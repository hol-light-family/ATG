#!/bin/bash
# Prune the segments of a finished run of run_holtrace.sh to its headline theorems, with
# HOLTrace's pruner holtrace-prune, and check the pruned segments as the others were checked:
# HOLTrace's C checker on every pruned segment, a replay of all of them through HOL Light's
# kernel in one fresh session, the link check, and the comparison of the headline lines with
# those of the traced session.
#
# usage (from the repository root):   holtrace/prune_segments.sh WORK_DIR RUN_NAME
#   WORK_DIR   the work directory of holtrace/run_holtrace.sh
#   RUN_NAME   the name of a run under WORK_DIR/run that had its good end (as ABC_check)
# The segments are pruned from the last one backwards (prune_segments.py says how). The pruned
# segments, a manifest and the logs are written to WORK_DIR/run/RUN_NAME/pruned, which then has
# the files of a run directory, so results_table.py and controls.sh take it as one
# (holtrace/controls.sh WORK_DIR RUN_NAME/pruned). Variables: HT_JOBS (processes of the link
# check, 4).
# Exit status 0 and the line GOOD END: the pruned segments passed every check.
set -e -o pipefail
[ $# -eq 2 ] || { echo "usage: $0 WORK_DIR RUN_NAME" >&2; exit 2; }
REPO=$(pwd -P)
[ -f "$REPO/holtrace/prune_segments.py" ] ||
  { echo "run this from the repository root" >&2; exit 2; }
WORK=$(cd "$1" && pwd -P); RUN="$WORK/run/$2"; P="$RUN/pruned"
HT="$WORK/holtrace-20261122"; HLR="$WORK/hol-light-replay"; JOBS=${HT_JOBS:-4}
grep -aq '@@REPLAY-DONE ok=true ' "$RUN/replay.log" 2> /dev/null &&
  tail -n 1 "$RUN/seg.manifest" | grep -q ' last$' ||
  { echo "$RUN has no finished run with a good replay" >&2; exit 2; }
[ ! -e "$P" ] || { echo "$P exists: remove it and run again" >&2; exit 1; }
if [ -d "$HLR/_opam" ]; then eval $(opam env --switch "$HLR/" --set-switch); fi
HEADLINES=$(tr '\n' ' ' < "$RUN/headlines.txt")
NHEAD=$(echo $HEADLINES | wc -w)

echo "== 1. HOLTrace's pruner"
FLAGS="gcc -std=gnu17 -O3 -fwrapv -g -march=native -mtune=native"
build_pruner () {
  (cd "$HT" && make holtrace-prune) && return 0
  (cd "$HT" && make holtrace-prune CC="$FLAGS") && return 0
  (cd "$HT" && make holtrace-prune CC="$FLAGS" DSECCOMP= LIBSECCOMP=)
}
if [ ! -x "$HT/holtrace-prune" ]; then
  build_pruner > "$WORK/build-prune.log" 2>&1 ||
    { echo "the pruner did not build: see $WORK/build-prune.log" >&2; exit 1; }
fi

echo "== 2. the segments pruned from the last one backwards"
mkdir -p "$P/empty" "$P/sum" "$P/scripts"
date -u +"start %Y-%m-%dT%H:%M:%SZ %s" > "$P/when.txt"
python3 -I -B "$REPO/holtrace/prune_segments.py" --manifest "$RUN/seg.manifest" \
  --headlines "$HEADLINES" --pruner "$HT/holtrace-prune" --out "$P" --sum "$RUN/sum" \
  --jobs "$JOBS" > "$P/prune.log" 2>&1 || { tail -n 3 "$P/prune.log"; exit 1; }
grep '^PRUNE-OK' "$P/prune.log" | cut -c1-300
date -u +"pruned %Y-%m-%dT%H:%M:%SZ %s" >> "$P/when.txt"

echo "== 3. the replay of the pruned segments; beside it the C checker on each of them"
cp "$REPO/holtrace/statement_digest.ml" "$REPO/holtrace/replay_segments.ml" \
  "$REPO/holtrace/core_statements.txt" "$P/scripts/"
printf '#use "%s";;\n#use "%s";;\n#use "%s";;\n' "$HLR/hol.ml" \
  "$P/scripts/statement_digest.ml" "$P/scripts/replay_segments.ml" > "$P/replay_init.ml"
cp "$RUN/headlines.txt" "$RUN/statements.traced.tsv" "$P/"
PIDS=
trap '[ -z "$PIDS" ] || kill $PIDS 2> /dev/null || true' EXIT
trap 'exit 130' INT TERM
( cd "$P/empty" && export HOLLIGHT_DIR="$HLR" HOLLIGHT_DEBUG_INFO=0 \
    HT_MANIFEST="$P/seg.manifest" HT_HEADLINES="$HEADLINES" \
    HT_STATEMENTS="$P/statements.traced.tsv" HT_STATEMENTS_OUT="$P/statements.replay.tsv" \
    HT_CORE_STATEMENTS="$P/scripts/core_statements.txt" HT_LINKS="$P/links.txt" &&
  unset HOLLIGHT_USE_MODULE HT_FOLLOW HT_TRACES HT_THMS HT_CHECK_THMS &&
  exec "$HLR/ocaml-hol" -init "$P/replay_init.ml" -I "$HLR" \
    < /dev/null > "$P/replay.log" 2>&1 ) &
PIDS=$!
GTIME=; if /usr/bin/time -f %M true > /dev/null 2>&1; then GTIME=1; fi
k=0
for f in $(awk '$1 == "SEG" {print $3}' "$P/seg.manifest"); do
  k=$((k + 1)); t0=$(date +%s)
  if [ -n "$GTIME" ]; then
    r=$( { /usr/bin/time -f "time=%es cpu=%Us+%Ss maxrss=%MkB" \
             "$HT/holtrace-verify" < "$f"; } 2>&1 | tr '\n' ' ') || true
  else
    r=$("$HT/holtrace-verify" < "$f" 2>&1 | tr '\n' ' ') || true
    r="$r time=$(( $(date +%s) - t0 ))s"
  fi
  echo "CHECK $k $f $r" >> "$P/ccheck.txt"
done
wait $PIDS || true
PIDS=
date -u +"replay-ended %Y-%m-%dT%H:%M:%SZ %s" >> "$P/when.txt"

echo "== 4. the link check of the pruned segments"
python3 -I "$REPO/holtrace/seglink.py" --manifest "$P/seg.manifest" --headlines "$HEADLINES" \
  --statements "$P/statements.link.tsv" --top-file "$P/top.txt" --jobs "$JOBS" \
  --sum "$P/sum" > "$P/link.log" 2>&1 || true
date -u +"link-ended %Y-%m-%dT%H:%M:%SZ %s" >> "$P/when.txt"

echo "== 5. results"
OK=1
bad () { echo "NOT GOOD: $1"; OK=0; }
NSEG=$(grep -c '^SEG ' "$P/seg.manifest")
NVER=$(grep -c '^CHECK [0-9]* [^ ]* verified ' "$P/ccheck.txt" 2> /dev/null || true)
echo "C checker: ${NVER:-0} of $NSEG pruned segments verified"
[ "${NVER:-0}" = "$NSEG" ] || bad "a pruned segment is not verified (see $P/ccheck.txt)"
grep -a '@@REPLAY-REFUSED\|@@LINK-FAILED\|@@HEADLINE-\|@@CORE-STATEMENT\|@@HEADLINES' \
  "$P/replay.log" | cut -c1-400 || true
grep -a '@@AXIOM\|@@REPLAY-DONE' "$P/replay.log" | cut -c1-400 || true
grep -aq "@@REPLAY-DONE ok=true segments=$NSEG axioms=3 .* headlines_ok=true " "$P/replay.log" ||
  bad "the replay did not restore the pruned segments with the headline theorems"
cmp -s "$P/statements.traced.tsv" "$P/statements.replay.tsv" ||
  bad "the replay of the pruned segments restored other headline statements"
cmp -s "$P/statements.traced.tsv" "$P/statements.link.tsv" ||
  bad "the link check read other headline statements in the pruned segments"
grep '^LINK-' "$P/link.log" | cut -c1-400 || true
grep -q '^LINK-OK ' "$P/link.log" || bad "the link check did not accept (see $P/link.log)"
echo "pruned segments and logs: $P"
if [ "$OK" = 1 ]; then
  TH=theorems; [ "$NHEAD" != 1 ] || TH=theorem
  echo "GOOD END: the $NHEAD headline $TH re-checked on $NSEG pruned segments"
else
  echo "NO GOOD END"; exit 1
fi
