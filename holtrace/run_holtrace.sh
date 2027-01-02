#!/bin/bash
# Re-check one load of the repository with HOLTrace (https://holtrace.cr.yp.to/): trace ONE
# session that loads a check file, with the trace cut into segments; check every segment with
# HOLTrace's C checker; replay all segments through HOL Light's kernel in one session; check the
# links between the segments without HOL Light; compare the headline theorems of the three.
#
# usage (from the repository root):   holtrace/run_holtrace.sh HOL_LIGHT_DIR WORK_DIR CHECK_FILE
#   HOL_LIGHT_DIR  a built HOL Light (it must contain ocaml-hol); it is NOT modified
#   WORK_DIR       a directory for HOLTrace, two copies of HOL Light, and the segments and
#                  logs of each run (WORK_DIR/run/NAME)
#   CHECK_FILE     the check file to load, one of
#                  RH/check.ml  ABC/check.ml  H10/check.ml  H10/check_undecidability.ml
#                  Extras/check_fermat.ml  Extras/check_catalan.ml
#                  Extras/check_abc_consequences.ml  Extras/check_mazur.ml
#                  Extras/check_von_koch.ml  Extras/check_rh_forms.ml
#                  Extras/check_abc_consequences_belyi.ml  Extras/check_szpiro.ml
#                  Extras/check_lindelof.ml  Extras/check_mertens.ml  Extras/check_prime_gaps.ml
#                  Extras/check_primes_in_progressions.ml  Extras/check_least_nonresidue.ml
#                  Extras/check_miller.ml
#                  Extras/check_prime_ideal.ml  Extras/check_lindelof_lfunctions.ml
#                  Extras/check_quadratic_field_primes.ml
#                  Extras/check_consecutive_fourfull.ml
#                  Extras/check_kummer_fields.ml  Extras/check_artin.ml
#                  Extras/check_prime_ideals_short.ml
#                  Extras/check_least_primitive_root.ml  Extras/check_zero_counting.ml
#                  Extras/check_franel_landau.ml
#                  Extras/check_lfunction_zeros.ml
#                  Extras/check_landau_gronwall.ml
#                  Extras/check_riesz.ml
#                  Extras/check_squarefree.ml
#                  Extras/check_littlewood.ml
#                  Extras/check_abc_powers.ml
#                  Extras/check_littlewood_critical.ml
#                  Extras/check_zero_gaps.ml
#                  Extras/check_cramer.ml
#                  Extras/check_hasse.ml
#                  Extras/check_piltz.ml
#                  Extras/check_landau.ml
#                  Extras/check_explicit_formula.ml
#                  Extras/check_mason_stothers.ml
#                  Extras/check_littlewood_lfunctions.ml
#                  Extras/check_selberg.ml
#                  Extras/check_li_criterion.ml
#                  Extras/check_nicolas.ml
#                  Beal/check.ml, and check.ml, which loads it, are REFUSED: the finite searches
#                  of Beal's conjecture are not re-checked with HOLTrace (README.md, "What is
#                  re-checked and what is not")
# Run it in the environment in which your HOL Light runs (the opam switch that built it).
# WORK_DIR is set up by the first run and used again by the later ones; to run several loads at
# the same time, set it up first (SETUP_ONLY=1, then CHECK_FILE may be left out) and then start
# them.
# Environment:
#   HOLTRACE_TARBALL  a local copy of holtrace-20261122.tar.gz (otherwise it is downloaded)
#   HT_SEGMENT_MB     the size in MB at which a segment is cut between two phrases (default 50)
#   HT_HARD_MB        the size in MB at which a segment is cut inside a phrase (default: 3 times
#                     HT_SEGMENT_MB). Two phrases of the loads above reach it: the proof of
#                     CATALAN_CONJ_EVAL in the loads of Extras/check_catalan.ml and
#                     Extras/check_consecutive_fourfull.ml (one segment of each run is cut
#                     inside it), and the proof of FOURFULL_CANDIDATES in the second of
#                     these loads (eight segments of its run are cut inside it)
#   HT_BEAL_SEARCHES  yes: do not refuse Beal/check.ml and check.ml. By our measurements their
#                     trace is 1.3 to 2 TB, the traced load takes 9 to 17 days, and the replay
#                     as it is does not finish (README.md)
#   HT_FILES          a short trial: the load ends after this number of files behind HOL Light's
#                     core; the replay then compares every named theorem of the session with the
#                     restored one, since the headline theorems are not reached
#   HT_HEADLINES      the names of the headline theorems, blanks between (default: the names
#                     that CHECK_FILE prints; in a trial: none)
#   HT_HASHTT         1: trace in a copy of HOL Light with HOLTrace's hashtt patch (a hash in
#                     every type, term and theorem of the kernel). The tracer is faster then,
#                     but a proof whose search depends on OCaml's generic hash of a term can
#                     take another course, and two loads of this repository do not get
#                     through (README.md). The default, 0: the kernel file is unchanged and
#                     every proof runs exactly as in a load without HOLTrace
#   HT_JOBS           the number of processes of the link check (default 4)
#   HT_RUN_NAME       the name of the run directory under WORK_DIR/run (default: CHECK_FILE
#                     without .ml and with _ for /, as in ABC_check; trial_ before it in a trial)
#   SETUP_ONLY        if set, stop after setting up WORK_DIR
# The traced load, the C checker and the replay run at the same time: the checker and the replay
# follow the tracer segment by segment. See holtrace/README.md for time and memory.
# Exit status 0 and the line GOOD END: every check accepted. Logs and segments: WORK_DIR/run/NAME.
set -e -o pipefail
LOADS="RH/check.ml ABC/check.ml H10/check.ml H10/check_undecidability.ml Extras/check_fermat.ml"
LOADS="$LOADS Extras/check_catalan.ml Extras/check_abc_consequences.ml Extras/check_mazur.ml"
LOADS="$LOADS Extras/check_von_koch.ml Extras/check_rh_forms.ml"
LOADS="$LOADS Extras/check_abc_consequences_belyi.ml Extras/check_szpiro.ml"
LOADS="$LOADS Extras/check_lindelof.ml Extras/check_mertens.ml Extras/check_prime_gaps.ml"
LOADS="$LOADS Extras/check_primes_in_progressions.ml Extras/check_least_nonresidue.ml"
LOADS="$LOADS Extras/check_miller.ml"
LOADS="$LOADS Extras/check_prime_ideal.ml Extras/check_lindelof_lfunctions.ml"
LOADS="$LOADS Extras/check_quadratic_field_primes.ml"
LOADS="$LOADS Extras/check_consecutive_fourfull.ml"
LOADS="$LOADS Extras/check_kummer_fields.ml Extras/check_artin.ml"
LOADS="$LOADS Extras/check_prime_ideals_short.ml"
LOADS="$LOADS Extras/check_least_primitive_root.ml Extras/check_zero_counting.ml"
LOADS="$LOADS Extras/check_franel_landau.ml"
LOADS="$LOADS Extras/check_lfunction_zeros.ml"
LOADS="$LOADS Extras/check_landau_gronwall.ml"
LOADS="$LOADS Extras/check_riesz.ml"
LOADS="$LOADS Extras/check_squarefree.ml"
LOADS="$LOADS Extras/check_littlewood.ml"
LOADS="$LOADS Extras/check_abc_powers.ml"
LOADS="$LOADS Extras/check_littlewood_critical.ml"
LOADS="$LOADS Extras/check_zero_gaps.ml"
LOADS="$LOADS Extras/check_cramer.ml"
LOADS="$LOADS Extras/check_hasse.ml"
LOADS="$LOADS Extras/check_piltz.ml"
LOADS="$LOADS Extras/check_landau.ml"
LOADS="$LOADS Extras/check_explicit_formula.ml"
LOADS="$LOADS Extras/check_mason_stothers.ml"
LOADS="$LOADS Extras/check_littlewood_lfunctions.ml"
LOADS="$LOADS Extras/check_selberg.ml"
LOADS="$LOADS Extras/check_li_criterion.ml"
LOADS="$LOADS Extras/check_nicolas.ml"
[ $# -eq 3 ] || { [ $# -eq 2 ] && [ -n "$SETUP_ONLY" ]; } ||
  { echo "usage: $0 HOL_LIGHT_DIR WORK_DIR CHECK_FILE" >&2
    echo "  CHECK_FILE: one of $LOADS" >&2; exit 2; }
REPO=$(pwd -P)
CHECK=${3:-}
[ -f "$REPO/holtrace/trace_load.ml" ] && [ -f "$REPO/check.ml" ] && [ -f "$REPO/init.ml" ] ||
  { echo "run this from the repository root" >&2; exit 2; }
[ -z "$CHECK" ] || [ -f "$REPO/$CHECK" ] ||
  { echo "no check file $CHECK in the repository" >&2; exit 2; }
# The finite searches of Beal's conjecture are not re-checked with HOLTrace: the two check
# files that load them are refused, so that nobody starts a job of weeks without meaning to.
case "$CHECK" in
  check.ml|Beal/check.ml)
    if [ "$HT_BEAL_SEARCHES" != yes ]; then
      echo "$CHECK is NOT RE-CHECKED WITH HOLTRACE and this script refuses it: it loads the" >&2
      echo "finite searches of Beal's conjecture, whose trace would be 1.3 to 2 TB and whose" >&2
      echo "traced load would take 9 to 17 days by our measurements (holtrace/README.md, \"What" >&2
      echo "is re-checked and what is not\"). The check files that are re-checked:" >&2
      echo "  $LOADS" >&2
      echo "(To try it all the same: HT_BEAL_SEARCHES=yes.)" >&2
      exit 2
    fi;;
esac
HOL=$(cd "$1" && pwd -P)
[ -x "$HOL/ocaml-hol" ] || { echo "$HOL has no ocaml-hol: build HOL Light first" >&2; exit 2; }
TARBALL=
[ -z "$HOLTRACE_TARBALL" ] ||
  TARBALL=$(cd "$(dirname "$HOLTRACE_TARBALL")" && pwd -P)/$(basename "$HOLTRACE_TARBALL")
mkdir -p "$2"; WORK=$(cd "$2" && pwd -P)
HASHTT=${HT_HASHTT:-0}; SUFFIX=; [ "$HASHTT" != 1 ] || SUFFIX=_hashtt
NAME=${HT_RUN_NAME:-${HT_FILES:+trial_}$(echo "${CHECK%.ml}" | tr / _)$SUFFIX}
case "$REPO$HOL$WORK$CHECK$NAME" in
  *[!A-Za-z0-9_./+=,@:-]*) echo "a path has a blank or an unusual character" >&2; exit 2;;
esac
V=20261122
SHA=7e6cf89f7482cfebbd405d5e87fd26e14771872c17eb3707f87fdfa02ea8c878
HT="$WORK/holtrace-$V"; HTC="$WORK/holtrace-$V-cut"
HLT="$WORK/hol-light-trace"; HLR="$WORK/hol-light-replay"
RUN="$WORK/run/$NAME"
# With the unchanged kernel (the default) the files of the repository are loaded as they are;
# with the hashtt patch from a copy of them in which the patterns on the kernel's constructors
# are rewritten.
TREE="$REPO"
if [ "$HASHTT" = 1 ]; then
  HTC="$WORK/holtrace-$V-cut-hashtt"; HLT="$WORK/hol-light-trace-hashtt"; TREE="$WORK/tree"
fi
SEG_MB=${HT_SEGMENT_MB:-50}; HARD_MB=${HT_HARD_MB:-$((3 * SEG_MB))}; JOBS=${HT_JOBS:-4}
# If HOL Light has its own opam switch, use it, as hol.sh does.
if [ -d "$HOL/_opam" ]; then eval $(opam env --switch "$HOL/" --set-switch); fi

echo "== 1. HOLTrace $V"
cd "$WORK"
if [ ! -f "holtrace-$V.tar.gz" ]; then
  if [ -n "$TARBALL" ]; then cp "$TARBALL" "holtrace-$V.tar.gz"
  else curl -sSLO "https://holtrace.cr.yp.to/holtrace-$V.tar.gz"; fi
fi
if command -v sha256sum > /dev/null; then echo "$SHA  holtrace-$V.tar.gz" | sha256sum -c -
else echo "$SHA  holtrace-$V.tar.gz" | shasum -a 256 -c -; fi
[ -d "$HT" ] || tar -xzf "holtrace-$V.tar.gz"
# The C checker. Newer compilers need -std=gnu17 (the sources have a variable named bool);
# without libseccomp the checker is built without its sandbox, which changes no verdict.
FLAGS="gcc -std=gnu17 -O3 -fwrapv -g -march=native -mtune=native"
build_checker () {
  (cd "$HT" && make holtrace-verify) && return 0
  (cd "$HT" && make holtrace-verify CC="$FLAGS") && return 0
  echo "== building without the seccomp sandbox"
  (cd "$HT" && rm -f maybesandbox.o && make holtrace-verify CC="$FLAGS" DSECCOMP= LIBSECCOMP=)
}
if [ ! -x "$HT/holtrace-verify" ]; then
  build_checker > "$WORK/build.log" 2>&1 ||
    { echo "the C checker did not build: see $WORK/build.log" >&2; exit 1; }
  grep "^== building without" "$WORK/build.log" || true
fi

echo "== 2. two copies of HOL Light with HOLTrace (the original is left alone)"
[ "$HASHTT" != 1 ] || echo "   tracing with the hashtt patch of the kernel (HT_HASHTT=1)"
OV=$("$HOL/ocaml-hol" -version | sed 's/.* //') ||
  { echo "ocaml-hol does not start: run this in the environment of your HOL Light" >&2; exit 2; }
case "$OV" in
  5.[2-9]*|5.[1-9][0-9]*|[6-9].*) ;;
  *) echo "OCaml $OV: the tracer with cuts needs OCaml 5.2 or later" >&2; exit 2;;
esac
copy_hol () {
  [ ! -e "$1" ] || { echo "$1 is incomplete: remove it and run again" >&2; exit 1; }
  mkdir "$1" && tar -C "$HOL" --exclude=./.git --exclude=./_opam -cf - . | tar -C "$1" -xf -
}
# HOLTrace's installer, run from the package directory $1 with the command $2 on the copy $3. It
# starts a pool of processes and needs the start method "fork", which newer versions of Python
# no longer take by default; so it is started this way, and the package is not changed.
run_installer () {
  (cd "$1" && OCAML_VERSION="$OV" python3 -I -c 'import multiprocessing, sys
multiprocessing.set_start_method("fork")
exec(compile(open("install-worker").read(), "install-worker", "exec"))' "$2" "$3")
}
if [ ! -f "$HLT/.ht-ready" ]; then
  # For tracing: the tracer with cuts in the place of HOLTrace's tracer (the installer treats
  # it as its own: a copy of the package holds it under that name), and the loader, loaded
  # right behind the tracer. By default HOLTrace's plain install, which leaves the kernel file
  # unchanged; the tracer is then the variant that plain_tracer.py makes of it (tables that
  # need no hash in the kernel's terms). With HT_HASHTT=1 HOLTrace's install+hashtt, which
  # changes the kernel file.
  copy_hol "$HLT"
  [ -d "$HTC" ] || cp -R "$HT" "$HTC"
  if [ "$HASHTT" = 1 ]; then
    cp "$REPO/holtrace/holtrace_save_cut.ml" "$HTC/holtrace_save.ml"
    run_installer "$HTC" install+hashtt "$HLT"
  else
    python3 -I "$REPO/holtrace/plain_tracer.py" "$REPO/holtrace/holtrace_save_cut.ml" \
      "$HTC/holtrace_save.ml"
    run_installer "$HTC" install "$HLT"
  fi
  cp "$REPO/holtrace/holtrace_loader.ml" "$HLT/holtrace_loader.ml"
  awk '{print} $0 == "loads \"holtrace_save.ml\";;" {print "loads \"holtrace_loader.ml\";;"}' \
    "$HLT/hol_lib.ml" > "$HLT/hol_lib.ml.new"
  mv "$HLT/hol_lib.ml.new" "$HLT/hol_lib.ml"
  grep -q '^loads "holtrace_loader.ml";;$' "$HLT/hol_lib.ml" ||
    { echo "the loader was not installed in $HLT/hol_lib.ml" >&2; exit 1; }
  touch "$HLT/.ht-ready"
fi
if [ ! -f "$HLR/.ht-ready" ]; then
  # For the replay: HOLTrace's plain install, which leaves the kernel file unchanged.
  copy_hol "$HLR"; run_installer "$HT" install "$HLR"; touch "$HLR/.ht-ready"
fi

if [ "$HASHTT" = 1 ] && [ ! -f "$TREE/.ht-ready" ]; then
  echo "== 3. a copy of the files of this repository with the pattern rewrite of install+hashtt"
  [ ! -e "$TREE" ] || { echo "$TREE is incomplete: remove it and run again" >&2; exit 1; }
  SKIP=
  case "$WORK/" in "$REPO"/*) SKIP=${WORK#"$REPO"/}; SKIP=${SKIP%%/*};; esac
  python3 -I "$REPO/holtrace/hashtt_copy.py" "$HT/install-worker" "$REPO" "$TREE" \
    "$WORK/tree-changes.txt" $SKIP
  touch "$TREE/.ht-ready"
fi
[ -z "$SETUP_ONLY" ] || { echo "setup done (SETUP_ONLY is set)"; exit 0; }

echo "== 4. the traced load of $CHECK in segments; the C checker and the replay follow it"
[ ! -e "$RUN/trace.log" ] ||
  { echo "$RUN has a run (remove it, or set HT_RUN_NAME or another WORK_DIR)" >&2; exit 1; }
# The headline theorems: the names that the check file prints (its lines "NAME",NAME).
if [ -n "$HT_FILES" ]; then HEADLINES=${HT_HEADLINES:-}; NAMES=all
else
  HEADLINES=${HT_HEADLINES:-$(python3 -I -c 'import re, sys
print(" ".join(m.group(1) for m in re.finditer(
    r"\"([A-Za-z0-9_\x27]+)\"\s*,\s*\1\s*[;\]]", open(sys.argv[1]).read())))' "$REPO/$CHECK")}
  NAMES=headlines
  [ -n "$HEADLINES" ] || { echo "$CHECK prints no headline theorem" >&2; exit 2; }
fi
NHEAD=$(echo $HEADLINES | wc -w)
mkdir -p "$RUN/empty" "$RUN/sum"
echo "$HEADLINES" | tr ' ' '\n' | sed '/^$/d' > "$RUN/headlines.txt"
echo "   $NHEAD headline theorems; run directory $RUN"
# Each session reads hol.ml and then its script from the file that -init names, as init.ml of
# this repository does: a load made there is no phrase of the toplevel's loop and needs much
# less memory. HOLLIGHT_USE_MODULE must not be set, so that the sources of the copy are loaded.
# The scripts of the sessions are copied into the run directory and read from there: a run
# keeps what it ran, and a later change of this directory does not reach a running session.
mkdir -p "$RUN/scripts"
cp "$REPO/holtrace/statement_digest.ml" "$REPO/holtrace/trace_load.ml" \
  "$REPO/holtrace/replay_segments.ml" "$REPO/holtrace/core_statements.txt" "$RUN/scripts/"
for S in trace replay; do
  if [ $S = trace ]; then H=$HLT; F=trace_load.ml; else H=$HLR; F=replay_segments.ml; fi
  printf '#use "%s";;\n#use "%s";;\n#use "%s";;\n' "$H/hol.ml" \
    "$RUN/scripts/statement_digest.ml" "$RUN/scripts/$F" > "$RUN/${S}_init.ml"
done
GTIME=; if /usr/bin/time -f %M true > /dev/null 2>&1; then GTIME=1; fi
PIDS=
trap '[ -z "$PIDS" ] || kill $PIDS 2> /dev/null || true' EXIT
trap 'exit 130' INT TERM
date -u +"start %Y-%m-%dT%H:%M:%SZ %s" > "$RUN/when.txt"
( cd "$TREE" && export HOLLIGHT_DIR="$HLT" HOLLIGHT_DEBUG_INFO=0 \
    HOLTRACE_SAVE="$RUN/seg" HOLTRACE_CUT_MB="$SEG_MB" HOLTRACE_CUT_HARD_MB="$HARD_MB" \
    HT_CHECK="$CHECK" HT_HEADLINES="$HEADLINES" HT_NAMES="$NAMES" \
    HT_STATEMENTS="$RUN/statements.traced.tsv" HT_THMS="$RUN/thms.tsv" \
    HT_MAX_FILES="${HT_FILES:-0}" && unset HOLLIGHT_USE_MODULE &&
  exec "$HLT/ocaml-hol" -init "$RUN/trace_init.ml" -I "$HLT" \
    < /dev/null > "$RUN/trace.log" 2>&1 ) &
TRACE_PID=$!; PIDS="$PIDS $TRACE_PID"
( cd "$RUN/empty" && export HOLLIGHT_DIR="$HLR" HOLLIGHT_DEBUG_INFO=0 \
    HT_MANIFEST="$RUN/seg.manifest" HT_FOLLOW=1 HT_STOP="$RUN/trace.ended" \
    HT_HEADLINES="$HEADLINES" HT_STATEMENTS="$RUN/statements.traced.tsv" \
    HT_STATEMENTS_OUT="$RUN/statements.replay.tsv" \
    HT_CORE_STATEMENTS="$RUN/scripts/core_statements.txt" \
    HT_THMS="$RUN/thms.tsv" HT_CHECK_THMS="${HT_FILES:+1}" HT_LINKS="$RUN/links.txt" &&
  unset HOLLIGHT_USE_MODULE &&
  exec "$HLR/ocaml-hol" -init "$RUN/replay_init.ml" -I "$HLR" \
    < /dev/null > "$RUN/replay.log" 2>&1 ) &
REPLAY_PID=$!; PIDS="$PIDS $REPLAY_PID"
# The C checker on every segment as it is closed: a line CHECK k file <the checker's line> in
# ccheck.txt, with the time and, where GNU time is at hand, the cpu time and the peak memory.
# (The two sessions write their own cpu time and peak memory into their logs, from /proc.)
check_follow () {
  local k=0 n line f r t0 ended
  while :; do
    ended=0; [ ! -e "$RUN/trace.ended" ] || ended=1      # read before the manifest
    n=$(grep -c 'redecl=' "$RUN/seg.manifest" 2> /dev/null || true); n=${n:-0}
    if [ "$n" -gt "$k" ]; then
      k=$((k + 1)); line=$(grep 'redecl=' "$RUN/seg.manifest" | sed -n "${k}p")
      f=$(echo "$line" | awk '{print $3}'); t0=$(date +%s)
      if [ -n "$GTIME" ]; then
        r=$( { /usr/bin/time -f "time=%es cpu=%Us+%Ss maxrss=%MkB" \
                 "$HT/holtrace-verify" < "$f"; } 2>&1 | tr '\n' ' ') || true
      else
        r=$("$HT/holtrace-verify" < "$f" 2>&1 | tr '\n' ' ') || true
        r="$r time=$(( $(date +%s) - t0 ))s"
      fi
      echo "CHECK $k $f $r" >> "$RUN/ccheck.txt"
      case "$line" in *" last") break;; esac
    elif [ "$ended" = 1 ]; then
      echo "CHECK gave up: the tracing session ended without a last segment" >> "$RUN/ccheck.txt"
      break
    else sleep 20; fi
  done
}
check_follow &
CHECK_PID=$!; PIDS="$PIDS $CHECK_PID"
echo "trace $TRACE_PID replay $REPLAY_PID checker $CHECK_PID" > "$RUN/pids"
echo "   running: $RUN/trace.log (tracing), replay.log (replay), ccheck.txt (C checker)"
wait "$TRACE_PID" || true
touch "$RUN/trace.ended"
date -u +"trace-ended %Y-%m-%dT%H:%M:%SZ %s" >> "$RUN/when.txt"
wait "$CHECK_PID" || true
wait "$REPLAY_PID" || true
date -u +"replay-ended %Y-%m-%dT%H:%M:%SZ %s" >> "$RUN/when.txt"
PIDS=

echo "== 5. the link check of the segments (without HOL Light)"
TOP=; [ -z "$HEADLINES" ] || TOP="--statements $RUN/statements.link.tsv --top-file $RUN/top.txt"
python3 -I "$REPO/holtrace/seglink.py" --manifest "$RUN/seg.manifest" \
  --headlines "$HEADLINES" $TOP --jobs "$JOBS" --sum "$RUN/sum" > "$RUN/link.log" 2>&1 || true
date -u +"link-ended %Y-%m-%dT%H:%M:%SZ %s" >> "$RUN/when.txt"

echo "== 6. results"
OK=1
bad () { echo "NOT GOOD: $1"; OK=0; }
NSEG=$(grep -c 'redecl=' "$RUN/seg.manifest" 2> /dev/null || true); NSEG=${NSEG:-0}
NVER=$(grep -c '^CHECK [0-9]* [^ ]* verified ' "$RUN/ccheck.txt" 2> /dev/null || true)
grep -a '@@TRACE-END load_ok=true ' "$RUN/trace.log" | cut -c1-300 ||
  bad "the traced load did not reach its end (see $RUN/trace.log)"
tail -n 1 "$RUN/seg.manifest" 2> /dev/null | grep -q ' last$' || bad "the trace has no last segment"
# what the check file printed in the traced session: the theorems, their hypotheses, the axioms
# (from the first line "NAME =" of a headline theorem to the next line of the scripts)
if [ -n "$HEADLINES" ] && [ -z "$HT_FILES" ]; then
  awk -v hs="$HEADLINES" 'BEGIN {n = split(hs, a, " "); for (i = 1; i <= n; i++) h[a[i] " ="] = 1}
       !p && ($0 in h) {p = 1} /^@@/ {if (p) exit} p' "$RUN/trace.log" > "$RUN/printed.txt" || true
  grep -q '^axioms of the session: 3$' "$RUN/printed.txt" ||
    bad "the traced session did not print its three axioms (see $RUN/printed.txt)"
fi
echo "C checker: ${NVER:-0} of $NSEG segments verified"
[ "$NSEG" -gt 0 ] && [ "${NVER:-0}" = "$NSEG" ] ||
  bad "a segment is not verified (see $RUN/ccheck.txt)"
grep -a '@@REPLAY-REFUSED\|@@LINK-FAILED\|@@FOLLOW-GAVE-UP\|@@NAME-\|@@NAMES-CHECK' \
  "$RUN/replay.log" | cut -c1-400 || true
grep -a '@@HEADLINE-\|@@CORE-STATEMENT\|@@HEADLINES\|@@AXIOM\|@@REPLAY-DONE' "$RUN/replay.log" |
  cut -c1-400 || true
grep -aq "@@REPLAY-DONE ok=true segments=$NSEG axioms=3 " "$RUN/replay.log" ||
  bad "the replay did not restore every segment with three axioms (see $RUN/replay.log)"
if [ -n "$HT_FILES" ]; then
  grep -aq '@@NAMES-CHECK listed=\([0-9]*\) same=\1 different=0 missing=0@@' "$RUN/replay.log" ||
    bad "a named theorem of the traced session was not restored with its statement"
fi
if [ -n "$HEADLINES" ]; then
  # the headline theorems: the same lines from the traced session, the replay and the link
  # check; each without hypotheses and with a definition for every constant and type under it
  T="$RUN/statements.traced.tsv"
  [ "$(wc -l < "$T" 2> /dev/null || echo 0)" = "$NHEAD" ] ||
    bad "the traced session did not write its $NHEAD headline theorems (see $T)"
  cmp -s "$T" "$RUN/statements.replay.tsv" ||
    bad "the replay restored other headline statements than the traced session has"
  cmp -s "$T" "$RUN/statements.link.tsv" ||
    bad "the link check read other headline statements than the traced session has"
  if awk -F'\t' '$2 != 0 || $7 != "-" {bad = 1} END {exit bad}' "$T" 2> /dev/null; then :
  else bad "a headline theorem has a hypothesis or rests on a name without a definition"; fi
  grep -aq '@@REPLAY-DONE .* headlines_ok=true ' "$RUN/replay.log" ||
    bad "the replay did not confirm the headline theorems (see $RUN/replay.log)"
  echo "headline theorems: $NHEAD; their lines (name, hypotheses, sha256 of the statement," \
    "sha256 with the definitions) are in $T"
  # the same lines from a load without the tracer, if holtrace/untraced_statements.sh made them
  if [ -f "$RUN/statements.untraced.tsv" ]; then
    if cmp -s "$T" "$RUN/statements.untraced.tsv"; then
      echo "the untraced load ($RUN/statements.untraced.tsv) has the same lines"
    else bad "the untraced load has other headline statements than the traced session"; fi
  fi
fi
grep '^LINK-' "$RUN/link.log" | cut -c1-400 || true
grep -q '^LINK-OK ' "$RUN/link.log" || bad "the link check did not accept (see $RUN/link.log)"
echo "segments and logs: $RUN"
if [ "$OK" = 1 ]; then
  if [ -n "$HT_FILES" ]; then
    echo "GOOD END of the trial ($CHECK, files behind the core: $HT_FILES): $NSEG segments"
  else
    TH=theorems; [ "$NHEAD" != 1 ] || TH=theorem
    echo "GOOD END: the $NHEAD headline $TH of $CHECK re-checked in $NSEG segments"
  fi
else
  echo "NO GOOD END"; exit 1
fi
