#!/bin/bash
# The lines of the headline theorems from a load WITHOUT the tracer, for the comparison with a
# run of run_holtrace.sh: one session of the replay copy of HOL Light (its kernel file is
# unchanged; HOLTrace's plain install keeps the list of the type definitions) loads the check
# file from the files of this repository as they are, and writes for every headline theorem the
# digest of its statement and of the definitions under it.
#
# usage (from the repository root):   holtrace/untraced_statements.sh WORK_DIR CHECK_FILE
#   WORK_DIR    a work directory that holtrace/run_holtrace.sh has set up
#   CHECK_FILE  as for run_holtrace.sh (any check file of the repository: this is an ordinary
#               load, so Beal/check.ml and check.ml are not refused here)
# The lines are written to WORK_DIR/run/NAME/statements.untraced.tsv (NAME as in
# run_holtrace.sh; HT_RUN_NAME sets another), the log to untraced.log beside it. If the run
# directory has the file statements.traced.tsv of a traced run, the two are compared: exit
# status 0 and the line SAME STATEMENTS if they are equal. The load takes the time and the
# memory of an ordinary load of the check file.
set -e -o pipefail
[ $# -eq 2 ] || { echo "usage: $0 WORK_DIR CHECK_FILE" >&2; exit 2; }
REPO=$(pwd -P)
CHECK=$2
[ -f "$REPO/holtrace/untraced_statements.ml" ] && [ -f "$REPO/$CHECK" ] ||
  { echo "run this from the repository root, with a check file of the repository" >&2; exit 2; }
WORK=$(cd "$1" && pwd -P); HLR="$WORK/hol-light-replay"
[ -f "$HLR/.ht-ready" ] || { echo "$WORK is not set up: run holtrace/run_holtrace.sh" >&2; exit 2; }
NAME=${HT_RUN_NAME:-$(echo "${CHECK%.ml}" | tr / _)}
RUN="$WORK/run/$NAME"
if [ -d "$HLR/_opam" ]; then eval $(opam env --switch "$HLR/" --set-switch); fi
HEADLINES=${HT_HEADLINES:-$(python3 -I -c 'import re, sys
print(" ".join(m.group(1) for m in re.finditer(
    r"\"([A-Za-z0-9_\x27]+)\"\s*,\s*\1\s*[;\]]", open(sys.argv[1]).read())))' "$REPO/$CHECK")}
[ -n "$HEADLINES" ] || { echo "$CHECK prints no headline theorem" >&2; exit 2; }
mkdir -p "$RUN/untraced"
cp "$REPO/holtrace/statement_digest.ml" "$REPO/holtrace/untraced_statements.ml" "$RUN/untraced/"
printf '#use "%s";;\n#use "%s";;\n#use "%s";;\n' "$HLR/hol.ml" \
  "$RUN/untraced/statement_digest.ml" "$RUN/untraced/untraced_statements.ml" \
  > "$RUN/untraced/init.ml"
OUT="$RUN/statements.untraced.tsv"
echo "   running: $RUN/untraced.log"
( cd "$REPO" && export HOLLIGHT_DIR="$HLR" HOLLIGHT_DEBUG_INFO=0 HT_CHECK="$CHECK" \
    HT_HEADLINES="$HEADLINES" HT_STATEMENTS_OUT="$OUT" &&
  unset HOLLIGHT_USE_MODULE HOLTRACE_SAVE &&
  exec "$HLR/ocaml-hol" -init "$RUN/untraced/init.ml" -I "$HLR" \
    < /dev/null > "$RUN/untraced.log" 2>&1 ) || true
grep -a '@@UNTRACED-END load_ok=true ' "$RUN/untraced.log" | cut -c1-300 ||
  { echo "the load did not reach its end (see $RUN/untraced.log)"; exit 1; }
[ "$(wc -l < "$OUT")" = "$(echo $HEADLINES | wc -w)" ] ||
  { echo "a headline theorem is missing (see $RUN/untraced.log)"; exit 1; }
if [ -f "$RUN/statements.traced.tsv" ]; then
  if cmp -s "$OUT" "$RUN/statements.traced.tsv"; then
    echo "SAME STATEMENTS: the untraced load and the traced run have the same $(wc -l < "$OUT")" \
      "lines ($OUT)"
  else echo "DIFFERENT STATEMENTS: $OUT and $RUN/statements.traced.tsv differ"; exit 1; fi
else echo "the lines are in $OUT (no traced run there to compare with)"; fi
