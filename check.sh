#!/bin/sh
# Check only source files. The installed Lean 4.19.0 and its Std are sufficient.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C LEAN_NUM_THREADS=1
LEAN=${LEAN:-lean}
case "$("$LEAN" --version)" in
    *"version 4.19.0,"*) ;;
    *) echo "Use Lean 4.19.0 (set LEAN to its absolute path)." >&2; exit 1 ;;
esac

# A source tripwire in addition to the kernel check and axiom reports.
banned='sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|implemented_by|extern|opaque|partial'
banned="$banned|notation|infix|infixl|infixr|postfix|prefix|syntax|macro|macro_rules|elab|elab_rules|run_tac|run_cmd"
if grep -nE "(^|[^[:alnum:]_])($banned)([^[:alnum:]_]|$)" lean/*.lean; then
    echo "Unexpected Lean source construct" >&2
    exit 1
else
    test "$?" -eq 1 || exit 1
fi

work=$(mktemp -d "$PWD/lean-check.XXXXXX")
cleanup() {
    cd "$work/.."
    rm -f "$work"/*.lean "$work"/*.olean "$work"/audit
    rmdir "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
cp lean/*.lean "$work/"
cd "$work"
export LEAN_PATH=.
for mod in Binary Fast Scale Addition Budget Cuts Restrict LowSum Finish Examples SmallP Ten Three Main Checks; do
    echo "Checking $mod"
    if ! "$LEAN" -j1 -o "$mod.olean" "$mod.lean" >audit 2>&1; then
        cat audit
        exit 1
    fi
    cat audit
    awk '
        /warning:|sorry|admit/ {bad = 1}
        /depends on axioms:/ {
            sub(/^.*depends on axioms: /, "")
            if ($0 !~ /^\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$/)
                bad = 1
        }
        END {exit bad ? 1 : 0}
    ' audit || { echo "Unexpected diagnostic or dependency in $mod" >&2; exit 1; }
    case "$mod" in
        Main) grep -q "^'Addition.maximum' depends on axioms:" audit ;;
        Checks) grep -q "^'Addition.attained' depends on axioms:" audit ;;
    esac
done
echo "Lean checks passed."
