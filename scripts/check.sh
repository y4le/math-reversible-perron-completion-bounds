#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake --wfail build Minimal

# Register advertised capstones here using their fully qualified Lean names.
capstones=(
  Minimal.Selection.kPeak_local_range
  Minimal.Selection.twoPeak_local_range
  Minimal.Selection.twoPeak_floor_gt_onePoint
  Minimal.Selection.twoPeak_floor_eq_iff
  Minimal.Selection.antipodalSix_attains_floor
  Minimal.Selection.directedSix_breaks_twoPeak_floor
  Minimal.Selection.peak_resolvent_sandwich
  Minimal.Selection.peak_lower_bound_eq_iff
  Minimal.Selection.two_state_attains
  Minimal.Selection.directed_cycle_breaks_lower_bound
  Minimal.Selection.two_state_lower_witness
  Minimal.Selection.existsUnique_twoPoint_root
  Minimal.Selection.twoPeak_cycleLaw_extrema
  Minimal.Selection.twoPeak_cycleLaw_strictMono
  Minimal.Selection.sixCycle_extremizers
  Minimal.Selection.disjointSix_breaks_extrema
)
capstones+=("$@")
if [[ -z ${capstones[0]+set} ]]; then
  exit 0
fi

work=$(mktemp -d)
audit="$work/MinimalAxiomAudit.lean"
trap 'unlink "$audit" && rmdir "$work"' EXIT
printf 'import Minimal\n' > "$audit"

cat >> "$audit" <<'LEAN'
open Lean
run_cmd do
  let modules := (← getEnv).header.moduleNames
  let forbidden := modules.filter fun name =>
    name.toString.startsWith "Mathlib.MeasureTheory" ||
    name.toString.startsWith "Mathlib.Probability"
  unless forbidden.isEmpty do
    throwError "Unexpected measure or probability imports: {forbidden}"
  logInfo m!"Checked {modules.size} transitive imports. No measure or probability imports."
LEAN

identifier="^[[:alpha:]_][[:alnum:]_']*(\.[[:alpha:]_][[:alnum:]_']*)*$"
for capstone in "${capstones[@]}"; do
  if [[ ! $capstone =~ $identifier ]]; then
    printf 'Invalid capstone name: %s\n' "$capstone" >&2
    exit 1
  fi
  printf '#print axioms %s\n' "$capstone" >> "$audit"
done

if ! output=$(lake env lean -DwarningAsError=true "$audit" 2>&1); then
  printf '%s\n' "$output" >&2
  exit 1
fi
printf '%s\n' "$output"
# Lean wraps a long axiom list onto continuation lines that begin with one space.
reports=${output//$'\n '/ }

for capstone in "${capstones[@]}"; do
  report=$(grep -F -- "'$capstone' " <<< "$reports" || true)
  if [[ $report == "'$capstone' does not depend on any axioms" ]]; then
    continue
  fi

  prefix="'$capstone' depends on axioms: ["
  if [[ $report != "$prefix"*']' || $report == *$'\n'* ]]; then
    printf 'Expected one axiom report for %s\n' "$capstone" >&2
    exit 1
  fi

  axioms=${report#"$prefix"}
  IFS=, read -r -a dependencies <<< "${axioms%]}"
  for dependency in "${dependencies[@]}"; do
    case "${dependency//[[:space:]]/}" in
      propext|Classical.choice|Quot.sound) ;;
      *)
        printf 'Unexpected axiom for %s: %s\n' "$capstone" "$dependency" >&2
        exit 1
        ;;
    esac
  done
done
