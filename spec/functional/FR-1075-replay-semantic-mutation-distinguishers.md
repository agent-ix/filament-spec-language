---
id: FR-1075
org: agent-ix
title: "Replay semantic mutation distinguishers"
type: FR
relationships:
  - { target: ix://agent-ix/filament-spec-language/FR-491, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-331, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-217, type: depends_on }
  - { target: ix://agent-ix/filament-spec-language/FR-941, type: depends_on }
---
# FR-1075: Replay semantic mutation distinguishers

## Description

When a qualified batch evaluator proposes a semantic mutation distinguisher,
the sensitivity assessment SHALL confirm it with native replay.

## Behavior

Keep the original checked obligation, admitted domain and fixed test oracle
independent of the checked mutant. Assign each mutant a stable identifier,
operator and source occurrence. Identify each input, trace or model in the
ordered corpus and retain its admissions, observed completeness and limits.
Classify input or trace perturbations separately from requirement and model
mutations. Evaluate both obligations over the same declared comparison
domain, retaining outcomes and definedness for each side.

Candidates are ordered by mutant, distinction direction and corpus ordinal.
Validate returned mutant ordinals and corpus indices before looking up
witness evidence. Protocol replay preserves original admission stages,
limits and typed dispositions.
The shared CPU campaign worker team fills caller-admitted output slots by
ordinal. The mutation owner sets the window and worker bounds, commits the
canonical prefix, and performs the independent replay before scoring.
Materialize enough input and evaluation identity to replay both sides and
reproduce the same distinction, including a distinguishing undefined result
when supported. A test-suite detection counts only when the fixed tests and
oracle discriminate it; a newly generated witness is separate evidence.
Incomplete replay, invalid evidence or unsupported mutants remain
unresolved with their cause.

Report semantic disposition separately from whether the fixed suite completed
and detected the mutant. Claim scoped equivalence only with an independently
checked argument over the declared domain or complete exact coverage of it
with equal outcomes. Classify strengthening or weakening only with established
strict inclusion over the declared comparable domain. Opposing comparable
witnesses establish incomparability. An undefined outcome only
establishes a definedness difference, and a refused comparison cannot establish
inclusion or equivalence.

The fixed-suite sensitivity fraction divides replay-confirmed fixed-suite
detections by all eligible mutants independently established distinguishable
under the same scope, including known distinguishable mutants the suite
missed. Report per-mutant fixed-suite coverage and typed semantic disposition,
including scoped-equivalent, unsupported, infeasible and unresolved. A complete
fixed suite that finds no difference does not close a larger comparison domain.
Publish the counts needed to reconstruct the fraction and report it as
unavailable when its denominator is zero.

## Dependencies

[FR-491](./FR-491-evaluate-a-state-clause-through-the-replay-facade.md) owns
replaying state evaluation. Observed temporal and protocol candidates use the
existing [temporal](./FR-331-replay-a-temporal-counterexample-over-an-observed-trace.md)
and [protocol](./FR-941-decide-a-finite-replay-item-over-a-supplied-protocol-trace.md)
evaluation and replay owners.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-1075-AC-1 | Over the admitted integer domain 0 through 10, the original predicate x ≤ 5 and a mutant x ≤ 7 yield an original-false/mutant-true witness at 6 in ascending order, even if the row for 7 completes first. Replay confirms 6 for both predicates. Fixed tests at 0, 5 and 9 miss that mutant and detect x < 5. With both independently established distinguishable the sensitivity is 1/2. | Test |
| FR-1075-AC-2 | The exact same domain shows x ≤ 5 and x < 6 are equivalent. A prefix ending at 4 with unexamined inputs yields no equivalence. Invalid inputs, unsupported mutations and resource stops have independent dispositions and reconstructible denominator counts. With only equivalent and unresolved cases the fraction is unavailable. A definedness difference reports its locus without implying strict inclusion. | Test |
| FR-1075-AC-3 | Over a bounded response property, replay distinguishes a mutant whose endpoint admits an additional event. An impossible trace and an unactivated obligation produce their existing admission or vacuity result and do not count as detected mutations. Corrupting the returned witness identity prevents detection. | Test |
