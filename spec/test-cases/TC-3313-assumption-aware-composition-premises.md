---
id: TC-3313
title: "Assumption-aware component guarantee checks"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-1083
    type: verifies
---
# TC-3313: Assumption-aware component guarantee checks

## Description

Check that an assume-guarantee composition carries each exact peer assumption
into the component guarantee check, and that unsupported or adversarial
contexts never become a proved composition.

## Test Procedure

Use an acyclic composition over one shared subject with peer guarantee `H`
and dependent component guarantee `G`, where the engine's conditional query
for `H => G` is proved and an empty-context query for `G` has a counterexample
that violates `H`. Use a recording assumption-aware engine fixture to inspect
the exact subject, extent, fairness and assumption slot identities received.
Run additional variants for the empty-set weakening path, forged or stale
contexts, circular dependencies, liveness, fairness and closure-stutter
counterexamples. Inspect the composition discharge record, replay data and
certificate validation inputs under the FR-176 rules.

## Vectors

| Vector | Mutation | Expected disposition |
| --- | --- | --- |
| AP-01 | Check `G` under the proved peer guarantee `H` in an acyclic same-subject composition | The engine receives the exact `H` context and proves `H => G`; the composition is `proved` only after the `H` slot is also proved; discharge records the exact context used (FR-1083-AC-1) |
| AP-02 | Supply an empty-context proof, a proof under a non-subset context, a stale proof, a reordered context, and two items with equal claim identity but different assumption identities | The empty-context proof fills a slot by weakening; all non-subset or mismatched cases fail to fill it; different contexts are not merged (FR-1083-AC-2) |
| AP-03 | Form a two-guarantee cycle in which each guarantee assumes the other | The composition is `unsupported` before premise items are checked; no cycle member proves another (FR-1083-AC-3) |
| AP-04 | Use a liveness guarantee or fairness premise outside the engine's exact supported profile; mutate a candidate replay with a missing assumption, wrong fairness, or closure stutter step | The engine outcome remains `unsupported` or `inconclusive`; the candidate cannot prove or refute the assumed check without exact replay under FR-176 (FR-1083-AC-4) |
| AP-05 | Remove or alter one assumption from the discharge record, replay evidence or certificate query | Validation rejects or leaves the evidence uncertified; no proved/certified result is accepted under a different context (FR-1083-AC-5) |

## Expected Results

Only an acyclic composition whose peer guarantees are independently proved
under authorized assumption sets may settle `proved`. Every used assumption
is bound to the same subject and check in the item's identity, discharge,
replay and certificate evidence. Cycles and any liveness, fairness, stutter or
identity case the engine cannot decide soundly remain unsupported or
inconclusive, never proved.
