---
id: FR-628
title: "Request possible, always-possible and unique-path state-graph items through analyze"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-620
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-165
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-166
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-168
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-169
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-170
    type: depends_on
---
# FR-628: Request possible, always-possible and unique-path state-graph items through analyze

## Description

When a `native-analyze/1` item names a checked state-graph claim
(`possible`, `always possible` or `unique path`, FR-165), FSL SHALL decide the
claim over the explored state graph (FR-167, FR-168). The FR-621 members of the
item carry its verdict, witness or counterexample and certificate.

## Inputs

### Request item

- `claim`: the declared name of a state-graph claim; `kind`
  `temporal-satisfaction`, `temporal.item_kind` `formula`.
- `temporal.subject`, `temporal.limits` (FR-625's members) and
  `temporal.witness_samples` with `temporal.seed`, the number of seeded walks
  phase 0 draws for a `possible` claim per instance and initial state, and
  their seed (FR-166). `witness_samples` bounds the walks, not the witnesses:
  FR-166 keeps the witness of the lowest-index walk that found one, so an
  instance has at most one sampled witness per initial state.
- `claim` names a checked claim. A target that the checker refuses, such as
  `c.value = 4` over a field typed `Int[0, 3]` (FR-104), refuses the program
  at check, so it never becomes an item; an unreachable target is written
  with values inside the field's type.
- Negotiation routes the item only to a backend whose manifest lists the
  claim's form in `state_graph_forms` (FSpec FR-390).

## Outputs

- `record`: `proved` or `refuted` with FR-169's settlement method; a proof
  carries the state-graph certificate. The claim-level record also carries
  `instance` when the selected record is refuted or is the first non-proved
  record and the claim has an `over` parameter. Its `key` is the bound
  object's canonical universe key. The binding is present even when the
  selected non-proved result has no evidence, and is omitted for proved
  records and claims without `over`.
- `counterexample` for a refuted `always possible` claim: a path to a state
  from which no goal state is reachable; for a refuted `unique path` claim:
  two distinct paths. A `possible` proof carries its witness paths in the
  record's evidence, an initial state's path being phase 0's witness with its
  `sampled` source when phase 0 found one (FSpec FR-393 `WitnessSource`); each
  is replayed (FR-170).

## Behavior

- **Bounded Possible.** An omitted walk count permits symbolic selection.
  A positive count requests explicit sampling. A seed or walk-step limit
  with no count requests sampling with the published count. An explicit
  zero disables sampling even with a seed or a walk-step limit. Explicit
  exploration, including fallback, uses the original FR-166 sampling settings.
  For an ordinary untimed bounded source request without requested sampling
  and with automatic method selection, EN-1 uses packed
  exploration below depth 8. At depth 8 or more, EN-1 attempts the complete
  symbolic encoding when the finite checked subject is in its fragment and
  the primary solver is configured. EN-1 searches transition depths from
  zero through the requested horizon and covers every initial state. It
  may report a completed horizon-open result only when the missing witness
  obligations reach an open frontier. When the checked fragment establishes
  definedness and each initial has a witness, EN-1 selects the shortest
  witness, breaking ties by FR-168 edge order, and replays each path before
  settling. A bounded-open result retains the replayed witness as evidence
  of the hit and reports the item as inconclusive. The record identifies the
  actual method, effective walk count and selection or decline reason.
  Automatic selection uses the existing state-graph route for
  requests requiring independent certification, unavailable or inconclusive
  symbolic executions, and rejected symbolic witness proposals. Typed
  resource stops during concrete replay retain their existing settlement.
- A source request can require this method using backend `en-1` and
  `options.method` `symbolic-possible`. If the method cannot establish the
  outcome, EN-1 reports the unavailability of that selection. The host
  selects the local primary solver through an absolute executable path in
  `FSL_CVC5`; the symbolic method starts it with a hard memory limit.
- **Budgets.** An exploration stopped by a limit with open nodes settles
  `incomplete` with `LimitReached{limit}`, unless the explored graph already
  decides the claim (FR-169), which settles it, or the item is a `possible`
  claim holding a witness for every initial state. That item settles
  `inconclusive` with `well-definedness-unchecked` (FR-166, FR-169): a
  witness exists, but the stopped run could not rule out a reachable
  undefined evaluation of the target, which would refute it (FSpec FR-391),
  so the record says a witness was found and the claim is unsettled rather
  than that nothing was learned. An `always possible` or `unique path` item
  has no witness that settles it early, so a stop leaves it `incomplete`.
- **Evidence encoding.** The item's evidence is FSpec FR-393's
  `GraphEvidence`. Its `instance.key` is the bound object's universe key in
  FSpec FR-181 typed canonical form: the object reference FR-125 writes for a
  binding out of a position, its `identity` spelled as the lowercase
  hexadecimal of the key's UTF-8 bytes, as every reference in the evidence
  is. So two runs over the same universe write the same
  key and a replay matches the instance by key equality. The item-level
  `instance` has the same value. The `undefined` arm's `where`
  carries `position`, `state_key` and `locus`, the source locus of the
  expression that has no value, with `predicate` or `transition` as FSpec
  FR-393 states, so the evidence replays on its own.
- **Cancellation** is FR-625's.
- **Refusals.** A form no candidate advertises settles `unsupported` with
  `unsupported-requested-capability`; `witness_samples` on a claim that is
  not `possible` refuses the request `invalid-request` naming the member.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-628-AC-1 | Over the Counter fixture, `possible (value = 3)` settles `proved` with a witness path of three steps that replays; over the Counter started at `value = 1`, `possible (value = 0)` settles `refuted`, since `inc` only increases the value. | Test (TC-1588) |
| FR-628-AC-2 | `always possible (value = 0)` settles `refuted` with a path to `value = 1`, from which no step returns to 0. | Test (TC-1588) |
| FR-628-AC-3 | `temporal.witness_samples` 3 with seed 7 on `possible (value = 3)` over the Counter fixture (one instance, one initial state) gives exactly one sampled witness, whose source names seed 7 and a trace index below 3; the record names `witness_samples` 3 and seed 7; two runs give equal evidence. | Test (TC-1588) |
| FR-628-AC-4 | The evidence of AC-1's proof has `instance` `{"type": "instance", "parameter": "c", "key": K}`, `K` counter `a`'s universe key in FSpec FR-181 typed canonical form, an object reference with `identity` `"61"` and never a bare string; the evidence validates against FSpec's `ItemEvidence`; the claim-level item carries the selected instance in the same shape even when its selected non-proved record has no evidence. A `possible` claim whose target calls `r(3 - c.value)`, where `function r using v(x: Integer): Integer pure { 1 div x }` is checked under `CheckMode::Kernel` (the unit checked under `CheckMode::Kernel` through the library compile entry and its package bytes selected through the analyze request's `package` member, FR-850, FR-952) and the Linked target calls it (a bare division by `3 - c.value` in the target is refused `undefined_expression`/`unproved-nonzero` at S3, FR-495-AC-3, FR-952), settles `refuted` with an `undefined` arm whose `where` carries `position`, `state_key`, `predicate` `"P"` and the `locus` of the division in `r`'s body, reached at `value = 3`. | Test (TC-2291) |
| FR-628-AC-5 | With `temporal.limits.max_states` 2, `possible (value = 3)` with the default `witness_samples` settles `inconclusive` `well-definedness-unchecked`, never `proved` and never `incomplete`; `always possible (value = 0)` under the same limit settles `incomplete` `LimitReached{max_states}`. | Test (TC-2291) |
| FR-628-AC-6 | With the primary solver configured and the walk count omitted or zero, automatic selection identifies packed exploration for the split-action commit fixture at participant count and horizon pairs `(3,4)`, `(3,5)`, `(5,6)`, and `(5,7)`, and `symbolic-possible` at `(7,8)` and `(7,9)`. A positive count keeps explicit sampling. A missing solver restores explicit exploration with the requested count or its published default. The record identifies the selection or decline reason. The pre-hit horizon settles `inconclusive` with `bound-reached` for an open frontier. At the first-hit horizon with an open frontier the shortest canonically ordered path from every admitted initial state replays and the record settles `inconclusive` with `well-definedness-unchecked` and witness evidence. On a closed-graph Possible request that the symbolic method cannot decide, automatic selection gives the replayed packed refutation. Explicitly requiring `symbolic-possible` for that request or an unsupported form yields `unsupported_construct` with the method in its detail. | Test (TC-1588) |

## Dependencies

- FR-165 to FR-170 own state-graph claims and their settlement.
