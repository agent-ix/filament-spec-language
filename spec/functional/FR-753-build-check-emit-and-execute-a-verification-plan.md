---
id: FR-753
title: "Build, check, emit and execute a verify plan"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-067
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-192
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-752
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-824
    type: depends_on
---
# FR-753: Build, check, emit and execute a verify plan

## Description

FSL SHALL carry a `verify` declaration through every stage: S2 builds a
`VerificationPlan` form, S3 resolves and checks it by FSpec FR-192 "Source
form", the compiler emits it as a linked `filament.verification-plan/v1`
document outside the checked package, and the plan coordinator executes it
by FSpec FR-192 "Plan execution graph".

## Inputs

A unit holding one or more `verify` declarations; the checked package; the
registered engines and the request's limits.

## Outputs

`DeclarationForm::VerificationPlan` at S2; a checked plan at S3; one emitted
plan document per plan; one plan result per execution, selected by the run
request's `verification_plan` member and written as the
`filament.verification-plan-outcome/v1` document (FR-1038, FSpec FR-824).

## Behavior

- S2 SHALL build `DeclarationForm::VerificationPlan` holding the plan name,
  profile alias and, per `check` step in source order, the step name and its
  `claim`, `method` and `domain` names, its `depends` names and its `bound`,
  each with its span. S2 SHALL NOT refuse a `verify` declaration that S1
  admitted.
- S3 SHALL apply FSpec FR-192 "Source form": resolve each name, map each
  method to its FR-290 kind, extent and evidence kind, and refuse with the
  causes it states, each at the span it names.
- The checked package identity SHALL NOT depend on any `verify` declaration;
  S4 SHALL emit each plan as its own `filament.verification-plan/v1`
  document bound to the package identity.
- The coordinator SHALL dispatch each step's item to its engine (or to
  FR-752, FR-754 or FSpec FR-181 simulation for the language methods) in
  `requires` order, record one disposition per node, block only the
  descendants of a step whose `requires` prerequisite is not satisfied
  (FSpec FR-824 "Outcome document"), and never substitute one evidence kind
  for another.

### Decision: the coordinator is `fsl-analyze`'s `plan` module

The coordinator runs engines, and FSL's engines are in `fsl-analyze`
(ADR-011 §6.1 layer A, FR-281) or below it (`fsl-eval`'s simulator and
model-based tester, `fsl-replay`'s replay facade, the hybrid provider seam).
A coordinator in a lower crate could not reach them, and one in
`fsl-command` would put engine dispatch in the request adapter. So the
coordinator SHALL be the module `plan` of `fsl-analyze`, after `analyze`
and before `monitor`, with one public entry:

```rust
pub fn execute_plan(
    plan: &ResolvedPlan<'_>,
    inputs: &PlanInputs<'_>,          // universe snapshot, initial snapshot per consuming step, seed, max_trace_length, max_value_bits
    engines: &Engines,
    negotiate: &dyn Negotiate,
    limits: &AnalyzeLimits,
    cancel: &filament_exact::Cancel,
) -> Result<Staged<PlanOutcome>, StageFailure<PlanRefusal>>
```

- `ResolvedPlan::admit` SHALL resolve one admitted plan document against a
  closed `PlanPackage` input, `Source(&CheckedPackage)` or
  `Package(PackagePlanInput)`, before request input admission or dispatch.
  `PackagePlanInput` borrows the admitted `BarePackage`, its exact bytes,
  dependency and witness supply, and the invocation's original shared
  native-join ledger. The resolved plan retains that input and one resolved
  target per node, with the exact claim occurrence, domain declaration,
  method semantics, bounds and original zero-based source index.
- Source admission SHALL prepare its genuine `ModelCheckInput` once and
  retain it with the original invocation's shared `ReferenceBudget`. A source
  tester step SHALL pass that retained input through
  `ModelBasedTestInput::Source(ModelCheckInput)`, preserving its actual owner
  and remaining allowance rather than constructing another source input at
  the tester entry. FR-752's source-owner refusal applies before any case.
- Admission SHALL check document shape and package-name equality before node
  resolution, and SHALL complete node resolution before runtime-input
  admission; an identity mismatch retains its existing precedence over
  missing generation bounds.
- Admission SHALL check every node, including a node a prerequisite would
  block, for an existing eligible claim occurrence and domain declaration,
  applicable closed method tuple (name, kind, extent and evidence kind), and
  valid positive bound when one is supplied. An absent bound SHALL retain the
  method's unbounded extent; a `model_based_test` step without a bound SHALL
  settle `unsupported_projection`/`unbounded-extent`, with no case or
  negotiation, as FSpec FR-192 specifies. An invalid member SHALL refuse before any negotiation
  or engine call, with `invalid_runtime_input`/`invalid-value` and that
  member's document pointer. The command SHALL prefix it with
  `/request/verification_plan/document`. A valid method lacking an available
  engine remains an unsupported step, not a malformed-plan refusal.
- `plan_consumers` and `execute_plan` SHALL read the same `ResolvedPlan`;
  neither SHALL resolve an authored name again or accept a caller verdict.
- Package occurrence resolution SHALL borrow the original funded canonical
  key cache through `PackageModelInput::prepare_node_key(&self, declaring:
  &BarePackage<'_>, declaration: &CheckedNodeId) ->
  Result<NodeKey, PendingPackageForm>`, retaining its first unpaid charge or
  cancellation. Each cache is bound to the actual admitted declaring document;
  only that document's operand rows may interpret its index segments. The
  root-only entry's existing callers SHALL name their actual root explicitly;
  no old signature or compatibility alias remains. Dependency lookups and
  body-to-callable association SHALL use their own declaring-document cache
  on the same original ledger and cancellation. The exact admitted declaration
  and occurrence SHALL be checked before accepting callable facts. A foreign
  world, changed occurrence or same-index row of another document SHALL not
  substitute a fact. The original-binding guard SHALL precede native work,
  cached reuse or spending a replacement ledger.
  Whole-plan admission and consumer
  classification SHALL NOT use an unmetered node-key reconstruction in place
  of that context. A native stop before dispatch SHALL be retained by
  `PlanRefusal::PackageInput { package: String, failure:
  Box<PendingPackageForm> }`, with the original typed input owner, catalog
  category, counter, limit, consumption and locus; it is a whole-plan native
  preparation stop, not a malformed document, invalid initial snapshot or tool
  fault. The command SHALL use the existing package-input failure adapter.
  No step or negotiator has run on this path.
  Value-parameter consumers SHALL read FR-752's owning signature facts and
  existing world/cache, without body projection, evaluation or a second
  prepared-value path. Repeated `plan_consumers` calls SHALL borrow the retained
  complete signature facts under the original context. A native denial or
  cancellation during that signature read, after world acquisition but before
  runtime-input admission, SHALL retain its own typed pre-dispatch stop and
  make zero negotiator/provider calls. Missing generation input retains its existing request
  closure precedence; unsupported bodies settle only their selected ready step.
- `plan` retains the admitted `filament.verification-plan/v1` document. Its
  emitter and strict reader are in `fsl-package` (layer 4), beside S4, and
  the reader refuses a document whose `package` is not `package`'s identity
  (FSpec FR-192 "Package form").
- `negotiate` is FR-281's `Negotiate`: the coordinator builds each step's
  FR-290 item, computes its candidates by FR-075 and asks the caller to
  settle it, exactly as `analyze` does, and never chooses an engine itself.
  A run request's existing `requirements.backend` selector and its options SHALL apply to that caller negotiation for every negotiated plan step.
- The package route SHALL feed each resolved step to the existing package
  analysis resolver and engine adapter with its original zero-based request
  index, including index 0, exact occurrence, bound or its absence, expected evidence, backend/options and
  effective certification. Each ready negotiated step SHALL negotiate once;
  tester and blocked steps SHALL never negotiate. A one-item adaptation SHALL
  NOT renumber a step or perform a second negotiation.
- One retained package invocation context SHALL own the original native-join
  ledger across whole-plan resolution, consumer classification, model testing,
  negotiated steps, simulation and evidence conversion. Existing package
  analysis preparation SHALL borrow that context instead of consuming a fresh
  allowance for each step. No step SHALL default, reconstruct, reset, enlarge
  or snapshot-and-restore the allowance; spend in a previous step remains
  consumed when the next step starts.
- A ready package tester step SHALL pass its exact resolved target and request
  to FR-752's native input preparation before the sole tester. The existing
  absent-bound `unsupported_projection`/`unbounded-extent` settlement SHALL
  precede preparation, also for a ready step; blocked steps SHALL not prepare.
  Native preparation failures SHALL retain their original typed owner at the
  existing package/reference settlement boundary, not become a tester request
  refusal or generic tool fault. This applies to package input preparation,
  clause construction and use projection alike: native resource exhaustion
  or cancellation settles `incomplete`, an unsupported projection settles
  `unsupported`, a genuine input refusal settles `declined`, and only an
  actual internal defect settles `failed`. Classification SHALL use the
  failure owner's typed catalog/category, not a shortlist of Rust variants
  or rendered text. A horizon or other clause-construction limit SHALL retain
  its incomplete category just as a native work/storage denial does. Direct
  and plan outputs SHALL retain the same code, cause and applicable original
  counter, configured limit, consumed amount, first unpaid charge and typed
  locus; the plan additionally retains its original source request index.
  The coordinator SHALL continue independent siblings and apply the ordinary
  blocking rule to prerequisites.
- `PlanOutcome` holds one `PlanDisposition` per node in source order, with
  the closed status of FSpec FR-824 "Outcome document", the method, the
  evidence kind, `blocked_by` and the step's terminal record. `fsl-command`
  writes it as the `filament.verification-plan-outcome/v1` document
  (FR-1038); the coordinator renders nothing.
- `fsl-command` serves the request member (FR-1038) and calls
  `execute_plan`, as it calls `fsl_analyze::analyze` for `native-analyze/1`
  (FR-621). That edge is the one ADR-011 §6.1 records for `fsl-command`.
- `PlanInputs` holds the request's per-step inputs as FSpec FR-824 reads
  them: the admitted `universe_snapshot` universes when present, the admitted
  `initial` snapshot per consuming step, the `seed`, and
  `max_trace_length` and `max_value_bits`, each `Option<u64>` and `None` when
  absent. The coordinator hands each member only to the steps FSpec FR-824
  says consume it. The request reader (FR-1038) refuses a missing member
  before `execute_plan` runs, and `execute_plan` checks it again for a
  direct caller: `None` is accepted when no step consumes the member.
- `PlanRefusal` is a whole-plan refusal before any step runs: the plan
  document's reader refusal, the package-identity mismatch, a
  retained original native package-input preparation stop, a
  `universe_snapshot` admission refusal, or an `initial`
  that no consuming step's model admits, or a `max_trace_length` or
  `max_value_bits` that is `None` while a step consumes it, which is
  `invalid_runtime_input`/`missing-member` naming the member and the first
  consuming step in source order, `max_trace_length` first when both are
  missing. The refusals are checked in that order, so a plan document whose
  `package` is another identity is refused for the identity mismatch even
  when a consuming step's member is also `None`.

### Dispatch per method

Each step runs on the route its method names in FSpec FR-192's method table,
and on no other:

| Method | Route | Owning requirement |
| --- | --- | --- |
| `model_check` | a negotiated `temporal-satisfaction` item through `analyze` (EN-1) | FR-281, FR-625 |
| `contract_check` | a negotiated `operation-contract` item through `analyze` | FR-281 |
| `value_check` | a negotiated `value-validity` item through `analyze` | FR-281 |
| `probabilistic_exact` | a negotiated `probabilistic-satisfaction` item with evidence `exact` (EN-5) | FR-196, FR-201 |
| `probabilistic_statistical` | a negotiated `probabilistic-satisfaction` item with evidence `statistical` (EN-4), seeded by the request's `seed` | FR-189, FR-191, FR-192 |
| `hybrid_solver` | a negotiated `temporal-satisfaction` item carrying the hybrid-dynamics requirement, run by the negotiated hybrid provider | FR-750, FR-1019 |
| `schedulability` | a negotiated `schedulability` item through `analyze` | FR-246, FR-633 |
| `model_based_test` | `fsl-eval`'s `run_model_based_test` (FR-752 "Entry"), given the checked package, the step's clause, domain and bound as `max_cases`, the request's `seed`, `max_trace_length` and `max_value_bits` where the step consumes them (FSpec FR-824), for a clause over a state model the model subject whose `universes` are from the admitted `universe_snapshot` when supplied (otherwise from its initial snapshots) and whose `initial` is the step's admitted `initial` snapshot from `PlanInputs`, `AnalyzeLimits.expansion` for each expansion's `max_candidates`, `AnalyzeLimits.simulation` for exploration and trace-step limits, `AnalyzeLimits.position_limit` for the distinct model-domain position bound, the other shared limits from `AnalyzeLimits`, and `NativeAdmission`; the entry builds the model system; its FR-190 record, whose `result` and `cause` carry the step's FR-331 settlement, is the step's result | FR-752 |
| `simulate` | a `simulation` item through `analyze`, not negotiated | FR-634, FR-120 |
| `replay` | a negotiated `finite-replay` item, run through the layer-6 replay facade | FR-098 |

A step whose item settles anything other than `supported` runs no engine and
settles as FSpec FR-824 "Outcome document" states; with no registered engine
for its kind it settles `unsupported` with
`unsupported_projection`/`unsupported-requested-capability`, as FR-281-AC-8
settles the same item outside a plan.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-753-AC-1 | S2 builds FSpec FR-192's `Release` plan into one `VerificationPlan` form with three steps in source order, their names, methods, bounds `20`, `500` and none, and `timely`'s `depends [safe]`, each with its span. | Test (TC-2103) |
| FR-753-AC-2 | S3 checks `Release` and refuses each of FSpec FR-192-AC-9's and AC-10's mutations with the cause and span stated, including the `a`/`b` cycle as `invalid_package`/`definition-cycle`. | Test (TC-2103) |
| FR-753-AC-3 | The unit's checked package identity is equal with and without `Release`; S4 emits its plan document with three nodes and one `requires` edge. | Test (TC-2103) |
| FR-753-AC-4 | Executing `Release` with `PlanInputs` `max_trace_length` `Some(8)` where `safe` settles `refuted` still runs the independent step `tested`, blocks `timely` with the disposition `blocked` naming `safe`, and records one disposition per node. With `max_trace_length` `None`, `execute_plan` returns `PlanRefusal` `invalid_runtime_input`/`missing-member` naming `max_trace_length` and the step `tested`, and runs no step; over a plan of `model_check` steps only, `None` is accepted and the plan runs. | Test (TC-2103) |
| FR-753-AC-5 | `fsl_analyze::plan::execute_plan` over `Release` with engines holding no `temporal-satisfaction` engine returns `safe` `unsupported` with `unsupported_projection`/`unsupported-requested-capability`, `tested` `tested` from `fsl-eval`'s model-based test entry with `max_cases` 500, the given seed and `max_trace_length` 8 from `PlanInputs`, and `timely` `blocked` by `safe`; a recording `Negotiate` is asked for `safe` only, never for the blocked `timely` and never for `tested`, whose method is not negotiated; a plan document whose `package` is another identity refuses before any step, naming both identities, with `max_trace_length` `Some(8)` and with `None` alike, the identity mismatch being checked first. | Test (TC-3028) |
| FR-753-AC-6 | Over `test/no-initial`'s `model_based_test` state-subject step, where class-P root `unbounded_cells: Population<UnboundedCell>` has an admitted `complete: false` row, `execute_plan` propagates FR-752's `ModelBasedTestRefusal {member:"subject",code:"requires_bound",cause:"requires-bound",details:{domains:[{key:DomainKey::Population{member_type:{package:"test/no-initial",path:["model","object_type","ix://test/no-initial/UnboundedCell"],ordinal:0},ordinal:1},kind:Population(None)}]}}` into a `Declined` disposition whose result is `NotRun {refusal:{member:"subject",code:"requires_bound",cause:"requires-bound",details:{domains:[the same ordered root list]}}}`. The outcome document preserves those exact refusal fields and root key, has exit 20, and no case runs; the step is neither `unsupported` nor `failed`. | Test (TC-3018) |
| FR-753-AC-7 | For a checked package with a state model declaring independent fields `x` and `y`, each `Int[0,1000]`, and an `attemptUpdate` operation that modifies both fields, use a complete two-object population with objects `root` and `child` and a holding invariant `Ready { true }`; compile `verify Release using v { check tested claim Ready method model_based_test domain Config::ConfigVersion bound 20; }` and run the plan with the initial snapshot and `max_trace_length` 8. The operation expansion has 2,004,002 candidate successors (two receivers × 1001 values for `x` × 1001 values for `y`). With no caller candidate setting, the step receives `AnalyzeLimits.expansion.max_candidates` 200000, `simulation.max_states` 10000000, `simulation.max_transitions` 100000000, `simulation.max_steps` 16777216 and `position_limit` 10000. Expansion stops before allocating a candidate whose charge would exceed 200000, returns no partial successor set, and settles `tested` `incomplete` with result cause `limit-reached{limit: max_candidates, value: 200000, setting: expansion.max_candidates}`; the plan's most severe category is `incomplete`, which FR-285 maps to exit 22. | Test (TC-3028) |
| FR-753-AC-8 | A supplied plan of the correct package whose later node independently has a changed claim occurrence ordinal, missing domain node, inconsistent method tuple or zero bound refuses with `invalid_runtime_input`/`invalid-value` at that node's defective document member and makes zero negotiation/provider calls, also when the node would otherwise be blocked. With different app/library operand rows at the same index, an imported claim and its body-to-declaration link resolve against the library; a changed occurrence or foreign world cannot substitute app facts. A valid unsupported method retains its ordinary unsupported disposition and independent siblings run. | Test |
| FR-753-AC-9 | In a three-node plan whose first node is a tester and second is a negotiated step, a recording negotiator observes the second node's original request index 1 and exact resolved occurrence, bounds, evidence and backend options exactly once; it observes neither the tester nor a third node blocked by an unsatisfied prerequisite. The step settles under the request's effective certification. Source and package dispositions agree. | Test |
| FR-753-AC-10 | Two package steps that each complete alone under a measured finite native-join allowance share one ledger when executed together. A bound between the measured single-step spend and combined spend permits the first step and denies the second step's first unpaid charge, retaining the original counter, limit, consumed amount and typed refusal/incomplete locus; no second allowance is created. The same ledger also includes preflight and consumer-resolution charges. | Test |
| FR-753-AC-11 | Exercise actual package-native preparation denial, cancellation and unsupported projection through both direct and plan commands, including `PendingPackageForm::Preparation` and a clause-construction horizon limit. Direct and plan rendered code/cause, applicable counter, original configured limit, consumption, first unpaid charge and typed locus agree; plan statuses are respectively `incomplete`, `incomplete`, `unsupported` and `incomplete`, preserving the exact original nonzero request index. A sibling still runs and a dependent blocks. A selected tester's actual `Fault` at original index 2 settles `failed` through the owned step-error path with that index and the original internal-failure category, stage, invariant and native named cause; it has no accepted model-test evidence, an independent later sibling is dispatched and its dependent is blocked. This selected-step handling is shared by Source and Package callers; only a plan-level fault aborts through `StageFailure::Fault`. Verify the original named cause before rendering and the existing outward catalog/category/stage/invariant separately; no new wire field is implied. An unbounded ready tester step returns `unsupported_projection`/`unbounded-extent` before any target preparation charge or case; a blocked tester also performs no target preparation. A denial or cancellation inside a parameter read after world acquisition is a whole-plan typed native stop before runtime input errors and with zero dispatch; successful signatures are reused by repeated consumers. A missing value bound precedes an unsupported body projection. | Test |

## Dependencies

- FR-067 (S2 dispatch); FR-752, FR-754 (language methods); FSpec FR-192.
