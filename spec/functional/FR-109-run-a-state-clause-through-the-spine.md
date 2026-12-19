---
id: FR-109
title: "Run a selected state clause through the spine and report a typed disposition"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-003
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-012
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: traces_to
  - target: ix://agent-ix/filament-specification/FR-301
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: traces_to
---
# FR-109: Run a selected state clause through the spine and report a typed disposition

## Description

FSL SHALL provide `fsl_replay::spine::run_clause`, a layer-6 entry beside
FR-100's `fsl_replay::spine::run`. It compiles a `1-draft` unit through the
spine (S1 to S4, the same `spine::compile` CLI `compile` and FR-100 use),
selects one state clause, or one Boolean function run as a claim, by name,
admits the supplied observations (FR-106), evaluates through S6a (FR-107 or
`CheckedPackage::call`) and returns one `ClauseRunReport`: the typed
disposition and compiled `package_id`. It is the one
clause execution path (ADR-011 §5).

FR-100 owns the spine run's typed public argument binding and S6a outcome
mapping. This requirement reuses their applicable rules and adds observations
and the claim reading of a Boolean result. Its `Function` selection remains
a Boolean claim. A Reference-valued Value function is called through
FR-100's existing `spine::run` entry, including TC-792 step 1; it is not
selected as a claim to work around the Value-call boundary.

## Inputs

A `ClauseRunRequest`:

- the unit's source bytes and its two FR-001 labels, or an I3 extracted
  source (ADR-011 I3, `fsl-source`, under `fsl-replay`'s feature
  `filament-extraction`; the root crate has no such feature) with its
  original document identity;
- FR-056's package input (domain packages by canonical package identity) and
  FR-099's dependency input;
- the snapshot and invocation provisions (FR-106);
- a selection: `Clause(ClauseSelection)` (FR-106), `Frame { operation,
  invocation }` (FR-115), or `Function { name,
  arguments, snapshot }`. `name` follows FR-100's `function` rule.
  For a function selection read from a request file, `arguments` are
  `{parameter, value}` pairs, one per parameter, in any order. Each `value`
  uses FR-100's public command encoding: FSpec FR-181's tagged canonical
  form for a value type, or FR-650's `{"population": P}` selection for a
  population parameter. A `Reference<T>` uses FR-181's tagged `reference`
  form, including its universe, most-specific object type and identity.
  References and population selections resolve against the current snapshot
  named by `snapshot`; FR-106 and FR-650 own their admission and refusal
  behavior;
- `SpineLimits`, `ObservationLimits` and the caller-owned value, search,
  storage, live-frame and deadline bounds (FR-100, FR-277).

The request has no check-mode input. `CheckMode::Kernel` stays internal to
function bodies, and every declared clause is checked under `Linked` (FR-952
"Declared clauses"), so `run_clause` always runs a clause checked under
`Linked`. A caller cannot ask for a clause to be checked under `Kernel`,
because a declared clause whose obligation `Linked` refuses is never admitted.

## Outputs

`Result<ClauseRunReport, ClauseRunRefusal>`. `ClauseRunRefusal` is only for a
request that cannot be formed (such as an empty source); every compile,
selection, admission or evaluation result is a report.

`ClauseRunReport` holds:

- `disposition`: `stage` (`compile`, `select`, `admit` or `evaluate`),
  `category` (`success`, `violation`, `refusal`,
  `unsupported`, `incomplete` or `internal-failure`), `truth` (for
  `success`, and `false` for a `violation`), the
  `UndefinedEvaluation{cause}` of a `violation` whose clause
  evaluated undefined, with `cause` in FR-100's
  undefined `reason` spelling, and, for every other category, the one
  record: for `compile`, `select` and `admit` a `RefusalRecord` (code,
  cause, locus); for an `evaluate` refusal, unsupported or incomplete, FR-100's
  `outcome` member for that S6a outcome; for an evaluated `Frame` violation,
  `truth: false` and a `refusal` record carrying
  `frame_violation`/`unauthorized-change` and the complete FR-115
  `FrameWitness` as `frame_witness`, with no `outcome` member; for `evaluate` `internal-failure`, the `InternalFault`'s stage
  and invariant, as FR-100's internal-failure section gives them;
- `package_id`: the compiled package's identity, when compile completed, and
  `claim`: the FSpec FR-331 claim occurrence of the selected state or temporal
  clause, both as
  [FR-267](FR-267-write-run-results-as-native-run-result-2.md)'s "Run identity
  wire" defines them;
- `consequent_source_events`: `Unavailable` for every run that completes no
  Boolean truth and for a `Function` or `Frame` selection; for a `Clause`
  run that completes a Boolean, `Produced(events)` or a typed `Refused`; for
  a completed `Temporal` verdict, `Refused(temporal-clause)`. See "Consequent
  source events" below;

The report's `package_id` identifies the compiled FSL package. The report
does not authenticate generated Rust, its source map or coverage-producer
execution. [FR-267](FR-267-write-run-results-as-native-run-result-2.md)'s CG
source-identity boundary requires a separate CG-owned producer/artifact
binding receipt when CG consumes the serialized result.

## Behavior

- The entry SHALL compile first. If the compile refuses or hits a limit, then
  the entry SHALL report stage `compile` with that code (for example
  `missing_import`/`missing-selection` for a model selection whose package is
  not supplied) and SHALL admit and evaluate nothing.
- If the unit is an I3 extracted source whose declared language is not
  `ix:native`, then the entry SHALL report stage `compile`, category
  `refusal`, `unknown_language`, and SHALL compile, admit and evaluate nothing.
- The entry SHALL resolve a `Clause` or `Function` selection's name in the
  compiled package's one name table of state clauses and functions. A
  `Frame` selection names an operation, not a clause or function, and
  resolves as FR-115 states. FR-104 refuses a clause whose
  name equals another clause's or a function's, so a name resolves to at
  most one declaration. This is the same one name lookup after checking that
  FR-100's `spine::run` makes (ADR-011 §5).
- If a `Clause` selection's name resolves to no state clause, or a
  `Function` selection's name resolves to no function, then the entry SHALL
  report stage `select`, `missing_declaration`/`missing-name`.
- If a `Function` selection's function does not declare a `Boolean` result,
  then the entry SHALL report stage `select`, `ill_typed`/`type-mismatch`,
  naming the function and its declared result type as FR-867 states,
  before any call. `run_clause` runs a function as a claim; FR-100's `run`
  runs any value.
- If admission (FR-106) fails, then the entry SHALL report stage `admit` with
  its category and record. S6a runs only after admission succeeds, and runs
  exactly once.
- For `Function`, admission SHALL admit the one current snapshot, bind the
  arguments by FR-100's argument rules (with FR-100's refusals, reported at
  stage `admit`) and resolve each object argument to an object of that
  snapshot, refusing an unresolved one `invalid_runtime_input`/
  `wrong-role-mapping`; evaluation SHALL be `CheckedPackage::call` with that
  snapshot's `ObjectEnvironment`.
- Sharing FR-100's argument/result helpers SHALL NOT widen a `Function`
  claim's Boolean guard, require its object argument to be a member of a
  separate query population, or replace its actual snapshot admission.
  Its existing `wrong-role-mapping` unresolved-object oracle remains this
  claim selection's rule; the typed Value call retains FR-100's distinct
  call-admission and lookup outcomes.
- The entry SHALL map `Completed(true)` to `success` (exit 0) and
  `Completed(false)` to `violation` (exit 10), as FSpec FR-301 does for a
  claim, with `truth` set.
- When a clause evaluates undefined (the kernel `Outcome::Undefined(u)` or
  a family's `FamilyResult::Undefined(u)`), the entry SHALL report stage
  `evaluate`, category `violation` (FR-285), `truth` false, the claim
  refuted with `UndefinedEvaluation{cause}`, and exit 10: a clause is a
  claim, and an undefined claim does not hold (ADR-018 RU-5: "Refuted,
  cause `UndefinedEvaluation{where, cause}`... No new result kind"; FSpec
  FR-301: "A claim whose evaluation is undefined settles violation
  (refuted)"). Category `undefined` belongs to a value run only (FR-100),
  and FR-267 writes this report as its `undefined` kind with category
  `violation`.
- A clause run never reaches `sum-out-of-domain`. Under `Linked`, a `sum<N>`
  whose running total can leave `N` refuses at `check` with
  `undefined_expression`/`unproved-range` at the `sum` (FR-100 "`run` never
  yields `sum-out-of-domain`"), so the entry reports stage `compile`, exit 20.
  The mapping still SHALL be total: a constructed
  `Outcome::Undefined(Undefined::SumOutOfDomain)` maps by the rule above to
  stage `evaluate`, category `violation`, `truth` false,
  `UndefinedEvaluation{cause: sum-out-of-domain}`, exit 10. The cause of an
  undefined evaluation is always present; the report never carries a null
  cause for an outcome the evaluator typed.
- The entry SHALL map every other S6a outcome other than FR-100's internal
  failures, kernel or family, by FR-100's outcome mapping, to FR-100's
  `outcome` member and FR-100's exit status, category `refusal`,
  `unsupported` or `incomplete` by its ADR-013 O-16 category. It restates none of FR-100's
  rows.
- If the S6a outcome is one FR-100 handles as an internal failure (the
  kernel `Refusal::CheckedInvariant`, or `CallFailure::Fault`), then the
  entry SHALL report stage `evaluate`, category `internal-failure`, with the
  `InternalFault` FR-100's internal-failure section names, and FR-100's
  internal-failure exit status.
- The clause run's exit code SHALL be FR-285's exit code
  (`Category::exit_code`) of the disposition's category: 0 and 10 as above,
  an undefined evaluation included; FR-100's exit status for an `evaluate`
  refusal or incomplete; FR-100's internal-failure exit status for
  `evaluate` `internal-failure`; refusal (20) for a `select` result
  (`missing_declaration`, `ill_typed`); the category of the code for a
  `compile` refusal, an `admit` argument refusal or an `admit` refusal
  record (20, 21 for an unsupported code such as
  `unknown_required_feature`, 22 for an incomplete code); and incomplete
  (22) for an `admit` incomplete result.
- Each call SHALL create fresh operation state under the request's explicit
  owner limits and inherited finite deadline. A reached bound returns the
  common stop record. The entry SHALL read no path, environment variable,
  clock or search location: every byte arrives in the request.
- `run_clause` SHALL NOT be reachable by CG: FR-060's T12-A rule already
  refuses any CG reference into `fsl_replay::spine`. Like FR-100's `run`, no
  public item of `run_clause`'s signature names a `fsl_eval` path
  (FR-100-AC-8).
- A consumer SHALL NOT substitute the report's `package_id` for the external
  generated-source, source-map and producer-execution authentication required
  by [FR-267](FR-267-write-run-results-as-native-run-result-2.md).

### Consequent source events

A `Clause` run that completes a Boolean reports one event per `implies` node
of the checked clause body, in pre-order of that body (an implication inside
`and`, `or`, `not`, `if` or another implication is reported like any other).
Each `ConsequentSourceEvent` carries its zero-based `index` (equal to its
position in the list and independent of the evaluated values), the
`package_id` of the checked package that owns the clause, the
`implication` and `consequent` `SourceRegion`s of the checked package's
source map for those nodes, and a `state`:

- `Entered`: native evaluation reached the implication and its antecedent was
  true;
- `Skipped`: it reached the implication and its antecedent was false;
- `NotReached`: the implication sits in an operand that an enclosing
  `and`, `or`, `if` or `implies`'s own recorded decision provably skipped.

The evaluator records decisions only on the claim's own level, so an event
is never guessed. The report carries `Refused(refusal)` instead of the list,
and the run's truth is unchanged, when a reachable implication is under a
`forall`/`exists`/comprehension/fold/sequence binder
(`consequent-events-under-binder`), the body calls or dispatches to a
function whose body is not enumerated (`consequent-events-called-function`),
a reachable implication has no recorded decision
(`consequent-events-decision-not-recorded`), the clause is temporal
(`consequent-events-temporal-clause`), or the source map has no region for an
implication or consequent (`consequent-events-source-region-unavailable`).
A clause with no implication reports `Produced` with an empty list. These
refusals remain the behavior of the ordinary `run_clause` entry.

`run_clause` of a `ClauseRun` with `consequent_limits` SHALL run the same pipeline with
FR-107's explicit caller-owned consequent observation byte and visit limits.
When the ordinary static derivation can produce a stream, this entry SHALL
preserve that entire stream, including indices and states, even if unused
additional observation exhausted a limit. Root static metadata remains
bounded by checked-source admission and its owning storage limit; the finite
operation deadline bounds total effort.

Where the ordinary stream refuses a reachable binder or call, the observed
entry SHALL instead publish the native observed stream when complete. Each
event SHALL carry its actual owning occurrence and optional parent-linked
element/call context from FR-107, beside the owning package's implication and
consequent source regions. Source attribution SHALL resolve the occurrence
in its owning checked package, including imported packages, and SHALL NOT
choose a structurally equal occurrence from another declaration/package.
The report package id still names the selected root package. Dynamic event
indices SHALL be contiguous stream positions; their count/order can depend
on actual visits. The value-independent static ordinal contract remains in
force for every legacy local-only Produced stream.

Observation exhaustion/overflow/allocation denial SHALL report
`consequent-events-observation-limit`; unavailable/ambiguous native source
attribution SHALL report `consequent-events-source-region-unavailable`.
Neither case SHALL publish a partial Produced stream or change the run's
truth, first stop or witness. Missing native decisions SHALL remain a
typed refusal, never guessed NotReached. Event conversion SHALL consume the
remaining FR-107 observation byte/visit allowance before retaining each
expanded output event. Temporal and direct Function selection behavior
remains as defined below.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-109-AC-1 | The healthy-parent request reports stage `evaluate`, `success`, `truth: true`, exit code 0, with the compiled `package_id`; violating-parent reports `violation`, `truth: false`, exit 10. | Test |
| FR-109-AC-2 | missing-model (no package supplied) reports stage `compile`, `refusal`, `missing_import`/`missing-selection`, exit 20, with no `package_id`; a `Clause` selection naming `Absent`, and one naming the function `sameIdentity`, each report stage `select`, `missing_declaration`/`missing-name`. | Test |
| FR-109-AC-3 | dangling-parent reports stage `admit`, `refusal`, `dangling_reference`, exit 20; incomplete-population reports stage `admit`, `incomplete`, `incomplete_population`, exit 22; a caller value or search bound reached during evaluation reports stage `evaluate` and FR-100's common stopped outcome, exit 22; none carries `truth`. | Test |
| FR-109-AC-4 | A `Function` selection of `sameIdentity` with arguments `{b: child, a: root}` (given in that order) over the distinct-identities snapshot reports `violation`, `truth: false`; with `a` = `b` = `child`, `success`; with `b` naming `ghost`, stage `admit`, `invalid_runtime_input`/`wrong-role-mapping`; with an argument naming `c`, stage `admit`, FR-100's refusal for an unknown parameter; a function returning `Integer` reports stage `select`, `ill_typed`/`type-mismatch`, before any call. | Test |
| FR-109-AC-5 | Running one request twice gives equal semantic reports. For each S6a outcome other than `Completed`, the report's `outcome` member and exit code equal what FR-100's mapping gives for the same outcome (checked over the outcomes FR-100-AC-9 constructs); for the kernel `CheckedInvariant` and a `CallFailure::Fault`, which FR-100 handles as an internal failure, the report is stage `evaluate`, category `internal-failure`, carrying the fault's stage and invariant, with no `outcome` member and FR-100's internal-failure exit status. | Test |
| FR-109-AC-6 | The healthy-parent request whose unit is an I3 extracted source reports `success`, exit 0, with the `package_id` its extracted body compiles to; violating-parent over the same source reports `violation`, exit 10; missing-model over the same source reports stage `compile`, `refusal`, `missing_import`/`missing-selection`, exit 20; the same unit in an `ix:formal` fence reports stage `compile`, `refusal`, `unknown_language`, exit 20, with no `package_id`. | Test |
| FR-109-AC-7 | Over the model `M` of FR-107-AC-19 (`ready` with effective precondition `false`) and the clause `pre F using v on M::A::ready { self.ready() }`, run over a snapshot holding `r1` selecting `F`, the entry reports stage `evaluate`, category `violation`, `truth` false, `UndefinedEvaluation{cause: precondition-false}`, exit 10. | Test |
| FR-109-AC-8 | **RETIRED (misowned CG behavior).** Campaign binding of a serialized result, its external receipt, and generated-source/source-map association are consumed by CG and are owned by FR-267-AC-4 and FR-267-AC-6; FSL's state-clause run does not own or assert those checks. Route this criterion to the CG owner; no FSL criterion replaces it. | Test, retired |
| FR-109-AC-9 | The step 1 unit with the clause `invariant Ratio using v on Config::ConfigVersion at current { 6 / (self.versionNumber - self.versionNumber) >= 0 }` added reports stage `compile`, `ill_typed`, exit 20, no `package_id` and no `truth`, and admits and evaluates nothing: the checker refuses integer `/` that has no `Rational` expected type, so no linked clause divides by zero at run time. | Test |
| FR-109-AC-10 | FR-115's forbidden-parent-change `Frame` run reports stage `evaluate`, category `violation`, `truth: false`, and a `refusal` record with `frame_violation`/`unauthorized-change` and its complete `FrameWitness` as `frame_witness`; it carries no `outcome` or FR-351 separating `witness`. The same frame's changed-version run reports `success` with no `refusal` or `frame_witness`. | Test |
| FR-109-AC-11 | For a legacy local-only `Clause` run completing a Boolean over nested implication, conjunction, disjunction and negation (`(false implies (true implies false))` under `and`, an implication under `or` and under `not`), either entry's `consequent_source_events` is the same `Produced` stream with one event per `implies` node in pre-order, value-independent `index` equal to position, the report's `package_id`, `implication` and `consequent` regions equal to the checked package source map's regions of those nodes, and the `Entered`, `Skipped` or `NotReached` state native evaluation gave each, for both a true and a false verdict; a clause with no implication reports `Produced` with no events. | Test |
| FR-109-AC-12 | For the ordinary `run_clause` entry over a clause whose implication is under a `forall` or `exists` binder, or whose body calls a function, `consequent_source_events` is `Refused` with `consequent-events-under-binder` or `consequent-events-called-function`, never `NotReached`, and the report's disposition and `truth` equal those of the same run without the events. The observed entry extends these cases under AC-15 to AC-17. | Test |
| FR-109-AC-13 | A run that completes no Boolean truth (including a caller-bound or deadline stop) and a `Function` selection report `Unavailable`; a completed `Temporal` verdict reports `Refused` with `consequent-events-temporal-clause`; a pending temporal verdict reports `Unavailable`. | Test |
| FR-109-AC-14 | Over the outcomes FR-100-AC-9 constructs, as AC-5 checks them, a constructed `Outcome::Undefined(Undefined::SumOutOfDomain)` passed through `run_clause`'s mapping reports stage `evaluate`, category `violation`, `truth` false and `UndefinedEvaluation{cause: sum-out-of-domain}`, exit 10, and its cause is present, never null. A state clause `invariant S using v on Config::ConfigVersion at current { sum<Int[1, 9]>(x in seq(i in 0 .. 1: i): x) >= 1 }` added to the step 1 unit reports stage `compile`, `undefined_expression`/`unproved-range` at the `sum`, exit 20, and admits and evaluates nothing; a `sum<Int[0, 9]>` over the same sequence runs and holds, exit 0. | Test (TC-2830) |
| FR-109-AC-15 | The observed entry over forall, exists, comprehension, fold and seq with alternating antecedents reports complete ordered native per-element Entered/Skipped/NotReached events, exact owning occurrence/source regions and distinct actual contexts, including equal elements and nested binders. Empty domains and early quantifier exits report no fictional later contexts/events. | Test (TC-1269) |
| FR-109-AC-16 | The observed entry over repeated/nested local calls, calls under binders, an imported call and selected dispatch bodies/preconditions reports the actual entered bodies with their own package/source identity and distinct contexts. A short-circuited call contributes no callee context. Indices equal stream positions; root report package identity is unchanged. | Test (TC-1269) |
| FR-109-AC-17 | Exhausted observation byte or visit bounds, or missing/ambiguous attribution, refuses the whole required expanded stream, with no partial Produced and unchanged truth and witness. At the smallest successful native bounds, a clause with many statically NotReached implications, skipped binder/call subtrees or a binder with no implication retains its full legacy Produced stream even with both observation limits zero. Native non-Boolean outcomes, temporal selections and direct Function selections retain AC-13 behavior. | Test (TC-1269) |

## Dependencies

- [FR-100](FR-100-run-a-named-function-through-the-spine.md)'s proposed
  typed-public-call amendment supplies the Value-call boundary only;
  [TC-792](../test-cases/TC-792-state-model-causes-render-with-their-own-prefix.md)
  retains this claim runner for its separate dispatched-clause step 2.
  QSL-656 owns the request's operation-limit member; this amendment does not
  take ownership of TC-951.
- FR-100 (the spine run's argument binding, outcome mapping, internal-failure
  handling and exit statuses), FR-106, FR-107 (admission and evaluation), FR-099 and FR-027
  (the spine compile), FR-098, FR-060 (the CG
  boundary).
- FSpec FR-301 (exit codes); ADR-018 RU-5 (an undefined claim is
  refuted).
- [FR-390](FR-390-evaluate-a-protocol-node-expression-from-a-checked-package.md)
  evaluates a protocol node's expression from a checked package through the same
  S6a `ProtocolClause` arm.
- The clause-run result document is the library's serialization of
  `run_clause`'s `ClauseRunReport` as `native-run-result/2`
  ([FR-267](FR-267-write-run-results-as-native-run-result-2.md)).
- The request file form is
  [FR-312](FR-312-read-a-clause-run-request-and-run-it.md)'s: `run` and the
  driver read it with `read_clause_run_request` and call `run_clause`. It
  lands in the change that lands FR-100's clause runner (FR-312's reader plus `run_clause`), with the deletion of native `run`
  (ADR-031 R-1).
