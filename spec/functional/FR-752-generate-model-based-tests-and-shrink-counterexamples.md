---
id: FR-752
title: "Generate model-based tests from a checked model and shrink failing cases to a 1-minimal counterexample"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-190
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: depends_on
---
# FR-752: Generate model-based tests from a checked model and shrink failing cases to a 1-minimal counterexample

## Description

`fsl-eval` SHALL implement FSpec FR-190's model-based testing: generate
cases from the checked domains and test traces from a state model's
operations, evaluate the named clause natively as the oracle, and shrink a
failing case by FSpec FR-190's pinned order to a 1-minimal counterexample
that native replay reproduces.

## Inputs

A checked package, one clause identity, a generator profile, a seed,
`max_cases`, `max_trace_length`, `max_value_bits` (1 to 64) when a
generation root or an operation result has no finite bound (FSpec FR-190 "Value domains"), and the
run's limits and cancellation. A `verify` plan step with method
`model_based_test` (FR-753) supplies the clause, domain and bound
(`max_cases`), and the plan request supplies `seed`, `max_trace_length` and
`max_value_bits` (FSpec FR-824).

## Outputs

A direct `model_based_test` run writes the `native-model-based-test-result/1`
document (ADR-037): `format` and the one member `model_based_test`, the result
record, declared once as `fsl_command::command::ModelBasedTestDocument`. A
refused request writes the `native-run-result/2` command error (FR-267)
instead. The strict reader `fsl_command::command::read_model_based_test_result`
returns either form, the record or the command error.

The record's shape owner is FSpec FR-190: its settlement, `cases`, `checks`,
`partitions`, `partition_coverage`, operation coverage, provenance and at most
one retained counterexample. It always writes `checking: "not-checked"`:
model-based testing has no independent evidence checker. Request member
`evidence`, when `"checked"`, permits exportable operation-contract detail;
when absent, that detail is omitted while the concrete retained trace,
clause identity, case counts and retained disposition remain. A refuted
operation contract clause with no
implementation binding retains FSpec FR-485's `contract-counterexample`,
obligation `definedness`, declared once as
`fsl_replay::contract_check::ContractCounterexampleDocument` and shared with
the contract checker; its state records carry the context object's fields and
no population `set` field (QSL-3670). A `postcondition` of an operation with
an implementation binding has no implementation outcome to read here, so the
record settles `unsupported` before any case, with the `diagnostic`
`unsupported_projection`/`unsupported-requested-capability`, detail
`{kind: operation-contract, form: clause, reason: no-implementation-engine}`. A `model_based_test` plan step's `result` is the same
record.

A direct `model_based_test` request selects a value clause by name when every
parameter is an `Integer`, `Int[lo, hi]` or `Text[min, max; profile]` value;
a predicate with a parameter of another type refuses
`invalid_runtime_input`/`invalid-value` naming `clause`.

## Entry

`fsl-eval` SHALL expose model-based testing as one public entry in
`fsl_eval::simulation::model`:

```rust
pub fn run_model_based_test(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    admission: &dyn RootAdmission,
    cancel: &filament_exact::Cancel,
) -> Result<ModelBasedTestRecord, ModelBasedTestError>
```

- `ModelBasedTestInput` is a closed source or admitted-package input:
  `Source(ModelCheckInput)` or `Package(&PackageModelInput)`. A direct source
  caller constructs its source input with `ModelCheckInput::source`; a plan
  caller lends the model input retained by its `ResolvedPlan`. The source
  variant SHALL require the genuine checked-source owner established by
  `ModelCheckInput::reference_source_owner`, before clause selection, subject
  admission or any generated case. This reference-conversion authority check
  is necessary but not sufficient: the tester SHALL validate every supplied
  execution and evidence fact it consumes against that genuine source, or use
  an owner-bound projection that establishes those same facts. This includes
  the owned `state_clauses` rows and their ordering, names, node identities,
  claim occurrences, contexts, operations, observations and invariant flags;
  the other execution tables and retained source views consumed by the
  tester, its `ModelSystem`, oracle, replay, shrinker and evidence writer
  SHALL have that same source authority. A mixed or altered fact SHALL refuse
  before use, including when the source, evaluator and type pointers remain
  intact. An input with no such owner or with a mixed fact SHALL refuse
  `invalid_model_binding`/`malformed-declaration` naming `package`; it SHALL
  not use another source owner, reconstruct an input from its `source` field,
  or fall back to the package route. Both variants supply the existing
  `ModelCheckInput`; package evaluation retains the admitted
  `BarePackage`, dependency closure, witness supply and invocation's original
  execution context. The entry SHALL use the same preparation, generator,
  oracle, replay and shrinker for both inputs, with no source compilation or
  reconstructed source checked graph on the package route.
- A package caller SHALL prepare its selected native target through the
  existing admitted input owner before calling the sole tester:
  `PackageModelInput::prepare_model_based_target(&self, request:
  &ModelBasedTestRequest<'_>) -> Result<(), ModelBasedTestError>`. This is
  native input preparation, not another testing or evaluation entry. It and
  the sole tester SHALL use one definition of request/owner/selector
  validation; validation precedes native work. A request refusal at this
  preparation boundary and at the sole entry remains the original
  `ModelBasedTestRefusal`, held by `ModelBasedTestError::RequestRefused`;
  a native stop remains its original
  typed package, clause or projection failure. Neither runs a case.
  The tester SHALL require a complete successful preparation of that exact
  selected target under the applicable request limits and original invocation.
  Bypassing preparation, preparing another target, or passing a stale
  preparation SHALL refuse `invalid_model_binding`/`malformed-declaration`
  naming `package`, before subject admission or any case, without a panic.
  That refusal describes an unprepared input, not the native failure of an
  earlier preparation attempt; a caller SHALL settle that earlier native
  failure at the existing admitted-package boundary instead of entering the
  tester. Direct and plan command paths SHALL do so.
- Prepared target facts SHALL be private to their genuine admitted input
  owner and exact resolved claim occurrence, including the declaring
  dependency owner. Reuse SHALL match every limit that affects projection,
  including the temporal `position_limit`, the original shared execution context
  and identity limits, and the input's retained cancellation context. Only a
  complete successful preparation may be published. A failed attempt SHALL
  NOT authorize its target or limit tuple using a previous success. A changed
  limit SHALL require its own preparation; a generous cached preparation
  SHALL NOT authorize an insufficient smaller bound. Every lookup SHALL
  preserve cancellation and its required native visit counts and storage
  bounds under the original context. Rebinding caller limits SHALL NOT transfer model-based
  preparation authority to a different context or identity policy: a rebind
  makes that input ineligible for further model-based preparation/testing,
  with the same typed `package` binding refusal. Reattaching the identical
  original context and identity limits is not a rebind.
  Consuming an already prepared target at the sole tester, or reading its
  retained temporal facts, SHALL also preserve that original context's native
  lookup counts and cancellation before use. A valid prepared hit that stops
  there SHALL retain the original typed preparation failure and run no case;
  an absent or wrong-target preparation remains the request refusal above
  after a completed authority lookup. Request/owner/selector validation still
  precedes native work. If a value, storage or visit bound stops the authority
  lookup itself, the original typed stop SHALL survive; it SHALL NOT be labelled a
  completed lookup or an absent preparation. Failed preparation or consuming
  reads SHALL not publish authorization for the failed target/limit tuple.
- Parameter facts used by plan input classification SHALL come from the same
  checked callable signature used by the tester. On the package route,
  `PackageModelInput::value_world_for(&self, package: &BarePackage<'_>) ->
  Result<Arc<BareWorld>, PendingPackageForm>` SHALL lend the existing owning
  world/cache under the invocation's original caller limits and cancellation;
  it SHALL reject a package outside the admitted closure and SHALL NOT create
  another allowance. The root world is the original admitted world and each
  dependency world is prepared once on that same context.
  This boundary and bounded declaration lookup SHALL check the input's original
  binding before any cached hit, native work, lock of a replacement context or
  new preparation. A changed context or identity policy SHALL return the typed
  `PendingPackageForm::InvalidBinding` (`invalid_model_binding`/
  `malformed-declaration` naming `package`), without spending the replacement
  allowance or authorizing a hit. Identical original reattachment retains its
  ordinary bounded lookup behavior and original cancellation.
  `BarePackage::value_function_parameters_in_world(&self, function:
  &ValueFunction, declaration: &OccurrenceKey, world: &BareWorld,
  preparation: &mut InputPreparation<'_>) ->
  Result<Option<Vec<ReaderProtocolParameter>>, CallableReadFailure>`
  SHALL read admitted parameter names, declaration nodes and types without
  projecting or evaluating the body. The supplied world SHALL belong to the
  actual declaring package, and the exact declaration and occurrence SHALL
  match that document. It SHALL use the existing reader's
  `LookupPreparation`/native type provision over the passed original context;
  room, key copying, lookup, text and retained parameter allocation SHALL be
  bounded before they happen. `CallableReadFailure` SHALL retain the
  original `InputPreparationFailure` separately from the original selection
  failure or a foreign-world/occurrence mismatch; a typed limit stop or
  cancellation SHALL NOT become `None`, a denied marker, missing input or a
  generic fault. `None` means only an absent callable. This query and full
  callable projection SHALL share one parameter reader;
  `ReaderProtocolParameter` is the existing reader fact, not another result or
  authority carrier. The error type adds no wire form. Callable
  selection SHALL include the existing pure-function and predicate forms. A
  body projection that lacks a native operation SHALL remain a selected-step
  preparation settlement, not prevent parameter-based request closure. The
  query SHALL return facts, never a caller-supplied applicability or checker
  verdict; generation, evaluation and shrinking still have their one entry.
- The owning `PackageModelInput::value_parameters_for(&self, declaring:
  &BarePackage<'_>, function: &ValueFunction, declaration: &OccurrenceKey) ->
  Result<Option<Arc<[ReaderProtocolParameter]>>, PendingPackageForm>` SHALL
  lend that reader the original allowance and cancellation after the same
  original-binding guard. It SHALL retain complete successful signature facts
  by actual declaring owner and exact declaration/occurrence for repeated
  consumer classification; it SHALL not publish a partial or failed read.
  The signature SHALL be resolved before runtime input admission, so its own
  typed limit stop or cancellation after world acquisition is not masked by a
  runtime-input error. A missing `max_value_bits` for an unbounded Integer
  parameter SHALL be detected from those signature facts before an unsupported
  body projection can replace that request refusal. The actual declaring
  document's operand rows SHALL interpret every index, including parameter
  types and a body-to-declaration association; an app's row at index 0 SHALL
  never substitute for a library's different row at index 0.
- The same callable reader's full body projection SHALL borrow that original
  native context after parameter-based request closure:
  `BarePackage::project_value_function_in_world(&self, function:
  &ValueFunction, declaration: &OccurrenceKey, world: &BareWorld,
  preparation: &mut InputPreparation<'_>) ->
  Result<Option<ReaderProtocolProjection>, CallableReadFailure>`.
  `CallableReadFailure` is the single existing callable-read error owner,
  renamed from its signature-only name; its binding, original preparation
  failure and original selection variants SHALL serve both queries without
  an alias, duplicate error carrier or wire change. The projection SHALL
  authenticate the actual declaring world and declaration occurrence, then
  lend the same context to the existing reader's index construction, body
  and reached-function traversal, ID maps, type and identity copies, retained
  allocation and body-location traversal. Each stage's finite visit count and
  value/storage bounds SHALL be checked before the corresponding traversal or
  retention; the first typed stop or cancellation is preserved. A successful
  signature or index alone SHALL NOT authorize a body traversal that exceeds
  its own bound. The existing native input
  primitives SHALL remain native input admission, without constructing a
  second allocation-accounting structure, another allowance or another evaluator.
  Package target metadata SHALL reuse the authenticated retained signature
  and projection facts, or fund any required actual native copy through that
  same context. A body-read failure SHALL remain its original typed selected-
  step preparation failure and SHALL publish no complete target authorization.
- Preparation, `ModelSystem` construction and evidence production SHALL
  retain the invocation's original caller limits and cancellation context.
  The entry SHALL not substitute a new context or reconstruct limits from
  prior consumption, or create a separate preparation entry. A direct source
  input SHALL use its supplied context and SHALL not acquire an additional
  allowance. The original invocation remains the limits owner.
- The clause identity names a state clause or temporal clause of the checked
  package; a value clause of the checked package or of a package it imports
  directly, which runs over that package's own checked declarations; or the
  `state` node with `semantic_form` `frame` of an operation whose frame holds
  a `modifies`, `creates` or `deletes` set, which is the operation's `frame`
  clause (FSpec FR-485 "Forms"). A `frame` clause of an operation with no
  implementation binding settles `unsupported` before any case with FSpec
  FR-485 "Frame"'s diagnostic; a bound one is not selectable. The direct
  request's string selector names only a local clause. Its exact structural
  node selector MAY name an eligible clause or frame in the admitted dependency
  closure. A plan step MAY bind an imported value clause or operation frame
  by the resolved identity prescribed by FSpec FR-192. The result's `package`
  SHALL remain the run's owning package; the selected `clause` SHALL retain
  its declaring package. The frame node identity and its operation-anchor
  identity are distinct. Contract counterexample evidence SHALL retain the
  selected clause's claim occurrence and that operation's original anchor
  on both routes.
- A lower-level checked-system selection that accepts an operation anchor
  SHALL resolve it to the operation's frame explicitly; that anchor path is
  distinct from the direct request and plan's exact frame-node selection.
- `ModelBasedTestRequest` holds the clause identity, the generator profile,
  `seed`, `max_cases`, `max_trace_length` (`Option<u64>`), `max_value_bits`
  (`Option<u64>`), the model subject (`Option<ModelSubject>`),
  `expansion: ExpansionLimits` (FR-120's per-expansion candidate allowance),
  and the run's accounting, observation, normalization, exploration and
  position limits. Direct library callers supply these limits explicitly.
- `ModelSubject` is the subject a clause over a state model is tested
  against: FR-120's `ModelSimulationRequest` members other than the package
  and the limits, that is `packages` (FR-056), `snapshots` (the FR-106
  provision), `initial` (the initial snapshots) and `universes`. A value
  clause has none.
- The limits are the caller's finite value and storage limits for each
  evaluation, the observation and normalization limits the subject is
  admitted under (FR-106), an `ExpansionLimits`
  `max_candidates` allowance for each model expansion, the reachability
  exploration limits (`explore.states` and `explore.transitions`), the
  generated trace-step limit (`simulation.max_steps`), and the separate model
  domain position limit (`position_limit`). A plan step receives expansion,
  simulation and `position_limit` from FR-281's
  `AnalyzeLimits`: exploration defaults are 10000000 states and 100000000
  transitions, `expansion.max_candidates` defaults to 200000, the trace-step limit defaults to 16777216, and the distinct
  model-domain `position_limit` defaults to 10000.
- A direct `model_based_test` request member is run with the
  `expansion.max_candidates` default 200000, the `simulation.max_steps` in
  force, and the caller's value and storage limits; the command route SHALL
  pass these and no fixed value of its own (FR-255).
- The entry SHALL build the run's model system itself. For a clause over a
  state model it builds FR-120's `ModelSystem` from the package and the
  subject, giving it the size-bounded domain of each root with no finite
  bound ("Behavior"), the request's value and storage limits, its expansion limits
  and its observation and normalization limits, so every bound the request
  states reaches the system. For a value clause it builds no
  `ModelSystem`: the generator draws the clause's parameters and the oracle
  evaluates the clause by value evaluation.
- `ModelBasedTestError::Fault(InternalFault)` SHALL retain an actual
  authority, cache-borrowing or contract-evidence-construction invariant
  failure and its original invariant identity and named cause. A poisoned
  original cache or execution context is such a tool invariant, not a user binding
  refusal, limit denial or cancellation. This error SHALL not authorize a
  replacement context or publish an accepted result without its required
  evidence. The command and plan callers SHALL retain the internal-failure
  category and original fault. When it belongs to a selected plan step, both
  routes SHALL retain it as that step's `failed` disposition and original
  `RequestIndex`, through the existing owned `ModelTestPreparation` /
  `PackageRefused` result. Independent siblings continue and dependents block;
  the failed step carries no accepted test evidence. `StageFailure::Fault`
  propagation is reserved for plan-level faults, not selected-step failures.
  Existing native evaluation, expansion, replay
  and shrinking stops remain their record settlements below; this fault
  carrier does not change them. Direct and plan callers SHALL consume this
  same error sum from the sole entry, without a compatibility entry.
- `ModelBasedTestRefusal` is the payload of
  `ModelBasedTestError::RequestRefused`: a refusal of the whole request before any case
  runs, and nothing else: the request-member refusals of FSpec FR-190
  "Refusals" (no clause, an unknown clause identity, a `max_cases` or
  `max_trace_length` of 0, and the `max_value_bits` refusals of "Value
  domains"), each naming the member; a `max_trace_length` or `subject` that
  is `None` for a clause over a state model, `invalid_runtime_input`/
  `missing-member` naming the member, `max_trace_length` first, as FR-753
  refuses a missing plan input; a `subject` supplied for a value clause,
  `invalid_runtime_input`/`unknown-member` naming `subject`; a subject
  `ModelSystem::new` does not admit, with FR-120's admission refusal; the
  empty-domain refusal `invalid_model_binding`/`malformed-declaration`; the
  source-owner or mixed-execution/evidence-fact refusal
  `invalid_model_binding`/`malformed-declaration` naming `package`, before
  clause selection, subject admission or any generated case; the unprepared,
  mismatched, stale or rebound package-input refusal with that same code,
  cause and member, before subject admission or any case; and
  FR-120's `NotSimulated::RequiresBound` when a population has no finite
  universe for the initial-state domain. That refusal is represented by
  `member: "subject"`, `code: "requires_bound"`, `cause: "requires-bound"`
  and `details.domains`, the ordered FR-120 root list with each existing
  root's structural `key` and `kind`; it does not become a model-based-test
  record and no case runs.
  A `max_trace_length` supplied for a value clause is accepted and unused,
  as FR-753 hands it to every consuming step alike.
- `ModelBasedTestRecord` is FSpec FR-190's result record, and every FSpec
  FR-190 settlement lives in it, never in the refusal: `failed` with
  `tool-failure{defect: oracle-disagreement}` or
  `tool-failure{defect: invalid-shrink}`, `incomplete` with the
  `limit-reached` cause of the limit or the cancellation that stopped the
  run (FSpec FR-461), `unsupported` for a `frame` clause with no
  contract-level reading or a bound `postcondition` with no implementation
  engine, `inconclusive` with `no-evaluated-case`, `tested`
  and `refuted`. A stop inside native evaluation, expansion, replay or
  shrinking is therefore a settlement of the record, so a caller never has
  to map an error to a settlement.
- `RootAdmission` is the native admission that guards a generation root
  (FSpec FR-190 "Partitions"), one method per guard: argument admission for
  an operation argument and parameter admission for a value-clause
  parameter, each given the whole argument vector; and value admission for
  a field or initial-state value, given the declared field type and the
  value. Each returns admitted or refused.
- `NativeAdmission` is the `RootAdmission` every production caller passes.
  Its argument and parameter admission is
  `fsl_eval::value::expression::admit_arguments`, called with the vector
  that holds the refusal value at the root's position and every other root
  at its least member, so the `Population<T>[N]` maximum check and object
  admission apply as they do to a supplied call (FR-089). Its field and
  initial-state admission is the kernel `ValueType::admits` on the declared
  field type, the per-value check FR-106 snapshot admission applies to each
  field.
- A test passes another `RootAdmission`, a test double, to drive the
  `oracle-disagreement` path; the generator, oracle and shrinker are the
  same code under either admission.
- The plan coordinator (FR-753) calls this entry for a `model_based_test`
  step with the checked package, the step's clause, the request's `seed`,
  `max_trace_length` and `max_value_bits`, for a clause over a state model the model subject
  whose `initial` is the step's admitted `initial` snapshot and whose
  `universes` are from the admitted `universe_snapshot` when present (FR-1038),
  otherwise from its initial snapshots, accounting, observation and
  normalization limits from `AnalyzeLimits`, expansion limit from
  `AnalyzeLimits.expansion`, and exploration and position limits from
  `AnalyzeLimits.simulation` and `AnalyzeLimits.position_limit` (FR-281),
  passes `NativeAdmission`, and maps the record's `result` and `cause` to
  the step's disposition (FSpec FR-824); a `RequestRefused` payload settles
  the step as its original request refusal, while a selected step's `Fault`
  retains its original internal failure in the indexed `failed` disposition.

## Behavior

- The generator SHALL be a deterministic function of the package, clause,
  profile, seed and limits; it SHALL first emit every boundary partition of
  FSpec FR-190 "Generation and shrinking contract", then seeded cases.
- The generator SHALL classify each generation root and operation result as
  FSpec FR-190 "Value domains" states. The generator SHALL draw a root with no finite bound from
  the size-bounded domain of `max_value_bits` in size order, and every other
  root from its declared domain unchanged, so `max_value_bits` never narrows
  a declared finite domain. The provenance SHALL record `max_value_bits`,
  one `size_bounded` entry per such root and `value_bound_cuts`.
- For a state model the entry SHALL give FR-120's `ModelSystem` the
  size-bounded domain of each root with no finite bound (an operation result
  included), and the indexed declared domain of each declared-finite root
  FR-120 does not enumerate, as that root's bound for the requires-bound
  check (FR-120 "Bounds"); a clock-bearing root FR-120 lists as unbounded keeps
  its `RequiresBound` refusal. An enabled application whose postcondition has no
  candidate post-state or result inside a size-bounded domain SHALL be
  counted as a value-bound cut and yields no successor; it is never a
  deadlock.
  The state tester generates carried quantities over a finite Integer carrier
  or a Rational carrier whose denominator is always one, and SHALL refuse
  other finite Decimal and Rational generation roots as
  `unsupported_construct`/`expression-form` with the original node and path.
- When no initial snapshots are supplied for a state subject, FSL SHALL
  use FR-120's `ModelSystem::new_for_initial_domain` to draw each
  model-based-test initial state from FR-120's product of complete states
  over the supplied finite population universes and the roots' FR-190
  domains, and use that same domain in model-based-test reachability
  exploration. Neither operation SHALL infer or create object keys or
  population universes. When a population root is class P without a finite
  universe, the model-based-test entry SHALL return FR-120's
  `NotSimulated::RequiresBound` refusal before any case runs; the entry SHALL
  NOT convert that refusal to a settlement or a value-bounded population.
- A no-initial test trace SHALL retain its chosen root and the sampler,
  seed and case index that selected it for native replay, shrinking and
  trial views. Those operations SHALL NOT enumerate the initial-state
  product to locate that root. A trace naming another valid domain member
  under the retained draw context SHALL fail replay.
- The private model-based-test view of a generated root SHALL read the
  selected invariant through the same native clause evaluator and verdict
  interpretation used for observed states, without constructing an anchored
  `ModelFinding`. A false verdict SHALL retain the native failure and an
  undecided verdict SHALL retain its typed undetermined or exhausted outcome.
  Sampling, replay, shrinking, trials and coverage in this private view SHALL
  NOT invent an authored observation anchor. Ordinary restored-state finding
  and witness consumers SHALL continue to require actual anchor provenance.
- Domain-wide initial-state consumers, including partition search,
  operation coverage and value-cut search, SHALL admit lazy initial-state
  recipes under `explore.states` before materializing each distinct
  root. An incomplete initial closure SHALL give `undetermined` coverage,
  never a fabricated initial-state ordinal or an `unreachable` assertion.
  A model with no declared operations needs no operation-coverage closure.
  If retaining a counterexample's FR-364 initial ordinal needs a closure
  that exceeds this limit, the run SHALL settle `incomplete` with
  `limit-reached{limit: max_states, value, setting: explore.states}`.
- Every expansion made by a model-based-test run, including reachability
  exploration, SHALL use the request's `ExpansionLimits.max_candidates` as a
  local per-expansion ceiling. When the next candidate would exceed that
  ceiling, FR-120 SHALL stop before allocating its successor and return no
  partial successor set as completed. A stopped expansion SHALL NOT end the
  run's case generation: partition search, the sampled trace up to the stopped
  state, later cases and coverage exploration go on with what the run holds.
  A run in which an expansion reached that ceiling and which retains no
  counterexample SHALL settle `incomplete` with cause
  `limit-reached{limit: max_candidates, value, setting: expansion.max_candidates}`,
  with `value` equal to the configured bound. A retained counterexample SHALL
  settle the run `refuted` whether or not an expansion of the run reached the
  ceiling, and each operation the stopped coverage exploration left open is
  `uncovered` with reason `undetermined`, limit `candidates` and that bound as
  its value.
- A sampled trace is truncated when an expansion of its final state stopped
  (at the candidate ceiling, at a simulation or accounting limit) before the
  trace held `max_trace_length` steps, or when `simulation.max_steps`, below
  the requested `max_trace_length`, cut it while its final state had a
  successor or a stopped expansion. A temporal clause SHALL NOT be judged
  under closed finite-trace semantics on a truncated trace: it is read as a
  prefix of an unknown continuation, so it fails the case only when every
  continuation violates the clause, and a shrink candidate of such a trace is
  read the same way. A run that retains no counterexample and in which a
  trace was truncated SHALL settle `incomplete`: for a stopped expansion with
  that limit's `limit-reached` cause, and for the step setting with
  `limit-reached{limit: max_steps, value, setting: simulation.max_steps}`.
- A precondition or postcondition clause whose own case expansion of one
  state reaches the candidate ceiling SHALL skip that state and go on with the
  others, under the same two settlements.
- Partition cases SHALL be built as FSpec FR-190 "Partitions" states: in the
  domain through the shortest enabled prefix the coverage exploration finds,
  or as refusal cases through the native admission that guards the root.
  For a parameter partition value that no explored state within the bounds
  enables, the generator SHALL produce a generated case discarded
  `precondition-false`, never a skipped one. For a field partition value
  that no explored state holds, the generator SHALL record the partition
  `uncovered` with its reachability reason.
- The generator SHALL make every seeded draw with FSpec's
  `filament.simulation.sampler/v1` draw function at the coordinates FSpec
  FR-190 "Seeded draws" binds (`trace` the case index, `step` the invocation
  index, `choice` the root's position), with its uniform choice extended to
  any number of items, so a run reproduces from its seed on every platform.
- The generator SHALL draw a `Text[min, max; profile]` root (a declared
  Text value type, FR-056) as FSpec FR-190 "Text domains" states: `unrank` of
  an index drawn uniformly over the whole declared domain, by exact integer
  arithmetic over the pinned Unicode 17.0.0 tables, never narrowed to an
  alphabet subset and never refused because the domain exceeds one draw
  value; and it SHALL emit the root's `normalization` partitions after its
  length partitions. Under `unicode-scalars` and `binary-utf8` canonically
  equivalent sequences are distinct values and are never merged, as FSpec
  FR-141 compares them; under `nfc`, `nfd`, `nfkc` and `nfkd` the domain
  holds normal forms only, so the generator never produces a value the type
  cannot retain.
- The generator SHALL use bounded exact arithmetic to rank a Text root without
  materializing the domain's count table. It SHALL apply the configured text
  value-size limit to each generated value and reserve storage under the
  owning storage bound before retaining it. If either bound is exceeded, the
  run settles `incomplete` with a typed stop naming the setting, bound, needed
  amount and generation location; it never panics, narrows the declared domain
  or settles `unsupported` because a Text root is large.
- Filtering disabled argument vectors out of a `ModelSystem` expansion SHALL
  remain the construction of the enabled set: it produces no case and no
  count.
- The oracle SHALL evaluate the clause at the check points and under the
  premises FSpec FR-190 "Case accounting" gives its kind. A skipped check
  point is counted in `checks.skipped` and never passes a case.
- The result record SHALL carry `cases` (with `discarded_by`), `checks`,
  `partitions` and `partition_coverage`, and `max_cases` SHALL bound
  `cases.generated`, discarded cases included.
- A completed run with no failing and no passing case SHALL settle
  `inconclusive` with cause `no-evaluated-case`, never `tested`. A refusal
  case that native admission accepts SHALL settle the run `failed` with
  `tool-failure{defect: oracle-disagreement}`, and a shrink step that leaves
  the domain or changes the failing clause `failed` with
  `tool-failure{defect: invalid-shrink}`.
- With any size-bounded root or value-bound cut, operation and partition
  coverage SHALL NOT report `unreachable`, and every
  `unreachable-within-bound` entry SHALL carry `bounds` (FSpec FR-190
  "Operation coverage").
- Test traces SHALL be built by FR-120's `ModelSystem`: each invocation is
  chosen among those enabled at the current state, so no generated trace
  applies a disabled invocation, and every state is the system's successor.
- The oracle SHALL be the native evaluator: FSpec FR-181 execution for state clauses and
  contracts, the temporal evaluator under the clause's profile for temporal
  clauses, and value evaluation for value clauses.
- The shrinker SHALL follow FSpec FR-190 "Shrinking guarantee".
- The shrinker SHALL replay every accepted candidate natively.
- A retained counterexample settles the clause `refuted` only after native
  replay; a run with no failure records `tested` evidence and settles no
  verdict.
- For a clause over a state model, the result record SHALL carry FSpec
  FR-190 "Operation coverage": one `operations` entry per operation the
  model declares, `covered` with its first case or `uncovered` with its
  reason, and the `coverage` summary. The reachability behind `unreachable`,
  `unreachable-within-bound` and `not-generated` SHALL come from exploring
  FR-120's `ModelSystem` from the generation's initial-state domain under
  the run's limits, never from the generated cases alone, so an operation
  no case happened to apply is not reported unreachable.
- Coverage SHALL NOT change the item's verdict or its FR-285 category: an
  uncovered operation leaves a passing run `tested` with the exit of a
  completed run, and a refuted run exits as a violation, with the uncovered
  entries beside the counterexample.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-752-AC-1 | Over `test/counters` with `inc` on `Int[0, 5]` and `value <= 3`, every generated invocation is enabled, the first cases include `value` 0 and 5 and the just-outside refusals, and the retained counterexample is four `inc` from 0, 1-minimal and replay-reproduced. | Test (TC-2102) |
| FR-752-AC-2 | For every seed in a fixed set, every shrink step the shrinker accepts is strictly smaller in the pinned order, domain-valid, enabled and fails the same clause; no single removal or one-step decrease of the retained case still fails. | Test (TC-2102) |
| FR-752-AC-3 | A `verify` step `check t claim Bounded method model_based_test domain M::Counter bound 50;` runs at most 50 cases (`cases.generated` at most 50, discarded cases included) and its record names the step; a passing run settles no verdict and records `tested`. | Test (TC-2102) |
| FR-752-AC-4 | Over a counter model with `inc` (enabled while `value < 5`, `value` in `Int[0, 5]`), `reset` (enabled at `value = 5`) and `jam` (enabled at `value > 5`), seed 7, `max_cases` 100 and `max_trace_length` 8, `operations` lists `inc` and `reset` `covered` with their first case and `jam` `uncovered`, reason `unreachable`, and `coverage` is `partial`; with `max_trace_length` 3, `reset` is `uncovered`, reason `unreachable-within-bound` with `bounds` `["max_trace_length"]`. Two equal runs give equal `operations`, and the passing run stays `tested` with no verdict. | Test (TC-2956) |
| FR-752-AC-5 | Over the predicate `Square` with parameter `x: Integer` and body `x * x >= 0`, seed 7, `max_cases` 20 and `max_value_bits` 8: the first five cases are `x` = 0, -1, 1, -255 and 255 (`size-least`, `size-unit` twice, `size-extreme-low`, `size-extreme-high`); no case has `x` outside `[-255, 255]` and no partition kind ends in `-refusal`; `provenance.max_value_bits` is 8 and `provenance.size_bounded` has one entry with `values` `"511"`; the run is `tested` with `cases.generated` 20. Over the body `x < 200` the retained counterexample is `x` = 200, which native replay fails. `max_value_bits` 0 and 65 each refuse `invalid_runtime_input`/`invalid-value`, and `max_value_bits` 8 over the predicate `value <= 3` with parameter `value: Int[0, 5]` refuses `invalid_runtime_input`/`unknown-member`; each refusal names `max_value_bits` and runs no case. | Test (TC-2102) |
| FR-752-AC-6 | Over a counter with `value: Integer` (initial 0), `add(by: Int[1, 100])` (`value' = value + by`) and `big()` (enabled when `value >= 300`), seed 7, `max_cases` 100, `max_trace_length` 8 and `max_value_bits` 8: `big` is `uncovered` with reason `unreachable-within-bound` and `bounds` `["max_value_bits"]`, never `unreachable`; `provenance.value_bound_cuts.count` is at least 1; the run is `tested`. With `max_value_bits` 10, `big` is `covered`, or `not-generated` with an `enabled_at` prefix of `add` invocations whose arguments sum to at least 300. | Test (TC-2956) |
| FR-752-AC-7 | Over a counter with `value` in `Int[0, 5]` (initial 0), `inc(by: Int[1, 6])` (enabled when `value + by <= 5`) and `jam()` (enabled when `value > 5`), the postcondition clause `Inc` of `inc`, seed 7, `max_cases` 100 and `max_trace_length` 8: cases 0 to 7 are the partitions of `value` (-1, 0, 5, 6) followed by those of `by` (0, 1, 6, 7); the cases for `value` -1 and 6 and `by` 0 and 7 are refusal cases discarded `domain-refusal` with their partitions `refused`; the `by` 6 case is discarded `precondition-false` and its partition is `uncovered` with reason `precondition-false` and `bounds` `[]`; `cases.generated` is 100 and equals `passed + failed + discarded`; the run is `tested`. The precondition clause of `inc` over the same model has `discarded_by.precondition-false.count` 0, because a false precondition is a defined, passing point. The postcondition clause of `jam` discards all 100 cases, with `discarded_by` `domain-refusal` `{count: 4, first_case: 0}`, `precondition-false` `{count: 1, first_case: 6}` (the `by` 6 partition case), `invariant-false` `{count: 0, first_case: null}` and `no-check-point` `{count: 95, first_case: 1}`, has `cases.passed` 0, and settles `inconclusive` with cause `no-evaluated-case`, never `tested`; as step `j` of a plan whose step `k` has `depends [j]`, `k` is `blocked` by `j` and the exit is `22`. | Test (TC-2102) |
| FR-752-AC-8 | Over AC-7's model with a test-double `RootAdmission` passed to `run_model_based_test` that accepts `by` 7, the entry returns `Ok` with a record settled `failed` with `{"type": "tool-failure", "defect": "oracle-disagreement"}`, exit `30`, and writes no `tested` record. Two runs of AC-7 with equal inputs give byte-equal `cases`, `checks`, `partitions` and `partition_coverage`. | Test (TC-2102) |
| FR-752-AC-9 | Over a value clause `Label` with parameter `t: Text[0, 4; nfc]` and body `size(t) <= 4`, seed 7 and `max_cases` 30, run through `run_model_based_test` with no subject, the first cases are `t`'s partitions in FSpec FR-190-AC-19's order: the empty text, U+0000, U+0000 repeated 4 times, the `upper-refusal` refusal case of length 5 (discarded `domain-refusal`), then U+00E9, U+1E0D U+0307, U+AC00, U+00C5 and U+FB01; every seeded case is an `nfc`-normalized member of length at most 4; the run is `tested`. The same clause over `Text[0, 4; unicode-scalars]` has the eight witness spellings as eight distinct cases, U+00E9 and U+0065 U+0301 among them. Over `t: Text[0, 13; unicode-scalars]` the run draws 30 cases and is never `unsupported`. The generator's `unrank` gives FSpec FR-190-AC-18's values. With seed 7 the first seeded `x` of `Square` (`max_value_bits` 8) is 53 and the first seeded `t` over `Text[0, 2; unicode-scalars]` is U+D51A9 U+87AC9, the values FSpec FR-190-AC-21 computes. | Test (TC-2102) |
| FR-752-AC-10 | Over a value clause `Huge` with parameter `t: Text[0, 1099511627776; nfc]` (`max` 2^40) and body `size(t) >= 0`, seed 7 and `max_cases` 30, generation ranks the declared domain without materializing its count table. A generated Text value exceeding `value.text_scalars` returns a typed value-limit stop naming the setting, bound, needed amount and generation locus; the record is `incomplete`, `cases.generated` is 0, and the run neither panics nor reports `unsupported`. The same applies over `unicode-scalars`. Over `Text[0, 4; nfc]` with sufficient value and storage limits the run is `tested` with `cases.generated` 30. | Test (TC-3068) |
| FR-752-AC-11 | `run_model_based_test` returns `Err(ModelBasedTestError::RequestRefused(...))` with the original `ModelBasedTestRefusal` naming the member, and runs no case, for `max_cases` 0, `max_trace_length` `Some(0)`, an unknown clause identity, and `invalid_model_binding`/`malformed-declaration` for a clause over an empty domain. For AC-7's clause `Inc` it returns `invalid_runtime_input`/`missing-member` naming `max_trace_length` when that is `None`, and naming `subject` when the subject is `None`; for the value clause `Square` with a subject it returns `invalid_runtime_input`/`unknown-member` naming `subject`, and with `max_trace_length` `None` it runs. With `NativeAdmission`, AC-7's clause `Inc` (package, subject with `initial` value 0, seed 7, `max_cases` 100, `max_trace_length` `Some(8)`) returns `Ok` settled `tested`, and its `by` 0 and `by` 7 refusal cases are refused by `admit_arguments` over the argument vector `[by]`. The same request with `explore.states` 1 returns `Ok` settled `tested`; its `by` 6 partition is `uncovered` with reason `undetermined` naming `{"limit": "max_states", "setting": "explore.states", "value": 1}` (FR-255-AC-13), no case is generated for it, and `jam`'s `operations` entry is `undetermined` naming the same limit. As a `model_based_test` plan step running `Inc` with `AnalyzeLimits.simulation` `max_states` 1, the step's record equals that direct run's. | Test (TC-3068) |
| FR-752-AC-12 | Over package `test/no-initial`, whose successful `NoInitial` model declares only `cells: Population<Cell>` of object type `ix://test/no-initial/Cell` with `value: Int[0,1]`, the Cell declaration's model node key is `{package:"test/no-initial",path:["model","object_type","ix://test/no-initial/Cell"],ordinal:0}` by FR-322. With `universe_snapshot` row `cells` `complete: true` and object keys `[c1,c2]`, a state-clause model-based-test request with no initial snapshots, seed 7, `max_cases` 100 and `max_trace_length` 8 settles `tested`; every case's initial state belongs to the four-state product domain `{((c1,0),(c2,0)),((c1,0),(c2,1)),((c1,1),(c2,0)),((c1,1),(c2,1))}`, and reachability uses that same domain. The first seeded initial state is the uniform draw at FR-190 `step` 0, `choice` 0; repeated equal requests produce byte-equal records. No other object key or population is present. In a separate refusal fixture, the model declares `cells` of `Cell` followed by class-P root `unbounded_cells` of distinct object type `UnboundedCell`, also with `value: Int[0,1]`, and the snapshot has `cells` complete with `[c1,c2]` and `unbounded_cells` `complete: false` with no objects. That request returns `RequestRefused` containing `ModelBasedTestRefusal { member: "subject", code: "requires_bound", cause: "requires-bound", details: {domains: [{key: DomainKey::Population {member_type: {package:"test/no-initial",path:["model","object_type","ix://test/no-initial/UnboundedCell"],ordinal:0}, ordinal: 1}, kind: Population(None)}]} }` before any case runs. | Test (TC-3018) |
| FR-752-AC-13 | For the holding-claim fixture from FR-753-AC-7, the successful package `example/config-version` has model `Config::ConfigVersion` with fields `x: Int[0,1000]` and `y: Int[0,1000]`; the complete initial snapshot contains objects `root` and `child`, each with `x = 0` and `y = 0`; and operation `ix://example/config-version/ConfigVersion/attemptUpdate` independently modifies both fields. Its two-receiver successor domain contains 2,004,002 candidates (two receivers × 1001 `x` values × 1001 `y` values). A `model_based_test` plan step with no caller candidate override receives `AnalyzeLimits.expansion.max_candidates = 200000`, `simulation.max_states = 10000000`, `simulation.max_transitions = 100000000`, `simulation.max_steps = 16777216` and `position_limit = 10000`. An expansion that would exceed 200000 candidates stops before allocating the over-limit candidate, returns no partial successor set, and settles the plan step `incomplete` with cause `limit-reached{limit: max_candidates, value: 200000, setting: expansion.max_candidates}`; the plan exit is 22. | Test |
| FR-752-AC-14 | The measured holding-claim fixture has a successful `example/config-version` package, `Config::ConfigVersion` fields `x: Int[0,1000]` and `y: Int[0,1000]`, both independently modified by `ix://example/config-version/ConfigVersion/attemptUpdate`, and a complete snapshot containing objects `root` and `child` with both fields 0. Its `Ready { true }` model-based-test plan uses seed 7, bound 20 and `max_trace_length` 8. In the debug test profile, the same exact filtered direct integration-test binary was run once at each configured ceiling under a 12 GiB virtual-memory cap (`ulimit -v 12582912`); each run reported one passed test and 1255 filtered tests. At `expansion.max_candidates = 50000`, `/usr/bin/time -v` reported peak RSS 355896 kB and wall time 1:50.52 (test duration 110.48 s); the test reached `used = max_candidates = 50000` at the candidate-limit branch 121 times. At `expansion.max_candidates = 200000`, `/usr/bin/time -v` reported peak RSS 1078156 kB and wall time 10:32.00 (test duration 631.83 s); the test reached `used = max_candidates = 200000` at that branch 121 times. In the 200000 observation, the plan reported status `passed`, 20 generated and 20 passed cases, partial operation coverage with `attemptUpdate` uncovered at candidate limit value 200000, and `cause: null`; this observed result does not assert that the required over-limit `incomplete` settlement in AC-13 is already implemented. From these two capped measurements, the slope is `(1078156 - 355896) / 150000 = 4.81507 kB` per configured candidate, with an intercept of approximately 115143 kB. Linear extrapolation predicts 3726443 kB (about 3.55 GiB) at 750000 and 4930209 kB (about 4.70 GiB) at 1000000; 4 GiB is 4194304 kB. The selected plan-step default is 200000, directly measured below 4 GiB; 750000 is a projection and 1000000 projects above the threshold. | Analysis |
| FR-752-AC-15 | A direct `model_based_test` request member run with no candidate override receives `expansion.max_candidates` 200000 and uses the caller's value and storage limits. A caller value limit below a generated value's required size or a storage limit below a required reservation settles `incomplete` with the typed stop's setting, bound, needed amount and locus; candidate expansion remains independently bounded by `expansion.max_candidates`. | Test |
| FR-752-AC-16 | AC-13's holding-claim fixture, run as a direct `model_based_test` request member with no caller candidate setting, settles `incomplete` with cause `limit-reached{limit: max_candidates, value: 200000, setting: expansion.max_candidates}`. | Test |
| FR-752-AC-17 | AC-13's holding-claim fixture with the clause body `false` in place of the holding claim, run with no caller candidate setting, settles `refuted` with a 1-minimal, replay-reproduced counterexample of zero invocations, and its `attemptUpdate` operation is `uncovered` with reason `undetermined`, limit `candidates` and value 200000; this holds for a direct `model_based_test` request member and for a `model_based_test` plan step. | Test |
| FR-752-AC-18 | Over a counter with `value` in `Int[0, 5]` incremented one step at a time, the temporal clause `always[0,5] holds(c.value <= 5)` under the false-extension profile, run with `expansion.max_candidates` below what an expansion of its initial state needs, settles `incomplete` with cause `limit-reached{limit: max_candidates, value, setting: expansion.max_candidates}` and no counterexample; the same holds for `eventually[0,5] holds(c.value >= 4)`. | Test |
| FR-752-AC-19 | Over the same counter, `eventually[0,5] holds(c.value >= 4)` with requested `max_trace_length` 8 and `simulation.max_steps` 2 settles `incomplete` with cause `limit-reached{limit: max_steps, value: 2, setting: simulation.max_steps}` and no counterexample; with `simulation.max_steps` 8 it settles as with no step setting. | Test |
| FR-752-AC-20 | A precondition clause over two initial states, one whose case expansion exceeds `expansion.max_candidates` and one within it whose precondition evaluates undefined, settles `refuted`; with the undefined state absent the run settles `incomplete` naming `expansion.max_candidates`. | Test |
| FR-752-AC-21 | AC-3's direct run, written as a result and strictly read by `read_model_based_test_result` under `max_input_bytes` and `max_working_bytes` bounds, returns the record form with label `native-model-based-test-result/1`, `result` `tested`, `checking: "not-checked"`, no `status`, `evidence`, `verdict`, `domain` or `counterexample` member and `cases.generated` at most 50, and writing the read value again gives the same canonical bytes. The reader returns the command-error form for AC-11's `max_cases` 0 refusal (`native-run-result/2`), refuses a `native-run-result/2` clause-run document, and refuses the label for `read_native_run_result` as an unsupported format naming `native-model-based-test-result/1`. It refuses a record member given as a JSON array (`cases` as `[...]` in declared order), an unknown member `x`, a removed always-written member (`cases`) and a removed nullable member (`provenance.max_value_bits`), each naming `model_based_test` and that member, and an input over `max_input_bytes` or a working size over `max_working_bytes`. | Test (TC-2102) |
| FR-752-AC-22 | Over a no-initial model with 10000 supplied object keys, one `Int[0,1]` field per object, no operations and a holding invariant, the real model-based-test entry runs one case with `explore.states` 1 and returns `tested` without materializing the `2^10000` initial product. Its sampled trace replays and shrinks from the retained root; substituting another valid domain member without its draw context refuses replay. For the four-state AC-12 domain with a declared operation disabled at every root, initial budgets 0, 1 and 3 materialize exactly that many domain-wide roots and report the operation `undetermined` at `states`; budget 4 materializes four roots and reports it `unreachable`. A failing case whose global initial ordinal cannot be established within the initial budget settles `incomplete` naming `explore.states`, with no retained counterexample. With the complete four-state closure admitted, the same false generated-root invariant settles `refuted` with the correct canonical initial index and without an invented anchored finding; the native finding consumer still refuses that unanchored state. An undefined generated-root invariant retains `InvariantUndetermined` rather than `missing-required-artifact` or a false verdict. | Test (TC-3018) |
| FR-752-AC-23 | Source and admitted-package inputs of `app` selecting dependency `lib`'s exact `Nonneg` node produce the same test record with `package` `app` and `clause.package` `lib`; a bare string `Nonneg` in `app` does not select that imported clause. A direct exact frame node and a plan step bound to that frame settle the same unsupported frame diagnostic without an implementation binding; the frame node is not replaced by its operation anchor. A failing contract case retains its exact claim occurrence and operation anchor on both routes. | Test |
| FR-752-AC-24 | A direct `Source(ModelCheckInput::source(package))` caller retains the same clause behavior as the admitted-package caller. A source input with `source` cleared or replaced by another checked package, or with a foreign type/evaluator authority, refuses `invalid_model_binding`/`malformed-declaration` naming `package` before subject admission or any case. With all source/evaluator/type pointers intact, replacing just a contract row's claim with another occurrence of the same package gives that same typed `package` refusal before selection, subject admission or any case; the intact input retains the exact original claim occurrence in its contract evidence. Altering any other consumed execution/evidence fact also refuses before use. Preparation and evidence production retain the invocation's original caller limits and cancellation context. A changed or absent context cannot authorize a cached preparation or create additional allowances; a typed limit stop retains its original setting, bound, needed amount and locus. The source plan passes its retained input into the sole entry. | Test |
| FR-752-AC-25 | A direct library caller prepares an admitted imported `lib::Nonneg` target and then runs the sole tester with that exact request: it retains the outer app package and exact library clause identity and normal tested evidence. Calling without preparation or preparing A then requesting B instead returns the typed `package` binding refusal in `RequestRefused` before subject admission or any case, with no panic. Invalid request members retain their original request refusal before native preparation work. An actual native preparation stop is returned by its original typed owner and is never returned as `ModelBasedTestRefusal` by the tester. After a genuine target is warmed, a test-induced observer panic during actual cache-hit preparation poisons the original preparation cache; a subsequent sole-entry call returns `Fault` with the original invariant identity and poison cause, internal-failure category and zero root-admission callbacks. It publishes no accepted model-test record and obtains no replacement allowance; request-invalid and wrong-target controls remain `RequestRefused`. | Test |
| FR-752-AC-26 | Prepare a temporal claim at a sufficient high position limit, then at an insufficient lower one; the lower attempt has the same typed refusal, limit and locus as a fresh owner's cold lower attempt. Calling the tester at the lower limit cannot reuse the higher success and runs no case. After a successful preparation, a failed attempt publishes no authorization for its target/limit tuple. Rebinding the caller limits or identity policy prevents further model-based preparation/testing with the typed `package` binding refusal; repeating the identical original context preserves valid preparation. Successful cache hits retain the original context and cancellation. A reached limit preserves the first typed stop without adding a new allowance. Warm world, signature and declaring-key lookups reject a changed limits or identity context before any replacement context is used; identical reattachment retains bounded lookup behavior. After genuine world and signature acquisition, a complete value-body projection of an actual callable and its reached helper succeeds; a body traversal exceeding its own value or storage bound and cancellation at its final native observation retain the original body-reader locus and typed cause, distinct from a signature stop. The failed target publishes no preparation authorization and a subsequent sole-entry call refuses that absent preparation without admission callbacks. A blocked tester never performs the body read. A healthy warmed target's direct sole-entry hit obeys the retained original cancellation context even when the caller passes another healthy handle; a limit stop or cancellation at that hit retains its original preparation owner and runs no case. | Test |
| FR-752-AC-27 | For a contract-clause model test whose generated case fails, request evidence omitted or `"checked"` keeps `result: refuted`, the selected clause, concrete retained trace, failed-case count and actual retained disposition, and writes `checking: "not-checked"`. Without `"checked"`, it omits FR-485's exportable contract execution detail and writes the ordinary trace counterexample; with `"checked"`, it writes the existing contract-counterexample detail. The native run performs the same test and shrink decisions in both modes. The reader admits an older record whose checking member is absent, refuses a null checking member and requires the concrete counterexample for a refutation. | Test |

## Dependencies

- FR-120 (model transition system), FSpec FR-181 (execution), FR-753 plan
  steps; FSpec FR-190.
