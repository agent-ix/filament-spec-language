---
id: FR-750
title: "Run a hybrid item through its negotiated hybrid provider and settle what it returns"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-026
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-447
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-250
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-450
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-404
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-193
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-621
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-290
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-276
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-462
    type: depends_on
---
# FR-750: Run a hybrid item through its negotiated hybrid provider and settle what it returns

## Description

`analyze` SHALL run every hybrid item (an FSpec FR-331 `temporal-satisfaction`
item carrying the `hybrid-dynamics` requirement) on the hybrid provider that
negotiation routed it to, in process or in a process of its own, and SHALL
settle the provider's result by FR-250 and FR-450. FSL owns the provider
interface, the dispatch, the replay and the settlement; the solver is the
provider's, by design (ADR-026). A hybrid item with no provider settles
`unsupported`.

## Inputs

A checked package holding the claim's `CheckedHybridModel` and
`CheckedHybridClaim` (FR-447); one negotiated hybrid item; the registered
engines; and the request's limits, deadline and cancellation.

## Outputs

One terminal record per hybrid item and, when exact replay or an accepted
validated witness reproduces a trace, one `counterexamples` entry.

## Behavior

### The in-process provider interface

- `fsl-analyze` SHALL export a trait `HybridProvider`, as
  `fsl_analyze::provider::HybridProvider`, with two methods: `solve`, which takes the
  item's typed request `HybridSolveRequest` (its `CheckedHybridClaim`, its
  `CheckedHybridModel`, the checked package's graph, the emitted package's
  `WireGraph`, its resolved `hybrid.limits` as FR-250's `SolverBudget`, its
  FSpec FR-331 `options` and `deadline_ms`, read from the checked package,
  its emitted wire and the item; the two graphs let an in-process provider
  build an answer through `read_entry` below) and the cancellation token, and returns a
  `HybridAnswer`: a `HybridVerdict`, optionally with an FSpec FR-652
  certificate. The trait, the request and the answer are defined in
  `fsl-replay`'s `hybrid` module beside `SolverResult` and re-exported by
  `fsl-analyze`, so a provider crate below layer A, such as
  `fsl-hybrid-reference` (FR-1019, ADR-011 layer H), implements it without
  depending on `fsl-analyze`.
- `HybridProvider`'s second method SHALL be
  `check_options(&self, options: &BTreeMap<String, String>) -> Result<(), OptionRefusal>`,
  `pub struct OptionRefusal { pub option: String, pub value: String }`,
  whose default returns `Ok(())`. `fsl-analyze` SHALL call it once per item,
  after FR-967's unknown-option check and before `solve`, with the item's
  FSpec FR-331 `options`. A refusal SHALL settle the item `invalid-request`
  with `invalid_capability`/`invalid-option-value` (FSpec FR-779, FSpec
  FR-272), payload `request_index`, `backend` (the serving descriptor's
  backend), `option` and `value` as the refusal names them, and `solve`
  SHALL NOT be called. The method exists because a provider's value domains
  (a positive rational step, an integer precision in a range) are not closed
  sets the descriptor can publish, and a bad value is a defect of the
  request, not a solver outcome, so it has no `HybridVerdict` arm.
  FR-1019-AC-7 verifies it through the reference provider.
- `HybridVerdict` SHALL be the sum of what a hybrid provider can answer,
  one arm per settlement path, so no arm stands in for another:

  ```rust
  pub enum HybridVerdict {
      Solved(SolverResult),                 // proved, inconclusive or incomplete: FR-250's map
      Refuted(HybridCounterexample),        // a claimed refutation: settled only by FR-450
      Unsupported(UnsupportedConstruct),    // a construct outside the provider's class
  }
  pub struct UnsupportedConstruct {
      pub form: String,                     // the recognized construct, as FR-272 names it
      pub site: ExpressionSite,             // the flow, guard, reset, invariant or initial entry
      pub term: TermLocus,                  // the construct within that expression
      pub mode: ModeIndex,
      pub variable: Option<VariableIndex>,  // for a flow, the variable whose rate it is
  }
  ```

  `Solved` takes FR-250's verdict map and coverage rule. `Refuted` holds
  the provider's complete counterexample, its kind and trace, as a claim:
  FR-450's exact replay settles it `refuted` when it reproduces, and
  `inconclusive`, `ReplayParity(DisagreementCause::HybridTrace(..))` with
  that counterexample when it gives `NotReproduced`, or `NotExact` without a
  `validated-witness` FR-751 accepts; with an accepted one a `NotExact`
  trace settles `refuted` (FR-450 "Settlement"). A
  claimed refutation is never folded into `SolverOutcome::Unknown(trace)`,
  because FR-250 settles that `SolverInconclusive`, and replay parity needs
  the claim. `Unsupported` settles `unsupported` with the diagnostic
  `unsupported_construct`/`expression-form`, its `detail` naming `form`,
  the `declaration` (the hybrid model), `mode`, `variable` for a flow,
  `backend`, and `locus`, the FSpec FR-331 `Locus` `{node, occurrence}` of
  the construct's term node in the emitted package: the writer maps the
  checked graph's term node through the emitted package's `WireGraph` and
  writes the emitted node id, the id every wire reader decodes through that
  `WireGraph` (`read_entry` below; FSpec FR-193 "Solver result on the
  wire", FSpec FR-272); no engine verdict is written and replay
  does not run. An `UnsupportedConstruct` whose site or term the model does
  not have is an engine fault and settles `failed`
  `runtime_invariant`/`established-invariant-broken`.
- `HybridAnswer::read_entry(entry, counterexamples, graph, claim, wire)` SHALL read one
  FSpec FR-331 hybrid result entry (its value, basis or cause, trace,
  counterexample and `certificate`) into a `HybridAnswer`, refusing an
  entry FSpec FR-331 refuses with that cause and pointer. It takes the
  checked package's graph and the `CheckedHybridClaim`, and reads the
  claim's `CheckedHybridModel` (`model`) from them, because every trace it
  reads is checked against the model before it is kept (FR-250, FSpec FR-193 "Hybrid
  trace"): mode and variable names become indices only through the model,
  and a trace that names no mode of it is refused at its pointer. It takes
  the frame's `counterexamples` array because a `refuted` entry's
  `counterexample` member is a position in it (FSpec FR-331): the entry it
  names is read against `model` into `HybridVerdict::Refuted`, and a
  position outside the array refuses `invalid_result`/`invalid-value` at
  `/counterexample`. A `proved` entry reads into `Solved` by its `basis`,
  an `inconclusive` or `incomplete` entry into `Solved` by its `cause`, and
  an `unsupported` entry carrying the `expression-form` diagnostic into
  `Unsupported`, its `detail` read against `model` and its `locus` resolved
  through `wire` and `graph`. `wire` is the emitted package's `WireGraph`
  (`&WireGraph`): a `Locus` `{node, occurrence}` on the wire names a node of
  the emitted package, whose node order differs from the checked graph's, so
  `read_entry` SHALL decode the node id through `wire` and map the node it
  names to the checked graph's node, and only `graph` then maps that node
  to the `ExpressionSite` and `TermLocus` of the model's flow, guard, reset,
  invariant or initial entry that holds it. A node id `wire` does not hold
  is an unresolvable locus. The
  locus is therefore read wherever the entry is read, and `read_entry`
  never returns `NotRead` for an admitted `expression-form` entry. A
  `locus` that names no term node of the named `mode`'s entry (for a flow,
  of `variable`'s rate), or a `mode` or `variable` the model lacks, refuses
  `invalid_result`/`invalid-value` at `/diagnostic/detail/locus`,
  `/diagnostic/detail/mode` or `/diagnostic/detail/variable` (FSpec
  FR-193): the construct is the provider's claim about the caller's model,
  so an unresolvable one is a malformed result, not an engine fault. Any other
  admitted entry, such as `failed` with `tool-failure` or `unsupported`
  with `tool-unavailable`, is not a solver answer: `read_entry` returns
  `HybridEntryRefusal::NotRead` and the item takes FR-290's settlement of
  that entry unchanged. The process path below reads a provider's entry through it,
  and an in-process provider may build its answer through it.
- Every exact number the hybrid reader and writer handle SHALL be the FSpec
  FR-331 `Rational` object `{"numerator": n, "denominator": d}`: a
  `horizon`, a `delta`, each `lower` and `upper` of an `Interval`, a
  `where.time` and an FR-652 certificate's `step`. A plain string or a JSON
  number there refuses `invalid_result`/`wrong-value-kind` at the member
  (FSpec FR-193 "Solver result on the wire"). Only an item's `options`
  values are strings, as FSpec FR-331 keeps `options`; FR-1019's `step`
  option is such a string.
- `HybridCounterexample::to_wire(model, wire)` SHALL write every counterexample,
  of either kind, in FSpec FR-193's form, and SHALL return a value, not an
  `Option`. Kind `Formula` writes `"kind": "formula"`. Kind
  `UndefinedEvaluation{at, cause}` writes FSpec FR-364's envelope
  `{"type": "undefined-evaluation", "where": {"position", "time",
  "locus"}, "cause"}`: `position` is `at.state`; `time` is a point
  `Interval` when the instant is rational and otherwise the isolating
  interval of the instant's root, with rational ends; `locus` is the FSpec
  FR-331 `Locus` (node and occurrence) of the term node that `at.locus`
  names when that occurrence is exact, written as the node's id in the emitted package. `wire` is the
  emitted package's `WireGraph`, through which the checked graph's node is
  mapped to its emitted id, because the emitted node order differs from the
  checked graph's (FSpec FR-481); and `cause` is the
  FSpec FR-193 catalogued hybrid undefined reason, one-to-one
  over `UndefinedCause`: `DivisionByZero` as `division-by-zero`,
  `OutsideParameterRange` as `outside-parameter-range`,
  `OutsideResultRange` as `outside-result-range` and `OutsideCaptureRange`
  as `outside-capture-range`; the payload of the last three (function,
  parameter, capture) is not written, because `locus` names the call or
  capture term and replay recomputes it. The reader reads each spelling
  back to its variant, taking that payload from the term `locus` names, and
  refuses any other spelling `invalid_result`/`invalid-value` at
  `/kind/cause`. The plugin
  reader SHALL read that form back, decoding `where.locus` through the same
  `WireGraph` to the checked graph's node (a node id the wire does not hold
  refuses `invalid_result`/`invalid-value` at the counterexample's
  `/kind/where/locus`), keeping a non-point `time` as the interval it read, so a provider's undefined-evaluation claim reaches
  FR-450 as a `Refuted` answer. The record's counterexample is always the
  one FR-450's exact replay reproduced, written from the replay's own
  instant; a provider's `where` survives only inside its claim on a
  `replay-parity` record.
- The published `where.locus` for a reproduced hybrid undefined evaluation
  SHALL be either the unchanged FSpec FR-331 `Locus` or the outcome-only
  object `{"node": N, "occurrence": "ambiguous", "region": R}`. FSL SHALL use
  the second form only when its checker reproduced the undefined evaluation
  and the admitted package reader marked the expression occurrence ambiguous
  under FSpec FR-322. `N` is the known emitted node id. `R` is the known region,
  and the published object SHALL omit `region` when the region is unknown.
  The result and undefined cause SHALL be preserved. A parameter or a missing
  expression association retains the existing locus refusal. Provider result
  and replay request readers SHALL require an exact FR-331 `Locus`, including
  when presented with a previously published counterexample.
- A refuted hybrid item's `replay.target` SHALL be `{"state_clause": Q}`,
  `Q` the hybrid claim's declared qualified name, as FR-621 writes it for
  every temporal clause: a hybrid claim is a temporal clause whose `over`
  parameter is typed by a hybrid declaration (FSpec FR-193 "Hybrid
  claims"), and FSpec FR-323 resolves `state_clause` among the package's
  state clauses and declared claims. FR-098's executor SHALL dispatch a
  replay request whose `state_clause` resolves to a hybrid claim to FR-450
  over the recompiled claim and model, and write the FSpec FR-323 `hybrid`
  row: `reproduced-with-evaluated-witness` with the reproduced
  counterexample, `reproduced-with-validated-witness` with the counterexample
  when exact replay cannot decide the trace and FR-751 accepts the
  `validated-witness` the request carries beside it (FR-450 "Settlement"),
  `inconclusive` with the `hybrid-trace` disagreement, or `incomplete` with
  the search-limit stop. The executor SHALL read the request's
  `/replay/certificate` (FSpec FR-652 "Checking order" steps 1 to 3) before
  it replays, refusing a malformed or structurally mismatched witness
  `invalid_runtime_input` at `/replay/certificate/<member>` and never as an
  internal fault; it SHALL then run static and exact replay first, and check
  the witness by FR-751 only when exact replay returns `NotExact`. A trace
  exact replay decides writes its row by exact replay alone, whatever
  witness the request carries, and a witness check stopped by its
  owner-specific value/search bounds, deadline or cancellation writes the
  `incomplete` row with the common `StopRecord`.
- `Engine::hybrid(descriptor, provider)` SHALL make an engine from a
  descriptor whose `dynamics` holds `hybrid` and that advertises
  `temporal-satisfaction`. A descriptor that does not is refused with a typed
  error naming the backend and the cause `invalid-dynamics`, and no engine
  is made.
- `Engine::hybrid_process(descriptor, tool, exchange)` SHALL make the engine
  of a process provider from its `Process` descriptor, under the same
  descriptor rule, and an exchange that takes the FR-447 process request
  frame bytes and the cancellation token through the typed exchange below.

### Process exchange stops

- `fsl_analyze::analyze` SHALL publicly export `HybridProcessExchange` and
  `HybridExchangeError` together, with this interface; the request and
  cancellation arguments and their borrowing lifetimes are unchanged:

  ```rust
  pub enum HybridExchangeError {
      ToolFailure(fsl_replay::ToolFailure),
      TimedOut,
      Cancelled { source: filament_exact::CancelCause },
  }

  pub trait HybridProcessExchange: std::fmt::Debug + Send + Sync {
      fn exchange(
          &self,
          request: &[u8],
          cancel: &filament_exact::Cancel,
      ) -> Result<Vec<u8>, HybridExchangeError>;
  }
  ```

- The driver's plugin host SHALL enforce the provider's FR-462 transport
  bounds, `deadline_ms`, cancellation grace period and child-process cleanup.
  FSL owns the terminal record: the host reports a stop through
  `HybridExchangeError`, without manufacturing an FR-331 result frame or
  solver answer for it.
- When the provider's `deadline_ms` expires while its item is open, the
  host SHALL end and reap that process and return `Err(TimedOut)`; it SHALL
  leave the run's caller-owned `Cancel` unchanged. FSL SHALL map that stop
  through its existing `Refusal::Incomplete(IncompleteCause::TimedOut)` to
  the item's `incomplete` record with cause `timed-out`, naming the routed
  backend. Other providers' open items remain eligible to run under the
  same live cancellation handle.
- When the host observes cancellation of the supplied handle while its
  item is open, the host SHALL apply FR-462's cancel/grace/cleanup rules and
  return `Err(Cancelled { source })`, preserving the handle's actual
  `CancelCause`. FSL SHALL map it through the existing
  `Refusal::Incomplete(IncompleteCause::Cancelled { source })`. A provider
  deadline is `TimedOut`; a caller deadline that cancels the handle is
  `Cancelled { source: Deadline }`.
- FSL SHALL retain [FR-276](FR-276-cancel-a-lifecycle-operation.md)'s
  cancellation precedence: a caller cancellation observed while the item
  was open determines its `cancelled` record even if the exchange returns
  `TimedOut`, another error or result bytes. A cancellation after the item
  completed does not rewrite its record. The host SHALL return the observed
  cancellation source when cancellation and its provider deadline are both
  observed before it returns.
- When the exchange returns `Err(ToolFailure(failure))`, FSL SHALL retain
  the existing `failed`, `tool-failure` settlement with that exact defect
  and its existing payload, subject to the same cancellation precedence.
  A stop adds no `ToolFailure` defect, solver outcome, wire cause or catalog
  pair.
- When the exchange returns `Ok(bytes)`, FSL SHALL read those bytes through
  the existing strict FR-331 stage and hybrid-entry readers and settle the
  admitted answer by the existing dispatch rules. A malformed response
  retains its existing refusal; a genuine provider `incomplete` entry
  retains its existing settlement.
- Once a host stop has determined an open item's outcome, the host SHALL
  discard any subsequent response for it. FSL SHALL write no proof,
  counterexample, replay, witness or certificate from a stopped exchange;
  a late result cannot replace its `incomplete` record.

### Hybrid item settings

- `HybridItem`, the `ItemForm::Hybrid` settings, SHALL carry the item's
  proof bounds, its `hybrid.limits` (`max_solver_steps` and
  `max_solver_time`, each optional and taking the serving descriptor's
  `bounds` when absent, FSpec FR-193 "Solver budgets") and its FSpec FR-331
  `options`. FR-620's item resolution SHALL build `ItemForm::Hybrid` for
  every item whose claim is a checked hybrid claim, reading the document
  item's `hybrid` and `options` members, so a `native-analyze/1` item over a
  hybrid claim reaches the dispatch below.

### Dispatch

- For a hybrid item whose disposition is `supported` by a candidate that an
  engine made by `Engine::hybrid` serves, `analyze` SHALL call that engine's
  provider once, and SHALL settle its `SolverResult` by FR-250's verdict map
  and coverage rule and replay its traces by FR-450, so a provider's
  `refuted` settles `refuted` only after exact replay or an accepted
  validated witness.
- For a hybrid item whose candidate is a process provider (FR-404's plugin
  replay context), `analyze` SHALL write the FR-447 process request with the
  emitted package's v2 bytes, read the provider's FR-331 result entry, and
  settle it by the same rules. A clause request (a `native-analyze/1`
  request whose items name hybrid clauses by declared name, FR-620) SHALL
  offer process-provider composition for its hybrid clauses exactly as for
  an item request: the process provider is one of the `providers` the
  command entry takes (FR-635), made by `Engine::hybrid_process`.
- A settled hybrid item SHALL be written into FR-621's outcome item: its
  `record` carries `result`, the proof `basis` or the `cause`, the
  `certification` of a proved record and `backend`; a `refuted` item carries
  its one `HybridCounterexample` as `counterexample` with `replay`; and an
  item whose provider returned a certificate carries `certificate`, with
  `rule` and `at` when the certificate was rejected (FR-621).
- For an ordinary `analyze` request whose `evidence` is absent, any
  certificate parsing or validation required to establish the provider's
  verdict still runs and retains its existing refusals and stops. FR-250's
  verdict and coverage settlement, and FR-450's static and exact replay of a
  returned trace, also remain unchanged. The response omits the portable
  `certificate` member. With request `evidence: "checked"`, the same
  settlement runs and FR-621 carries the portable certificate record.
- A hybrid item with an empty candidate set SHALL settle `unsupported`,
  `HybridProviderAbsent` (`unsupported_projection`/
  `unsupported-requested-capability`, its warning naming
  `temporal-satisfaction` and `hybrid-dynamics`), and no engine runs.
- A hybrid item routed to a candidate that no registered engine or process
  provider serves SHALL settle `unsupported`,
  `unsupported_projection`/`tool-unavailable` naming that backend.
- Every returned certificate that the verdict rests on SHALL be checked by
  FR-751 before the record is written: the certificate of a `proved` entry
  that FR-250 and FSpec FR-193 coverage settle `proved`, and the
  `validated-witness` of a trace FR-450's exact replay returns `NotExact`
  for. Any other returned certificate, on a proof settled
  `insufficient-horizon` or with a trace exact replay decides, whose replay
  is refused or whose replay stops on an owner-specific bound, deadline or
  cancellation, is recorded unchecked
  (FR-621) and changes no settlement. With evidence omitted, the portable
  certificate record is not exported, but a structural refusal or a check
  that establishes the verdict still refuses or settles exactly as above.

### Replay refusals

Every `HybridReplayRefusal` FR-450's replay functions return SHALL settle as
the row below states, on the analyze path (the FR-621 outcome item) and on
FR-098's replay path (the FSpec FR-323 `hybrid` row), and no refusal SHALL
settle by a path the table does not name. Each settlement is the one its
owning requirement already gives the same fact; the table assigns it.

| Refusal | Analyze path (FR-621 item) | Replay path (FR-098, FSpec FR-323) |
| --- | --- | --- |
| `Trace(TraceRefusal)`: the trace breaks FSpec FR-193 "Hybrid trace" | the provider's entry is refused `invalid_result`/`invalid-value` at the trace member's pointer (FR-450), and the item takes FR-290's settlement of a refused result entry | the request's counterexample is caller input (FSpec FR-364, FR-331), so the request is refused `ReplayRefusal::HybridTrace(TraceRefusal)`, `invalid_runtime_input`/`invalid-value` at the member's pointer within the request's counterexample (FR-098); no row is written |
| `UnknownModel`: the claim names no hybrid model of the package | `failed`, `runtime_invariant`/`established-invariant-broken`, invariant `hybrid-claim-model`, naming the claim and the model index: the checked package's reader admits no claim whose `over` model it lacks (FSpec FR-322), so this is an evaluator fault, not provider or caller input | the request ends as an internal failure with the same code and invariant, exit `30`; no row is written |
| `Expansion(UnreachableFunction)`, `Expansion(UnsupportedBodyForm)`: a called function is missing or its checked body holds a form outside the hybrid expression forms | `failed`, `runtime_invariant`/`established-invariant-broken`, invariant `hybrid-call-expansion`, naming the function and node: S3 refuses a hybrid expression whose call is unresolved or whose body leaves FSpec FR-193 "Continuous values and expressions" | internal failure, as for `UnknownModel` |
| `Exact(IllKindedTerm)`: a Boolean read as a number or a number as a Boolean | `failed`, `runtime_invariant`/`established-invariant-broken`, invariant `hybrid-term-kind`: S3 refuses such a term `ill_typed`/`type-mismatch` (FSpec FR-193) | internal failure, as for `UnknownModel` |
| `Exact(RecursiveCall)`: the replay would evaluate a recursive call | not a refusal: exact replay SHALL return `NotExact`, as it does for a trace that is not a point trace or that dwells in a mode without a polynomial flow, the only three static-only cases (FR-450 "Exact replay", FSpec FR-193 "Exact replay"); a `solver-inconclusive` trace stays `inconclusive`, `SolverInconclusive{trace, replay}` with `exact` `{"outcome": "not-exact"}`, a provider's `refuted` entry settles `inconclusive`, `ReplayParity(DisagreementCause::HybridTrace(NotExact{counterexample}))`, and an accepted FSpec FR-652 `validated-witness` certificate still refutes | the `hybrid` row settles `inconclusive` with the `hybrid-trace` `not-exact` disagreement |
| `ResourceExhausted { cause: SearchLimit }` | FR-450 "Settlement": stopped with the common `StopRecord` naming the search setting, bound, needed count and position; no counterexample or verdict | the `hybrid` row settles stopped with that record |

`HybridReplayRefusal::UnsupportedCounterexampleKind` SHALL NOT exist. Every
counterexample kind FSpec FR-193 admits (`formula` and the FSpec FR-364
`undefined-evaluation` envelope) SHALL be exactly replayed, as "The
in-process provider interface" reads a provider's undefined-evaluation
claim into `Refuted`; a kind outside that set is refused by the reader
before replay (FSpec FR-331's schema). A provider's claimed kind agrees with
the reproduced one when both are `formula`, or both are
`undefined-evaluation` with equal `where.position`, equal `where.locus`,
equal `cause` spelling and a provider `where.time` interval that contains
the reproduced instant (FSpec FR-364 step 6); a reproduced kind that
disagrees with the claim is `NotReproduced` at check 5, `at` the pointer of
the trace state holding the reproduced decisive instant, and settles
`inconclusive`, `ReplayParity(HybridTrace(NotReproduced{counterexample}))`
(FR-450 "Settlement"); the record's counterexample is always the one replay
reproduced.

`ExactGap::ActivationState` and `ExactGap::NondeterministicReset` SHALL NOT
exist: exact replay decides an `on each` claim under `model-time` that reads
its activation state, and a fairness constraint over a transition with a
non-deterministic reset, as FR-450 "Exact replay" states, so such a trace
reproduces, does not reproduce, or returns the common stop for its
owner-specific search bound, deadline or cancellation like any other.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-750-AC-1 | With an in-process fixture provider registered through `Engine::hybrid`, `SlowEnough` over `Braking` is dispatched once to it, and its `delta-complete` `unsat` covering horizon 10 settles `proved`, `bounded-solver`, `uncertified`, naming the fixture backend. | Test (TC-2100) |
| FR-750-AC-2 | `Engine::hybrid` with a descriptor whose `dynamics` lacks `hybrid` returns a typed error naming the backend and makes no engine. | Test (TC-2100) |
| FR-750-AC-3 | With no hybrid provider registered, the hybrid item settles `unsupported`, `HybridProviderAbsent`, `unsupported-requested-capability`, its warning naming `temporal-satisfaction` and `hybrid-dynamics`, through `analyze` and through `provider::run`. | Test (TC-2100) |
| FR-750-AC-4 | A hybrid item routed to `hybrid-fixture` while no engine serves it settles `unsupported`, `tool-unavailable`, naming `hybrid-fixture`. | Test (TC-2100) |
| FR-750-AC-5 | A process fixture provider receiving the v2 bytes of a clause request over `SlowEnough` returns a `refuted` point trace that exact replay reproduces; the item settles `refuted` with one `HybridCounterexample`; a trace that does not reproduce settles `inconclusive`, `replay-parity`. | Test (TC-2100) |
| FR-750-AC-6 | `HybridAnswer::read_entry` reads a `proved` entry whose `horizon` is `{"numerator": "10", "denominator": "1"}` into `Solved` with horizon 10; the same entry with `horizon` `"10"` or `10` refuses `invalid_result`/`wrong-value-kind` at `/basis/horizon`, and a trace interval with `lower` `"0"` refuses at that member's pointer; an item with `options` `{"step": "1/16"}` reaches the provider with that string. | Test (TC-3035) |
| FR-750-AC-7 | An in-process fixture answering `Unsupported` for the flow `v' = -a / (1 + v)` of `Moving`, and a process fixture whose entry is `unsupported` with `unsupported_construct`/`expression-form` naming the same, each settle the item `unsupported` with that diagnostic, `detail` naming `form`, `declaration`, `mode` `Moving`, `variable` `v`, the backend and `locus`, the flow's term node as an FSpec FR-331 `Locus`, with no `counterexamples` entry and no replay; an `Unsupported` naming a mode the model does not have settles `failed`, `runtime_invariant`. | Test (TC-3035) |
| FR-750-AC-8 | An in-process fixture answering `Refuted` with the FR-450-AC-2 point trace against `always [0, 12] holds(h.v > 0)` settles `refuted` with one `HybridCounterexample`; the same answer with `before` `v = 1` settles `inconclusive`, `ReplayParity(DisagreementCause::HybridTrace(NotReproduced{counterexample}))` carrying the fixture's complete counterexample, never `SolverInconclusive`; and a `Solved` `Unknown(Some(trace))` with that trace settles `SolverInconclusive{trace, replay}`. | Test (TC-3035) |
| FR-750-AC-9 | Over `Braking` against `always [0, 12] holds(1 / (h.v - 5) != 0)`, the reproduced counterexample's `to_wire(model, wire)` is `{"type": "hybrid-counterexample", "kind": {"type": "undefined-evaluation", "where": {"position": 0, "time": {"lower": {"numerator": "15", "denominator": "2"}, "upper": {"numerator": "15", "denominator": "2"}}, "locus": L}, "cause": "division-by-zero"}, "trace": ...}`, `L` the division's term node as its emitted-package node id (not its checked-graph index, which differs), and the plugin reader decodes `L` through the same `WireGraph` back to the division and reads the whole counterexample back to a `Refuted` answer that FR-450 reproduces; the same counterexample whose `locus` names a node id the wire lacks refuses `invalid_result`/`invalid-value` at `/kind/where/locus`; a reproduced instant that is irrational writes a `time` with rational ends `lower < upper` that contains it; the analyze outcome item carries that counterexample and never settles `failed` for an unspelled counterexample. | Test (TC-3035) |
| FR-750-AC-10 | The refuted hybrid item `TooSlow` carries `replay` `{"target": {"state_clause": "TooSlow"}, "reproduced": true}`; the replay request built from it resolves to the hybrid claim in the recompiled package and FR-098 writes the FSpec FR-323 `hybrid` row `reproduced-with-evaluated-witness`; the same request with a non-reproducing trace writes `inconclusive` with the `hybrid-trace` disagreement. | Test (TC-3035) |
| FR-750-AC-11 | `read_entry(entry, counterexamples, graph, claim, wire)` reads a `refuted` entry whose `counterexample` is 0 from `counterexamples[0]` against `model` into `Refuted`; `counterexample` 1 with one entry refuses `invalid_result`/`invalid-value` at `/counterexample`; a `solver-inconclusive` trace naming a mode `Halted` the model lacks refuses `invalid_result`/`invalid-value` at `/cause/trace/start/mode`; a `failed` `tool-failure` entry returns `NotRead` and the item settles `failed` by FR-290. | Test (TC-3035) |
| FR-750-AC-12 | Each `HybridReplayRefusal` settles by its row of "Replay refusals" on both paths: a provider `refuted` trace whose `loop_to` is past its last state is refused `invalid_result`/`invalid-value` at `/loop` (FR-450), and the same counterexample in a replay request is refused `ReplayRefusal::HybridTrace`, `invalid_runtime_input`/`invalid-value` at its `/loop` pointer; a claim whose model index the graph lacks, a call to a function index the package lacks and an ill-kinded term each settle `failed`, `runtime_invariant`/`established-invariant-broken` with invariants `hybrid-claim-model`, `hybrid-call-expansion` and `hybrid-term-kind`, and end a replay request with exit `30` and no row; over `Shuttle`, `hybrid Shuttle using p { initial { mode Moving when { v = 0 }; } mode Moving invariant { v >= 0 and v <= 1 } flow { v' = 1; } transition to Moving when { v = 1 } reset { v = 0 }; transition to Stopped when { v >= 0 } reset { v >= 0 }; mode Stopped invariant { v >= 1 and v <= 2 } flow { v' = 0; } }`, and its point lasso `L` from `(Moving, v = 0)` at time 0 by transition 0 (`before` `(time 1, v = 1)`) to `(Moving, v = 0)` at time 1 with `loop_to` 0: (a) a capture claim of the FSpec FR-193-AC-15 form whose obligations depend on the activation instant `τ`, `on each (q: Shuttle) when (q.v > 0) { capture v0: Rational = q.v; eventually [0, 1] holds(h.v >= v0 + 1/2) }` under `model-time`, as a provider `refuted` claim on `L`, reproduces by exact replay with kind `formula`: in each period the obligation activated at `τ` (with `v0 = τ`) holds for `τ` in `(0, 1/2]` and is false for `τ` in `(1/2, 1)`, the item settles `refuted` with one counterexample and the replay row is `reproduced-with-evaluated-witness`, while the same claim with body `eventually [0, 1] holds(h.v >= v0)`, true for every `τ`, gives `NotReproduced` at check 5 and settles `inconclusive`, `ReplayParity(HybridTrace(NotReproduced{counterexample}))`; (b) the claim `on origin { fair Moving; eventually [0, *] holds(h.v > 1) }` as a provider `refuted` claim on `L` reproduces by exact replay with kind `formula` and settles `refuted`: `Moving -> Stopped`'s enabled instants are every instant of every period (its guard always holds and its reset `v >= 0` admits a post-jump `v` in `[1, 2]` under `Stopped`'s invariant), and the whole constraint `fair Moving;` is taken every period by the self-loop, so `L` is fair; the same claim with `fair Moving::Stopped;` gives `NotReproduced` at check 5 (that transition is enabled at every instant from time 0 on and never taken, so `L` is unfair) and settles `inconclusive`, `ReplayParity(HybridTrace(NotReproduced{..}))`; and with `fair Moving::Stopped;` and the reset changed to `v <= 1/2`, which no post-jump state under `Stopped`'s invariant meets, the enabled set is empty, `L` is fair and the item settles `refuted`; FR-450-AC-8's recursive-call guard under sufficient caller search bounds gives `NotExact`: a provider `refuted` trace settles `inconclusive`, `ReplayParity(HybridTrace(NotExact{counterexample}))`, a `solver-inconclusive` trace stays `SolverInconclusive` with `exact` `not-exact`, and the replay row is `inconclusive` with the `not-exact` disagreement; FR-450-AC-7's trace under a discrete search bound of 10 produces a `search-limit` stop with setting, bound 10 and needed count and its replay row `incomplete`; no row settles `failed` for any of these except the three invariant rows. | Test (TC-3037) |
| FR-750-AC-13 | `read_entry(entry, counterexamples, graph, claim, wire)` reads FR-750-AC-7's process `expression-form` entry, whose `locus` is the division's node id in the emitted package (a different id from the division's index in the checked graph), into `Unsupported` with the flow site of `v` in `Moving` and the division's `TermLocus`, decoding the id through `wire` and mapping it to the checked graph, never `NotRead`; the same entry with `locus` carrying the division's checked-graph index where that index names another node in the emitted package resolves through `wire` to that other node, not to the division, and refuses `invalid_result`/`invalid-value` at `/diagnostic/detail/locus` because that node is no term of `v`'s rate; a node id `wire` does not hold refuses `invalid_result`/`invalid-value` at `/diagnostic/detail/locus`; the same entry with `locus` naming a guard node of `Moving`, or a node outside the model, refuses `invalid_result`/`invalid-value` at `/diagnostic/detail/locus`, and with `mode` `Halted` at `/diagnostic/detail/mode`. | Test (TC-3037) |
| FR-750-AC-14 | `to_wire(model, wire)` writes `division-by-zero`, `outside-parameter-range`, `outside-result-range` and `outside-capture-range` for the four `UndefinedCause` variants (a `drag(s: Rational[-100, 100])` call reached with `s = 120`, its result bounded by a `Rational[0, 1]` result type exceeded, and a capture `v0: Rational[0, 10]` initialized at 12), each with `where.locus` the term's emitted-package node id, and the reader decodes each `locus` through the `WireGraph` and reads each back to the same variant with the payload taken from the term `locus` names; an in-process `Unsupported` answer for FR-750-AC-7's flow writes `detail.locus` as the division's emitted node id, which `read_entry` reads back to the same `ExpressionSite` and `TermLocus`; a `cause` `undefined` refuses `invalid_result`/`invalid-value` at `/kind/cause`. A provider's `undefined-evaluation` claim at the reproduced position, locus and cause whose `time` contains the reproduced irrational instant settles `refuted`, and the same claim with another `cause` or a `time` that excludes the instant settles `inconclusive`, `ReplayParity(HybridTrace(NotReproduced{..}))`. | Test (TC-3037) |
| FR-750-AC-15 | Over FSpec FR-652-AC-3's `Grow`, the replay request of its hybrid claim `Below`, carrying the point trace from `v = 1` as its `HybridCounterexample` and FR-652-AC-3's nine-step `validated-witness` at `/replay/certificate`, makes FR-098 write the FSpec FR-323 `hybrid` row `reproduced-with-validated-witness`, category `success`, with `replay` (static only, exact `not-exact`) and the request's counterexample; with the witness cut after its step at `[28, 32]`, or with no `certificate`, the row is `inconclusive` with the `hybrid-trace` `not-exact` disagreement; the witness on a `function` request refuses `invalid_runtime_input`/`unknown-member` at `/replay/certificate`. | Test (TC-3035) |
| FR-750-AC-16 | Exact replay settles before any witness: the FSpec FR-323 replay request of FSpec FR-193-AC-17's `Braking` point trace, which exact replay reproduces, carrying at `/replay/certificate` a structurally valid `validated-witness` whose `dwells/0/0` `box` misses the trace's start, writes the `hybrid` row `reproduced-with-evaluated-witness`, and the same request with `before` `v = 1` writes `inconclusive` with the `hybrid-trace` `not-reproduced` disagreement, the witness consulted by neither; FR-750-AC-15's request with the witness's `dwells/0/0/step` written `"4"` refuses `invalid_runtime_input`/`wrong-value-kind` at `/replay/certificate/dwells/0/0/step`, and with a second dwell for the one-state trace refuses `invalid_runtime_input`/`invalid-value` at `/replay/certificate/dwells`, never `failed` `internal_fault`; FR-750-AC-15's accepted request under a search bound that stops the witness check writes the `incomplete` row with the search-limit stop. On the analyze path with `evidence: "checked"`, a `bounded-solver` proof settled `insufficient-horizon` that carries a `flowpipe` records the certificate unchecked, with `form` and no `accepted`, and the item's `certification` is not `certified`; with evidence omitted, the item omits its portable certificate record. | Test (TC-3035) |
| FR-750-AC-17 | A consumer can import `HybridProcessExchange` and `HybridExchangeError` from `fsl_analyze::analyze` and implement the exact signature in "Process exchange stops", returning each of `ToolFailure(ToolFailure)`, `TimedOut` and `Cancelled { source: CancelCause }` without changing the request or cancellation argument lifetimes. | Inspection |
| FR-750-AC-18 | With two process hybrid backends A and B registered and one item explicitly routed to each, A's exchange returns `Err(TimedOut)` while the shared caller `Cancel` remains live. A settles `incomplete` with cause `timed-out` and backend A; B is called and its valid horizon-covering proof settles by the existing dispatch rules. The handle remains live after both records are written. | Test |
| FR-750-AC-19 | A process exchange that observes cancellation of its supplied handle and returns `Err(Cancelled { source })` gives an `incomplete`, `cancelled` item carrying exactly that source, for both `Requested` and `Deadline`. Neither becomes `timed-out` or `tool-failure`; caller-deadline cancellation is distinct from AC-18's provider deadline. | Test |
| FR-750-AC-20 | An exchange that observes `Requested` cancellation while its item is open, then returns `Err(TimedOut)` or valid proof bytes, gives `incomplete`, `cancelled` with source `requested` in both cases. Cancelling the handle after a completed item's record has been returned does not change that record. | Test |
| FR-750-AC-21 | With a live caller handle, `Err(ToolFailure(Crash))` settles `failed` with `tool-failure` defect `crash`; `Err(ToolFailure(FrameLength { limit: 1048576, value: 1048577 }))` preserves that defect and both byte counts. Neither is converted to an incomplete stop. | Test |
| FR-750-AC-22 | With a live caller handle, `Ok(bytes)` containing a valid FR-331 hybrid proof or a genuine provider `incomplete`/`timed-out` entry settles by the existing readers and dispatch. `Ok(bytes)` containing non-JSON bytes still settles `failed`, `tool-failure` defect `malformed-frame`; a structurally admitted hybrid entry with a malformed `horizon` retains AC-6's typed entry refusal rather than becoming a host stop. | Test |
| FR-750-AC-23 | A fixture process that supplies a valid proof, refuting trace or certificate only after the host has determined a deadline or cancellation stop never contributes that response to settlement. The affected item has exactly one `incomplete` record with its stop cause and no counterexample, replay, witness or certificate from that exchange. | Test |
| FR-750-AC-24 | A host fixture whose process stays open past the provider deadline returns `TimedOut` after ending and reaping it. On caller cancellation, both a process that acknowledges cancel and one that ignores it produce `Cancelled` with the actual source; the latter is ended and reaped when the configured grace period expires. No host stop requires a manufactured FR-331 result frame. | Test |
| FR-750-AC-25 | An independently reproduced division-by-zero in a duplicate hybrid jump guard settles `refuted`. The item retains the emitted node id and `occurrence: "ambiguous"`, omits `region` when the two candidate regions differ, and includes the common admitted region when the candidates share it. Submitting the published counterexample to the provider result reader refuses at `/kind/where/locus`. | Test |

| FR-750-AC-26 | For an ordinary hybrid analyze request with `evidence` omitted, a valid provider proof with an accepted `inductive-enclosure` certificate settles `proved`, `uncertified`, with no exported certificate; a mutated enclosure still settles `inconclusive`, `certificate-rejected` with its first rule and pointer, also with no exported certificate. With `evidence: "checked"`, the valid enclosure settles `proved`, `certified`, with an accepted certificate, and the mutated enclosure settles `inconclusive`, `certificate-rejected` with the same first rule and pointer and an exported rejection record. The outcome has `checking: "not-checked"` or `checking: "checked"` respectively, while FR-250's proof and coverage settlement remains active in both modes. | Test |

## Dependencies

- FR-447 (request writing), FR-250 (verdict map, budgets), FR-450 (replay),
  FR-404 (process provider context), FR-751 (certificates).
- FR-621 (the outcome item and its replay target) and FR-098 (the replay
  executor).
- FSpec FR-193, FR-323, FR-331 and FR-364.
- [FR-276](FR-276-cancel-a-lifecycle-operation.md) (caller cancellation and
  completion precedence); [FSpec FR-462](ix://agent-ix/filament-specification/FR-462)
  (provider deadlines, cancellation grace, cleanup and genuine tool failures).
