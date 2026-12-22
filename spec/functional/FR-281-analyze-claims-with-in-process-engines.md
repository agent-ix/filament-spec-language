---
id: FR-281
title: "Analyze claims over every behaviour with FSL's in-process engines"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-275
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-282
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-255
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-507
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-300"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-968
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-740
    type: depends_on
---
# FR-281: Analyze claims over every behaviour with FSL's in-process engines

## Description

`analyze` decides claims over every behaviour of a model with FSL's
in-process engines (ADR-029 OP-2). The engines are the ones in FSL layer A,
crate `fsl-analyze`: ADR-018's EN-1 model checker, ADR-024's EN-4
statistical engine, ADR-028's EN-5 exact probabilistic engine and ADR-026's
zone search, and each engine later added to layer A. Those records own each
engine's semantics; this requirement owns the operation that runs them and
settles their results.

A `proved` result is `certified` once the engine's certificate
checker in the qualified core accepts its certificate (FR-282). A proof from
a native engine with no core checker is `proved`, labelled `uncertified` (FR-290). A counterexample counts only
after S6a replay reproduces it.

An `analyze` item is a proof item. An evaluation of the claim that is
undefined at some state or step, in any engine, settles the item `refuted`
with cause `UndefinedEvaluation{where, cause}`: the claim did not hold there.
The item's category is violation, it exits 10 (FR-285), and it never carries
the `undefined` label (FR-286).

### Negotiated items

`analyze` does not negotiate and never chooses among engines. Negotiation is
not an FSL stage: CG's `negotiate_*` is the single negotiation point (FSpec
AD-016, FR-057), it settles each item from its `candidates` and extent under
FSpec FR-290's candidate table, it never selects among several candidates,
and FSL depends on no CG crate (FR-280). So the caller negotiates, as it does
for `prove`: it builds a registry from the manifests of the engines it
passes (FR-288), computes each item's `candidates` by FR-075, settles each
item with `negotiate_*`, and hands `analyze` each item with its settlement.
Routing then follows FR-057: an item settled `supported` runs on its one
candidate.

When negotiation performs bounded work and returns a typed `Stop`, `analyze`
returns `AnalyzeDocumentError::Stopped` with that same stop and the record
derived from the request's owner. The caller's bounds, storage ledger and
cancellation source therefore govern negotiation and settlement together.

- An item settled `Supported(candidate)` runs on the engine in `engines`
  whose `BackendId` is that candidate, and on no other engine.
- An authored temporal clause is a request member of its own: it carries the
  clause's occurrence key, the bytes of the source unit the package was
  checked from, and the run's budgets, and `analyze` builds its EN-1 item over
  the request's own package and binding. EN-1 is the only backend that runs
  it; an authored clause settled `Supported` on any other backend settles
  `unsupported` with `unsupported_projection`/
  `unsupported-requested-capability`, and a clause the package does not hold
  settles `invalid-request` with `invalid_capability`/`inapplicable-kind`.
- An item settled `requires-bound`, `unsupported` or `invalid-request` runs
  on no engine. Its terminal record is settled by that disposition (FSpec
  FR-331 `settled_by` `disposition`) and keeps the disposition's FR-272
  diagnostic. An item with more than one candidate and no named backend
  therefore reaches `analyze` settled `invalid-request` with
  `invalid_capability`/`ambiguous-backend`, and an item no engine advertises
  settled `unsupported` with `unsupported_projection`/
  `unsupported-requested-capability` naming its kind, exactly as through
  `prove`. That record carries the diagnostic as its
  `diagnostic` member (FR-286 items, FSpec FR-331) and no `cause`: FSpec
  FR-331 gives an `unsupported` record exactly one of `cause` and
  `diagnostic`, and its closed `unsupported` causes hold no claim-kind
  cause, so there is no `unsupported-claim-kind` cause and no `backend-absent`
  cause. The claim kind travels in the diagnostic's FR-272 payload (the
  item's FR-290 kind, and its `requirements` when it carries them).
- `analyze` reads no manifest to route an item: it computes no candidate set,
  and the only dispositions it settles are FR-507's `inapplicable-kind` and
  the `unknown-backend` and `inconsistent-candidates` checks below. An
  item's engine is its `Supported` candidate
  and no other, so an item two engines could decide reaches `analyze` only as
  the `invalid-request`/`ambiguous-backend` disposition above.
- A `Supported` candidate that `engines` does not hold settles the item
  `invalid-request` with `invalid_capability`/`unknown-backend` naming it,
  FR-290's first row, and no engine runs.
- A `Supported` candidate that `engines` holds, but whose manifest does not
  advertise the item's (kind, mode) pair, is a disposition negotiation could
  not have given (FSpec FR-290's candidate table admits only an advertising
  backend). It settles the item `invalid-request` with
  `invalid_capability`/`inconsistent-candidates` naming the candidate and the
  item's kind and mode, and no engine runs.

`analyze` judges each item in this order, and the first rule that applies
settles it:

1. FR-507's declaration-family check. An item whose kind does not apply to
   its claim's declaration family settles `invalid-request` with
   `invalid_capability`/`inapplicable-kind`, whatever disposition it was
   handed: `Supported` on any candidate (held or not, advertising its
   (kind, mode) or not), `RequiresBound`, `Unsupported`, or `InvalidRequest`
   with any other cause, `ambiguous-backend` included. This is FSpec FR-290's
   order, in which the check precedes every candidate-table cause, so the
   record equals the one a conforming `negotiate_*` gives.
2. A handed `RequiresBound`, `Unsupported` or `InvalidRequest`: a record
   settled by that disposition with its diagnostic.
3. `Supported(candidate)` with no engine in `engines` under that `BackendId`:
   `unknown-backend`.
4. `Supported(candidate)` on an engine that does not advertise the item's
   (kind, mode): `inconsistent-candidates`.
5. Otherwise the item runs on its candidate.

`Engines` is the set of in-process engines `analyze` and the provider entry
(FR-280) may run, each by its `BackendId` with its FR-331 manifest.
`Engines::fsl()` holds every layer-A engine, EN-5 among them, each under its
own `BackendId` (EN-1 `en-1`, EN-4 `en-4`, EN-5 `en-5`; FR-280). `Engines::with` adds an implementation of `fsl_analyze::Engine`,
the trait every layer-A engine implements: its manifest, and its run over one
item, which returns the engine's own result (a proof with its certificate or
none, a counterexample, an undefined evaluation, a budget stop, or the
engine's refusal) for `analyze` to settle. `Engines` holds at most one engine
per `BackendId`, so a candidate names at most one engine: `Engines::with`
given an engine whose manifest's `BackendId` the set already holds returns
`Err(DuplicateEngine)`, `invalid_capability`/`duplicate-backend` naming that
`BackendId` (the cause FSpec FR-290 gives a registry holding one backend
twice), and the set it was called on is unchanged. Tests use
it to run test engines. SMT, Kani and plugin providers are not `Engine`s:
they reach a claim through the driver's `prove`, never through `analyze`
(ADR-029 OP-2).

### Byte provision

Replay (FR-098) and the certificate checkers (FR-282) recompile the package
from bytes, so an item that reaches either needs the bytes the
`CheckedPackage` was checked from. A `CheckedPackage` names each source by its
FR-001 labels (authority and identity) and holds no bytes, so the caller
supplies them as the request's `provision`: for every source the package
names, and every source of its resolved dependencies, the bytes under those
labels, and nothing else. The caller that ran `check` read those bytes and
passes the same ones; `analyze` reads no file (FR-276). The subject's
domain-package and snapshot documents are the binding's `packages` and
`snapshots`, which `analyze` adds to each replay request's byte provision.

`analyze` builds every replay request and certificate-check request for an
item itself, from the checked package, the binding, the provision, the
item's `claim` and the request's limits; no caller builds a
`ReplayRequestWire` for an item. The request has the members of ADR-013 O-26:

- `package`: the FR-264 emission of the checked package with the item's
  temporal clock selections, read as FR-098's package reference;
- `byte_provision`: the provision's entry for each source label the package
  reference names, and the binding's documents;
- `replay_target`, `obligation_identity`, `backend`, `source` and
  `occurrence_key`: for an authored clause, FR-128's fixed members (the
  `state_clause` target naming the clause by its declared name, the clause
  node's obligation identity with no model identity and ordinal 0, the
  engine's `BackendId`, and the witness transcript
  `<<<assertion|model_check|clause|>>>`); for every other item kind, the
  members its replay requirement gives (FR-098 for a function or application
  claim, FR-193 for a sampled witness, FR-202 for an EN-5 witness);
- `state_environment` empty, `evaluation_bounds` the request's caller bounds,
  and no stage limits.

After the binding is admitted and before any item runs, `analyze` checks that
the provision holds an entry for every source label the package names. A
missing entry fails the whole request with
`StageFailure::Refused(AnalyzeRefusal::Provision)` naming the label, as FR-098
refuses it (`missing_import`/`missing-selection`), and no record. A source
label carries no digest, so bytes that are not the ones the package was
checked from are not detected at construction: the recompilation they give
may differ, a counterexample may then fail to replay, and the item settles
`inconclusive` with cause `replay_parity` or `replay_refused` (below), never
`refuted` on a replay that did not reproduce it.

The provision check applies to every request, whether or not the package
emits. A package that S4 refuses to emit has no package reference, so
an item over it takes the in-process subject instead of the wire: EN-4's
sampled witness replays over the checked subject (FR-193), and EN-5's
certificate is checked over it (FR-201 "Checking"). The provision is still the
bytes the package was checked from, which a separate frontend re-checks to
run the same certificate check (FR-282).

### Engine ownership of the state-budget cell

An engine's own state bound settles its own items. EN-1's `max_states`
(FR-126) and EN-5's `exact_prob.max_states` (FR-203) each settle an item
`incomplete` with FR-286's common `StopRecord`, naming the engine-owned
cause, setting, bound and next required state count. FR-564 says which of
these the lifecycle matrix uses.

### External provider arm

`analyze` also runs a registered external provider: a decision procedure
outside FSL, such as an SMT solver, that decides a `value-validity` item over
unbounded mathematical `Integer` operands, which no in-process engine decides
(FR-495), or an item of any other kind it advertises (FR-968). The provider is
an FSL-owned interface. It receives each item's claim target and reports one
of three verdicts, `proved`, `refuted` with a counterexample (an assignment of
the claim's parameters for a `value-validity` item, a `contract-counterexample`
for an `operation-contract` item, FR-968 "Verdicts"), or `unknown`; its types are FSL's own, so FSL
depends on no CG crate for it (FR-280).

- An engine is built from a provider only with a descriptor that advertises
  at least one (kind, mode) pair, and, when it advertises `value-validity`,
  advertises it in the `unbounded` mode (FR-968): the value-validity arm
  exists for unbounded operands no in-process engine decides, and a provider
  for another kind, such as `operation-contract`, registers for the kinds it
  advertises. A descriptor that breaks either rule is refused, naming its
  `BackendId`, and no engine is made. The provider is
  registered beside the in-process engines under its own `BackendId`; it never
  replaces one, and `Engines::with` keeps FR-281's one-engine-per-`BackendId`
  rule for it.
- A provider item runs on its provider only when it reaches `analyze` settled
  `Supported` on that provider's `BackendId`. Registering a provider does not
  change an item whose (kind, mode) the provider does not advertise: such an
  item settled for a bounded engine runs on that engine and no other, and a
  bounded engine's item whose operands are unbounded settles as it would with
  no provider registered. An item the provider also matches has the provider
  among its candidates, and its candidate set is settled as FR-962 states (an
  unnamed item whose matching set no tie rule decides settles
  `ambiguous-backend`; naming a backend selects it).
- The verdict is the provider's; FSL adds no verdict route of its own. A
  `proved` verdict settles the item `proved`, proof basis `inductive` at depth
  0, naming the provider, with certification `uncertified` for a provider
  registered as first-party (descriptor party `FirstParty`) and `trusted` for a
  plugin's (party `ThirdParty`), as FSpec FR-331 and FR-354 give each; no core
  checker covers either proof. An `unknown` verdict settles the item
  `inconclusive` with cause `solver-inconclusive`. A `refuted` verdict is a candidate
  violation, not a result. For a `value-validity` item, FSL replays the
  counterexample through the native evaluator at the assignment's own integers, never narrowed to any `Int[..]`
  (the replay of "A counterexample counts only after S6a replay reproduces
  it"). The item settles `refuted` with the counterexample as its `ItemCounterexample` only when
  the replay reproduces the violation; a counterexample that is not an
  assignment of the claim's parameters, or that the replay does not reproduce,
  settles the item `inconclusive` with cause `replay_parity`, and a
  counterexample that exhausts the case budget in replay settles `incomplete`
  with the case-budget limit cause. A `refuted` verdict on an item of any other kind replays and settles by
  FR-968 "Verdicts": a `contract-counterexample` on an `operation-contract`
  item settles `refuted` when FSpec FR-485 "Replay" reproduces it, and the
  assignment rule above does not apply to it. Cancellation ends a provider item as it
  ends any engine's: a cancelled run settles the item `incomplete` with the
  cancellation cause, and a cancellation that fires during the provider's
  check or the replay stops the replay the same way. A provider that panics is
  a caller defect, handled as a panic in any other engine is: `analyze` does
  not catch it.

If a provider verdict carries FR-290's typed unusable-counterexample reason,
`analyze` SHALL settle the item `inconclusive` with cause `replay-parity`
without attempting replay, and SHALL attach that reason as one item
diagnostic. It SHALL write no counterexample or replay result for the item.
This diagnostic explains why no assignment could be formed; it does not
change the terminal record's verdict or cause.

### Engine refusals

An engine's settlement map (FR-127 for EN-1, FR-192 for EN-4, FR-203 for
EN-5) gives some engine refusals no terminal record and leaves them to the
caller. `analyze` is that caller, and it returns exactly one record per item,
so it SHALL settle each such refusal of a `Supported` item by this table,
with the record naming the engine:

| Engine refusal | Record |
| --- | --- |
| `Admission(failure)` (FR-126 `ModelCheckRefusal`, FR-192, FR-203) | `declined`, cause `invalid-input` for a refused admission and `incomplete-input` for an incomplete one, with the failure's FR-272 diagnostic, as FR-280's provider entry settles a refused binding |
| `RequiresBound` (FR-126 `ModelCheckRefusal::RequiresBound`, FR-192, FR-203 `NotSimulated(RequiresBound)`) | `unsupported` with the diagnostic `unsupported_projection`/`unbounded-extent`, whose payload is FSpec FR-272's for that cause: the item's FR-290 kind, the candidate (the engine's `BackendId`) and the modes its manifest advertises for that kind (FSpec FR-272-AC-9). FR-272 closes that payload, so the unbounded root FR-101's `RequiresBound` names is not written in the record |
| EN-4 `Symmetry` (a malformed symmetry declaration, FR-151) | `declined`, cause `invalid-input`, diagnostic `invalid_runtime_input`/`invalid-value` |
| EN-4 `NotStatistical` | `invalid-request` with `invalid_capability`/`not-statistical`, settled by that disposition and carrying no result (FSpec FR-331) |
| Any other engine refusal with no settlement-map row, whose FR-272 diagnostic code is `unsupported_construct` or `unsupported_projection` | `unsupported` with that diagnostic |
| Any other engine refusal with no settlement-map row | `failed` with its FR-272 diagnostic |

An engine refusal never settles `proved`, `refuted` or `measured`, and no item
is left without a record.

## Inputs

```rust
pub fn analyze(
    package: &CheckedPackage,
    request: &AnalyzeRequest,
    engines: &Engines,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
) -> Result<Staged<AnalyzeOutcome>, StageFailure<AnalyzeRefusal>>;

pub struct AnalyzeRequest {
    pub binding: SubjectBinding,
    pub provision: SourceProvision,
    pub items: Vec<NegotiatedItem>,
    pub certification: CertificationPolicy, // FR-1052; default `AdmitAny`
}

pub struct ClaimItem {
    pub request_index: RequestIndex,
    pub claim: OccurrenceKey,              // {node, occurrence}
    pub kind: Capability,
    pub extent: Extent,                    // bounded{bounds} or unbounded{..}
    pub backend: Option<BackendId>,
    pub candidates: Vec<Candidate>,
    pub options: ItemOptions,
    pub form: Option<ItemForm>,            // none for value-validity and operation-contract items
}

pub enum ItemForm {
    Temporal(TemporalItem),
    Probabilistic(ProbabilisticItem),
    Hybrid(HybridItem),
}

pub struct TemporalItem {
    pub proof_bounds: Vec<ProofBound>,     // FR-331 `subject.proof_bounds`, independent of `extent`
    pub item_kind: ItemKind,               // formula, deadlock-freedom, time-lock-freedom, race-freedom, refinement
    pub abstract_subject: Option<AbstractSubject>,  // a refinement item's
    pub fairness: Vec<FairnessConstraint>, // the resolved set
    pub stutter_closure: Option<StutterClosure>,
    pub max_depth: Option<u64>,
    pub limits: ModelCheckLimits,          // FR-126: max_states, max_transitions, max_automaton_states, max_candidates
    pub smt_encoding: Option<SmtEncodingLimits>,
    pub reductions: Reductions,            // FR-159
}

pub struct ProbabilisticItem {
    pub evidence: EvidenceKind,            // statistical or exact
    pub limits: ProbabilisticLimits,       // statistical: StatisticalLimits (FR-189); exact: ExactProbLimits (FR-203)
    pub method: Option<StatisticalMethod>, // statistical evidence: method, seed, sampler, max_witnesses,
    pub seed: Option<u64>,                 // symmetry and timed_sampling follow, as EN-4's request (FR-189)
    pub sampler: Option<DefinitionRef>,
    pub max_witnesses: Option<u32>,
    pub symmetry: Vec<SymmetryDeclaration>,
    pub timed_sampling: Option<TimedSampling>,
    pub required: bool,                    // FR-507-AC-5
}

pub struct NegotiatedItem {
    pub item: ClaimItem,
    pub disposition: Disposition,
    pub diagnostic: Option<DispositionDiagnostic>,
}

pub struct AnalyzeLimits {
    pub evaluation: EvaluationBounds,
    pub observation: ObservationLimits,
    pub normalization: ModelNormalizationLimits,
    pub expansion: fsl_eval::simulation::model::ExpansionLimits,
    pub simulation: SimulationLimits,
    pub position_limit: u64,
    pub deadline: DeadlineSupply,
    pub emit: fsl_package::EmitLimits,
    pub read: fsl_package::V2ReadLimits, // `i2.*`; `emit` carries the same value to the clause-root read-back
    pub replay: fsl_replay::ReplayLimits,
    pub engines: EngineBounds,
}

pub struct EvaluationBounds {
    pub value: ValueSizeLimits,
    pub search: SearchLimits,   // caller-owned discrete search bounds
    pub live_occurrences: u64,  // `evaluation.live_occurrences`
    pub storage: EvaluationStorageLimits,
}

pub struct ValueSizeLimits {
    pub integer_bits: u64,
    pub decimal_digits: u64,
    pub scale_expansion: u64,
    pub text_input_bytes: u64,
    pub text_scalars: u64,
    pub normalized_scalars: u64,
    pub unit_edges: u64,
    pub value_occurrences: u64,
}

pub struct SimulationLimits {
    pub max_states: u64,       // `explore.states`, default 10000000
    pub max_transitions: u64,  // `explore.transitions`, default 100000000
    pub max_steps: u64,        // `simulation.max_steps`, default 16777216
}

pub struct EngineBounds { /* bounds explicitly named by the caller */ }

pub enum DeadlineSupply {
    Unbounded,
    Milliseconds(u64),
}
```

- `&CheckedPackage`.
- `SubjectBinding`: the subject the claims are decided over, FR-120's
  `ModelSimulationRequest` members other than the package: `packages`
  (FR-056's domain package input), `snapshots` (the FR-106 snapshot
  provision), `initial: Vec<DocumentRef>` and `universes:
  Vec<PopulationUniverse>`. `analyze` admits it as `ModelSystem::new`
  admits a request (FR-120) before any item runs.
- `SourceProvision`: "Byte provision" above.
- `ClaimItem`: one requested item, the typed value of an FSpec FR-331
  request item in its in-process form ("Items"): `request_index` (values
  `0..n` in `items` order), `claim`, `kind`, `extent`, the named `backend`
  when the caller names one, `candidates`, `options`, and `form`, the kind's
  own member when it has one: `temporal` (a `temporal-satisfaction` item),
  `probabilistic` (a `probabilistic-satisfaction` item) or `hybrid` (a
  hybrid-dynamics item, FR-193), as FSpec FR-331 names them, each with its
  settings and limits. A `value-validity` or `operation-contract` item has no
  `form` and carries its kind's own `check` settings (FSpec FR-483) in
  `options`. A `ClaimItem` is built by a constructor that takes the
  `CheckedPackage`, so it holds no unresolved claim:
  - `claim` is the item's occurrence key `{node, occurrence}` (FSpec FR-331
    `claim`). A `formula` temporal item's `node` is the checked clause node
    (`temporal` or `state_clause`) and its `occurrence` that node's `claim`
    occurrence; a derived or refinement item names its anchor node and that
    node's occurrence (FSpec FR-368); a probabilistic item's key is its
    checked claim's occurrence (FR-498). The constructor resolves the key
    against the package's checked nodes of the item's kind and refuses with a
    typed `ClaimRefusal::UnknownClaim` when none matches, so `analyze` never
    settles an unresolved claim.
  - `extent` is the item's classification as FSpec FR-331 gives it: a
    probabilistic claim and an infinite-trace temporal clause classify
    `unbounded`, and `bounds` belong to a `bounded` extent only. A temporal
    item's integer-range and cardinality `ProofBound`s are
    `temporal.proof_bounds`, which FSpec FR-331 keeps independent of `extent`;
    they become the `proof_bounds` of the engine's subject (FR-120
    `ModelSubject`), which the engine's admission reads. A root domain that no
    proof bound covers and that is unbounded refuses the engine's run
    `RequiresBound`, which settles by "Engine refusals".
  - An item reaches `Supported(en-1)` or `Supported(en-5)` by negotiation
    because those engines advertise `unbounded` for their kinds (FR-280): FSpec
    FR-290-AC-6 settles an unbounded extent `supported` only on a candidate
    that advertises `unbounded`. On a candidate that advertises only
    `bounded`, an unbounded extent settles `requires-bound` (a finite bound is
    available) or `unsupported` with `unbounded-extent` (none is), and the
    item reaches `analyze` with that disposition.
  - `temporal.limits` and `temporal.max_depth` are EN-1's `ModelCheckLimits`
    and search horizon (FR-126), each with its published default when the
    request sets none; `probabilistic.limits` are EN-4's (FR-189) or EN-5's
    (FR-203) by `evidence`.
- `NegotiatedItem`: a `ClaimItem` with the settlement `negotiate_*` gave it:
  `disposition`, FR-057's `fsl_route::RouteDisposition` (`Supported(candidate)`,
  `RequiresBound`, `Unsupported` or `InvalidRequest`), and `diagnostic`, the
  FR-272 code, cause and payload of an `unsupported` or `invalid-request`
  disposition (FSpec FR-331), present exactly for those two.
- `Engines`: the engines "Negotiated items" describes.
- `AnalyzeLimits`: the caller-owned evaluation bounds, observation and model-normalization
  limits under which the binding is admitted (FR-277), expansion limits
  `expansion`, simulation limits `simulation`, request deadline `deadline`,
  package emission limits `emit`, replay reader limits `replay`, and
  explicitly named engine bounds `engines`. `position_limit` is the separate
  bound on model-domain positions used by model-based testing, default 10000;
  it is not the trace-step limit `simulation.max_steps` and has no
  FR-255 caller-limit setting. `expansion.max_candidates`
  defaults to 200000 in `AnalyzeLimits::published`; a caller may
  replace it through FR-255's `expansion.max_candidates` setting.
  `DeadlineSupply` has no `Default`, so `AnalyzeLimits` has none and the
  caller supplies `deadline` explicitly, as FR-277 has callers supply
  `evaluation` and `supplied`: `Milliseconds(n)`, the FSpec FR-331
  `deadline_ms` of the request, or `Unbounded` only for an explicitly trusted
  local run. An omitted wire deadline is supplied as FR-255's finite default
  (`TBD(measurement)`); a requested finite deadline can only shorten that
  inherited default. External replay and independent checking always use a
  finite deadline and cannot select `Unbounded`. `analyze` reads no clock and
  never measures the deadline (FR-276). The frontend that owns the timer
  arms it at intake from the effective deadline, carries it through
  evaluation and publication, and, when it expires, cancels the request's
  `Cancel` handle with `CancelCause::Deadline`; `analyze` sees the expiry only
  through that handle. `analyze` passes `deadline` to no engine:
  it is part of the request so that the request states its deadline and the
  timer is armed from that one value.
- `SimulationLimits`: the exploration limits `explore.states` and
  `explore.transitions` (FR-255) and the trace-step limit
  `simulation.max_steps`, each with the published default shown, so a
  caller that sets none gets the defaults a `simulation` item uses. They
  bound state exploration and generated trace length for a `model_based_test`
  plan step (FR-752 "Entry"); they do not set the separate `position_limit`
  used to bound model-domain positions. An `analyze` item that carries its own
  `simulation` member (FR-634) keeps its own settings.
- A plan `model_based_test` step receives `AnalyzeLimits.expansion` for each
  expansion, `AnalyzeLimits.simulation` for exploration and the trace-step
  ceiling, and `AnalyzeLimits.position_limit` for model-domain positions.
- `&Cancel`.

## Outputs

```rust
pub struct AnalyzeOutcome {
    pub records: Vec<TerminalRecord>,
    pub counterexamples: Vec<ItemCounterexample>,
}

pub struct ItemCounterexample {
    pub request_index: RequestIndex,
    pub backend: BackendId,
    pub counterexample: Counterexample,
}

pub enum Counterexample {                 // FSpec FR-331 `counterexamples`
    Temporal(TemporalCounterexample),     // FR-364: kinds formula, deadlock, undefined-evaluation, race,
                                          // time-lock (with final_delay), refinement_failure
    Probabilistic(ProbabilisticCounterexample), // FR-413, FR-202
    Hybrid(HybridCounterexample),         // FR-193
    Hyper(HyperCounterexample),           // FR-400
    Graph(GraphEvidence),                 // FR-393
    Assignments(Assignments),             // FR-181 canonical assignments
    Contract(ContractCounterexample),     // FR-485
}

pub enum AnalyzeRefusal {
    Binding(AdmissionFailure),
    Provision(ProvisionRefusal),
}
```

`Staged<AnalyzeOutcome>`: exactly one terminal record per requested item,
in `request_index` order, and exactly one `ItemCounterexample` for each
`refuted` record (the FSpec FR-331 `counterexamples` entry `{request_index,
backend, counterexample}`: the counterexample a replay reproduced, never the
engine's unreplayed candidate). A `refuted` record holds no counterexample
itself and every counterexample lives in that list. Each record has the FR-331 result vocabulary, its O-16
category, its typed cause, its basis and its certificate where it has one. A record of an item an engine ran
names that engine's `BackendId` and is settled by its result; a record of an
item settled `requires-bound`, `unsupported` or `invalid-request`, or refused
`inapplicable-kind` by FR-507, is settled by that disposition, names no engine
and carries its diagnostic. An undefined
claim evaluation gives a `refuted` record, category violation, with cause
`UndefinedEvaluation{where, cause}` and the point where the evaluation was
undefined as its `ItemCounterexample`. A binding that FR-120 admission does not admit
fails the whole request with `StageFailure::Refused(AnalyzeRefusal::Binding)`
holding the `AdmissionFailure`, and no record; a provision that lacks a source
the package names fails it with `StageFailure::Refused(AnalyzeRefusal::Provision)`
holding the `ProvisionRefusal` that names the label, and no record.

## Behavior

- The `analyze` operation shall return exactly one terminal record for each
  requested item.
- When an item's disposition is `Supported(candidate)` and `engines` holds
  that candidate, the `analyze` operation shall run the item on that engine
  only.
- If an item's kind does not apply to its claim's declaration family
  (FR-507), then `analyze` shall settle the item, without running any engine
  for it, `invalid-request` with `invalid_capability`/`inapplicable-kind`,
  whatever disposition the item was handed, before any other rule below.
- If an item's kind applies to its claim's family and its disposition is
  `RequiresBound`, `Unsupported` or `InvalidRequest`, then `analyze` shall
  return, without running any engine for it, a record settled by that
  disposition with its diagnostic.
- If an item's kind applies to its claim's family, its disposition is
  `Supported(candidate)` and `engines` holds no
  engine with that `BackendId`, then `analyze` shall settle the item, without
  running any engine for it, `invalid-request` with
  `invalid_capability`/`unknown-backend` naming the candidate.
- The `analyze` operation shall run an item only on the candidate its
  disposition names, and never choose among engines.
- If an item's kind applies to its claim's family, its disposition is
  `Supported(candidate)` and the engine `engines`
  holds for that candidate does not advertise the item's (kind, mode), then
  `analyze` shall settle the item, without running any engine for it,
  `invalid-request` with `invalid_capability`/`inconsistent-candidates`.
- If `Engines::with` is given an engine whose `BackendId` the set holds, then
  it shall return `invalid_capability`/`duplicate-backend` naming that
  `BackendId` and leave the set unchanged.
- When an engine refuses an item and its settlement map gives the refusal no
  terminal record, `analyze` shall settle the item by "Engine refusals".
- If FR-120 admission does not admit the subject binding, then `analyze` shall
  return `StageFailure::Refused(AnalyzeRefusal::Binding)` with the
  admission failure, before any item runs.
- If the request's `provision` holds no entry for a source label the package
  names, then `analyze` shall return
  `StageFailure::Refused(AnalyzeRefusal::Provision)` naming the label, after
  binding admission and before any item runs.
- The `analyze` operation shall build each replay request and certificate
  check request for an item from the checked package, the binding, the
  provision, the item's `claim` and the request's limits.
- When an engine reports a counterexample and the replay reproduces it,
  `analyze` shall settle the item `refuted` and return the counterexample as
  that item's one `ItemCounterexample`, naming the item's engine.
- When an engine reports a proof with a certificate, `analyze` shall run the
  engine's certificate checker (FR-282) and settle the item `proved`, with
  the certification `certified`, only if the checker accepts the
  certificate.
- If the certificate checker rejects the certificate, then `analyze` shall
  settle the item `inconclusive` with cause `CertificateRejected` and the
  checker's typed rejection.
- If an engine reports a proof and the qualified core holds no certificate
  checker for that engine, then `analyze` shall settle the item `proved`,
  category success, with the certification `uncertified` naming the engine.
- When an engine reports a counterexample, `analyze` shall replay it through
  layer-6 `replay` (FR-098) and settle the item `refuted` only if the replay
  reproduces it.
- If the replay does not reproduce the counterexample, then `analyze` shall
  settle the item `inconclusive` with cause `replay_parity`; if the replay
  refuses, with cause `replay_refused` and the refusal's catalog code.
- When a provider verdict carries FR-290's typed unusable-counterexample
  reason, `analyze` shall settle the item `inconclusive` with cause
  `replay-parity`, attach its item diagnostic and write neither a
  counterexample nor a replay member.
- If an engine's evaluation of an item's claim is undefined at a state or
  step, then `analyze` shall replay the path to that point through layer-6
  `replay` and, when the replay reproduces the undefined value, settle the
  item `refuted`, category violation, with cause
  `UndefinedEvaluation{where, cause}`, where `where` locates the state or
  step and `cause` is the undefined reason.
- The `analyze` operation shall give no item the `undefined` label.
- When an engine-owned bound, value/search limit or the `Cancel`
  handle is cancelled, `analyze` shall settle each open item `incomplete`
  with the limit or cancellation cause kept. A deadline or cancellation stop
  never settles an open item `proved`, `refuted` or `measured`.
- The `analyze` operation shall read no clock.
- When the `Cancel` handle is cancelled with `CancelCause::Deadline`, the
  `analyze` operation shall settle each open item `incomplete` with cause
  `deadline` and shall preserve records already settled.
  When it is cancelled with `CancelCause::Requested`, each open item shall
  carry `cancelled`; if an engine-owned bound or a
  value/search limit
  stops an item first, `analyze` shall keep that item's typed limit
  result. A binding admission failure shall still return
  `StageFailure::Refused(AnalyzeRefusal::Binding)` before any item runs.

### Request documents and the full engine registry

`analyze` is reached from a file through FR-620's `native-analyze/1` document
and writes FR-621's outcome. `Engines::fsl()` SHALL hold every layer-A engine,
EN-7 under `en-7` included, so that a schedulability item routed through the
registry reaches EN-7 (FR-620, FR-633).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-281-AC-1 | Over ADR-028 §15.4's `Link` model with the claim `probability >= 0.95 [ eventually holds(m.delivered) ]` under every scheduler, an EN-5 item settled `Supported(en-5)` by `negotiate_*` (EN-5 advertises `unbounded`, FR-280) and built from the source bytes and the provision settles `proved` with category success after the EN-5 certificate checker, run over the checked subject (FR-201 "Checking"), accepts its certificate (values `24/25`, `4/5`, 1 and 0, FR-201-AC-1), and the record carries the certificate and names `en-5`. | Test (TC-762) |
| FR-281-AC-2 | Over FR-564's Counter subject, an EN-1 item for the clause `P` (`always holds(c.value < 2)`, an infinite-trace clause whose extent is `unbounded`), settled `Supported(en-1)` by `negotiate_*` (EN-1 advertises `unbounded`, FR-280) and built from the source bytes, the provision and the clause's occurrence key, settles `refuted`, category violation, naming `en-1`; the outcome holds exactly one `ItemCounterexample` of kind `formula`, and replaying that counterexample through `replay` over the same bytes reproduces it. | Test (TC-762) |
| FR-281-AC-3 | A request of three items over `Engines::fsl()`, one whose claim kind no layer-A engine advertises, settled `Unsupported` with the diagnostic `unsupported_projection`/`unsupported-requested-capability` naming that kind (the settlement `negotiate_*` gives its empty candidate set), one an engine proves and one an engine refutes, each settled `Supported` on its engine, returns exactly three records, the first settled by its `unsupported` disposition, its record carrying the `unsupported_projection`/`unsupported-requested-capability` diagnostic naming the claim kind as its `diagnostic` member and no `cause`, and the FR-286 item serialized from it holding that diagnostic. | Test (TC-762) |
| FR-281-AC-4 | With the test engine's certificate altered in one member before checking, the item settles `inconclusive` with cause `CertificateRejected`; with an engine that reports a proof no core certificate checker covers (EN-1 under partial-order reduction, ADR-021 RV-1), the item settles `proved`, category success, with the certification `uncertified` naming that engine, and the same item unreduced settles `certified`. This clause is observed at `analyze` over an engine set holding EN-1: the reduced item is an EN-1 item whose request selects partial-order reduction (FR-159), so EN-1 reports `HoldsReduced` and no engine or checker-less seam is added to `analyze`. The step engine's absent-certificate mapping (`BackendCertificate::Absent` to `uncertified`, FR-146) is a separate rule and does not satisfy this clause. | Test (TC-763) |
| FR-281-AC-5 | With a test engine that reports a counterexample replay does not reproduce, the item settles `inconclusive` with cause `replay_parity`; with one whose counterexample names a parameter the function lacks, `inconclusive` with cause `replay_refused`. | Test (TC-763) |
| FR-281-AC-6 | (a) AC-2's EN-1 item with `limits.max_states` 1 settles `incomplete` with FR-286's common `StopRecord` naming the EN-1 state-count cause, setting, bound 1 and next required count, exit 22, carries no counterexample and is never `refuted` or `proved`. (b) AC-1's EN-5 item with `exact_prob.max_states` 1 settles `incomplete` with the same record shape naming the EN-5 state-count cause and setting `exact_prob.max_states`. | Test (TC-763) |
| FR-281-AC-7 | Over a finite model with one reachable state at which the clause `always holds(q(2 - c.value) >= 0)` divides by zero, where `function q using v(x: Integer): Integer pure { 6 mod x }` has its body checked under `CheckMode::Kernel` and the Linked clause calls it (FR-495-AC-3, FR-952), an EN-1 item claiming that clause settles `refuted`, category violation, with cause `UndefinedEvaluation` whose `where` names that state and whose `cause` is `division-by-zero`; its `ItemCounterexample` is of kind `undefined-evaluation` and replay reproduces the undefined value at that state, the record carries no `undefined` label, and FR-285 maps the outcome to exit 10. | Test (TC-763) |
| FR-281-AC-8 | With `engines` holding test engines `fsl.test-a` and `fsl.test-b`, both advertising (`value-validity`, `bounded`): an item settled `Supported(fsl.test-b)` runs on `fsl.test-b` alone and its record names it; the same item settled `InvalidRequest` with `invalid_capability`/`ambiguous-backend` naming `fsl.test-a` and `fsl.test-b`, as `negotiate_*` settles it with both candidates and no named backend (FSpec FR-290, FR-331-AC-4), returns a record settled by that disposition with that diagnostic and runs neither engine; settled `Unsupported` with `unsupported_projection`/`unsupported-requested-capability`, a record settled by that disposition and no run; settled `RequiresBound`, a record settled by that disposition with no diagnostic and no run; and settled `Supported(fsl.test-c)`, which `engines` does not hold, `invalid-request` with `invalid_capability`/`unknown-backend` naming `fsl.test-c` and no run. | Test (TC-762) |
| FR-281-AC-9 | AC-3's request returns its three records in `request_index` order 0, 1, 2. The same request whose binding's `universes` name a population the package does not declare returns `StageFailure::Refused(AnalyzeRefusal::Binding)` holding FR-120's `invalid_runtime_input`/`wrong-role-mapping`, no record, and no engine runs. | Test (TC-762) |
| FR-281-AC-10 | `Engines::with` holding `fsl.test-a`, given a second engine whose manifest's `BackendId` is `fsl.test-a`, returns `invalid_capability`/`duplicate-backend` naming `fsl.test-a`, and the set still runs the first engine for an item settled `Supported(fsl.test-a)`. With `fsl.test-a` advertising only (`value-validity`, `bounded`), a `temporal-satisfaction` item settled `Supported(fsl.test-a)` settles `invalid-request` with `invalid_capability`/`inconsistent-candidates` naming `fsl.test-a` and the item's kind and mode, and `fsl.test-a` does not run. AC-3's unsupported record carries the diagnostic naming the claim kind and no `cause` member. | Test (TC-762) |
| FR-281-AC-11 | With test engines that each refuse a `Supported` item, `analyze` settles: an `Admission` refusal `declined` with cause `invalid-input` and its diagnostic, and an incomplete admission `declined` with `incomplete-input`; a `RequiresBound` refusal `unsupported` with `unsupported_projection`/`unbounded-extent` whose payload names the item's kind, the engine's `BackendId` and the modes its manifest advertises for that kind; a `Symmetry` refusal `declined`, `invalid-input`, `invalid_runtime_input`/`invalid-value`; a `NotStatistical` refusal `invalid-request` with `invalid_capability`/`not-statistical` and no result, and an engine-supplied typed `invalid-request` refusal with its own diagnostic; a refusal carrying `unsupported_construct`/`not-yet-implemented` `unsupported` with that diagnostic, and a typed non-stochastic refusal `unsupported` with `unsupported_construct`/`not-stochastic`; and a refusal carrying `invalid_runtime_input`/`wrong-value-kind` `failed` with that diagnostic. Each record names its engine. One request holding the refused-admission case and the five cases after it returns those six records in `request_index` order; the incomplete admission is a seventh case, run as a request of its own because a test engine reports one admission outcome per run, and returns one `declined`, `incomplete-input` record. Over a model one of whose operations `modifies` a field of type `Integer` (an unbounded FR-120 root), an EN-1 item over `Engines::fsl()` settled `Supported` on EN-1 settles `unsupported` with `unsupported_projection`/`unbounded-extent` whose payload names `temporal-satisfaction`, EN-1's `BackendId` and its advertised modes `bounded` and `unbounded`, and the item's exit is 21. | Test (TC-763) |
| FR-281-AC-12 | A `compile_fail` doctest that builds `AnalyzeLimits` with `..Default::default()` and no `deadline` fails to compile, with a compiling control that states `deadline`. An omitted wire deadline resolves to FR-255's finite default (`TBD(measurement)`); only an explicitly trusted local run may set `DeadlineSupply::Unbounded`, while external replay and independent checking must remain finite. A three-item request arms its finite `Milliseconds(1)` deadline at intake; a fake monotonic clock advances past expiry after the first item settles while two items remain open. The frontend cancels the request's handle with `CancelCause::Deadline`; `analyze` settles those items `incomplete` with cause `deadline`, no proved, refuted or measured verdict, and keeps the first record unchanged. A handle cancelled with `CancelCause::Requested` settles each open item with cause `cancelled`; if an engine-owned bound or a value/search limit stops an item first, `analyze` keeps that item's typed stop result. A binding admission failure still returns `StageFailure::Refused(AnalyzeRefusal::Binding)` before any item runs. | Test (TC-763) |
| FR-281-AC-13 | With `engines` holding `fsl.test-a` advertising only (`value-validity`, `unbounded`), a `finite-replay` item on a state clause's claim settles `invalid-request` with `invalid_capability`/`inapplicable-kind`, payload `family` `state-model`, and no engine runs, in each case: handed `Supported(fsl.test-c)`, which `engines` does not hold (not `unknown-backend`); handed `Supported(fsl.test-a)`, which does not advertise its (kind, mode) (not `inconsistent-candidates`); and handed `InvalidRequest` with `invalid_capability`/`ambiguous-backend` (not that disposition). A `temporal-satisfaction` item on a temporal clause's claim, whose kind applies, handed the same three settles `unknown-backend` naming `fsl.test-c`, `inconsistent-candidates` naming `fsl.test-a`, and `ambiguous-backend` respectively. | Test (TC-762, TC-1302) |
| FR-281-AC-14 | With a test provider registered under `fsl.test-smt` advertising (`value-validity`, `unbounded`) beside the value-validity arm, the item `function q using v(a: Integer, b: Integer): Integer pure { a div b }` settled `Supported(fsl.test-smt)` whose provider reports `refuted` with the counterexample `a` = 2^100, `b` = 0 settles `refuted`, category violation, naming `fsl.test-smt`, and the item's `ItemCounterexample` holds that counterexample at those integers; the replay of the counterexample reproduces the `division-by-zero` violation at the `div`. The item `if b != 0 then a div b else 0` over the same parameters, whose provider reports `proved`, settles `proved` with basis `inductive` at depth 0, certification `uncertified`, naming `fsl.test-smt`. | Test (TC-1337) |
| FR-281-AC-15 | With the AC-14 provider reporting `refuted` with `a` = 7, `b` = 2 (an assignment at which the claim holds), with `b` = 0 and a missing second operand, or with a Boolean in place of an `Integer`, the item settles `inconclusive` with cause `replay_parity` and no counterexample, never `refuted`. With the provider reporting `unknown` the item settles `inconclusive` with cause `solver-inconclusive`. | Test (TC-1337) |
| FR-281-AC-16 | With the AC-14 provider registered beside the value-validity arm, the arm's item over the AC-14 claim settled `Supported(value-checker)` settles as it does with no provider registered: `unsupported` with `unsupported_projection`/`unbounded-extent`, naming `value-checker`, and the provider is not called for it; the same record results with no provider registered. | Test (TC-1337) |
| FR-281-AC-17 | Building an engine from a provider with a descriptor advertising only (`value-validity`, `bounded`) is refused naming that descriptor's `BackendId`, and with one advertising (`value-validity`, `unbounded`) succeeds; the refused provider is never called. | Test (TC-1337) |
| FR-281-AC-18 | With the AC-14 `proved` provider registered under a descriptor of party `FirstParty` the record's certification is `uncertified`; under an otherwise identical descriptor of party `ThirdParty` it is `trusted`, whatever the origin; basis `inductive` at depth 0 in both. | Test (TC-1337) |
| FR-281-AC-19 | With the AC-14 `refuted` provider whose descriptor publishes `max_cases` 1, the item settles `incomplete` with the `ValueCheckMaxCases` limit cause and no counterexample. With the run's `Cancel` cancelled before `analyze`, the provider item settles `incomplete` with `cancelled` and the provider is not called; with a provider that cancels the run during its check and reports the AC-14 counterexample, the item settles `incomplete` with `cancelled`, never `refuted`. | Test (TC-1337) |
| FR-281-AC-20 | A request whose `provision` omits the source the package names fails with `StageFailure::Refused(AnalyzeRefusal::Provision)` naming that label, `missing_import`/`missing-selection`, no record and no engine run; the same request with the provision complete returns its records. With AC-2's request whose provision holds, under the right label, the Counter unit with `P`'s bound changed from `< 2` to `< 5`, the item settles `inconclusive` with cause `replay_parity`, and returns no `ItemCounterexample`. A request over `Service` supplemented with TC-628 step 4's independent `test/mixed-workload` selection and `Both` workload, whose S4 package is emitted with `Both` over the selected package's `model_root` and its two operation weights (FR-740-AC-9), whose provision omits its source fails the same way while its stochastic model, `Steady` workload, claim, initial snapshot and universe remain unchanged. | Test (TC-763) |
| FR-281-AC-21 | A `ClaimItem` constructor given a `claim` key whose node is a clause of the package but whose occurrence is not that clause's `claim` occurrence, and one given a node the package does not hold as a checked clause, refuses `ClaimRefusal::UnknownClaim`; the constructor for AC-2's clause key returns an item with that key as its `claim`. | Test (TC-762) |
| FR-281-AC-22 | Over AC-11's model (an operation `modifies` a field of type `Integer`), an EN-1 item whose `temporal.proof_bounds` hold an `integer-range` `ProofBound` for that field, with `extent` `unbounded` unchanged, is admitted, explores the bounded subject and settles a verdict; the same item with empty `proof_bounds` settles `unsupported` with `unsupported_projection`/`unbounded-extent` and explores no state. | Test (TC-763) |
| FR-281-AC-23 | `Engines::fsl()` registers `en-7` advertising `schedulability`, and a schedulability item settled `Supported(en-7)` runs on EN-7. | Test (TC-1580) |
| FR-281-AC-24 | When an external provider reports a refuted verdict with each FR-290 unusable-counterexample reason in turn, the item settles `inconclusive` with cause `replay-parity`, carries one item diagnostic with code `invalid_result`, cause `invalid-value` and that typed reason, and carries neither `counterexample` nor `replay`; a refuted verdict with mapped assignments still follows the existing replay rule. | Test (TC-774) |

| FR-281-AC-25 | If an engine returns `undefined` while evaluating a claim at a state or step, the item settles `refuted` with `UndefinedEvaluation{where, cause}` identifying that state or step. It is not settled with an `undefined` label. | Test (TC-763) |
| FR-281-AC-26 | `AnalyzeLimits::published(deadline)` sets `expansion.max_candidates` to `200000`, `simulation.max_states` to `10000000`, `simulation.max_transitions` to `100000000`, `simulation.max_steps` to `16777216` and `position_limit` to `10000`; replacing only `expansion.max_candidates` with caller value `B` changes only that field. The `AnalyzeLimits` fields are `evaluation`, `observation`, `normalization`, `expansion`, `simulation`, `position_limit`, `deadline`, `emit`, `read`, `replay` and `engines`; `evaluation` carries the eight named value-size bounds, caller-owned discrete search bounds, live-occurrence bound and storage bounds; `deadline` is the separate finite operation deadline. | Test |
| FR-281-AC-27 | Through the public external-provider item path, an owner-validated declined result preserves its native `DeclineCode`, `ProofRefusalCause`, and plugin identity; a provider-request refusal settles every routed item `failed` with its own `OutcomeDiagnostic`; and a refused plugin result is settled by the existing typed plugin refusal as `failed` with its diagnostic. Changing only diagnostic text or detail leaves terminal selection unchanged and leaves an unrelated built-in item's complete outcome equal to the no-plugin control. A valid result wire form that has no typed provider mapping remains a typed refusal and never falls back to `unknown`, a process failure, or another terminal. A plugin proof remains `trusted` without inventing a Kani check count, and a plugin refutation remains a candidate until FSL replay reproduces it. | Test |
| FR-281-AC-28 | When a caller's `Negotiate` returns a typed `Stop` produced by bounded negotiation work, settlement returns `AnalyzeDocumentError::Stopped` with the same stop and a stop record derived from that caller's owner. | Test |
## Dependencies

- ADR-029 OP-2, CB-3: the operation and layer A.
- ADR-013 O-16, O-24: categories and terminal records.
- ADR-011 FB-07: replay through S6a.
- [FR-495](FR-495-reach-the-integer-division-zero-divisor-and-state-core-rows-from-fsl-source.md): the unbounded `Integer` division items the external provider arm decides.
- ADR-018, ADR-024, ADR-026, ADR-028 (drafts): the engines and their
  certificates.
- [FR-282](FR-282-check-analyze-certificates-in-the-qualified-core.md): the certificate checkers.
- [FR-098](FR-098-execute-a-replay-request.md): replay.
- [FR-120](FR-120-simulate-a-checked-package-s-state-family.md): the subject binding.
- [FR-507](FR-507-apply-each-capability-kind-to-its-declaration-family-only.md): the declaration-family check that precedes every other disposition rule.
- FSpec FR-300: the `analyze` operation; FSpec FR-331: the result vocabulary.

## References

- QSL-393 (V1-A06): typed library APIs.
- QSL-390 (ARCH-50): rulings RU-2, RU-3 and RU-6 (an engine with no core
  checker settles `proved`, labelled `uncertified`), recorded on the ticket.
- QSL-366: an undefined claim evaluation settles `refuted` with cause
  `UndefinedEvaluation{where, cause}`, the cross-cutting ruling recorded on
  the ticket.
- FSpec FR-300 (STD-141): the FSpec half.
