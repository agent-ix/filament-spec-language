---
id: FR-290
title: "Settle plugin results as typed terminal records, with plugin proofs labelled trusted"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-030
    type: traces_to
  - target: ix://agent-ix/filament-spec-language/ADR-029
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-288
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-289
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-298
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-281
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-282
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-127
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-314
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-062
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-057
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-071
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-278
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-404
    type: references
  - target: "ix://agent-ix/filament-specification/FR-272"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-305"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-331"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-354"
    type: depends_on
  - target: "ix://agent-ix/filament-specification/FR-462"
    type: depends_on
  - target: "ix://agent-ix/filament-spec-language/FR-447"
    type: references
---
# FR-290: Settle plugin results as typed terminal records, with plugin proofs labelled trusted

## Description

A plugin is either a compile-time Rust implementation of the driver's
`Provider` trait, linked into the binary, or a third-party executable that
runs as its own operating-system process and speaks the plugin wire
`filament.plugin-wire/v1` (ADR-029 PL-1 to PL-5). FSpec FR-305 owns the plugin
forms and FSpec FR-462 owns the wire. An installed plugin is a trusted
program, like any program the user installs, and runs with the user's own
authority.

This requirement states how a plugin's result becomes an FSL terminal record:

- Every result is read with the typed FR-331 reader. A plugin receives the
  package's v2 bytes and returns FR-331 results; it never produces a checked
  object, and IR's reader revalidates the `package_id` it was given
  (ADR-011 §4).
- A plugin's counterexample is canonical assignments. Its item settles
  `refuted` only when S6a replay reproduces it (FR-289 item 4).
- A plugin's `proved` result has no replay and no in-core certificate
  checker. Its terminal record keeps the result `proved`, names the plugin's
  `BackendId` (FR-288), and carries the certification `trusted`. A renderer
  shows the label beside the verdict (FR-298).

The terminal record type and its `Certification` member are FSL's, in
layer 6 `fsl-replay` (FR-127, ADR-018 PC-1). FSL settles the records of its
native engines and of process plugins there; CG keeps the C-09 map that
settles a Kani outcome (ADR-013 C-09), run by the orchestrating driver
(ADR-011 T-13). The driver submits or performs a linked replay action by the
subject route; CG builds model replay requests, and FSL evaluates the selected
rule over the returned images. A positive-check Kani proof settles as
`proved` with the `bounded-proof` basis and `uncertified` certification,
naming the backend. Zero-check, cover-unsatisfied and vacuous Kani outcomes
settle as `inconclusive` with cause `kani_vacuous_proof`, with no proof basis
or certification. Every other `proved` record carries exactly one
certification, by its producer:

| Producer of the `proved` result | Settled by | Certification | The record also names |
| --- | --- | --- | --- |
| An `analyze` engine whose certificate a qualified-core checker accepted (FR-281, FR-282) | FSL, `fsl-replay` | `certified` | the checker that accepted it |
| A native `analyze` engine with no qualified-core certificate checker (FR-281) | FSL, `fsl-replay` | `uncertified` | the engine |
| A third-party out-of-process plugin | FSL, `fsl-replay` | `trusted` | the plugin's `BackendId` |
| The Kani backend | CG, C-09 | `uncertified` | the backend's `BackendId` |
| The SMT provider route | FSL, `fsl-replay`, after FR-314's check (FR-127) | `certified` when FR-314 verifies the solver's certificate, `uncertified` when the certificate is absent or unverifiable | the backend's `BackendId` |

FSpec FR-331 owns the wire member `certification` and its three values;
FSpec FR-305 states the plugin row and FSpec FR-354 the SMT row.

The terminal record holds the SMT backend's Z3 cross-check beside the
certification (FSpec FR-349, FR-354). CG's SMT map hands FSL cvc5's result
together with the cross-check's verdict, Z3's own result for the same query
(`Proved`, `Refuted` or `Inconclusive`), or with FSpec FR-349's
`cross-check-absent{tool}` warning when no cross-check ran. FSL settles the
SMT row's certification from FR-314's check alone (FR-127), then:

When an accepted temporal SMT certificate carries more than one query, the
backend cross-checks every query carried by that certificate. It short-circuits at the
first Z3 `sat` result and returns `Refuted`, even if another query returned
`unknown`. The cross-check verdict is `Proved` only when Z3 reports `unsat`
for every query; it is `Inconclusive` otherwise when no query returned `sat`,
including an `unknown` result, timeout or other unsuccessful result. A
cross-check is absent if Z3 is not configured, its binary is missing, or
starting it fails on any query; the backend does not use a partial set of Z3
results. For an inductive certificate, the queries are its base query and step
query. This aggregates Z3's answer to whether each cvc5 proof query is
unsatisfiable; it does not let Z3 settle the claim or replace FR-314's
certificate check.

| cvc5 result, after FR-314's check | Z3's verdict | Terminal record |
| --- | --- | --- |
| `proved`, `certified` | `Proved`, `Refuted` or `Inconclusive` | `proved`, `certified`, `cross_check: Some(CrossCheck { tool, verdict })`: a certified proof stands whatever Z3 says, and a verdict other than `Proved`, `Inconclusive` included, records the disagreement |
| `proved`, `uncertified` | `Proved` | `proved`, `uncertified`, with `cross_check` verdict `Proved` |
| `proved`, `uncertified` | `Refuted` or `Inconclusive` | `inconclusive`, `InconclusiveCause::CrossCheckDisagreement { tool, primary: Proved, cross_check }`, never `proved` |
| a counterexample replay reproduces | `Refuted` | `refuted`, with no `cross_check` (FSpec FR-331 gives it to `proved` only) |
| a counterexample replay reproduces | `Proved` or `Inconclusive` | `inconclusive`, `CrossCheckDisagreement { tool, primary: Refuted, cross_check }` |
| `inconclusive` | `Proved` or `Refuted` | `inconclusive`, `CrossCheckDisagreement { tool, primary: Inconclusive, cross_check }`: Z3 alone never settles a claim |
| `inconclusive` | `Inconclusive` | cvc5's `inconclusive` with its own cause, with no `cross_check` |
| any | none ran | cvc5's settlement, with no `cross_check` and the `cross-check-absent{tool}` warning kept |

The table is FSpec FR-349's cross-check table (STD-423), row for row.
`CrossCheck { tool, verdict }` serializes as FSpec FR-331's `cross_check`
member and `CrossCheckDisagreement` as its `cross-check-disagreement{tool,
primary, cross_check}` cause (STD-423). The cross-check never changes a
certification.

The admitted alternate tool identity from FR-950 SHALL remain in the item's
FR-621 accounting when a query starts, including a query that stops or whose
comparison has no terminal verdict. Its presence SHALL leave the table's
verdict, certification and evidence checks intact. A later query failing to
start can leave the comparison absent while accounting preserves an earlier
query's actual tool.

### Reading a plugin result member

The driver holds a plugin's FR-331 result as wire JSON. `fsl-replay` gives it
four readers, re-exported at the crate root. Each takes one member as a
`serde_json::Value`, as `read_supplied_limits` and `read_object_environment`
do:

- `read_plugin_basis` reads a `proved` entry's `basis` into a `ProofBasis`.
- `read_plugin_certification` reads a `proved` entry's `certification`. It
  takes an `Option<&serde_json::Value>`, so it can report an absent member.
- `read_plugin_inconclusive_cause` reads an `inconclusive` entry's `cause`
  into an `InconclusiveCause`.
- `read_plugin_assignments` reads the item's `counterexamples` entry into the
  `Vec<CanonicalAssignment>` that `ReplaySource::Input` replays.
- `read_plugin_hybrid_counterexample` reads a process provider's
  `hybrid-counterexample` counterexample for a routed hybrid claim, using
  FSpec FR-193's hybrid trace wire form and the claim's checked hybrid model
  to map named modes, variables and transitions to their checked indices.
  It returns the typed `HybridCounterexample` or a `PluginResultRefusal`; it
  does not accept that arm for a non-hybrid claim.

Each reader returns the typed value or a `PluginResultRefusal`. The readers
accept only the FR-331 wire spellings, and refuse every value a plugin may
not send (ADR-029 PL-7). A refused member settles its item `failed`, naming
the plugin's `BackendId`, as every refused plugin result does (FR-289). For a
`proved` entry, the driver calls `read_plugin_certification` before
`read_plugin_basis`, so an entry that both readers would refuse is refused for
its `certification`.

A pointer is an RFC 6901 JSON pointer. For `basis`, `certification` and
`cause` it is relative to the result entry, as in `/basis/depth`. For
assignments it is relative to the `counterexamples` entry, as in
`/counterexample/values/0/value`; the empty pointer `""` names the whole
entry. An FR-331 count is a JSON integer from 0 to 2^53 − 1. A positive count
is at least 1. "Member-name order" is the order of member names by their
UTF-16 code units, the RFC 8785 order.

#### Basis and cause

`read_plugin_basis` and `read_plugin_inconclusive_cause` check their member in
this order, and return the first refusal:

1. The member is not a JSON object: `Malformed` at the member.
2. The member has no `type`: `MissingMember` at `/<member>/type`. If `type`
   is not a string: `Malformed` there.
3. The spelling is refused for a plugin whatever the payload. For a
   `basis`, a core-only basis (`bounded-proof`, `closed-form`, `witnessed`,
   `exact-value`, `value-bounds`, `zone-certified`) is `CoreOnlyBasis`. For a
   `cause`, an FSL-only cause (`replay-parity`, `replay-refused`,
   `stale-dependency`, `invalid-request`, `kani_vacuous_proof`, and FSpec
   FR-331's planner-only `transfer-not-preserving` and `premise-unproved`,
   which only FR-529's `planner` writes, and its method-record-only
   `no-evaluated-case`, which only FR-752's model-based test record writes) is
   `FslOnlyCause`. FSpec FR-331's stage schema excludes the three
   method-record-only spellings (`no-evaluated-case` and the `tool-failure`
   defects `oracle-disagreement` and `invalid-shrink`), so a plugin `result`
   frame carrying one fails the schema before these readers run, and FR-291
   (FSpec FR-462) settles the item `failed` with `tool-failure`
   `malformed-body`. `read_plugin_inconclusive_cause` refuses
   `no-evaluated-case` `FslOnlyCause` when it is called on such an entry
   directly; the defects are never read here. The `stale-dependency` spelling is FSpec's.
   `invalid-request` is FR-127's `InvalidRequest{requested, certified}`. Each is at `/<member>/type`.
   Each check applies only to its
   own member. A `basis` that spells an FSL-only cause, or a `cause` that
   spells a core-only basis, is caught at step 4.
4. The `type` is not in FR-331's closed set for this member:
   `UnknownSpelling` at `/<member>/type`. That covers every spelling outside FR-331, including
   `kani-vacuous-proof`. It also covers FSL's own outcome-document
   spellings that FR-331 does not list, such as `scalar-agrees`.
5. The `type` is a valid FR-331 value that FSL's type cannot hold for a
   plugin: `Unsupported`.
6. A required payload member is absent: `MissingMember` at its pointer, the
   first absent one in member-name order.
7. A member the spelling does not define is present: `UnknownMember` at its
   pointer, the first such member in member-name order.
8. A payload member is outside its FR-331 domain: `Malformed` at its pointer,
   the payload members read in member-name order. This covers a wrong JSON
   kind and an out-of-range number. A payload
   string inside FR-331's domain that names something FSL's type cannot
   hold is `Unsupported` at its pointer, for the same reason as step 5. The
   one such string is `cause` `form`; a `basis` `method` is drawn from FSpec
   FR-193's closed method table, so a spelling outside it is `Malformed`.

| Wire `basis` | `ProofBasis` | Payload rules |
| --- | --- | --- |
| `{"type": "exhaustive"}` | `Exhaustive` | no payload member |
| `{"type": "bounded-complete", "depth": d}` | `BoundedComplete { depth: d }` | `depth` is a count |
| `{"type": "inductive", "depth": d}` | `Inductive { depth: d }` | `depth` is a count |
| `{"type": "bounded-solver", "method": m, "horizon": h, "jumps": j, "exhaustive": e}` | `BoundedSolver { method, horizon, jumps, exhaustive }` | `method` is a non-empty string; an empty or non-string `method` is `Malformed`. The four bounded `SolverMethod` spellings of FSpec FR-193's method table, `delta-complete`, `flowpipe-outward-rounded`, `flowpipe-unrounded` and `unclassified`, read as their variant. Any other non-empty string, `inductive-enclosure` included, is `Malformed` at `/basis/method`, because FSpec FR-193's closed table admits no other spelling for this basis. All four are accepted from a plugin, `flowpipe-unrounded` and `unclassified` included. A plugin's `proved` is trusted (ADR-029 PL-7, RU-4). FR-250's rule that a method kind decides soundness applies to the solvers FSL runs, not to a plugin's report. `horizon` is a checked-package v2 `Rational` `{numerator, denominator}` in lowest terms, with a non-negative numerator (`SolverHorizon`) and a positive denominator. `jumps` is a count. `exhaustive` is an array of distinct labels, each `time` or `jumps`, read as the `BoundDimension` set; a repeated or other label is `Malformed` at `/basis/exhaustive`. The record settles by FR-250's coverage rule: a proof that does not cover its hybrid claim settles `Inconclusive(InsufficientHorizon{horizon, jumps, exhaustive})`, never `proved`. |
| `{"type": "inductive-solver", "method": m}` | `InductiveSolver { method }` | `method` is exactly `inductive-enclosure`, read as `SolverMethod::InductiveEnclosure`; any other string is `Malformed` at `/basis/method`. It covers every hybrid claim (FR-250). |
| `{"type": "reduced", "reductions": [...]}` | `Reduced { reductions }` | `reductions` is a non-empty array, kept in wire order, of `{reduction, parameters, row}`. `partial-order` with `parameters` `{"proviso": "breadth-first-revisit"}` reads as `AppliedReduction::PartialOrder { proviso: BreadthFirstRevisit }`. `copy-swap` with `parameters` `{"classes": [...]}` reads as `AppliedReduction::CopySwap { classes }`; each class holds two or more distinct non-empty strings, and a class that breaks this is `Malformed` at `/basis/reductions/<i>/parameters/classes/<k>`. `row` is a non-empty string. The reader checks `row` but does not keep it, because `AppliedReduction` has no member for it. `symmetry` is `Unsupported` at `/basis/reductions/<i>/reduction`: its wire parameters are FR-382 symmetry declarations, not the group, orbit and stabiliser that `AppliedReduction::Symmetry` holds. |

| Wire inconclusive `cause` | `InconclusiveCause` | Payload rules |
| --- | --- | --- |
| `undecided-successor`, `no-initial-state`, `no-instance`, `sufficient-test-failed`, `match-undetermined`, `vacuous-match` | the variant of the same name | no payload member |
| `solver-inconclusive{trace}` | `SolverInconclusive { trace }` | `trace` is optional, and absent reads as `None`. On an item whose claim is a hybrid claim (FR-447), a present `trace` reads in FSpec FR-193's "Hybrid trace" form into `Some(HybridTrace)`, its names resolved to indices against the claim's `CheckedHybridModel`, and each correspondence failure FR-250 lists is `Malformed` at its member. On any other item a present `trace` is `Malformed` at `/cause/trace`. The reader keeps the trace and neither replays it nor reads a counterexample from it (FR-250). |
| `bound-reached{depth}`, `induction-not-closed{depth}` | `BoundReached { depth }`, `InductionNotClosed { depth }` | `depth` is a count |
| `insufficient-horizon{horizon, jumps, exhaustive}` | `InsufficientHorizon { horizon, jumps, exhaustive }` | `horizon`, `jumps` and `exhaustive` are read as the `bounded-solver` members are. On an item whose claim is not a hybrid claim the cause is `Malformed` at `/cause/type`. |
| `reduction-not-preserving{reduction, form}` | `ReductionNotPreserving { reduction, form }` | `reduction` is `symmetry`, `partial-order` or `constraint`, read as `ReductionKind::Symmetry`, `PartialOrder` or `StateConstraint`; any other value is `Malformed`. `form` is a `PropertyForm` canonical spelling (filament-semantic-value FR-121): a non-empty string for a fieldless form, or `{"refinement":{"liveness":<bool>}}` for `Refinement { liveness }`, read as that form and written back in the same spelling. An empty string or a value of another kind is `Malformed`, and an object with a member other than `refinement`, or a refinement body with a member other than `liveness`, holds an `UnknownMember`. Any other non-empty string is `Unsupported` at `/cause/form`. |
| `constraint-reached{boundary_states}` | `ConstraintReached { boundary_states }` | `boundary_states` is a positive count |
| `reduction-horizon{max_depth}` | `ReductionHorizon { max_depth }` | `max_depth` is a count |
| `memory-bound-reached{limit, value, states}` | `MemoryBoundReached { bound: MemoryBound { member, value }, states }` | `limit` is `max_store_buffer` or `max_messages`; `value` and `states` are positive counts |
| `instance-bound-reached{limit, value, states}` | `InstanceBoundReached { bound: InstanceBound { value }, states }` | `limit` is `max_live_instances`; `value` and `states` are positive counts |
| `mapping-undetermined{row, state_key, prefix}` | `MappingUndetermined` | Each member is checked to its FR-331 domain: `row` a non-empty string, `state_key` an FR-331 `State` `{key}` (`key` the unpadded base64url of the state key octets), and `prefix` an array of FR-331 `ModelStep` values (FR-364: `transition` and `post_state`, a `State`, plus `delay` when present). The reader checks them but does not keep them, because the variant carries no payload. |
| `hypotheses-not-established{hypothesis, result}` | `HypothesesNotEstablished { hypothesis, result }` | `hypothesis` is a checked-package node id, read as its `NodeKey`; `result` is an FR-331 result value, read as its `ItemLabel` (FSpec FR-468) |

The reader returns `Unsupported` for these FR-331 inconclusive causes:

- `certificate-rejected`: FR-331-AC-26 binds a rejection to the checker
  that the request's claim resolves. A plugin proof has no in-core checker
  (ADR-029 PL-7), so there is no checker to bind it to.
- `well-definedness-unchecked`: the FSL variant records witnesses that FSL
  replayed (FR-169), and a plugin's witnesses are not replayed.
- `symmetry-broken`: its wire payload does not carry the `DeclarationKey`
  and permutation that the variant holds.
- `lasso-not-concretized` and `no-admitted-behaviour`: `InconclusiveCause`
  has no variant for them.

#### Certification

`read_plugin_certification(certification, party)` accepts exactly the label
of the registered `ProviderParty` (FR-288): the JSON string `trusted` for a
`ThirdParty` provider (FSpec FR-331 "Certification", FR-331-AC-23: a plugin
proof is `trusted`) and `uncertified` for a `FirstParty` one. It never accepts
`certified`, which only the core claims. It returns no value, because an
accepted entry's record carries the party's label
(`TerminalRecord::from_plugin_proof`). It checks in this order:

1. The member is absent: `MissingMember` at `/certification`.
2. The member is not a string: `Malformed` at `/certification`.
3. The string is not one of FR-331's three values `certified`,
   `uncertified` and `trusted`: `Malformed` at `/certification`.
4. The string is a value of FR-331's three that is not the party's label
   (`certified` always, `uncertified` for a `ThirdParty` provider, `trusted`
   for a `FirstParty` one): `CertificationMismatch` at `/certification`,
   retaining the expected and the received string.

#### Assignments

`read_plugin_assignments` checks a `counterexamples` entry in this order,
which is FSpec FR-331's reading order ("Result entries"):

1. The entry is not a JSON object: `Malformed` at `""`.
2. The entry has no `counterexample`, including an entry that names a
   `transcript` instead: `MissingCounterexample` at `/counterexample`
   (ADR-029 PL-7: a plugin's counterexample is canonical assignments).
3. A member that FR-331 does not define for a plugin's entry is present:
   `UnknownMember`. At the entry, that is every member but `request_index`,
   `backend` and `counterexample`, so a `transcript` beside a
   `counterexample` is one. The reader names the first such member in
   member-name order.
4. The `counterexample` is not canonical assignments: `MissingCounterexample`
   at `/counterexample` when it is not an object, and at
   `/counterexample/type` when it has no `type`, its `type` is not a string,
   or its `type` is a string other than `assignments`, such as a
   `TemporalCounterexample`, a `ProbabilisticCounterexample`, graph evidence
   or a hyperproperty counterexample.
5. `values` is absent: `MissingMember` at `/counterexample/values`.
6. A member of the counterexample other than `type` and `values` is
   present: `UnknownMember`, the first in member-name order.
7. `values` is not an array: `Malformed` at `/counterexample/values`.
8. Each element `i`, in array order, is checked in turn:
   - an element that is not an object is `Malformed` at
     `/counterexample/values/<i>`;
   - an absent `parameter` or `value` is `MissingMember`, `parameter`
     first;
   - any other member is `UnknownMember`;
   - a `parameter` that is not an FR-331 `NodeId` (64 lowercase hex digits),
     or that equals an earlier element's, is `Malformed` at
     `/counterexample/values/<i>/parameter`;
   - a `value` that the FR-070 witness-value-text decode refuses, when it
     reads the value's RFC 8785 encoding as an FR-181 typed value, is
     `Malformed` at `/counterexample/values/<i>/value`.

An empty `values` is a call with no arguments. The reader reads each
`parameter` as a `WireNodeId` and each `value` as a `WitnessValue`. It does
not check the declared type of a value; `replay` checks it when it converts
the argument (FR-098). The reader does not check the entry's `request_index`
or `backend` either. The driver joins the entry to its item by
`request_index`, and ADR-029 PL-7's failures cover an entry for an item that
was not routed to the plugin.

#### Diagnostics

`PluginResultRefusal::diagnostic(item_index, received)` builds the
outcome-document diagnostic (`OutcomeDiagnostic::new`, ADR-029 CB-4). Its
detail names the result item index, the member or pointer, and the received
spelling or JSON kind. Every code comes from FSpec FR-272's closed table:

| Refusal | Code / cause |
| --- | --- |
| `FslOnlyCause`, `CoreOnlyBasis`, `UnknownSpelling` | `invalid_result`/`unknown-cause` at `/basis/type` or `/cause/type`: a spelling outside FR-331's closed set, or a core-only basis or cause, which FSpec FR-331 "Result entries" excludes from a plugin's entry (its core-only causes are this requirement's FSL-only causes) |
| `MissingMember` | `invalid_result`/`missing-member` |
| `MissingCounterexample` | at `/counterexample`: `invalid_result`/`missing-member` for an absent one, `invalid_result`/`wrong-value-kind` for one that is not an object; at `/counterexample/type`: `missing-member` for an absent `type`, `wrong-value-kind` for a `type` that is not a string, `invalid-value` for any other `type`, since a plugin's counterexample is assignments (FSpec FR-305, FR-331 "Result entries") |
| `UnknownMember` | `invalid_result`/`unknown-member` |
| `Malformed` | `invalid_result`/`wrong-value-kind` when the member's JSON kind is not the kind its domain takes (a non-object `basis`, a string `depth`, a non-string `certification`); otherwise `invalid_result`/`invalid-value` |
| `CertificationNotTrusted` | `invalid_result`/`certification-mismatch`, with `expected` `trusted` and `actual` the received value |
| `Unsupported` | `unknown_required_feature`/`unsupported-feature`: the feature is the received spelling, and the consumer is plugin settlement (FSpec FR-331 "Result entries") |

Every refusal but `Unsupported` carries its pointer, which the steps above
give, and its `invalid_result` diagnostic names that pointer as
`document_pointer` (FSpec FR-272, FR-331-AC-34). `Malformed` and
`MissingCounterexample` carry which of their causes applies.

`read_plugin_cause_kind` keeps its narrower contract (FR-289-AC-11,
FR-289-AC-13). `read_plugin_inconclusive_cause` applies it at step 3.
`TerminalRecord::from_plugin_proof` and
`TerminalRecord::from_plugin_inconclusive` are still the settlement steps.
They take the values these readers return. A bounded-solver proof for a
hybrid claim SHALL go through `hybrid_plugin_proof_record`,
which checks coverage against that claim under FR-250; the generic
`from_plugin_proof` SHALL refuse that basis, so it cannot bypass the coverage
check.

### Replay context

A plugin counterexample settles only through its S6a replay (FR-289 item 4).
FR-098's `replay` decides, for a `function` request, the claim its occurrence
key selects. FSL replays a plugin's canonical assignments for two kinds of
item, each at the item's own occurrence:

- A **function-contract item**: an item whose occurrence key is the
  `declaration` occurrence (the function's node, role `declaration`,
  ordinal 0) of a checked function declaration whose result type is
  `Boolean`. That is ADR-013 O-09's function-contract subject, which
  FR-121's `call_site` locates. Its replay decides FR-098's predicate claim:
  a `false` result reproduces the violation.
- An **application item**: an item whose occurrence holds a
  `value-validity` record at a scalar operation application (FR-062) whose
  owner is a function declaration of the checked unit. Its claim is that
  the application is defined and its result lies in its result bound. Its
  replay calls the owner and decides FR-098's application claim at the
  item's occurrence, so the item is refuted only when the application is
  undefined or out of its bound under the assignments. Predicate replay of
  the owner would not test that claim: `p(x: Int[0, 9])` returning `x > 3`
  returns `false` at `x = 0` while the claim of its `>` application holds.
  The assignments join the owner's declared parameters by FR-098's rules.
  `replay` binds an owner parameter the record reads nowhere and the
  assignments leave unbound, when its type is `Boolean` or an integer type
  (FR-098 "unread parameters"). An assignment to a binder root of the
  record's extent, and one that leaves unbound an owner parameter that is an
  extent root, is a replay refusal.

FSL's request writer writes no item at a `declaration` occurrence: a `Value`
function declaration carries no claim of its own, and its claims are its
scalar operation applications (FR-057 claim-form table, FR-062 part 4).
So the plugin counterexamples that FSL's own routing produces replay as
application items.

Every other item is a **non-replayable item**: an `operation-contract` or
`temporal-satisfaction` record, which has no owner (FR-062), and a
`value-validity` record whose owner is a function the checker synthesizes
from an operation `body` or a `pre` clause, which `replay` cannot select by
name (FR-062). A non-replayable item's counterexample is not replayed. The
item settles `inconclusive` with cause `replay-refused` (FR-331's closed
cause, ADR-029 PL-7) and the catalog code `unknown_required_feature`. That
is the code FR-098 gives a construct its replay does not support. The record
keeps no replay result.

`PluginReplayContext`, in `fsl-replay` and re-exported at the crate root,
holds the package-wide members of the request. The driver supplies no member
of its own. `PluginReplayContext::new` takes:

- the `CheckedUnit` from `check`;
- the `EmittedUnit` that `package` emitted from it;
- the `AdmittedModels` from `select`;
- the run's `CallerLimits` (FR-255), whose `spine` limits the compile ran
  under (FR-278).

It copies what it needs and refuses nothing. A pair of units that do not
match is caught by the replay's own recompile, which requires the recompiled
`package_id` to equal the request's (FR-098).
The caller also supplies the selected source invocation and pre-snapshot
documents. The context carries those exact documents into each request
alongside the domain package documents; replay validates their identities
and contents under FR-071 and FR-106.

A consumer that runs a call through the replay facade names none of these
units: it takes the context of that same run from `run_with_replay_context`
(FR-404), which builds requests only for the call's own items.

`PluginReplayContext::request(occurrence, proof_bounds, plugin, assignments)`
builds the `ReplayRequestWire` for one counterexample. It takes:

- the routed item's `OccurrenceKey` and the substituted `ProofBound`s of its
  extent, which the driver wrote into the FR-331 request item (FSpec FR-331
  "Items");
- the plugin's `BackendId`;
- the assignments that `read_plugin_assignments` returned.

| `ReplayRequestWire` member | Value | Source |
| --- | --- | --- |
| `profile_selections` | empty: the checked package's `profile_selections` rows are clause-profile laws (a role and a definition), not FR-071 semantic profile selections, so the context carries none | ADR-013 O-25, FR-071 |
| `package_id` | the emitted package's `package_id`, in `filament.package.semantic/v2` | FR-071, FR-098 |
| `sources` | the unit's own source reference, the one source the recompile reads | FR-071, FR-098 |
| `dependencies` | one entry per resolved library selection of the checked package (the package's direct `dependency_selections` and the libraries they import in turn, which the replay's recompile also needs), in ascending identity order: its `identity`, its `package_id`, and as `sources` the reference of the library source that `check` resolved for it (`CheckedUnit::libraries`) | FR-071, ADR-015 D-4 |
| `selected_function` | for a function-contract item, the qualified name of the function whose `declaration` occurrence the item names; for an application item, its record's owner | ADR-013 O-09, FR-062, FR-098, FR-121 |
| `occurrence_key` | the routed item's `OccurrenceKey`, its node as a `WireNodeId` | ADR-013 O-25, FR-071, FR-098 |
| `source` | `ReplaySource::Input(assignments)` | ADR-029 PL-7, ADR-013 O-25 |
| `obligation_identity` | the `process-provider` obligation identity below | ADR-013 O-09 |
| `backend` | the plugin's `BackendId` string | ADR-013 O-19, ADR-029 PL-5 |
| `state_environment` | empty: the FR-331 request carries no state environment, so the plugin run started from none | FR-071 |
| `evaluation_bounds` | the run's caller value, search, live-frame and storage bounds | FR-071, FR-255 |
| `stage_limits` | every FR-255 stage setting of the `CallerLimits` (`SettingLimits::bounds`) that a replay request carries: those replay consumes (FR-255 "Lifecycle caller-limit coverage") except `replay.input_bytes` (FR-071, FR-263). This covers the spine (`emit.output_bytes` included), library, admission, observation and `model_check.*` replay settings, so the replay compiles under the limits the package was compiled under and never under FSL's defaults. | FR-071, FR-263, FR-399 |
| `supplied_limits` | `None`. The call converts its arguments under the published supplied-value ceilings (FSpec FR-323 `limits.supplied`), because the compile takes no supplied ceilings and the FR-331 request carries none. | FR-071 |
| `object_environment` | `None`: canonical assignments carry no snapshot | FR-071, FR-098 |
| `declared_domains` | `DeclaredDomain::new(bound)` for each item proof bound, in the item's order | FR-071, ADR-014 B-4 |
| `byte_provision` | each source of `EmittedUnit::sources()` under its source identity labels, and each domain package document that `AdmittedModels` holds under its identity | FR-071, FR-278 |
| `documents` | the exact source invocation and selected pre-snapshot documents supplied to the context, together with the domain package documents from `AdmittedModels` | FR-071, FR-106 |

The request carries `s1.input_bytes` from the `CallerLimits`. FR-098 refuses
a request whose `s1.input_bytes` is above the `ReplayLimits` the driver passes
to `replay` (`LimitAboveReader`), and that refusal settles through
`settle::plugin_counterexample_record`. So the driver passes the
`ReplayLimits` of the same `CallerLimits` (`CallerLimits::replay`).

The `process-provider` obligation identity is the structural value of an
object with these members, compared by equality, with no hash.

- `declared_domains`: the item's proof bounds, in O-09's parity `bounds` form
  (`{"tag": "bounds", "entries": [{key, bound}]}`, with entries ascending by
  the encoded `key`);
- `node`: the occurrence key's node;
- `obligation_kind`: `value-validity`, the FSpec FR-290 capability kind that
  FSL FR-057 gives a Boolean predicate's claim;
- `occurrence_key`: `{ordinal, role}`;
- `subject_kind`: the string `process-provider`.

A process item has no CG obligation (ADR-029 PV-4 ruling 3), so FSL computes
this identity itself. The `subject_kind` tag keeps it distinct from every CG
obligation form. The structural rules are O-09's parity rules.

`request` checks in this order, and returns the first `PluginReplayRefusal`:

1. The occurrence key is neither the `declaration` occurrence of a checked
   function declaration nor the occurrence of a requirement record of the
   checked package: `UnknownOccurrence`, `missing_declaration`/`missing-name`.
   The refusal retains the key.
2. The item is a non-replayable item, as defined above: `NotReplayable`. The
   refusal retains the occurrence key.
3. A resolved library selection of the checked package has no library
   source that `check` resolved: `UnresolvedDependency`,
   `missing_import`/`missing-selection`. The refusal retains the entry's
   `identity`. This is the code FR-071-AC-5 gives a source reference with no
   provision. The step is a defensive check: the selections and
   `CheckedUnit::libraries` come from the same `CheckedUnit`, and `check`
   resolves every library it selects, so consistent inputs never reach it,
   and no acceptance criterion builds it.
4. Two proof bounds name the same `DomainKey`, which O-09 forbids
   ("no two entries having an equal `key`"): `DuplicateBoundKey`,
   `invalid_runtime_input`/`duplicate-member`. The refusal retains the key.
   Every other preimage member is a decimal string or a `u32`, so the
   encoder can refuse nothing else; if an invariant of the checked package
   fails here, `request` returns `Fault`, which carries an `InternalFault`
   (`runtime_invariant`/`established-invariant-broken`) and settles the item
   `failed`.

`PluginReplayRefusal::record(request_index, plugin)` settles the item and
names the plugin's `BackendId`:

- `NotReplayable` settles `inconclusive` with
  `InconclusiveCause::ReplayRefused(unknown_required_feature)` and keeps no
  replay result.
- Every other refusal settles `failed`. Its diagnostic goes in the outcome
  document, built by `PluginReplayRefusal::diagnostic(item_index)`, as for
  `PluginResultRefusal`.

`request` does not decode or verify the request it builds. `replay` reads it
through `decode_replay_request` (FR-071). Every later FR-071 and FR-098
refusal settles through `settle::plugin_counterexample_record`
(FR-289).

## Inputs

An FR-331 result from a process provider, the items routed to it, and the
package's byte provision for replay. For a counterexample, the inputs also
include the `CheckedUnit`, `EmittedUnit` and `AdmittedModels` of the
package's compile and the run's `CallerLimits`.

## Outputs

One FSL terminal record per routed item.

## Behavior

- FSL shall read every process-provider result with the typed FR-331 reader
  before it builds a terminal record from it.
- When a process provider reports a counterexample for a function-contract
  item or an application item, FSL shall replay it through layer-6 `replay`
  (FR-098) at the item's occurrence and settle the item `refuted` only if
  the replay reproduces it.
- For a refuted external-provider verdict, `ProviderVerdict` SHALL carry
  either mapped assignments for its counterexample or one typed
  unusable-counterexample reason, never both and never provider-supplied
  reason text. This contract does not add a reason to `proved` or `unknown`
  verdicts. The closed reason set is:

  | Reason | Meaning |
  | --- | --- |
  | `assignment-not-claim-parameter` | An assignment names a node that is not a parameter of the claim. |
  | `claim-parameter-unassigned` | A parameter of the claim has no assignment. |
  | `node-id-unresolved` | An assigned node id does not resolve in the package graph. |
  | `package-graph-unreadable` | The package graph cannot be read to map assignment ids. |
  | `parameter-value-kind-mismatch` | An assignment value has the wrong kind for its claim parameter. |

  The driver SHALL produce these reasons only from its typed assignment
  mapping checks. If multiple defects apply, the selected reason SHALL be
  the first in this order: unreadable package graph, unresolved node id,
  assignment to a non-parameter, missing claim-parameter assignment, then
  parameter value-kind mismatch.
- When FSL receives an unusable-counterexample reason, it SHALL settle the
  item `inconclusive` with cause `replay-parity`, skip replay, and write no
  counterexample or replay member. It SHALL attach one item diagnostic
  `{"code":"invalid_result","cause":"invalid-value","reason":R}`,
  where `R` is the reason spelling above. The existing FR-272 catalog pair
  `invalid_result`/`invalid-value` is used; this item diagnostic is distinct
  from a terminal record's disposition `diagnostic` and from the
  document-level `diagnostics` array.
- If the replay does not reproduce the counterexample, then FSL shall settle
  the item `inconclusive` with cause `replay_parity`, or with cause
  `replay_refused` and the refusal's catalog code when the replay refuses.
- When a third-party provider (a plugin) reports `proved`, FSL shall settle the item
  `proved` with the provider's `BackendId` and the certification `trusted`,
  linked or as a process.
- When a first-party process provider reports `proved` and no core checker
  accepts a certificate, FSL shall settle the item `proved` with the
  provider's `BackendId` and the certification `uncertified`. The
  registration's `ProviderParty` (FR-288) decides, never the transport.
- When a qualified-core certificate checker accepts an `analyze` engine's
  certificate, FSL shall settle the item `proved` with the certification
  `certified` and the checker's name.
- When an `analyze` engine with no qualified-core certificate checker
  reports a proof, FSL shall settle the item `proved` with the
  certification `uncertified` and the engine's name.
- The terminal record type shall hold a positive-check Kani `proved` that
  CG's C-09 map settles with the `bounded-proof` basis and certification
  `uncertified`, naming the backend. A zero-check, cover-unsatisfied or
  vacuous Kani outcome settles `inconclusive` with cause `kani_vacuous_proof`
  and has no proof basis or certification.
- FSL shall settle an SMT-route `proved` result's certification from
  FR-314's check alone, with no input from the cross-check.
- When an SMT result carries a cross-check verdict, FSL shall settle the
  result by the cross-check table, with the verdict as the `cross_check`
  member of each `proved` record.
- `read_plugin_basis`, `read_plugin_certification`,
  `read_plugin_inconclusive_cause` and `read_plugin_assignments` shall each
  accept exactly the wire values that "Reading a plugin result member"
  states for that reader.
- `read_plugin_basis` and `read_plugin_inconclusive_cause` shall refuse a
  member they do not accept in the order of steps 1 to 8 in "Basis and
  cause", returning the `PluginResultRefusal` that the steps name.
- `read_plugin_basis` shall refuse a core-only basis by its spelling alone,
  whatever its payload.
- `read_plugin_inconclusive_cause` shall refuse an FSL-only cause by its
  spelling alone, whatever its payload.
- `read_plugin_certification` shall refuse a member it does not accept in the
  order "Certification" gives.
- `read_plugin_assignments` shall refuse an entry it does not accept in the
  order "Assignments" gives.
- Each `PluginResultRefusal`'s diagnostic shall carry the FR-272 code that
  the diagnostics table gives.
- `PluginReplayContext::request` shall build each `ReplayRequestWire` member
  from the source that the replay-context table gives, and shall take no
  other input.
- When the occurrence names neither a checked function declaration nor a
  requirement record, or names a non-replayable item, or a resolved library selection
  has no resolved source (a defensive check), or two proof bounds share a
  domain key,
  `request` shall refuse in that order and return no request.
- When `request` refuses `NotReplayable`, FSL shall settle the item
  `inconclusive` with cause `replay-refused` and code
  `unknown_required_feature`, naming the plugin's `BackendId`, with no
  replay result.
- When a reader or `request` returns any other refusal, FSL shall settle the
  item `failed`, naming the plugin's `BackendId`, and shall put the refusal's
  diagnostic in the outcome document.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-290-AC-1 | A third-party provider's (plugin's) FR-331 result of `proved` for a routed non-hybrid item with a basis admitted for that item settles a terminal record with value `proved`, the provider's `BackendId` and certification `trusted`; for a hybrid claim, FR-290-AC-5's bounded-solver basis uses the coverage-checked hybrid settlement. The FR-281-AC-1 record's certification is `certified`, naming the EN-5 checker; FR-281-AC-4's record from EN-1 under partial-order reduction (no core checker), observed at `analyze` over an engine set holding EN-1, has certification `uncertified`, naming that engine; a positive-check Kani `proved` record built as C-09 has the `bounded-proof` basis and certification `uncertified`, naming the backend. A zero-check, cover-unsatisfied or vacuous Kani outcome settles `inconclusive` with cause `kani_vacuous_proof`, with no basis or certification. | Test (TC-774) |
| FR-290-AC-2 | A process-provider counterexample that replay reproduces settles `refuted`; one whose assignment replay evaluates to `true` settles `inconclusive` with cause `replay_parity`; one naming a parameter the function lacks settles `inconclusive` with cause `replay_refused`. | Test (TC-774) |
| FR-290-AC-3 | A process-provider result that fails the FR-331 reader builds no terminal record from its body, and its items settle as FR-291 states. | Test (TC-774) |
| FR-290-AC-4 | The text rendering (FR-298) of AC-1's plugin record shows `proved` with the label `trusted` beside it, and its JSON outcome document holds the certification `trusted`; the `uncertified` record renders with the label `uncertified` beside `proved`; the AC-1 positive-check Kani record renders `proved` with the label `uncertified` beside it. | Test (TC-774) |
| FR-290-AC-5 | `read_plugin_basis` reads `{"type":"exhaustive"}` as `Exhaustive`, `{"type":"bounded-complete","depth":4}` as `BoundedComplete{depth:4}`, `{"type":"inductive","depth":0}` as `Inductive{depth:0}`, `{"type":"bounded-solver","exhaustive":["time"],"horizon":{"denominator":"2","numerator":"5"},"jumps":3,"method":"delta-complete"}` as `BoundedSolver{DeltaComplete, 5/2, 3, {Time}}`, the same basis with `method` `"flowpipe-unrounded"` as `BoundedSolver{FlowpipeUnrounded, 5/2, 3, {Time}}`, and `{"type":"reduced","reductions":[{"parameters":{"proviso":"breadth-first-revisit"},"reduction":"partial-order","row":"invariant"},{"parameters":{"classes":[["a","b"]]},"reduction":"copy-swap","row":"hyper"}]}` as `Reduced` holding `PartialOrder{BreadthFirstRevisit}` then `CopySwap{[["a","b"]]}`. Non-hybrid proof bases other than `BoundedSolver`, passed to `TerminalRecord::from_plugin_proof`, settle `proved` with `trusted`, naming the plugin. A `BoundedSolver` is refused by `from_plugin_proof`; on a hybrid claim, it is passed to `hybrid_plugin_proof_record`, where coverage satisfying FR-250 settles `proved`, `trusted`, naming the plugin, and insufficient coverage settles `inconclusive` with `InsufficientHorizon` carrying the reported coverage. | Test (TC-774) |
| FR-290-AC-6 | `read_plugin_basis` refuses each of these, with the refusal and pointer given: <br>- each of the six core-only spellings with its valid FR-331 payload, and `{"type":"closed-form","extra":1}`: `CoreOnlyBasis` at `/basis/type` (the spelling is read before the members); <br>- `{"type":"replay-parity"}` and `{"type":"bounded_complete","depth":4}`: `UnknownSpelling` at `/basis/type`; <br>- `"exhaustive"`: `Malformed` at `/basis`; <br>- `{"depth":4}`: `MissingMember` at `/basis/type`; <br>- `{"type":7}`: `Malformed` at `/basis/type`; <br>- `{"type":"inductive"}`: `MissingMember` at `/basis/depth`; <br>- `{"type":"exhaustive","depth":3}`: `UnknownMember` at `/basis/depth`; <br>- `{"type":"inductive","depth":"3"}`, `{"type":"inductive","depth":-1}` and `{"type":"inductive","depth":9007199254740992}`: `Malformed` at `/basis/depth`; <br>- a `bounded-solver` with `method` `"dreal"` or `""`: `Malformed` at `/basis/method`; <br>- a `bounded-solver` with horizon `{"denominator":"1","numerator":"-1"}` or `{"denominator":"4","numerator":"2"}`: `Malformed` at `/basis/horizon`; <br>- a `reduced` whose first reduction is `symmetry` with one valid FR-382 declaration: `Unsupported` at `/basis/reductions/0/reduction`; <br>- a `reduced` whose first reduction is a `copy-swap` with the class `["a","a"]`: `Malformed` at `/basis/reductions/0/parameters/classes/0`. | Test (TC-774) |
| FR-290-AC-7 | `read_plugin_certification` accepts `"trusted"`. It refuses an absent member with `MissingMember` at `/certification`, `7` and `"vouched"` each with `Malformed` at `/certification`, and `"certified"` and `"uncertified"` each with `CertificationNotTrusted` at `/certification`. For a `proved` entry with `certification` `"certified"` and basis `{"type":"bounded-proof","checks":3}`, the driver's reading order returns `CertificationNotTrusted`. | Test (TC-774) |
| FR-290-AC-8 | `read_plugin_inconclusive_cause` reads: <br>- each payload-free spelling of its table as its variant; <br>- `{"type":"bound-reached","depth":7}` as `BoundReached{7}`; <br>- `{"type":"reduction-not-preserving","form":"liveness","reduction":"constraint"}` as `ReductionNotPreserving{StateConstraint, Liveness}`; <br>- `{"type":"constraint-reached","boundary_states":2}`; <br>- `{"type":"reduction-horizon","max_depth":5}`; <br>- `{"type":"memory-bound-reached","limit":"max_messages","states":3,"value":2}` as `MemoryBoundReached{MaxMessages 2, 3}`; <br>- `{"type":"instance-bound-reached","limit":"max_live_instances","states":1,"value":4}`; <br>- a `mapping-undetermined` with `row` `"r"`, `state_key` `{"key":"WzAsW11d"}` and an empty `prefix` as `MappingUndetermined`. <br>Each value it reads, passed to `TerminalRecord::from_plugin_inconclusive`, settles `inconclusive` with it. | Test (TC-774) |
| FR-290-AC-9 | `read_plugin_inconclusive_cause` refuses each of these, with the refusal and pointer given: <br>- `replay-parity`, `replay-refused` and `kani_vacuous_proof`, each also with an extra member, `stale-dependency` with its valid `requested` and `recompiled` members (FSpec FR-331-AC-34), and `invalid-request` with its valid `requested` and `certified` members (FR-127), and `transfer-not-preserving` and `premise-unproved` each with its valid FSpec FR-331 payload, and `{"type":"no-evaluated-case"}`: `FslOnlyCause` at `/cause/type`; <br>- `{"type":"closed-form","analysis":"edf"}`, `kani-vacuous-proof`, `scalar-agrees` and `bound_reached`: `UnknownSpelling` at `/cause/type`; <br>- each of the five causes of its `Unsupported` list, each with its valid FR-331 payload: `Unsupported`; <br>- a `reduction-not-preserving` with `form` `"fairness"`: `Unsupported` at `/cause/form`; <br>- `{"type":"constraint-reached","boundary_states":0}`: `Malformed` at `/cause/boundary_states`; <br>- `{"type":"memory-bound-reached","limit":"max_store","states":1,"value":1}`: `Malformed` at `/cause/limit`; <br>- a `mapping-undetermined` whose `state_key` is `"abc"`: `Malformed` at `/cause/state_key`; one whose `state_key` is `{"key":"a"}`: `Malformed` at `/cause/state_key/key`; <br>- a `mapping-undetermined` whose `prefix` is `[{"transition":{"type":"terminal-stutter"}}]`: `MissingMember` at `/cause/prefix/0/post_state`; <br>- `{"type":"no-instance","depth":1}`: `UnknownMember` at `/cause/depth`. | Test (TC-774) |
| FR-290-AC-10 | `read_plugin_assignments` reads `{"backend":"acme","counterexample":{"type":"assignments","values":[{"parameter":"<64 hex>","value":{"type":"integer","value":"0"}}]},"request_index":0}` as one `CanonicalAssignment` of that `WireNodeId` and `ExactInteger(0)`, and an empty `values` as no assignment. It refuses each of these, with the refusal and pointer given: <br>- `[]`: `Malformed` at `""`; <br>- an entry naming `transcript` with no `counterexample`, and an entry with no `counterexample`: `MissingCounterexample` at `/counterexample`; <br>- an entry with a valid `counterexample` and a `transcript`: `UnknownMember` at `/transcript`; <br>- one whose `counterexample` is `7`: `MissingCounterexample` at `/counterexample`; <br>- one whose `counterexample` has no `type`, and one whose `counterexample` is a `TemporalCounterexample`: `MissingCounterexample` at `/counterexample/type`; <br>- an entry with an `extra` member: `UnknownMember` at `/extra`; <br>- a counterexample with no `values`: `MissingMember` at `/counterexample/values`; <br>- a counterexample whose `values` is `{}`: `Malformed` at `/counterexample/values`; <br>- an element with no `value`: `MissingMember` at `/counterexample/values/0/value`; <br>- a `parameter` of 63 hex digits or with an uppercase digit: `Malformed` at `/counterexample/values/0/parameter`; <br>- a value `{"type":"integer","value":"07"}`: `Malformed` at `/counterexample/values/0/value`; <br>- a second element repeating the first's parameter: `Malformed` at `/counterexample/values/1/parameter`. | Test (TC-774) |
| FR-290-AC-11 | The diagnostic of each refusal kind in AC-6 to AC-10 carries the code and cause the diagnostics table gives, `Malformed` and `MissingCounterexample` the cause of their case. Its detail names the result item index, the received spelling or JSON kind, and, for every `invalid_result` cause, `document_pointer`: the refusal's pointer, such as `/basis/type` for `CoreOnlyBasis`; `CertificationNotTrusted`'s also names `expected` `trusted` and `actual` the received value. A refused member's item settles `failed`, naming the plugin, with no diagnostic in the record. | Test (TC-774) |
| FR-290-AC-12 | Take a unit compiled through `parse`, `select`, `check` and `package` whose Boolean function `p(x: Int[0, 9])` returns `x > 3`, and whose `Integer` function `q(x: Int[0, 9])` returns `x + 1`. Build the context from its units and limits. <br>- For the function-contract item at `p`'s `declaration` occurrence with assignment `x = 0` (a hand-built item: FSL's request writer writes no item at a `declaration` occurrence), `request` gives a `ReplayRequestWire` whose members are those of the replay-context table: `sources` the unit's one source, `selected_function` `p`, `occurrence_key` `p`'s `declaration` occurrence, `backend` the plugin's identity, `declared_domains` the item's proof bounds, an empty state environment, no object environment, and a byte provision holding the unit's source. `replay` of it settles the input arm reproduced with category violation, and `settle::plugin_counterexample_record` settles `refuted`, naming the plugin. <br>- The same item with `x = 5` settles `inconclusive` with cause `replay-parity`. <br>- For the application item of `q`'s `x + 1` with assignment `x = 9`, `request` gives a request whose `selected_function` is `q` and whose `occurrence_key` is the item's; `replay` of it settles `inconclusive` with cause `Verdicts` (`violation`/`success`) and evaluated value `true`, the application claim's Boolean (FR-098 "Application claim: the observation"; `9 + 1` is `10`, inside the result bound `Integer`), as FR-098-AC-22 states for the same request, and the item settles `inconclusive` with cause `replay-parity`, naming the plugin. | Test (TC-774) |
| FR-290-AC-13 | The `process-provider` identity for node `11` repeated 32 times, occurrence `{"ordinal":0,"role":"declaration"}`, and one bound `integer_range` 0 to 9 at `DomainKey::Node` `22` repeated 32 times with an empty path, is the tuple `declared_domains` = `bounds` with the one entry (`DomainKey::Node` `22` repeated 32 times, empty path; `integer_range` lower `0`, upper `9`), `node` = `11` repeated 32 times, `obligation_kind` = `value-validity`, `occurrence_key` = (`declaration`, ordinal 0), `subject_kind` = `process-provider`, and two identities are equal exactly when these tuples are equal. With no bound, the tuple has an empty `bounds` entry list and no other difference. AC-12's request for `p` carries the identity of its item's tuple. | Test (TC-774) |
| FR-290-AC-14 | The context built with `CallerLimits` whose `s1.tokens` is 200000, whose `library.definitions` is 9000, and whose evaluation bounds admit the call gives a request whose `stage_limits` holds `s1.tokens` 200000 and `library.definitions` 9000 and whose `evaluation_bounds` match the run. Every other stage setting a replay request carries is at its bound, no entry names a setting it does not carry, and evaluation bounds contain no kernel work-unit setting. `request` refuses each of these, in this order: <br>- an occurrence key that is no function declaration and no record of the package: `UnknownOccurrence` (`missing_declaration`/`missing-name`); <br>- a state clause's `operation-contract` record: `NotReplayable`, which comes before `DuplicateBoundKey` for the same call when the record's call also carries two proof bounds at one `DomainKey`; <br>- for `p` with two proof bounds at one `DomainKey`: `DuplicateBoundKey` (`invalid_runtime_input`/`duplicate-member`). <br>Each refusal other than `NotReplayable` settles the item `failed`, naming the plugin. | Test (TC-774) |
| FR-290-AC-15 | Take FR-290-AC-12's unit with `function r using v(x: Int[0, 9]): Integer pure { 10 mod x }` added. <br>- For the application item of `r`'s `10 mod x` with assignment `x = 0`, `request` gives a request whose `selected_function` is `r`, whose `occurrence_key` is the item's `expression` occurrence and whose `obligation_identity` is the `process-provider` identity of that node and occurrence; `replay` finds the application undefined, settles the input arm reproduced with category violation, and `settle::plugin_counterexample_record` settles `refuted`, naming the plugin. <br>- The same item with `x = 3` (`1`) settles `inconclusive` with cause `replay-parity`. <br>- For the application item of `p`'s `x > 3` with assignment `x = 0`, the item settles `inconclusive` with cause `replay-parity`, while AC-12's function-contract item of `p` with the same assignment settles `refuted`. <br>- The same item of `r` with `x = 12` settles `inconclusive` with cause `replay-refused` and the code `invalid_runtime_input` (`WrongValueKind`). <br>- Over a unit holding FR-395-AC-12's operation `body` (`body renamed using v on Config::ConfigVersion::add(n) { n + deref(self).versionNumber }`), `request` for the `value-validity` item of its `+`, whose owner is the function the checker synthesizes from the `body`, refuses `NotReplayable`, and the item settles `inconclusive` with `ReplayRefused(unknown_required_feature)`, naming the plugin. | Test (TC-774) |
| FR-290-AC-16 | FR-314-AC-1's accepted bounded certificate, its SMT `proved` result handed with Z3 verdict `Proved`, settles `proved`, `certified`, `cross_check` `{tool: "z3", verdict: Proved}`; with Z3 verdict `Refuted`, `proved`, `certified`, `cross_check` verdict `Refuted`; with Z3 verdict `Inconclusive`, `proved`, `certified`, `cross_check` verdict `Inconclusive`. The same result with no certificate (`uncertified`) and Z3 verdict `Proved` settles `proved`, `uncertified`, `cross_check` verdict `Proved`; with Z3 verdict `Refuted`, `inconclusive`, `CrossCheckDisagreement { tool: "z3", primary: Proved, cross_check: Refuted }`. If FR-314 rejects a supplied certificate, `CertificateRejected { rule, at }` remains the terminal cause for every Z3 verdict. A cvc5 result of `incomplete`, `failed` (a failed tool run included), `unsupported` or `declined`, with each Z3 verdict, settles as cvc5's result with no `cross_check` and no refusal. An `inconclusive` that the core settles on its own account, `replay-parity` for a counterexample that fails replay, keeps its own cause with no `cross_check` whatever Z3 says; the `SolverInconclusive` rows below apply only to the `inconclusive` cvc5 itself returns. When the cvc5 proof claim (`Proved`) disagrees with Z3 `Refuted` or `Inconclusive`, the FR-621 item retains both verdicts in its `smt-cross-check-disagreement` note; its FR-331 record carries no `cross_check` member. A reproduced counterexample with Z3 verdict `Proved` settles `inconclusive`, `CrossCheckDisagreement { primary: Refuted, cross_check: Proved }`, and with Z3 `Refuted` settles `refuted` with no `cross_check`. A cvc5 `inconclusive` (`SolverInconclusive`) with Z3 `Proved` or `Refuted` settles `inconclusive`, `CrossCheckDisagreement { primary: Inconclusive, cross_check }`, and with Z3 `Inconclusive` keeps `SolverInconclusive` with no `cross_check`. Each result with no cross-check and a `cross-check-absent{tool}` warning settles cvc5's value and certification, with no `cross_check` and the warning kept. A temporal SMT run stopped by the configured memory ceiling (`StoppedAtMemoryLimit`) uses FSL primary `SolverInconclusive`: Z3 `Proved` or `Refuted` settles `inconclusive`, `CrossCheckDisagreement { primary: Inconclusive, cross_check }`; Z3 `Inconclusive` keeps `SolverInconclusive` with no `cross_check`. A solver stop status other than `StoppedAtMemoryLimit` (`StoppedAtInputLimit`, `StoppedAtWallClockLimit`, `StoppedAtOutputLimit`, `MalformedResponse`, `ProcessFailed`, `Cancelled`, and `MissingTool`) keeps the AnalyzeRun record as it is, and a `proved` or `refuted` record under any of those statuses is refused with `NonProofPrimaryMismatch`. Each record serializes (FR-286) with `cross_check` and `cross-check-disagreement` in FSpec FR-331's spelling, and reads back equal. | Test (TC-774) |
| FR-290-AC-17 | The SMT row (FR-127, FSpec FR-354-AC-2 to AC-4): FR-314-AC-1's accepted bounded certificate settles `proved`, `certified`; the same proof with no certificate, and with one step's rule replaced by `hole` (`Unverifiable`), settles `proved`, `uncertified`; FR-314-AC-2's certificate with its query encoded at depth 2 settles `inconclusive`, `CertificateRejected { rule: QueryMismatch, at: Unrolling }`, never `proved`; each `proved` record carries exactly one certification and names the SMT backend's `BackendId`. | Test (TC-774) |
| FR-290-AC-18 | `read_plugin_basis` reads `{"type":"bounded-solver","exhaustive":[],"horizon":{"denominator":"1","numerator":"10"},"jumps":0,"method":"unclassified"}` as `BoundedSolver{Unclassified, 10, 0, {}}` and `{"type":"inductive-solver","method":"inductive-enclosure"}` as `InductiveSolver{InductiveEnclosure}`, each settling `proved`, `trusted` on a hybrid claim it covers; it refuses a `bounded-solver` with `method` `"inductive-enclosure"` and an `inductive-solver` with `method` `"delta-complete"`, each `Malformed` at `/basis/method`; a `bounded-solver` without `exhaustive` is `MissingMember` at `/basis/exhaustive`, and one with `exhaustive` `["time","time"]` or `["positions"]` is `Malformed` at `/basis/exhaustive`. `read_plugin_inconclusive_cause` reads `{"type":"insufficient-horizon","exhaustive":["time"],"horizon":{"denominator":"1","numerator":"1"},"jumps":1}` on FR-447's `SlowEnough` as `InsufficientHorizon{1, 1, {Time}}`, and the same cause on an FR-468 refinement item is `Malformed` at `/cause/type`. | Test (TC-774) |
| FR-290-AC-19 | For a routed hybrid claim, `read_plugin_hybrid_counterexample` reads a process-provider `refuted` entry's FSpec FR-193 `hybrid-counterexample` into the same typed `HybridCounterexample` represented by its named wire trace; exact replay that reproduces it settles `refuted` with that counterexample, while `NotReproduced` and `NotExact` settle through FR-450's distinct `ReplayParity(DisagreementCause::HybridTrace(...))` arms, each preserving it. The shared `DisagreementCause` codec round-trips those arms when given the checked model bound to the routed claim; a missing model context is refused for a hybrid-trace cause. A malformed hybrid trace is refused before a terminal record is built; the hybrid-counterexample arm on a non-hybrid claim is malformed. | Test (TC-1221) |
| FR-290-AC-20 | A refuted external-provider verdict whose counterexample is unusable for one of the five reasons above yields exactly that closed reason in `ProviderVerdict`, never provider text or a partial assignment; FSL settles the item `inconclusive`/`replay-parity` without replay or a counterexample and writes exactly one item diagnostic with code `invalid_result`, cause `invalid-value` and the reason spelling. When defects coexist, the selected reason follows the declared priority: package-graph-unreadable over node-id-unresolved; node-id-unresolved over assignment-not-claim-parameter; assignment-not-claim-parameter over claim-parameter-unassigned; and claim-parameter-unassigned over parameter-value-kind-mismatch. Mapped assignments continue through replay, and a reproduced violation still settles `refuted`. | Test (TC-774) |
| FR-290-AC-21 | For an accepted temporal SMT bounded certificate, Z3 cross-checks its one query. For an accepted temporal SMT inductive certificate, Z3 cross-checks both its base and step queries. Across either query set the verdict is `Proved` exactly when every query is `unsat`; the first `sat` short-circuits to `Refuted`, even if another query returned `unknown`; otherwise the verdict is `Inconclusive`. The terminal result follows the FR-290-AC-16 table. If Z3 is unconfigured, its binary is missing, or it fails to start on any query, no partial verdict is used and the cvc5 settlement retains `cross-check-absent{z3}`. | Test (TC-1642) |
| FR-290-AC-22 | A first-party process hybrid provider's `bounded-solver` proof with no accepted certificate settles `proved`, `uncertified`, and a third-party one's settles `proved`, `trusted`. `read_plugin_certification` with party `ThirdParty` accepts `trusted` and refuses `uncertified` with `CertificationMismatch`; with party `FirstParty` it accepts `uncertified` and refuses `trusted` and `certified` with `CertificationMismatch`. | Test (TC-774) |

## Dependencies

- ADR-029 PL-1, PL-4, PL-5, PL-7: the plugin forms, the result rules and the
  trusted label; rulings RU-4.
- ADR-011 §4, FB-07: checked objects and replay.
- ADR-013 O-16, O-24: categories and terminal records.
- [FR-288](FR-288-build-the-registry-from-provider-manifests.md): `BackendId`.
- [FR-289](FR-289-keep-results-unchanged-by-provider-installation.md): the meaning invariant.
- [FR-098](FR-098-execute-a-replay-request.md): replay.
- [FR-298](FR-298-render-outcomes-and-views-from-typed-values.md): rendering.
- [FR-062](FR-062-implement-checked-family-contract.md): requirement records and their owner.
- [FR-057](FR-057-admit-shared-capability-kinds.md): the claim-form table, under which a `Value` function declaration carries no claim of its own.
- [FR-121](FR-121-locate-a-function-call-site-through-the-replay-facade.md): the function-contract subject.
- [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md): witness value text.
- [FR-071](FR-071-implement-typed-replay-request.md): the replay request the context builds.
- [FR-278](FR-278-parse-select-check-and-package-as-library-operations.md): the units the context is built from.
- ADR-013 O-09, O-19, O-25: obligation identity, backend identity, the packet members.
- FSpec FR-305: the plugin forms; FSpec FR-462: the `filament.plugin-wire/v1`
  wire; FSpec FR-331: results, their wire spellings and the `certification`
  member; FSpec FR-354: the SMT route's certification; FSpec FR-272: the
  refusal codes.

## Overlap

The driver repository owns the plugin host, `filament-plugin-host`: starting
the process, reading frames and adapting a plugin to the `Provider` trait.

## References

- QSL-393 (V1-A06a): the plugin wire.
- QSL-390 (ARCH-50): owner ruling 4 and RU-4, recorded on the ticket.
- FSpec FR-305, FR-462, FR-354 (STD-141): the FSpec half.
- QSL-390: ruling RU-6 (`uncertified`), recorded on the ticket.
