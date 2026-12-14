---
id: ADR-039
title: "Split fsl-replay into layered crates behind one facade"
type: ADR
relationships:
  - target: ix://agent-ix/filament-spec-language/ADR-011
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-010
    type: depends_on
---
# ADR-039: Split fsl-replay into layered crates behind one facade

## Status

Accepted; the split is carried out. The current crate map is the README `## Crates` section; the open gaps are listed under "Implementation status" below.

Accepted, 2026-12-09 (QSL-4407). Proposed 2026-12-04. Refines the layer-6 row of ADR-011 section
6.1: `fsl-replay` stays the one crate that consumers name, and its body moves
into the crates below. Amended 2026-12-10 (QSL-4421): the outcome document
crate, settled cut 2, criterion 3 and the extraction plan. Amended 2026-12-10
(QSL-4425): settled cuts 1 and 2 keep `protocol_analysis` in the engine rank.
Amended 2026-12-10 (QSL-4421): the rows for the certificate data that base
modules read. Admitted context transport is generic in the spine lifecycle;
the admitted facade owns its context accessors and refusal-to-outcome adapter,
keeping production references directed from admitted into spine.

The timed forward-closure checker and its embedded tests live in
`certificate::timed_explore` at rank 2. Its timed model inputs remain rank 0;
`timed` retains only shared timed-model helpers. Existing callers import the
checker from its certificate owner. FR-1051 continues to classify the checker
file as checker code.

## Implementation status at audit head eefc19b6

The zero-cycle and one-class-per-crate constraints remain targets. They are
not claims about the current tree: the measured base SCC has 10 modules and
the engine SCC has 4; upward and sideways references are zero. The base also
contains 39 checker, 47 settling, 13 out-of-scope and 107 producer-class
files; the engine contains 8 checker-class files; certificate-check contains
311 checker, 4 settling and 16 producer-class files. These are implementation
gaps against the class and cycle targets.

The facade target remains at most 20 `pub use` lines, but its source currently
has 262. The facade source also contains inline definitions and macros, so
“re-exports only” is a target description, not the current implementation.
The rank-2 row's statement that execution, diagnostics and settlement remain
above it does not describe current file classes: that crate includes producer
`execute`, `request` and `hybrid` files and settling files. No class rule is
changed by this note.

The older text below describing an open protocol-engine edge and temporary
`engine-homes.toml` edges is superseded by the current graph: the edge is
closed, and those temporary edges are not recorded. The current path table
for `RefinementWitness`, `RefinementWitnessError` and retired
`step_view_over` agrees with the consumer audit. ADR-040 D-2 / FR-059's engine
base consumers remain a cross-record exception to the generic external-crate
stop rule below; no additional exception is created here.

## Context

`fsl-replay` holds 59 top-level modules and about 442,000 lines. One cycle of
36 modules holds 417,000 of those lines, so no part of it can be built, tested
or reviewed alone, and a change to any module rebuilds all of it. The cycle
exists because result and envelope types name the engines that fill them, and
the engines name each other. `spec/architecture/replay-split.toml` maps every
module to one planned crate and `arch-lint crate-split` counts the references
that point upward or sideways across a planned boundary. The current counts
are the `[ratchet]` table in that file.

## Decision

### Crates and ranks

A crate may refer only to crates of a lower rank. The planned crates, lowest
first:

| Rank | Crate | Holds |
| --- | --- | --- |
| 0 | `fsl-replay-base` | The envelopes: result, witness, proof-result (including `proof_result::axes`), plain request member types, request-independent limits and identity types, wire shapes, and shared canonical model-key admission (`product_action::key_scope`); `target::FrameOperation` is owned here and re-exported by `witness`; the hybrid counterexample, its codec and the exact real numbers it holds (`hybrid_replay::{counterexample, locus, poly, real, trace}`) |
| 1 | `fsl-replay-spine` | Compile and consume decoded request data, the spine stages, call sites, object environments, object-reference witness construction and generic emitted-unit lifecycle |
| 2 | `fsl-replay-certificate-check` | Independent certificate checkers, request decoding and the admitted `ReplayRequest`, B-11 recompilation and refusals, replay subject construction and plugin evidence reading. Execution, diagnostics and settlement remain above this crate. The [physical plan](../architecture/replay-certificate-check-split.toml) measures its module cycles. |
| 3 | `fsl-replay-engine` | The producers: `execute`, `model_check`, `refinement`, `composite`, `statistical`, `protocol_analysis`, `scalar` and the other analyses; the compile entries (`compile_entry`), which return the recompile's `ReplayRefusal` |
| 4 | `fsl-replay-clause`, `fsl-replay-settle` | The clause runner, including frame and state-clause replay callers, state-clause outcome derivation and the canonical atom printer (`canonical_atom`); settlement of results, including the same-run plugin replay context (`call_replay_context`). Equal rank, no reference between them (see the extraction plan) |
| 5 | `fsl-replay-outcome` | The outcome document reader and writer, which assembles documents from spine, engine, clause and settlement values |
| 6 | `fsl-replay-planner` | The planner, which reads outcome documents |
| top | `fsl-replay` | The facade: re-exports only |

The plain request members are envelope data. At certificate rank,
`request::decoder` owns `ReplayRequestWire` and the admitted `ReplayRequest`.
Only a successful decode can construct the latter. It binds the source or
checked-package route and the input allowance used for byte measurement.
Execution checks both after polling cancellation. The facade keeps its
existing paths and wire-taking frame and state-clause entry points. Spine
operations consume the individual members they need.

The accepted residual cycles remain a design gap, not a change to the
zero-cycle target. The QSL-4426 measurement recorded at source `eefc19b6`
(r15107) found one base-rank SCC containing `certificate`,
`exact_probabilistic`, `model_check`, `outcome`, `probability_certificate`,
`proof_result`, `protocol_analysis`, `refinement`, `result` and `statistical`
(10 modules), and one engine-rank SCC containing `execute`, `model_check`,
`protocol_analysis` and `spine` (4 modules). The seven other replay roots were
singletons. Upward and sideways references were both zero. These measured
residual SCCs remain open decomposition work; no cycle allowance is added.

The checker sits below the engine because the engine calls it: the producer
hands its run to the checker, which shares nothing with the producer's
internals (CE-7, CF-3 and CF-6 of the independent-checker design). Behaviour
submodules of a result type (`proof_result::plugin*`, `witness::derivation`,
`result::wire::replay`) belong to settle and are mapped by path
in `replay-split.toml`. The plugin member reader `proof_result::plugin_read`
belongs to the certificate rank instead (QSL-4425): the hybrid provider reads
its entries with it, and it names checker types of `hybrid`. A behaviour submodule goes up whole only for types it
defines. An inherent method on a lower-crate type either moves down with its
type, when it needs only lower items, or becomes a free function or an
extension trait in the higher crate. Decision tables (settlement, soundness,
coverage) stay in the crate that owns the decision. Only wire codecs,
invariant-guarding constructors and a number type's own arithmetic move down
with a data type. That arithmetic is what defines the type's equality and
order and the rest of its number library, including sign determination and
root isolation, even where a higher crate is the only caller.

The hybrid counterexample vocabulary and its codec
(`hybrid_replay::{counterexample, locus, trace}`) are base-owned, with the
trace admission that the reader runs. A counterexample holds exact real
numbers whose equality is algebraic (a common factor and root refinement), so
the exact real-number library (`hybrid_replay::{real, poly}`) is base-owned
arithmetic too, including the sign determination and root isolation that the
exact replay calls. All five files stay under `hybrid_replay/**` and stay
FR-1051 checker-class code. No verdict, settlement or replay decision moves
down; rational functions (`hybrid_replay::rat_func`) stay in the certificate
rank.

`result::identity_admission` is base codec support alongside `CauseCodecError`:
it owns the request-funded canonical identity reads and comparisons used by
result producers. `result::wire`, the `DisagreementCause` codec, is base too: it
names nothing above base once it reads `hybrid_replay::counterexample`. Only
`result::wire::replay`, which serializes a replay result through the spine and
protocol analysis writers, remains in settle.

The clause-specific frame and state-clause replay adapters live in
`fsl-replay-clause::wire_replay`, with their original bodies and facade
signatures. Clause report assembly belongs to the clause rank. The shared
witness walk in `fsl-replay-engine::model_check::derivation` also serves
`execute::state_clause`, so its derivation and decisive-stop operations stay
at engine rank. Clause callers consume that same walk through the minimum
criterion-3 interface; they do not copy it or introduce an upward engine edge.
`Derived` keeps its fields private and transfers its existing basis and record
through one consuming operation. The engine retains its independent separation
helpers. Clause and settlement remain equal rank, with no dependency between
them, including test dependencies.

The verdict vocabulary (`Execution`, `ResultLabel`, and `Truth`) is base-owned
data in `proof_result::verdict_label`; `model_check::settle` retains its facade
re-exports. The state-graph terminal payload (`StateGraphRecord`, `RunEnd`, and
`GraphUndefined`) is also base-owned in `proof_result::state_graph_record`,
while its `InstanceRecord` implementation remains in the engine. The
`model_check::graph_settle` and `model_check::state_graph` paths remain as
compatibility re-exports. FR-1051's class-by-file assignment is unchanged.

The protocol, subject and candidate data of a refinement (the step view's
values, the subject openers' inputs, systems record and refusals, and the
candidate lasso rows) are base-owned in `refinement::vocabulary`. The step
view, the openers and the lasso check stay at their ranks. The file stays
under `refinement/**` and stays FR-1051 checker-class code.

The zone certificate's plain data (`StateGraphPart`,
`StateGraphCertificateForm`, `NonZeno`, `UNDEFINED_POSITION_STATE`,
`ProductMark`, `SilentMove`, `Components` with its non-recursive `Clone`,
`PartialEq`, `Debug` and `Drop`, `ComponentReason`, `AcceptanceSet`,
`FairnessMember`, `CertEdge`, `DivergenceWitness`, `DivergentTarget`) and the
aLU bounds `LuBounds`, without an `Exact` bound, are base-owned in
`certificate::zone_certificate::vocabulary`. `ZoneCertificate`, `CertNode`, the
zone, and the certificate's wire codec, retention and sizing stay at the
certificate rank. The file stays under `certificate/**` and stays FR-1051
checker-class code.

The data an engine writes for a refinement and its checker reads is base-owned
too: `Taken`, `CandidateStep`, the protocol paths, `StepResult` and
`StepVerdict` (`refinement::failure::vocabulary`); `RefinementPosition`,
`ConcreteStep`, `ProtocolStateRelation` and `ProtocolRelationError`
(`refinement::step::vocabulary`); `HistoryValues` with its canonical key
(`refinement::history::vocabulary`); `CertifiedPosition`, `CertifiedEdge` and
`SimulationCertificate` (`certificate::simulation::vocabulary`); and the zone
certificate's `RefinementPart`. The step checks, the history updates and the
certificate checkers stay at the certificate rank. These files stay under
`refinement/**` and `certificate/**` and stay FR-1051 checker-class code.

The outcome vocabulary that lower crates use (locus, diagnostic, item label,
counterexample wire) belongs to the base crate, and so do `outcome::accounting`
and `outcome::engine` (the rank ADR-040 gives an engine outcome type), the zone
engine's outcomes included. The rest of `outcome` is the rank-5 document crate.
The plain refusal causes `MalformedOperationReason` and `PackageReadRefusal`
are base-owned in `execute::refusal::causes::vocabulary`; `causes.rs` retains
their existing re-exports, while `ReplayRefusal` and its decision behavior stay
at the certificate rank.

### Settled cuts (QSL-4407)

Accepted with these three cuts, taken from ADR-040 and ADR-043:

1. The replay checker files of `model_check` (`replay`, `refinement_replay`,
   `hyper_replay`, `finite_hyper_replay`, `graph_replay`, `race_replay`,
   `graph_evidence_read`), all of `refinement`, and `contract_check` move
   from the engine rank to the certificate rank, so each crate holds one
   FR-1051 class. The B-11 service items they name in `execute` (`ReplayRefusal` with its remaining field types,
   `request_limits`, `recompile`,
   `recompile_with_temporal_selections`) and the B-12 module `not_digitisable`
   move down with them, together with `model_check::graph_hyper`. The moved
   services stay FR-1051 producer code that checker code may name; the
   certificate rank holds checker code and these services only.
   `protocol_analysis` stays in the engine rank (QSL-4425): FR-1051 classes it
   as producer and out-of-scope code, and `protocol_analysis/settle.rs`
   settles results without a checker. The engine-rank producer `protocol_witness`
   builds the protocol refinement record. The facade exports its witness
   and error at the root. The protocol engine uses the step view in
   `fsl-engine-kernel`. Removing the unused second implementation from
   replay leaves no checker-to-engine re-export in `refinement.rs`.
2. At the audit head, the protocol-engine edge to the replay-engine rank is
   closed. `realize.rs` and `refinement_kernel/step_view.rs` name the base-owned
   `protocol_analysis::arena`; no temporary edge for them is recorded in
   `engine-homes.toml`. The older open-edge sentence is retained here only as
   the accepted cut history, not as the current graph. The placement rule for
   `ReplayRefusal`, `CauseCodecError` and base-owned payloads remains unchanged.
3. The certified item carries the emitted package, so that
   `zone_certificate.rs` stops calling `emit_checked` (QSL-4442, QSL-4425).

The facade owns the 95 clause exports and the three protocol structure
exports in its inline `spine` module. The rank-1 crate depends on neither
higher module. The independent certificate root has no upward or sideways edges.

### Criteria for placing a boundary

1. A reference from a lower crate to a higher or equal one is a violation. A
   cut is made by moving the item down, by remapping the referencing
   submodule up, or by inversion: the higher crate keeps its type and the
   lower one carries a payload that belongs to the lower crate.
2. A type moves down only if the types of its fields stay in its own crate or
   below. A type that would carry more than 20 field types along, or whose
   fields reach a higher crate, is inverted instead.
3. A move changes no behaviour: bodies are identical apart from paths, and
   the old path keeps working through `pub use` unless the path table below
   explicitly retires it. An item may widen from
   `pub(crate)` or `pub(super)` to `pub` only when a higher split crate names
   it. A widened item is `#[doc(hidden)]`, is listed in
   `replay-split-items.toml` with `widened = "<calling crate>"`, and is never
   re-exported by `fsl-replay`. No path becomes reachable from `fsl_replay`
   that was not reachable before. An evidence token that only a checker may
   construct (`ReproducedTimedChain`) is never widened: the base crate carries
   a payload instead.
4. The path-consumer list (`replay-path-consumers.txt`) does not change; the
   facade re-exports every public path except an explicit retirement below.
5. Each group's move and its extraction into its package land together. An old
   public module path to a type that moved inside one package counts the
   type's members twice in the public-surface inventory.

### Public path decisions for rank 2 (QSL-4425, QSL-4428)

The 2026-12-12 decision supersedes C14 for the two witness names. The
protocol kernel owns the only step walker. Re-exporting it from the facade
would introduce a dependency cycle with `fsl-engine-kernel`.

| Previous path | Decision | Current path |
| --- | --- | --- |
| `fsl_replay::refinement::RefinementWitness` | Retain both paths | Same nested path and `fsl_replay::RefinementWitness` |
| `fsl_replay::refinement::RefinementWitnessError` | Retain both paths | Same nested path and `fsl_replay::RefinementWitnessError` |
| `fsl_replay::refinement::step_view_over` | Retire | `fsl_engine_kernel::model_check::refinement_kernel::step_view_over` |

The consumer audit for QSL-4428 found no remaining callers of the retired
path in these three repositories.

| Repository and revision | Consumer and destination |
| --- | --- |
| filament-spec-language `4f864735` | `fsl-engine-protocol/src/protocol_analysis/step_view.rs` already calls `fsl_engine_kernel::model_check::refinement_kernel::step_view_over`. The old facade held the redundant definition and export only. |
| filament-contract-codegen `882ab982` | No reference to `step_view_over`. No caller to migrate. |
| filament-driver `a9ab56f9` | No reference to `step_view_over`. No caller to migrate. |

### Targets

- `lib.rs` of the facade has at most 20 `pub use` lines.
- Zero upward and zero sideways references across crate boundaries.
- Every crate is at most 100,000 lines, except `fsl-replay-certificate-check`.

### Ratchet and stop rule

`[ratchet]` in `replay-split.toml` is the count reached so far and may only
fall. `arch-lint crate-split` fails when a count rises above the ratchet, when a
crossing item has no class in `replay-split-items.toml`, when a class
contradicts the item's fields, or when `replay-path-consumers.txt` is wrong. A
cut series stops, and is reported instead of continued, when two consecutive
commits each lower `items_upward`
by fewer than 5, or when a cut needs a file that another open pull request
changes.

`arch-lint crate-split` also guards the widened items of criterion 3. It fails
when a package other than `fsl-replay` and `fsl-replay-*` depends on a split
crate, when `fsl-replay` re-exports a widened item, when a widened item has no
caller in the crate its row names, and when a widened item is not listed as a
row of `replay-split-items.toml` with that crate.

During a staged extraction, higher code still physically in `fsl-replay`
uses that actual package name in its widened row. The guard resolves each
non-test caller's lexical module and item against the selected ownership
plan's longest prefix and requires a rank above the defining split crate.
This includes inline modules and item-specific base prefixes inside a higher
parent; a facade import alone does not establish a caller. No rank is assigned
to the facade as a whole, and unclassified callers cannot justify widening.
Hidden definitions still belong to physical split crates, and the facade
must not re-export them. Existing bare-name method and field matching remains
unchanged, subject to the occurrence's rank when it is in the facade.

### Extraction plan (QSL-4421)

The base and spine extractions form one change. Its first extraction commit
registers the base package and leaves the base and retained facade independently
compiling. The spine follows in the same change, with the base, spine and facade
each independently compiling under their own default features. The lower roots
register defining modules; the existing public facade paths are preserved by
explicit exports, never by copying the facade export list into a lower root.

The physical move starts only when the four source checks on landed code find
no higher inherent blocks on base types, no engine-used data outside its base
owner, no base test modules naming higher items, and no base references through
higher root exports. Affected source claims must also be released. Preparing
manifests, module registrations and inactive guard data does not establish any
of those conditions or activate an empty package.

At the base cut, compiler privacy errors identify the crate-private items
actually used by higher code. That evidence produces one machine-readable
list, used both for the guard's widened-item rows and for the change's evidence;
each row names the item and its actual higher calling package. Regenerate the
list from the compiler evidence rather than maintaining a preliminary private
inventory or editing its rows by hand. State its count in the change. Widen
only those items under criterion 3; an item without a higher user stays
crate-private. Checker-only evidence construction remains above the payload
boundary.

Test fixtures stay with their owning tests. Helpers needed across the new
boundary are exposed only through the existing explicit `test-support` feature,
never by enabling test support in shipped dependency edges. Forward the
facade's existing extraction feature to its spine owner without enabling it
by default. Source, fixture includes, manifests, layering and split ownership
data change with their definitions. The base and spine have zero upward and
sideways cross-boundary references. Measure the largest strongly connected
component separately in each crate root. A module cycle cannot cross the
crate boundary. Use the measured size in each root, check its membership
against the original 19 modules and remove newly cyclic modules in the cut.
Transfer existing size allowances by path only with the sites that moved.
No root-surface snapshots, fingerprint pins or relocation inventories are
introduced by this extraction. The live path-consumer check and the public
facade guarantee remain in force.

**Sideways references left by the outcome split.** All are the clause runner
reading settlement.

| Item | Step that removes it |
| --- | --- |
| `result::wire::decode_state_value`, `result::wire::encode_state_value` | The state value codec moves to the base crate |
| `model_check::derivation::Derived`, `decisive_stop`, `decisive_package_stop`, `derive_separating_witness`, `derive_package_separating_witness` | The shared engine witness walk serves engine separation and clause reports. Its single definition stays at rank 3; the clause at rank 4 calls the criterion-3 interface directly. Clause and settle stay at the same rank and have no edge between them. |

**The outcome split inside `fsl-replay`.** The base vocabulary is in
`outcome::{call_record, call_site_refusal, counterexample, diagnostic,
front_end_refusal, front_end_values, hint, label, locus, recording,
recording_header, recording_vocabulary, schema, spine_stage, statistical_wire,
unspelled, wire_values}`.
`outcome::engine` and `outcome::accounting` are mapped to the base crate and the
rest of `outcome` to the outcome document crate. `ZoneCheckRefusal` names only
engine refusals; settlement's two own refusals, replay materialization and
certificate retention, are `ZoneSettleRefusal` in `settle::zone_check`, which
carries the engine's refusal as `Check`. `expression_location_json` is in
the base module `result`, and `RecordingHeaderStorage::FIELDS` is written in
`outcome::recording_header`. `move_load_buffering_diagnostics_to_outcome` is a
free function beside the outcome document; its test in
`model_check::settle` moves up when the crate is extracted. The category and
diagnostics that `spine::filament_fences` and `spine::native_fences` report
come from `spine::front_end_report`, which `OutcomeDocument` also calls.

**Model-check settlement rows.** `model_check::settle::vocabulary::Row`
contains only stored terminal fields in the base. Its construction, replay
refusal projection and certificate-result mappings remain the crate-private
`row_*` free functions in `model_check::settle`, shared by the graph, hyper,
refinement, existential and step settlement maps. No settlement decision moves
into the vocabulary, and the row and its fields keep their current visibility.

`ModelCheckRecord` and its storage and cancellation functions live together in
`model_check::settle::record` at settlement rank. The facade exports the
non-exhaustive record. Only settlement can assemble it or install the verdict
snapshot. The finite replay engine carries the materializer’s associated record
and reads the retained counterexample through the same adapter. The analyzer
projects model metadata after settlement. No engine needs construction access.

**Engine crates and the outcome document crate.** The guard scans only
`fsl-replay/src`. `fsl-engine-kernel` returns an admission refusal as its
category and diagnostic (`engine_kernel::admission_refusal`) and the analyze
adapter and the monitor build the document. `fsl-engine-protocol` holds a
recording's raw rows as `RecordingConformanceOutput`, the base
`ProtocolConformanceFrame` with no ordinary prefixes, and reads a publication
as the base `PublishedRecording` that `SharedRecordingOutput::published` gives
its caller; the recording shape reader `outcome::recording` is base. The
outcome document instantiates the frame as `ProtocolConformanceOutput` and
keeps the proof-withholding policy. `fsl-monitor`, which
`fsl-engine-protocol` depends on, still builds `OutcomeDocument`s.

**A reference the count does not show.** The guard counts the path a reference
names, not the definition, so every function that moves is checked by reading
its body.

`RequestClocks` keeps its stored data, constructors and map accessors in
`shared_wire::request_clocks`. Its nine clock-selection methods become free
functions in `spine::clocks`: parsed and checked selection, model derivation,
library admission and their private helpers remain above the stored data.
The four public operations are exported by `spine`; library selection remains
crate-visible, and the four helpers remain private. Source identity matching,
missing-selection policy and unused-member accounting retain their existing
order and rules. No constructor, field or lower callable visibility widens.

**Methods and variants of `proof_result` types that hold higher types.**

| Item | Takes or holds | Verdict |
| --- | --- | --- |
| `TerminalRecord::proved_by_smt_proof`, `from_smt_settlement` | `SmtProofSettlement` | Settle, with the cross-check table |
| `TerminalRecord::{with_cross_check, settle_beside, settled_beside_handed_cross_check}` | the FR-290 table | Settle, as the extension trait `TerminalRecordCrossCheck` that `fsl_replay::settle` exports, which also carries `proved_by_smt_proof` and `from_smt_settlement`. `settle_beside` and `settled_beside_handed_cross_check` are private free functions that set the cross-check and write the disagreement record through the kit's `set_cross_check` and `cross_check_disagreement`. The accessors and the data types stay in base |
| `TerminalRecord::of_protocol_analysis` | `ProtocolAnalysisSettlement` | Stays in base and takes the settlement's `TerminalValue`; it reads no other member of the settlement |
| `ProtocolAnalysisSettlement::of` | `ProtocolAnalysisResult` | The engine-rank extension trait `SettleProtocolAnalysis` in `protocol_analysis::settle` supplies the operation. The native protocol settlement tests stay with the facade. |
| `TerminalRecord::of_model_settlement` | `TemporalCounterexample` | Free function in the crate that owns the argument |
| `TerminalRecord::from_plugin_counterexample` | `ReplayRefusal` | Now the free function `plugin_counterexample_record`, written in `proof_result::plugin` and exported as `settle::plugin_counterexample_record`. It builds its record through the settling kit (below): `refuted_record` when the replay reproduced the violation, which also keeps the replay result, and `settled_record` for every other value. Neither `with_backend` nor the `replay` field is widened |
| `TerminalRecord::{from_plugin_proof, from_plugin_inconclusive}` and the `trusted_proof` that they and the hybrid proof share | base only | Moved down to `proof_result::plugin_refusal` (base), beside their refusal types, because the certificate rank (`hybrid::process_request`) calls `from_plugin_inconclusive`. The inherent `trusted_proof` stays `pub(crate)` in base; `hybrid` calls the kit's free function `trusted_proof`, which wraps it. The FR-1051 class stays settling |
| `TerminalRecord::from_hybrid_plugin_proof`, `SolverMethod::is_sound_for`, `SolverCoverage::covers` | hybrid decisions | The certificate checker validates coverage and the claim. `hybrid_plugin_proof_record` at the facade passes the decision to settlement, which alone constructs the retained record. The plugin basis table stays inside `TerminalRecord::from_plugin_proof`. |
| `TerminalValue::from_call_site_refusal` | `CallSiteRefusal` | `From<&CallSiteRefusal>` in base, beside `CallSiteRefusal` |
| `InconclusiveCause::from_replay_refusal`, `TerminalValue::from_replay_refusal` | `ReplayRefusal` | `From<&ReplayRefusal>` in the crate that owns `ReplayRefusal` |
| `InconclusiveCause::RetainedRefinementReplayParity` | `RetainedRefinementReplayParity` (move-down: its field types stay at or below base) | Moves down with its field types |
| `InconclusiveCause::ScalarAgrees` | `ScalarAgreement`, its claim and outcome | The base owns the concrete claim, outcome and comparison. The engine evaluates the claim and submits both operands. Only equality produces an agreement. The base measures the retained data itself. This replaces the open trait that allowed arbitrary payloads and caller-selected byte counts. `ScalarAgreementView` preserves access to both values (FR-357-AC-10). |
| `ReplaySource`, `ObservedTemporalEnvelope`, `StateClauseCounterexample` | The concrete graph, temporal, protocol and separating witness records | Base `result` binds these evidence types and owns `ReplaySourceExt`. Base `witness` keeps the generic envelope, transcript, value types and their accounting. The scalar claim can retain the original source and operands without the witness envelope depending on replay decisions. All three facade paths stay at the root. |
| `MatchWitnessCheck` variant `Refused` | `ReplayRefusal` | No base item names `MatchWitnessCheck`, so it moves whole to `model_check::hyper_replay`, which returns it |
| `TerminalRecord::{proved_by_exact_certificate, proved_by_value_bounds, proved_by_partial_value_bounds}`, `ProofBasis::{from_exact_probability, from_probability_bounds, from_partial_probability_bounds}` | `ExactProbabilityCertificateCheck` | Settle, written in `proof_result::settlement` |
| `TerminalRecord::{refuted_by_finite_hyper, refuted_by_probability_witness, refuted_by_timed_chain}` | a reproduced refutation token, which is not widened (criterion 3) | Settle, written in `proof_result::settlement` |
| `TerminalRecord::refuted_by_assignment` | a `ReproducedViolation` token, which is not widened (criterion 3) | Settle, a private free function in `settle::value_check` |
| `TerminalRecord::refuted_by_contract` | a `ReproducedContractViolation` token, which is not widened (criterion 3) | Settle, a private free function in `settle::contract_check` |
| `TerminalRecord::{of_hyper, of_hybrid}`, `HyperTerminalRetentionError` | `HyperRecord`, `HybridCounterexample` | Settle, written in `proof_result::settlement`. The methods of these three rows are the extension trait `TerminalRecordSettlement`, with `ProofBasisSettlement` for the `ProofBasis::from_*` rows and `TerminalRecordCrossCheck` for the cross-check rows above, exported at `fsl_replay::settle` and not at the root. They build their records through the settling kit; the record constructor and the evidence fields stay private to base. The tests below that rank that call these methods (`of_hybrid` in the tests of `proof_result::retention`, `of_hyper` and `HyperTerminalRetentionError` in `proof_result::hyper_retention_tests`, `proved_by_exact_certificate` in `probability_certificate_tests`) move up with them or change |
| `HybridTrace` and its state, jump and interval types; replay outcomes (`StaticReplay`, `StaticCheck`, `ReplayRecord`, `ExactRecord` and `ExactCheck`); the FR-148 assumption evidence (`ProtocolAssumptionWitness` and its field types) | data of a solver outcome and of an `inconclusive` cause | Base: `hybrid_replay::trace` owns the trace data and `hybrid_replay::record` owns replay outcomes; `proof_result::assumption_witness` owns the FR-148 evidence. The trace reader, writer and admission stay written in `hybrid_replay::trace`, which is base, so they stay inherent |
| `RecordedWarning`, `RecordedWarningView` | `StrongFairnessHint`, whose codec reads `FairnessRead` | Base (`proof_result::recorded_warning`). `StrongFairnessHint`, `FairnessRead` and its read types, `DeclarationKeyWire` and `EffectiveIdRead` with its `Drop` and `Debug` are in `shared_wire::fairness`. `TerminalRecord::cross_check_warning` is written beside the warning, because the base `TerminalRecord::warnings` calls it. At extraction the `pub(crate)` items and members of `shared_wire::fairness` that higher crates use, among them those the native temporal identity reader of the spine fills, are widened to them (criterion 3) |
| `SeparatingWitnessRecord::recording_wire_funded` | the native protocol prefix scope of `model_check::replay` | An extension trait, `SeparatingWitnessRecordWire`, written in `model_check::replay::native_wire` and re-exported at the root. The trusted-base codec row is renamed one for one to the trait method |
| `PluginReplayContext`, `PluginReplayInvocation`, `PluginReplayRefusal` | built from checked units and an `execute` obligation | Stay in settle. `call_replay_context`, their one lower caller, is settle too, and `PackageId`, which `request` reads, is in `identity` (base). The base-ranked tests in `proof_result::plugin_tests` that build them move up with them |
| `ClaimForm::admits` | `StatisticalMethod` | Moved down to `statistical::claim` (base), beside `ClaimForm`. This changes its FR-1051 class from producer code (`statistical.rs`) to out of scope (`statistical/claim.rs`): it is a pure table over two base enums of which method decides which form (FR-189, FR-190), it checks no certificate, and `fsl-engine-statistical` calls it |
| `ProtocolAnalysisKey` with its bounds, premises, drafts and read refusals; `ProtocolAnalysisEvidence` with the projection counterexample; `ProtocolReplayResult` | data of a proof result, a witness envelope and a replay result | Base (`proof_result::{protocol_key, protocol_evidence}`). `protocol_premises_from_view`, `projection_counterexample_wire` and `realizability_counterexample_wire` are free functions written in the engine rank and exported by `protocol_analysis` |
| `CertificateRule` and the hybrid `Rule` | an `inconclusive` cause | Base (`proof_result::certificate_rule`). The decision tables `CertificateRule::listed_at` (`proof_result::certificate_locus`) and `Rule::is_proof_rule`, which it calls, are base too: the cause readers call `listed_at`, no checker does, and an extension trait in a higher crate would be out of their reach |

The current definition of `protocol_premises_from_view` is
`fsl-replay-engine/src/spine/protocol_premises.rs`. Its two production callers
are `fsl-analyze/src/protocol_analysis/{project,realize}.rs`; the facade
re-export remains at `fsl-replay/src/lib.rs`. Retirement of that export is
unresolved while those callers remain.

`CompileRefusal` moves down as classified, so the `OutcomeDiagnostic`
constructors that take it stay inherent in base.
`ReplayResult::to_function_json` is the free function `replay_result_function_json` written in `result::wire::replay` (settle) and exported by `settle`.
`ExactProbBuildRecord::into_terminal` is written in `exact_probabilistic` beside the record: it maps a value that `settle_exact_prob_build_issue` has already decided into the public `TerminalRecord` constructors and decides nothing, so its FR-1051 class changes from settling code (`settle::exact_probabilistic`) to producer code.

**Diagnostic and identity data that base modules read.**

| Item | Verdict |
| --- | --- |
| `CallRefusal`, `CallLocus`, `CallIncomplete` | Base (`outcome::call_record`); the spine re-exports them. `OutcomeDiagnostic::from_call_refusal` and `From<&CallIncomplete> for ResultLimit` stay in base |
| `kernel_undefined_reason` | Base (`outcome::label`). At extraction it is widened to the spine and the engine that call it (criterion 3) |
| `is_effective_form` | Base (`identity`), with the one reader of an effective id's owner chain. That reader returns a base `FormDefect`, which `spine::identity_form` turns into its read stop. At extraction the reader, the member check and the defect types are widened to the spine (criterion 3) |
| `HyperProductIdentity` | Base (`model_check::hyper_smt_outcome`), with its accessors, `of`, the checks `of` runs and `HyperQueryRequest`. No field or constructor is widened, so only `of` and `encode_hyper_query`, which calls it, make one (FR-315-AC-14) |
| `CompileRefusal`, `CallSiteRefusal` | Base (`outcome::front_end_refusal`, `outcome::call_site_refusal`) with their field types, message writers and `causes()`; the spine and `call_site` re-export them. The `OutcomeDiagnostic` constructors stay inherent in base. At extraction `CompileRefusal::is_closure_level`, `LocatedAssemblyRefusal` with its `new` and `iter`, and the two `from_compile_refusal*_for_operation` methods are widened to the spine (the latter also to the outcome crate), and `RefusalCause::{new, reaching, INVARIANT}` to the spine and the clause crate (criterion 3). Widening `LocatedAssemblyRefusal::new` lets a crate outside `fsl-replay` build an `Assembly` refusal; that is accepted, since the refusal carries no evidence |
| `OutcomeDiagnostic::from_source_diagnostic` | Spine free function `spine::from_source_diagnostic`, no longer a method of the base type. It takes S1's pre-check diagnostic, which `arch-lint checked-input` (ADR-032 CK-3) admits only in the spine, so it stays there. Base code calls `project_source_diagnostic`, which it wraps |
| `TemporalValuation` | `canonical_atom` belongs to the clause rank, so no base module names it. The spine's re-export of `TemporalValuation` remains |

**Certificate data that base modules read.**

| Item | Read by | Verdict |
| --- | --- | --- |
| `ProductClosureCertificate` | `model_check::existential_outcome`, `model_check::hyper_outcome` | Moved to `model_check::outcome` (base) with its field types (`ProductClosure`, `ProductStateKey`, `HyperSubjectClosure`, `HyperExecutionEdges`, `HyperTransitionEdge`), `HyperTransitionTuple`, which shares the edge writer, and the key writer `product_key_wire`, which `CertificateLocus` also calls and the trusted-base data records as a codec. `relation_bytes` returns the checker's refusal, so it is the extension trait `ProductClosureRelationBytes`, written in `certificate::product` and re-exported at the root. The two outcome modules stay base, because `fsl-engine-explicit` builds their types |
| `ProbabilityWitnessError` | `exact_probabilistic` | Moved to `exact_probabilistic` (base, FR-1051 producer code) with the rejection it holds: `ProbabilityCertificateRejection`, `ProbabilityCertificateRule`, `ProbabilityCertificatePart` and `ProbabilityCertificateLocus`. `ExactProbBuildIssue` and `ExactProbBuildRecord` stay in base (ADR-040 D-3), and the `From<QualifiedBoundedError>` impl the producer calls stays beside the type. `From<MonitorError>` takes a checker type and stays in the checker |
| `TaskTransitionTemplate` | `reference_codec` | The struct is in `task_transition` (base). `to_wire_with_references` and `from_wire_with_references` only call the `ReferenceScope` codec and are written beside it in `reference_codec` (base), not in `task_transition`, which would put `task_transition` into the module cycle. This changes their FR-1051 class from checker (`certificate/**`) to producer (`reference_codec.rs`). `from_wire`, `to_wire` and `same_identity` use checker helpers: they are the extension trait `TaskTransitionTemplateWire`, written in `certificate::task_product::wire` and re-exported at the root. The reader at a pointer stays a `pub(crate)` free function there, `read_task_transition_template`, which `certificate::zone_certificate::wire` calls. The tests below that rank that call `from_wire` and `same_identity` (in `reference_codec` and `spine::run_value::accounting_tests`) move with the cut or compare wire values instead |
| `TaskProductShapeRefusal` | `reference_codec::output` | Moved to `task_transition` (base) with `TaskProductShapeReason`. `rejection` returns a checker type, so it is the crate-private extension trait `TaskProductShapeRejection`, written in `certificate::task_product::wire`; only the certificate crate's own tests call it |
| `TaskQueueBound`, `TaskProductCertificate` | `certificate::task_product` | Their data and the `ABSTRACTION` discriminator belong to base `certificate::task_product::vocabulary`. Queue derivation and candidate construction remain free functions in the higher checker module; task-product wire reading and writing remain free functions in its `wire` child. The facade exports these functions for external callers without making the checker modules public. Producer task-admission construction stays independent |
| `ZoneCertificate`, `CertEdge`, `CertNode` | `model_check::state_graph`, `reference_codec::output` | Inverted (criterion 2): the base holds the certificate as data, `StoredZoneCertificate` over `StoredZone` (the matrix an engine writes, `dim * dim` bounds in row-major order, nothing closed or compared), and `GraphEvidenceEnvelope` stores it directly, with `with_zone_certificate` and `zone_certificate` as its own methods; the base trait `RetainedZoneCertificate` and its slot are removed. `ZoneCertificate` and `CertNode` as the checker reads them, over its own `Zone` (the default of the type parameter), are aliases at certificate rank, and `read_stored_certificate` is the one place a stored matrix becomes a `Zone`: it keeps each bound as given and derives nothing (FR-1051); the check refuses a zone that is not its own closure. The envelope's retained size counts the stored node and edge sizes, as before. The wire methods are the certificate-rank trait `ZoneCertificateWire`, implemented for the checker's certificate; the producer's read-back of its own wire moves to `fsl-analyze`, which reads the stored certificate first. `ReferenceScope::retain_zone_certificate` is the method of the extension trait `ZoneCertificateScope`, written in `certificate::zone_certificate::retention` and re-exported at the root. It is recorded as C-1: it writes the typed certificate to its wire value through `to_wire_with_references` and keeps that value. The writer places the stored members (the stored LU bounds once for each distinct node state and clock, the clock names as the supplied source spells them, `automaton` as 0, the only admitted value), refuses the forms it cannot write, and judges no claim. Trusted-base records: `ZoneCertificate::from_wire` and `from_wire_with_source`, now named at `certificate::zone_certificate::vocabulary::ZoneCertificate`, stay C-1 (the read-back in `fsl-analyze` calls them); `StoredZone::new` is C-2, it checks that `dim * dim` bounds were supplied and stores them; `read_stored_certificate` is C-2, it moves each supplied member and builds each node's zone through `Zone::from_stored_bounds` (C-2), deriving no bound; `GraphEvidenceEnvelope::with_zone_certificate` stays C-2, it stores the certificate its caller built. |
| `ProbabilityProductKey` | `product_action`, `proof_result` | Moved to `product_action` (base) with `from_canonical_bytes` and `as_bytes`; the trusted-base codec record names that path. The other methods call checker codecs, so they are free functions, not inherent methods: `model_state_product_key` in `probability_certificate`, and `model_product_key`, `model_product_key_with_budget`, `formula_product_key_with_budget`, `activated_product_key`, `activated_product_key_with_budget`, `pending_product_key_with_budget` and `reset_product_key_with_budget` in `probability_certificate::document::key`, which already existed as the bodies of the methods. The monitor argument of `model_product_key` and `formula_product_key_with_budget` is an `Option`, absent for the model key. The two crate-private comparators are the existing `same_model_state_key` and `same_product_key`. The root re-exports each one, and at extraction they move to the certificate crate with the facade re-exports |
| `ExactProbabilityCertificate`, `ProbabilisticCounterexample`, `ProbabilityUndefinedWitness` | `proof_result`, `outcome::counterexample` | Moved to `exact_probabilistic` (base) with their field types (`ExactProbabilityValue`, `ProbabilityWitnessPath`, `ProbabilityWitnessStep`, `ProbabilitySubsystemCertificate` and its `as_bytes`). The `ProbabilitySubsystemCertificate` constructors call checker codecs, so they are the free functions `subsystem_from_bytes`, `subsystem_from_long_run`, `subsystem_from_weighted_long_run`, `subsystem_from_reset_long_run`, `subsystem_from_value_bound` and `subsystem_from_measure_document`, written in `probability_certificate::witness`, where the trusted-base data records them as codecs with their former classes. They wrap their bytes through the base `from_canonical_bytes`, recorded as a codec, so the member stays private. At extraction they move to the certificate crate and `from_canonical_bytes` is widened to it. Accepted limit: Rust cannot restrict it to that crate, so that only admitted or written bytes are wrapped is then a convention, and native replay checks the bytes again |
| `ProbabilisticSchedulerChoice` | `proof_result::claim_forms` | Stays in `proof_result`. `from_bytes` and `to_bytes` call the document accounting helpers (work and storage charges, scalar checks), which are checker code, so they became free functions written in `probability_certificate::document::scheduler_choice`: `read_scheduler_choice` (crate-private) and `write_scheduler_choice` (public, re-exported by the facade; `fsl-analyze` writes policy bodies with it). The writer is recorded in the trusted base as a C-1 codec at its defining path. |
| `CertificateLocus` | `proof_result` | Moved to `proof_result::certificate_locus` (base, FR-1051 settling code) with `QueryPart` and its writers. The step verdict it holds moved with it: `FailedStep`, `UndeterminedStep`, `EvaluationOutcome`, `IncompleteLimit` and the FR-149 verdict writer to `proof_result::failed_step`, and `Undetermined`, `EvalFailure` and `MappingUndetermined` to `proof_result::refinement_values`. `UndeterminedStep`'s members stay private. Its base constructor `from_parts` is crate-visible and takes the evaluation outcome from the caller, and its one caller is the checker's `undetermined_step`, which derives the outcome from the cause. The readings (`failed_step_of`, `undetermined_step`, `evaluation_of_undetermined`, `evaluation_meter_counter`, `incomplete_limit`, `undetermined_cause`, `safety_undecided_cause`) are free functions written in `certificate::simulation`, `refinement::failure` and `refinement::outcome`, all crate-private. That a cause and its outcome agree therefore rests on `from_parts` having checker callers only. At extraction the readings move to the certificate crate as they are, no producer calls them (the serialization of `UndeterminedStep` is tested in `fsl-replay`), and `from_parts` is widened to the certificate crate; Rust cannot restrict it to that crate, so the agreement is then a convention. The public-surface inventory drops 14 `reexport` rows with no replacement (`EvaluationOutcome` and its variants, `FailedStep`'s variants, `IncompleteLimit`'s variants and `as_str`, `UndeterminedStep` with `cause` and `evaluation`, and `CertificateRule::listed_at`) because the scanner follows one re-export level and names a method by the module of its impl block; the surface did not shrink |
| `CheckedSubject`, `SubjectPackage` | `outcome::counterexample` | Not moved: their one reader below the checker was `replay_task_product_trace`, which FR-1051 classes as checker code and which builds its model input with the checker's own `subject_simulation`. It and `TaskProductTraceReplayRefusal` moved up to `certificate::task_product::replay`; `outcome` re-exports both at their paths. The step alphabet bound `Spelling` and the `outcome::counterexample` module are widened to the crate; at extraction `Spelling` is public in base (criterion 3) |

**Operation-contract and realizability data (QSL-4419).** The engine crates
name this data, so it is at base rank. `contract_check::vocabulary` holds the
claim, the subject, the cases, the counterexample, its wire document and
`ContractRefusal`, together with the public route facts `ContractSimulationData`
and `ContractTargetData`; it stays FR-1051 checker code (`contract_check/**`).
The target's evaluation, encoding and replay remain private free functions in
the certificate-rank parent. The route facts keep their original native owners
and grant no checker evidence construction authority.
`protocol_analysis::strategy`, the realizability artifacts, is remapped whole.
`ReadDocument` and `ReproducedContractViolation` do not move: only the checker
builds the token (criterion 3). The certificate-rank
`contract_check::contract_claim_refusal(&ContractClaim)` free function keeps
the refusal decision beside the checker while the claim data stays at base rank.

**Package-refinement and plan data (QSL-4419).**
`refinement::package::vocabulary` holds the rows read from an admitted package
and `PackageRefinementRefusal`; it stays FR-1051 checker code
(`refinement/**`). `refinement::read::vocabulary` owns the private seal, the
`RefinementWorld`, `MappingExpression`, `PopulationMapping`, `FieldMapping`,
`ObjectMapping`, `StepMapping` and `RefinementRead` declarations, `MappingTarget`
and the native borrowed views. Its `source` and `package` children own all eight
source and six package implementations, restricted to stored field and table
projections. Their lower native getters are plain projections; no expression
evaluation, evaluator-input construction, subject fallback selection or timed
selection enters the base. The root facade exports the declarations directly.
Checker expression evaluation, native input construction and timed selection
remain free functions in `refinement::read`; subject fallback selection remains
in `refinement::map`. Producer code keeps its independent reader/evaluator and
constructs its input in its own rank. No upper crate implements the sealed base
traits for foreign records. These files remain FR-1051 checker code under
`refinement/**`, despite base ownership. `read_package_refinement` stays written
in `refinement::package` as a free function; at extraction it moves to the
certificate crate unchanged. `plan_certificate::types::vocabulary` holds the plan
data that holds no rule and stays FR-1051 producer code. `PlanStep`,
`RetainedPlanSemanticIncomplete`, and `PlanView` and `RuleStop` which hold
them, do not move: their constructors guard what they retain.

**Value-check, instance and digitisation data below the engines.** The
values of the FR-621 instance fold, the value-check domains, assignments and
verdicts (with the owned operations of `ParameterDomain`), the
`not_digitisable` member with its strict reading, and the task-product key are
base data. The fold and record selector are shared Producer machinery in
`fsl-engine-kernel::instance_records`; their native data stay in replay's
vocabulary. Target selection, `ReproducedViolation` and the digitisation rules
stay above. `NotDigitisable::of_state_graph` is an
inherent method on a base type; it becomes the rank-2 free function
`not_digitisable_from_state_graph`.

**Projection records below the engines.** The projection artifacts' records,
the assessed-root draft and the global structure's run limits, event kinds,
choice bases and merge results are base data. `GlobalStructure`, `AssessedRoot`
and the projection replay stay above. The draft's `read_assessed_root` and
`copy_assessed_root_funded` are free functions in `protocol_analysis::artifact`;
their validation and funded-copy operations stay above the base data.

**Refinement mapping data below the engines (QSL-4419).** The values state mapping
returns, the borrowed views of the original mapping rows and the protocol
system's memory-model variant are base data. The sealed native read interfaces
and `MappingTarget`, which borrows the data-only `MappingExpression` interface,
also belong to base in `refinement::read::vocabulary`, with their stored-data
implementations. Mapping and lifting rules, expression evaluation, input
construction and subject selection stay above. `AbstractProtocolSystem` and
`ReplayTransitions` are stored data in `protocol_system::vocabulary`; only
stored-reference getters accompany them. Protocol construction, execution,
fairness, encoding and ledger mutation are checker-owned free functions in
`protocol_system`. `ReplayTransitions` has no `Default` implementation:
`spine::protocol_replay` supplies its default and fresh retained ledgers at
rank 1, above the rank-0 storage and below the rank-2 checker callers. Its two
exact non-member-deriving ledger services are recorded under FR-1051 B-11;
the child is producer infrastructure, not a shared decision or codec exception.
At extraction its crate-private service visibility is widened for those
checker callers (criterion 3). The kernel retains its independent constructor,
fairness and execution functions over the same storage. The
`vocabulary` files of `refinement::{map, read, protocol_system}`, including the
read vocabulary's native projection children, stay under `refinement/**` and
remain FR-1051 checker code.

**Probability document ceilings below the engines (QSL-4421).**
`probability_certificate::document::vocabulary` holds
`ProbabilityDocumentLimits`, `ProbabilityDocumentLimit`,
`TimedProbabilityRoute`, `TimedProbabilityForm` and
`WorkloadFreeDelayRefusal` with their methods, which name base items only; it
stays FR-1051 checker code (`probability_certificate/**`), and the three limit
projections keep their codec records at the new path. The `pub(crate)`
`accounting_meter` and the module-private `accounting_meter_in_scope` are
called by the checker, so at extraction they are widened to it (criterion 3).
`TimedProbabilityObjective` and `ProbabilityDocumentError` move with QSL-4419
(below), once `TimedChain` and `ChainRefusal` are base data.

Its `retain_reference_output` method needs only lower items (the build issue,
the reference output context and `ModelSystem`), so it moved with the type into
`document::vocabulary`.

**Probability and statistical data below the engines (QSL-4419).** The
probability document's timed objective metadata and refusals, the refuting
chain and the statistical run's results are base data. The codec, the checkers
and `ReproducedTimedChain` stay above. The new
`probability_certificate` files stay FR-1051 checker code; the new `statistical`
files fall under `statistical/**`, so the types that were in `statistical.rs`
are now out of scope rather than producer code.
The witness reader interface is also base-owned, including its unchanged
input-independent `TimedUnsupported` default. Replay and the implementations
that read claims remain above; this default does not evaluate or admit input.

**Protocol and refinement results below the engines (QSL-4419).** A protocol
analysis's premise refusal, run limit and result, why its global structure was
not built, and a refinement's safety and liveness results are base data.
`SafetyUndecided::cause` stays at certificate rank and becomes a free function
at extraction. `AbstractClass`'s stored data moves to rank 0; the checker keeps
independent free-function decisions, and the kernel keeps its independent
producer methods. The engine/checker separation remains intact. The new
`protocol_analysis` file falls under
`protocol_analysis/**`, so its types are out of scope rather than producer
code. The new `refinement::outcome` file stays FR-1051 checker code
(`refinement/**`), and `spine/protocol_structure/vocabulary.rs` is listed beside
`spine/protocol_structure.rs` as producer code.

**Digital product key members below the engines (QSL-4421).**
`probability_certificate::vocabulary` holds `ActivationPhase`, `DigitalTail`,
`DigitalClockKey`, `DigitalDeadlineKey` and `DigitalProductKeyInput`, and the
module `probability_certificate::monitor_member` is base as it stands:
`MonitorMember` with its non-recursive `Clone`, `PartialEq`, `Debug` and
`Drop`. Both stay FR-1051 checker code (`probability_certificate/**`). The key
encoder `digital_probability_product_key` stays at the certificate rank, and so
does the reader `DigitalProductKeyInput::read`, now the extension trait
`DigitalProductKeyRead` there. `DigitalTail::tag` stays visible to
`probability_certificate` only, so at extraction it is widened to the checker
(criterion 3).

**Replay requests and refusals below the engines (QSL-4419).** The handoff
supply, the protocol trace run and end, the closure and protocol certificate
requests and the state-record refusal are base data. `ReadDocument` and
`ReproducedContractViolation` stay above, as stated for the operation-contract
data. `admit_handoff_package` and its private reader helper stay above as
free functions in `model_check::replay`; no admission method remains on the
base supply. The new files stay under their
parents' FR-1051 classes: `certificate/closure/vocabulary.rs`,
`contract_check/vocabulary.rs` and `model_check/replay/vocabulary.rs` are
checker code (`certificate/**`, `contract_check/**`, `model_check/replay/**`).

**Arena and product evidence below the engines (QSL-4419).** `ArenaNames`,
`RoleStep` and `FindingValue` of a protocol arena, and `ProductEvidence` with
`HyperProductMember` of a hyper product certificate, are base data. The arena
builder, the `arena_names_from_parts` constructor and the deciding node and
channel lookups stay above as free functions; the stored-field getters stay
beside `ArenaNames` at base rank. The product checks stay above. The new
`protocol_analysis/arena/vocabulary.rs` falls under `protocol_analysis/**`
(out of scope) and `certificate/product/vocabulary.rs` is checker code
(`certificate/**`). The refinement step view resolves its control and
channel names independently from the base getters, without calling the
arena's deciding lookups.
`ArenaNames` keeps its fields private. Its base-owned `from_members` only
stores the maps, roles and nodes computed above; it derives no name,
ambiguity, ordering or endpoint. The new `from_members` and `end_members`
stay crate-private until the base/engine split: at that cut they widen to
the replay engine under criterion 3, so it can assemble and borrow the data
without field access across crates. The already-public stored-field
getters keep their visibility. Arena consumers name the canonical public
`protocol_analysis::arena::vocabulary` module; the arena parent retains no
old type-path re-exports. The product types are exported directly from their
defining vocabulary at the root facade; the product parent retains no
intermediate type re-exports.

**Hybrid evidence below the checker.** The certificate rank names these
crate-private items of the base modules of `hybrid_replay`. Each is widened at
extraction (criterion 3); until then no visibility changes and no `widened`
row exists, because a row names a `#[doc(hidden)] pub` item of a split crate.

| Module | Items widened to the certificate crate |
| --- | --- |
| `hybrid_replay::counterexample` | `HybridCounterexampleKind::from_wire` (called by `proof_result::plugin_read`) |
| `hybrid_replay::trace` | `HybridTrace::{tolerance, from_wire_at}`, `state_pointer`, `jump_pointer`, `before_pointer`, `loop_pointer`, `zero`. The pointer functions stay here because `admit` calls them |
| `hybrid_replay::real` | `ExactReal::{between, shifted, sign_of, sign_with, size}` |
| `hybrid_replay::poly` | `midpoint`, `sign`, `one`, `square_of_words`, `Poly` and `Poly::{add, as_constant, coefficients, constant, degree, derivative, eval, exact_div, gcd, gcd_work, horner_work, integral, is_zero, lead, mul, neg, new, real_roots_by, rem, roots_between_by, roots_in, roots_in_by, scale, shifted, sign_at, size, square_free, sturm, sub, words, zero}`. `roots_in` is named by certificate-rank tests only |

The `deep_tests` modules of `hybrid_replay::{real, poly, locus}` import the
stack helpers of `hybrid_replay::deep` (`on_stack`, `on_small_stack`, `DEPTH`,
`TIGHT_STACK`), which is a certificate-rank test module. They test private
functions of their files, so at extraction those helpers move to base with
them.

**Clause run report readers below clause rank.** `native_result` and
`refinement` are spine modules whose public entries take a `ClauseRunReport`.
Each declares a trait (`NativeClauseRun`, `ClauseItemSource`,
`ClassifiableClauseRun`) and its `clause_report` child, which
`replay-split.toml` gives to the clause rank, implements it for the report.
The traits are in private modules, so no other crate can name or implement
them. `fsl_replay::ClauseRunReport` is the report's public path. At extraction
the traits are widened to the clause crate (criterion 3) and the two child
files move into it, which needs the wire types they build to be widened too.
`ClauseDisposition`'s own projections (`Disposition::of`) are still written in
`native_result`.

**Settlement authority (QSL-4421, QSL-4432).** The extraction widened
record construction to public functions in base. A producer could then
construct a refutation without replay, even though the facade kept the old
names private. The engine and lower-crate compile-fail tests cover the
physical paths as well as the facade.

The base stores `TerminalStorage<A, D>`, invariant in the authority type
`A`. The provider record uses the uninhabited type `Infallible`. The
settlement record uses a key whose constructor is private to the settlement
module. The record carries no key. Splitting a record preserves the same
authority type. The base storage write consumes a key of that exact type.

The old `TerminalRecordParts::with_value` setter is retired for every
authority. It could replace a failed result with a refutation while retaining
an empty replay field. `try_share_value` takes only an output owner,
charges before allocating, and shares the original value alongside its
unchanged metadata. Refusal returns the original record.

| Operation | Owner and input |
| --- | --- |
| `settled_record` | Settlement retains evidence and refuses a refuted value, including a shared one. |
| `refuted_record` | Settlement callers provide the reproduced replay or the evidence of the route that settled the entry. |
| `record_provenance`, `attach_warnings` | Settlement transfers the original warning source, cancellation snapshot and diagnostics. |
| `set_cross_check`, `cross_check_disagreement` | The cross-check table in settlement decides whether and how to record the report. |
| `read_result_entry` | Settlement owns the strict reader. The planner consumes the decoded entry. A read-back retains the entry's origin and does not perform a new replay. |
| `proof_source`, `storage_value`, `take_load_buffering_diagnostics` | Base projects retained data without giving the reader a write key. |

The spine seals `SourceWriter`. Only the production package writer implements
the binding outside unit tests. The producer selects that implementation.
The checker with default features depends on the reader and package data.
Emission is checked against the original source and checked package name
as well as the retained graph and output. Graph, model and protocol checks
match the original admission and checked graph before reading the claim.
The decoder initializes the external-package ledger from its measured
input and bound. The spine charges each package against that ledger.

FR-289-AC-3 (no `refuted` record without its reproducing replay through the
public API) is not met by the existing public constructors
(`TerminalRecord::of_protocol_analysis`, the
`pub value` of `ModelCheckRecord`, `HyperRecord`, `StepSimulationSettlement`
and `StatisticalRecord`, and `plugin_counterexample_record` given a facade-built
input arm). QSL-4519 tracks those remaining pre-extraction paths. A hand-built `StepSimulationSettlement` or
`StatisticalRecord` with a `refuted` value still settles `refuted`, with no
replay result, as before: both route that one value through `refuted_record`
and every other value through `settled_record`. `statistical::settle` belongs to
the settle crate (ADR-040). The routing is the free function
`statistical_terminal_record` written in `statistical::settle` and exported
from the settle facade, so it needs no engine widening. `StatisticalRecord`'s
stored readings `measured` and `category` are inherent methods beside the type
in `statistical::settle::vocabulary`; its private builders `of` and `failed`
are private free functions in `statistical::settle`. The ordinary
`UnsettledRefusal` data and its stored-allocation projection also belong to
`statistical::settle::vocabulary`, exported directly by the settle facade;
its settlement, admission and classification rules stay in `statistical::settle`.

### Known tool limits

- A widened method or field counts as called when any method call or field
  access of the same bare name is in the named crate, whatever its receiver,
  so a stale widening of a common name (`as_str`, `code`) is not reported.
  The check for unlisted callers uses names of owners, imports and return
  types of referenced functions. It resolves aliases across files. It cannot
  infer every receiver type that Rust resolves from generic bounds.
- A reference is counted at the path it names, not at the definition, so lower
  code is repointed after each move.
- Functions and constants are classed by name only. The tool does not read
  their bodies, so a function that looks like `move-down` may carry a call
  into a higher crate; the cut reads the body.
- Macro bodies are not read. A reference inside a `macro_rules!` expansion is
  neither counted nor classed.
- A glob re-export (`pub use module::*`) is not followed, so a path through one is
  attributed to the module that holds the glob.
- Field types resolve through the file's `use` bindings or the same module. A
  prelude type, an external type or a glob import is not followed.
- A name that two modules both define can be reported against the wrong one
  (for example `ModelCheckLimit`); the class table marks such rows.

## Consequences

- A crate is built and tested alone, and a checker change no longer rebuilds
  the producers.
- Consumers see no change: they name `fsl_replay` paths, which the facade
  re-exports.
- Layering policy (`layering.toml`) gains one row per crate in the same change
  that creates the crate. The workspace check refuses a policy row for a
  package that does not exist, so the rows land with the crates.

## Alternatives Considered

- Leave one crate and enforce module layering by lint only. Rejected: the
  cycle stays, and build and review cost stay with it.
- Split by feature (`certificate`, `model_check`, ...) without ranks.
  Rejected: the engines and result types refer to each other, so the crates
  would form a cycle that Cargo refuses.
