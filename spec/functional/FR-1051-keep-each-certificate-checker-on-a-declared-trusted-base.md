---
id: FR-1051
title: "Keep each certificate checker on a declared trusted base"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-205
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-282
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-921
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-170
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-284
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-028
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-026
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-038
    type: depends_on
---
# FR-1051: Keep each certificate checker on a declared trusted base

## Description

A certificate checker (FR-282) accepts a `proved` only when its own code
establishes the claim from the certificate. A function that the checker and
the producer of the certificate both call is trusted without being checked:
a defect in it writes a wrong certificate that the checker then accepts. This
requirement names the code a checker may rely on (its trusted base), forbids
every other sharing between producer and checker, and requires two kinds of
evidence that a checker rejects what it should: single mutations of accepted
certificates, and false claims whose truth a definitional reference computes.
It also requires agreement evidence for the probabilistic and timed verdicts:
on a named set of small cases, a value derived by hand, the verdict of
analysis and the answer of an external tool agree. The external tools are
test oracles only; no verdict reads their output.

This requirement narrows ADR-028 CE-7 and ADR-026 CF-6. CE-7, as ADR-038 amended it, says the
EN-5 checker shares the concrete run alone; it derives its own bounded monitor
and keys. The EN-1 translations other checkers still share are the recorded
exception S-1, to be removed. CF-6 makes only the zone checker's
DBM operations separate code; here every function outside the trusted base
is separate. It generalises FR-921 item 7 (no monitor shared by the
timed-product producer and checker) to every checker of FR-282's table and
to the replay checkers below, including FR-170's trap replay. FR-098's
recompilation is a trusted-base service.

### Derived members and the one-type rule

The project rule "one type per interface, and each derived field from one
function both sides call" applies here to data types, and to functions used
on one side only. A certificate document's data types are one type shared by
its writer and its checker. A function that derives a member value (a key, a
rank, an objective, a fairness record, a value, an identity) SHALL NOT be
called by both a producer and a checker: the checker SHALL re-derive every
derived member it compares, with its own code. Sharing the function would
make the comparison agree with itself.

ADR-040's producer sublayers impose a narrower dependency boundary on its
eight engine crates: within the replay split they depend only on
`fsl-replay-base`, under the existing layering permissions, and never on the
facade or a higher replay crate through normal, development or build
dependencies. A source alias is resolved to its defining owner; it cannot
turn higher behavior into base vocabulary. The analyzer supplies native
operations through the engines' required interfaces while evidence
construction and settlement stay with their higher owners. Such a binding
is a trusted producer capability, not authentication of an arbitrary
implementation. Sharing canonical data types does not admit sharing the
producer's and checker's decisions or change the trusted-base rows below.

### Where the item lists live

This requirement states the rules, the classes of code, the trusted base by
crate and module, the exception rows (one per sharing) and the routes. The
item-level lists (each check entry, codec function, trusted-base service
item and exception item) are the arch-lint check's Rust data, and each entry
there names the row, route or codec class of this requirement it belongs to.
This requirement does not repeat them.

For R-38 and R-39 the checker returns a verdict on the complete product
or relation scope. R-40 requires the corresponding verdict on the admitted
package scope. Both precede the empty-set decision and per-certificate
checks. For R-42 the checker judges the proof basis even when the certificate
is absent. These are check entries under the existing routes. For R-54 the
checker constructs the existential alias from the admitted request and
keeps the model system private to the checker subject.

## Behavior

Transfer settlement is a checked-input settlement boundary, not a certificate
route. `planner/transfer.rs` and its children are settling code. The
`settle_transfer` entry is checked for producer-built parameters by the same
input traversal as certificate check entries; its fact derivations belong
inside that boundary. The transfer premise contract is FR-1030, including
the byte-read certification ceiling.

### Checked settlement entries

These entries apply the producer-object input traversal of check entries
without claiming a certificate route:

| Entry | Contract |
|---|---|
| `fsl_replay_planner::planner::transfer::settle_transfer` | FR-1030 checked declarations and original terminal-record custody. |
| `fsl_replay_settle::model_check::settle::settle_model_check` | Model request data and independent native replay. |
| `fsl_replay_settle::model_check::settle::settle_model_check_with_source` | The same boundary with retained native source. |
| `fsl_replay_settle::model_check::settle::settle_model_check_over_stutter_closure` | Original untimed liveness selection and independent stutter replay. |
| `fsl_replay_settle::model_check::settle::settle_protocol_check` | Original protocol request and independent replay. |
| `fsl_replay_settle::model_check::settle::settle_protocol_check_with_source` | The same protocol boundary with source custody. |
| `fsl_replay_settle::model_check::settle::settle_protocol_verdict_before_diagnostics` | Original protocol request before native diagnostics. |
| `fsl_replay_settle::model_check::settle::settle_global_conformance` | Global claim binding, pending delivery and independent replay. |
| `fsl_replay_settle::model_check::hyper_settle::settle_hyper_check` | One original hyper request for certificate and replay. |
| `fsl_replay_settle::model_check::hyper_settle::settle_hyper_check_with_source` | The same hyper boundary with source custody. |
| `fsl_replay_settle::model_check::hyper_settle::settle_model_relation_check` | Original relation request and independent replay. |
| `fsl_replay_settle::model_check::hyper_settle::settle_package_hyper_check` | Original admitted package scope and independent replay. |
| `fsl_replay_settle::model_check::graph_settle::settle_state_graph` | Original graph owner, instance and evidence request. |
| `fsl_replay_settle::model_check::graph_settle::settle_graph_refutation` | Original timed graph candidate, checked occurrence, native reading and resources; one independent replay and private closed-record issuance. |
| `fsl_replay_settle::model_check::graph_settle::settle_timed_graph_completion` | Owned private state-graph certificate completion retaining its original checked request, original witness replay DATA and invocation resources; same completion returned on denial, fixed native proof issuance after its actual Accepted/Holds decision and independent replay. Full input traversal remains in force. |
| `fsl_replay_settle::model_check::digital_graph_settle::settle_digital_graph_completion` | Owned private digital completion retaining its original checked selection after the native all-instances decision and each required witness replay; one analyzer caller, fixed Exhaustive/Uncertified issuance and same completion returned on retention denial. Full input traversal remains in force. |
| `fsl_replay_settle::settle::hybrid::settle_hybrid_answer` | Original checked package/occurrence, provider verdict and certificate DATA, registered ProviderParty and original invocation resources. Selects the exact checked claim and calls its existing native settlement once; proof paths require no replay, refutations require exact replay or an accepted validated witness, and only the core certificate check can issue Certified. Full input traversal remains in force. |
| `fsl_replay_settle::settle::mismatch::settle_source_interface_mismatch` | Original checked source package and composition query occurrence, candidate mismatch DATA and invocation output owner. Recomputes the declaration-only first mismatch through the existing reason-major kernel, compares the candidate, and issues only under that checked owner and occurrence. Retention denial returns the computed mismatch with the original typed output refusal. Full input traversal remains in force; no replay is required for this native declaration refutation. |
| `fsl_replay_settle::settle::mismatch::settle_source_declared_mismatch` | Original checked source package, composition occurrence and invocation output owner. Computes the first declaration mismatch through the same existing kernel and returns that computed fact beside the issued record; no supplied verdict or witness authorizes it. Full input traversal remains in force. |
| `fsl_replay_settle::settle::mismatch::settle_package_declared_mismatch` | Original admitted package, composition occurrence, cumulative native ledger and invocation output owner. Computes the first declaration mismatch through the same existing kernel and returns that computed fact beside the issued record, preserving native read and first-denial details. Full input traversal remains in force. |
| `fsl_replay_settle::settle::composition::settle_source_component_refutation` | Original checked composition occurrence, slot selector, closed earlier decision and original ordered subject/output owner. Requires unchanged native temporal Refuted custody for the actual selected dependency owner and clause, with ordinary mode (`stutter_closure == false`) for every property form. Returns the held prior request index; the original result/cause stays outside the entry. Full input traversal remains in force. |
| `fsl_replay_settle::settle::composition::settle_package_component_refutation` | The same component binding under the original admitted package and cumulative native ledger. Observational, proved, inconclusive, foreign or closure-mode premises cannot settle the composition. Original native/output refusals are retained, and the returned prior index comes from the closed record. Full input traversal remains in force. |
| `fsl_replay_settle::settle::mismatch::settle_package_interface_mismatch_bounded` | Original admitted package owner and composition query occurrence, candidate mismatch DATA, cumulative native ledger and invocation output owner. Reads the actual owner-bound declaration members and operation fairness, preserves cycle refusal, and invokes the same reason-major kernel before candidate equality and private issuance. Original native failures and retention denial remain typed. Full input traversal remains in force; no replay is required for this native declaration refutation. |
| `fsl_replay_settle::model_check::refinement_settle::settle_refinement` | Original refinement replay request and native certificate. |
| `fsl_replay_settle::model_check::refinement_settle::settle_refinement_safety` | Original refinement request for its safety half. |
| `fsl_replay_settle::model_check::refinement_settle::settle_refinement_with_assumption_replay` | One original request for refinement and assumption evidence. |
| `fsl_replay_settle::model_check::refinement_settle::settle_refinement_safety_with_assumption_replay` | The same safety boundary with assumption evidence. |
| `fsl_replay_settle::settle::zone_check::settle_zone_check` | Concrete scope metadata, original timed selection and independent replay. |
| `fsl_replay_settle::model_check::task_settle::settle_task_counterexample` | Original checked task request DATA, one independent replay under the caller-owned finite value, storage and discrete search bounds, identity, cancellation and finite deadline, and private terminal issuance with original-owner context retention. |
| `fsl_replay_settle::settle::plugin::plugin_counterexample_record` | Original admitted replay job DATA, one existing independent replay under its caller resources and private plugin terminal issuance; supplied replay observations do not cross this entry. |
| `fsl_replay_settle::settle::zone_check::settle_timed_refinement` | Concrete scope metadata and one native refinement request. |
| `fsl_replay_settle::model_check::step_safety::settle_step_records` | Initial evidence bound to the original SMT Base query. |
| `fsl_replay_settle::model_check::settle::settle_smt_proof` | Original SMT request and independently checked certificate. |
| `fsl_replay_settle::model_check::settle::settle_smt_proof_with_evidence` | The same SMT boundary with checker evidence. |
| `fsl_replay_settle::model_check::hyper_settle::settle_hyper_smt` | Original checked hyper settlement request, exact resource overlaps and independently checked witness/product binding. |
| `fsl_replay_settle::model_check::existential_settle::settle_existential` | Original existential product request and native certificate. |
| `fsl_replay_settle::model_check::existential_settle::settle_package_existential` | Original admitted existential package request. |

### Native settlement decisions

The exact shared-vocabulary item
`fsl_replay_engine::source_finite_subject::profile_reads` is the B-12 vocabulary item recorded separately under B-16. Its constant
temporal-profile to trace-kind table searches nothing, evaluates nothing and
decides no verdict. This grants no module, replay-result leaf or traversal
exception (QSL-4519, coordinator ruling b677b36c).

The separate native settlement-decision inventory in FR-1051-AC-39 checks
existence and settling class for `settle_hyper_check_with`,
`settle_contract_outcome` and `settle_closed` at their declared replay-settle
paths, and `settle_protocol_projection`, `settle_protocol_realizability` and
`settle_recording_native` in `fsl_replay_settle::settle::protocol_analysis`.
Those decisions may be private; their inventory grants no independent checker
or certified standing, does not grant a public checked-input boundary, and
does not apply the producer-object input contract.

### Classes of code

Every non-test Rust source file of the workspace SHALL be in exactly one
class below. Test code is code under `#[cfg(test)]`, `#[cfg(kani)]` or
`#[cfg(any(test, kani))]`, the files reached only through it, `tests/`,
`benches/` and `examples/` directories, and the crates of the Tools row.
Code under `#[cfg(feature = "test-support")]` is not test code. Paths are
relative to the defining replay root (`fsl-replay/src`, `fsl-replay-base/src`, `fsl-replay-spine/src`, `fsl-replay-certificate-check/src`, `fsl-replay-engine/src`, `fsl-replay-clause/src`, `fsl-replay-settle/src`, `fsl-replay-outcome/src` or `fsl-replay-planner/src`) unless they name a crate. The same relative file classes apply to all nine roots, including mixed module parents.

| Class | Members |
| --- | --- |
| Checker code | `probability_certificate.rs`, `probability_certificate/**`, `probability_certificate_wire.rs`; `certificate.rs`, `certificate/**`; `smt/independent_query/**`; `hybrid_replay.rs`, `hybrid_replay/**`; `model_check/replay.rs`, `model_check/replay/**`, `model_check/race_replay.rs`, `certificate/timed_explore.rs`; `model_check/graph_replay.rs`, `model_check/graph_evidence_read.rs`, `model_check/graph_hyper.rs`; `model_check/hyper_replay.rs`, `model_check/hyper_replay/**`, `model_check/finite_hyper_replay.rs`, `model_check/finite_hyper_replay/**`; `refinement.rs`, `refinement/**`, `model_check/refinement_replay.rs`, `model_check/refinement_replay/concrete.rs`, `model_check/refinement_replay/failure.rs`, `model_check/refinement_replay/subject.rs`, `model_check/refinement_replay/initial_hypotheses.rs`, `model_check/refinement_replay/initial_verdict_tests.rs`, `product_action/key_scope.rs`, `state_key.rs`, `trace_refusal.rs`, `checker_exports.rs`; `contract_check.rs`, `contract_check/entry.rs`, `contract_check/implementation.rs`, `contract_check/package.rs`, `contract_check/state_read.rs`; the method `RefinementQueryRequest::check_smt_proof` in `refinement_query.rs`; the method `HybridPlanAnswer::check_exact_certificate` and functions `check_exact_hybrid_plan_certificate`, `plan_certificate`, `plan_check_bounds`, `judged`, `read_judged`, `exact_hybrid_plan_initial_state`, `certificate_refusal`, `point`, `mode_at_boundary`, `contains_unsupported_boundary_logic` and `comparison_at_boundary` and the private enum `PlanFailure` in `hybrid/provider.rs`; the function `state_key_failure` in `lib.rs`; the measurement function `record_retained_bytes` in `test_support.rs`; the functions `clock_constraints`, `clock_constraints_with_budget`, `follow_carries`, `follow_carries_with_budget` and `model_constants` in `timed.rs`; the crate `tools/fsl-probability-check` except the binary launcher below |
| Settling code | `settle.rs`, `settling.rs`, `settle/**`; `outcome/engine.rs`, `outcome/engine/**`; `model_check/settle.rs`, `model_check/settle/record.rs`, `model_check/settle/vocabulary.rs`, `model_check/graph_settle.rs`, `model_check/graph_settle/vocabulary.rs`, `model_check/hyper_settle.rs`, `model_check/existential_settle.rs`, `model_check/refinement_settle.rs`, `model_check/step_settle.rs`, `model_check/step_safety.rs`, `hybrid.rs`, `settlement_diagnostics.rs`, `proof_result.rs`, `proof_result/**`, `result/replay_values.rs`, `result/terminal_data.rs`, `model_check/state_graph_certificate.rs`, `model_check/digital_graph_settle.rs`, `model_check/graph_record.rs`, `model_check/step_records.rs`, `model_check/step_input.rs`, `model_check/task_settle.rs`, `planner/transfer.rs`, `planner/transfer/**` |
| Trusted-base crates | the workspace crates `fsl-proof-ir`, `fsl-foundation`, `fsl-cst`, `fsl-source`, `fsl-forms`, `fsl-semantics`, `fsl-semantics-value`, `fsl-semantics-model`, `fsl-semantics-library`, `fsl-semantics-check`, `fsl-package-base`, `fsl-package-read`, `fsl-route` and `fsl-eval` (what checker code may name of `fsl-eval` is set by the Trusted base table) |
| Out of scope | `statistical/claim.rs`, `statistical/verdict.rs`, `statistical/vocabulary.rs`, `statistical/settle/vocabulary.rs`, `statistical/witness/vocabulary.rs`, `statistical/wire/tests.rs`, `statistical/witness.rs`, `statistical/settle.rs`, `statistical/settle/record.rs`, `statistical/result_reader.rs`, `protocol_analysis/**`, `plan_certificate_transport.rs` |
| Producer code | the binary root `tools/fsl-probability-check/src/launcher.rs` only, which binds source compilation for the checker library, and the crates `fsl-package`, `fsl-package-write`, `fsl-analyze`, `fsl-export`, `fsl-qualification`, `fsl-hybrid-reference`, `fsl-command`, `fsl-inspect`, `fsl-conformance`, `fsl-jit`, `fsl-plan`, `fsl-eval-kernel`, `fsl-engine-kernel`, `fsl-engine-mutation`, `fsl-engine-protocol`, `fsl-engine-arms`, `fsl-engine-explicit`, `fsl-engine-plan`, `fsl-engine-probabilistic`, `fsl-engine-statistical`, `fsl-engine-zone`, `fsl-gpu`, `fsl-gpu-plan`, `fsl-monitor`, `tools/fsl-hybrid-test-provider`, the root crate `filament-spec-language`, and `fsl-model-intake`; and, in the nine replay roots, the files `admitted.rs`, `application.rs`, `backends.rs`, `bounds.rs`, `heavy_test.rs`, `reference_codec/resource_tests.rs`, `build_inventory.rs`, `call_replay_context.rs`, `canonical_atom.rs`, `clause_evaluation.rs`, `source_replay.rs`, `settlement_replay.rs`, `graph_settlement_replay.rs`, `composite.rs`, `composite/parity.rs`, `exact_probabilistic.rs`, `probability_certificate_data.rs`, `execute/argument.rs`, `execute/composite_domain.rs`, `execute/composite_site.rs`, `execute/object_environment.rs`, `execute/operator_parity.rs`, `execute/parity_identity.rs`, `execute/compilation.rs`, `execute/refusal/admission.rs`, `execute/recompile.rs`, `execute/refusal.rs`, `execute/refusal/catalog.rs`, `execute/refusal/causes.rs`, `execute/refusal/causes/vocabulary.rs`, `execute.rs`, `execute/scalar_site/walk.rs`, `execute/scalar_site.rs`, `execute/state_clause.rs`, `execute/value_parity.rs`, `fault.rs`, `hybrid/locus.rs`, `hybrid/process_request.rs`, `hybrid/provider.rs`, `identity.rs`, `id_text.rs`, `instance_records.rs`, `instance_records/vocabulary.rs`, `lib.rs`, `limits.rs`, `limits/model_check_limits.rs`, `limits/plan_search.rs`, `limits/statistical_limits.rs`, `model_check/counterexample.rs`, `model_check/derivation.rs`, `model_check/digital_state_graph.rs`, `model_check/existential_outcome.rs`, `model_check/hyper_counterexample.rs`, `model_check/hyper_outcome.rs`, `model_check/hyper_smt_outcome.rs`, `model_check/hyper_smt_query.rs`, `model_check/identity.rs`, `model_check/item.rs`, `model_check/limits.rs`, `model_check/bound.rs`, `model_check/bound/verdict.rs`, `model_check/graph_evidence.rs`, `model_check/counterexample/refinement.rs`, `model_check/outcome.rs`, `model_check.rs`, `model_check/smt_query.rs`, `model_check/state_graph.rs`, `model_check/subject_identity.rs`, `model_check/subject_identity/settlement_scope.rs`, `model_check/trace_engine/**`, `monitor_plan.rs`, `not_digitisable.rs`, `not_digitisable/vocabulary.rs`, `object_environment.rs`, `object_reference_witness.rs`, `outcome/accounting.rs`, `recording_accounting.rs`, `outcome/recording_vocabulary.rs`, `outcome/attempt_outcome.rs`, `outcome/call_site_refusal.rs`, `outcome/diagnostic.rs`, `outcome/front_end_refusal.rs`, `outcome/front_end_refusal/causes.rs`, `outcome/front_end_refusal/messages.rs`, `outcome/front_end_refusal/messages/detail.rs`, `outcome/front_end_refusal/owned.rs`, `outcome/front_end_refusal/types.rs`, `outcome/label.rs`, `outcome/locus.rs`, `outcome/wire_values.rs`, `outcome/recording.rs`, `outcome/recording_header.rs`, `outcome/proof_basis_funding.rs`, `outcome/refinement_replay.rs`, `outcome/counterexample.rs`, `outcome/hint.rs`, `outcome.rs`, `outcome/schema.rs`, `outcome/unspelled.rs`, `plan_certificate.rs`, `plan_certificate/**`, `planner/accounting.rs`, `planner/admitted_declaration.rs`, `planner/compose.rs`, `planner/composition_graph.rs`, `planner/declaration.rs`, `planner/entry.rs`, `planner/from_admitted.rs`, `planner/from_package.rs`, `planner/item.rs`, `planner/json.rs`, `planner/key_build.rs`, `planner/key.rs`, `planner/mismatch.rs`, `planner/request.rs`, `planner/result_pair.rs`, `planner.rs`, `planner/settle.rs`, `planner/step_for_step.rs`, `product_action.rs`, `protocol_analysis.rs`, `reference_budget.rs`, `reference_codec/json.rs`, `reference_codec/output.rs`, `reference_codec/refusal.rs`, `reference_codec/source.rs`, `reference_codec.rs`, `reference_codec/wire_ext.rs`, `reference_codec/values.rs`, `protocol_witness.rs`, `refinement_query/handoff.rs`, `refinement_query.rs`, `replay_model_input.rs`, `request/decoder.rs`, `request/package.rs`, `request.rs`, `result.rs`, `result/cause_codec.rs`, `result/cause_codec/diagnostic.rs`, `result/wire/replay/arms.rs`, `result/wire/replay.rs`, `result/wire.rs`, `result/wire/fairness.rs`, `result/wire/temporal.rs`, `result/wire/witness_record.rs`, `result/wire/value.rs`, `scalar.rs`, `scalar/composite.rs`, `scalar_smt.rs`, `scalar_smt/induction.rs`, `scalar_smt/script.rs`, `scalar/operator.rs`, `shared_wire.rs`, `shared_wire/clock_place.rs`, `shared_wire/dbm.rs`, `shared_wire/diagnostic.rs`, `shared_wire/diagnostic_measure.rs`, `shared_wire/rational.rs`, `shared_wire/request_clocks.rs`, `shared_wire/locus.rs`, `shared_wire/wire_values.rs`, `witness_payload.rs`, `shared_wire/state.rs`, `shared_wire/transition.rs`, `shared_wire/transition/typed/source.rs`, `solver_status.rs`, `source_inventory.rs`, `statistical.rs`, `statistical/wire.rs`, `spine/bind.rs`, `spine/call.rs`, `spine/call/backend_refusal.rs`, `spine/call_requirements.rs`, `spine/call_site.rs`, `spine/call_site/value_identity.rs`, `spine/clause/clause_state/progress.rs`, `spine/clause/clause_state/refusal.rs`, `spine/clause/clause_state.rs`, `spine/clause/clause_state/snapshot.rs`, `spine/clause/correction.rs`, `spine/clause/checked_admission.rs`, `spine/clause/late_data.rs`, `spine/clause/disposition_walk.rs`, `spine/clause/frame_replay.rs`, `spine/clause/state_clause_derivation.rs`, `spine/clause/state_clause_replay.rs`, `spine/clause/model_trace.rs`, `spine/clause/package_state.rs`, `spine/clause/package_authentication.rs`, `spine/clause.rs`, `compile_entry.rs`, `limits/spine_limits.rs`, `outcome/call_record.rs`, `outcome/front_end_values.rs`, `outcome/spine_stage.rs`, `result/identity_admission.rs`, `shared_wire/located_reason.rs`, `shared_wire/model_step.rs`, `shared_wire/node_id_text.rs`, `spine/clause_request.rs`, `spine/compile.rs`, `spine/evidence_ledger.rs`, `spine/ledger_wire.rs`, `spine/native_failure.rs`, `spine/progress.rs`, `spine/run_vocabulary.rs`, `spine/temporal_verdict.rs`, `spine/trace_input.rs`, `spine/native_result/clause_report.rs`, `spine/native_result/protocol_entry.rs`, `spine/protocol_structure/vocabulary.rs`, `spine/writer.rs`, `spine/refinement/clause_report.rs`, `test_support.rs`, `spine/clause/temporal/package_selection.rs`, `spine/clause/temporal/package_window.rs`, `spine/clause/temporal.rs`, `spine/clause/temporal/source_render.rs`, `spine/clause/trace_refusal.rs`, `spine/clause/trace_subject.rs`, `spine/clocks.rs`, `spine_eval_api.rs`, `spine/identity_form.rs`, `spine/lifecycle.rs`, `spine/protocol_replay.rs`, `spine/native_fences.rs`, `spine/native_result/protocol.rs`, `spine/native_result.rs`, `spine/native_result/label.rs`, `spine/native_result/stop_wire.rs`, `spine/native_result/wire.rs`, `spine/native_result/wire/extraction.rs`, `spine/native_result/wire/locus.rs`, `spine/native_result/temporal/model_read.rs`, `spine/native_result/temporal/native_owned.rs`, `spine/native_result/temporal.rs`, `spine/package_call.rs`, `spine/protocol_premises.rs`, `spine/protocol_proof.rs`, `spine/protocol_structure.rs`, `spine/query_proof.rs`, `spine/filament_fences.rs`, `spine/front_end_report.rs`, `spine/refinement.rs`, `spine/relationships.rs`, `spine/request.rs`, `spine.rs`, `spine/mod.rs`, `spine/timed_fixture.rs`, `spine/run_value/canonical.rs`, `spine/run_value/references.rs`, `spine/run_value.rs`, `spine/subject.rs`, `spine/source_fixture.rs`, `supplied_limits.rs`, `target.rs`, `task_transition.rs`, `timed.rs`, `value_check.rs`, `value_check/vocabulary.rs`, `value_check/domain_walk.rs`, `witness_entry_name.rs`, `witness/frame.rs`, `witness.rs`, `result/state_clause.rs`, `witness/value.rs`, `witness/value_text.rs`, `wire_replay.rs`, `temporal_fixture.rs`, `written_operation.rs`, `fsl-replay/src`, `fsl-replay-base/src`, `fsl-replay-spine/src`, `fsl-replay-certificate-check/src`, `fsl-replay-engine/src`, `fsl-replay-clause/src`, `fsl-replay-settle/src`, `fsl-replay-outcome/src`, `fsl-replay-planner/src`, `axes.rs`, `execute/composite_parity.rs`, `execute/frame.rs`, `limits/zone_check.rs`, `value_check/induction.rs`, `witness/derivation.rs`, `package_history.rs`, `task_candidates.rs`, `result/wire/refinement.rs`, `source_provision.rs`, `instance_records/record.rs`, `execute/recompile/preparation.rs`, `spine/lifecycle/prepared_position.rs`, `spine/lifecycle/emitted_dependencies.rs`, `spine/clause/package_frame.rs`, `compile_entry/frame_selection.rs`, `document_selection.rs`, `run_binding.rs`, `model_check/fingerprint.rs`, `model_check/digital_graph_execution.rs`, `model_check/digital_graph_execution_search.rs`, `model_check/refusal.rs`, `model_check/spill.rs`, `model_check/spill/journal.rs`, `model_check/spill/resident.rs`, `model_check/spill/roots.rs`, `source_finite_subject.rs`, `clause_usage.rs`, `observed_counterexample.rs`, `package_finite_subject.rs`, `package_finite_subject/context.rs`, `source_atom.rs`, `planner/ag1.rs`, `planner/key/global_search.rs`, `planner/mismatch_wire.rs`, `planner/native.rs`, `contract_check/vocabulary.rs`, `exact_numbers.rs`, `measurement_support.rs`, `model_check/graph_replay_request.rs`, `route.rs`, `scalar_smt/induction/exact.rs`, `scalar_smt/induction/grid.rs`, `scalar_smt/induction/project.rs`, `scalar_smt/universal.rs`, `value_check/induction/qualification.rs` |
| Tools | `xtask`, `tools/arch-lint`, `fsl-string-edge`, `fsl-proptest-policy`, `fsl-bench`, `tests/fixtures/**`, `fuzz`, the mutation harness crate `fsl-certificate-mutation`, the definitional reference crate `fsl-definitional-reference` and the allocation-profile test crate `tools/qsl3300-drop-profile` |

Classes are by file, except the items of checker code listed under Checker code inside the producer files `refinement_query.rs`, `hybrid/provider.rs`, `lib.rs`, `test_support.rs` and `timed.rs`. The Trusted base table says what checker code may name; it does not class files, so a file of `fsl-replay` whose type items are trusted base (rows B-11, B-12) is still producer or out-of-scope code for its functions.

The QSL-4432 source audit against main `eefc19b6` reconciles the explicit
producer crate and file members above with the trusted-base classification:
23 producer files listed by guard data are named in the FR class row, and the
four file names absent from every replay root are removed from that FR row.
Trusted-base guard data remains untouched with its owner. The checker path is
corrected to its certificate-check owner. The path list remains explicit; it
grants no additional trusted-base permission. The `include!` member above
inherits its containing producer file's class.

- The arch-lint check SHALL fail, naming the crate or file, when a workspace
  member crate, or a non-test file of a crate whose class is given by file,
  is in no class or in two.
- Settling code settles an engine record on a check entry's verdict; it is
  neither checker nor producer code.
- The shared concrete-input universe admission in
  `fsl_replay_base::proof_result::subject_universes` belongs to the existing
  settling extent. B-12 records only `check_universes`, `bind_universes` and
  `unique_source_population` as admission services; they resolve supplied
  snapshot populations and derive no certificate member or verdict.
- A checker subject is a type of checker code that holds a `ModelSystem` the
  checker built itself from the checked package or, on the package route,
  from the `PackageModelInput` that the shared package admission
  (`PackageModelInput::of` and its forms in `fsl_eval`) builds from the
  `BarePackage` alone (never a `ModelSystem` the producer supplies). The
  `PackageModelInput` is the package route's form of the checked package: it
  holds the `BarePackage` and the tables read from its nodes, and no value
  the producer derived. A subject constructor is
  a public function of checker code that returns a checker subject. It takes
  as evidence only what the first bullet of "No producer objects" allows
  (never a producer-built value), and it belongs to at least one route. The
  methods of a checker subject are check entries, and producer code may name
  a subject constructor and its methods as it names a check entry.
- These paths settle a proof as `proved`, `Uncertified` with no FR-282
  checker: protocol analysis (`protocol_analysis/settle.rs`) and the streaming
  protocol monitor session (`recording/session.rs`), the execute
  bounded shadow (`VerifiedShadowResult::Proved`),
  the operation-contract arm (from its case enumeration), an SMT outcome
  without a certificate (`model_check/settle.rs`), a held state-graph item
  on the untimed route (`state_graph_item.rs`, the `Exhaustive` proof; the timed
  route settles `Proved{ZoneCertified, Certified}` only after the zone
  certificate checker accepts, FR-235-AC-1), a hybrid claim (`hybrid.rs`) and closed
  event-position universal hyper outcomes (`HoldsClosed` and
  `HoldsReduced{ClosedExecutions}`). A vacuous operation-contract outcome
  settles `Inconclusive(KaniVacuousProof)`, never a native certified proof.
  Closed existential witness recomputation accepts only a complete list
  containing exactly one path for each initial state, in initial-state order;
  the path count and initial-state identities are checked before any path is
  judged. A closed trap's initial index SHALL name an admitted initial state;
  an out-of-range index or empty initial scope SHALL NOT settle a refutation
  by inspecting no execution. The require-certified policy (QSL-3503) is what keeps these
  from a caller who asks for certified results; this requirement adds no
  checker for them.

`result/wire.rs` is Producer code and names no Checker-code item. The checker's
own typed protocol witness projection and validation, `recording_wire_funded`,
is written in `model_check/replay/native_wire.rs`, which is Checker code by its
path; it neither returns a verdict nor serves producer calls.

### Names and detection

The arch-lint check is a rule over module paths, built on the existing
`syn`-based api-surface machinery (FR-060). It SHALL find what code names
from these paths only:

- `use` trees, including globs, `self`, nested groups and `as` aliases, and
  `extern crate` aliases;
- qualified paths in expressions, types, trait bounds, struct literals and
  patterns, including associated-function paths `T::f`;
- path token runs written inside macro arguments, as the api-surface rule
  matches them;
- a bare path bound by a `use` leaf or glob import, and a path through a `type` alias, each naming the item it stands for;
- the function paths a `serde` attribute writes as strings (`default`,
  `with`, `serialize_with`, `deserialize_with`, `skip_serializing_if`);

each resolved through the `pub use` re-exports of the workspace crates to
the item it names. The check SHALL scan every non-test file with every
feature's code included; `#[cfg(feature = "test-support")]` code is
scanned, not skipped.

The check does not see calls made on values, and this requirement does not
claim it does: method calls `x.m(..)`, operators, `Deref`, the `From`
conversion of `?`, formatting traits, calls through trait objects and
generic bounds, macro bodies and expansions, and code a build script
generates. Sharing that happens only through such calls is covered by the
mutation harness, the false-claim corpus and review, not by the check. The
resolved path forms above exclude receiver-syntax method calls, so a clean
guard result is not evidence of method independence. The
same misreading written twice in separate code (design mechanism B) is
caught only by the false-claim corpus.

The ratchet is per item: an exception entry covers every site that names its
item, so a new caller of an item an entry already records passes the check;
new call sites of a recorded item, and an entry recorded under the wrong one
of overlapping rows, are for review.

### Trusted base

Checker code SHALL name, outside checker code, only items of this table or
of an exception row. A row whose extent is "whole crate" allows every item
of the crate; "module" allows every public item of the module and its
submodules except the parts the listed exception rows name; "type items"
allows the module's structs, enums, type aliases and traits and only the
functions the check's data records under that row, each a service or codec
function that derives no member value. Text in parentheses describes a row
and does not narrow it. Where a type-items row or module row is nested under a broader row, the
most specific row governs its items. B-15 narrows B-1's whole-crate extent
for `fsl_foundation::task_transition` to its three listed types; all other
Foundation items retain B-1 coverage. B-5 similarly does not admit the
native task producer files explicitly excluded by B-6, or what S-9 names
in `fsl_eval::simulation::protocol`. That a function recorded under B-9, B-11 or B-12
derives no member value is checked by the review of the change that records
it, not by the arch-lint check; B-10 admits data items only, which the check
tests (AC-8).

| ID | Part | Crates and modules | Extent |
| --- | --- | --- | --- |
| B-1 | Front end and checked package | `fsl_foundation`, `fsl_cst`, `fsl_source`, `fsl_forms`, `fsl_semantics`, `fsl_semantics_value`, `fsl_semantics_model`, `fsl_semantics_library`, `fsl_semantics_check`, `fsl_package_base`, `fsl_package_read`, `filament_checked`, `filament_contract_model`, `filament_semantic_value` | whole crate |
| B-2 | Data and support crates | `filament_eval`, `filament_walk`, `filament_observation`, `fsl_route`, `thiserror`, `ix_trace_rs`, `std` | whole crate |
| B-3 | Canonical codec | `filament_canonical`, `serde`, `serde_json`, `serde_path_to_error`, `base64`, `sha2` | whole crate |
| B-4 | Exact arithmetic | `filament_exact`, `num_bigint`, `num_integer`, `num_traits` | whole crate |
| B-5 | Model stepping and model keys | `fsl_eval::simulation` (transition systems, expansion and limits; the re-exported kernel `StateKey` is listed exactly under B-14) | module, except S-5 and the producer files `fsl-eval/src/simulation/model/task_automaton.rs`, `fsl-eval/src/simulation/model/task_key.rs`, `fsl-eval/src/simulation/model/task_product.rs` |
| B-6 | Model stepping, frames and model keys | `fsl_eval::simulation::model` (`ModelSystem`, `TimedSystem`, their steps, guards, invariants, urgency and frame judgement, predicate reading, model and reference key encoding) | module, except S-5 and the producer files `fsl-eval/src/simulation/model/task_automaton.rs`, `fsl-eval/src/simulation/model/task_key.rs`, `fsl-eval/src/simulation/model/task_product.rs` |
| B-7 | Protocol stepping | `fsl_eval::simulation::protocol` (protocol stepping, memory models, capacities and bounds) | module, except S-9 |
| B-8 | Predicate reading | `fsl_eval::model_subject` | module |
| B-9 | Position automaton and monitor key data | the position automaton of `fsl_eval_kernel::automaton` (`position_automaton` and the types it returns and reads: clocked edges, reads, stamps, window claims, atoms, letters, state ids, automaton errors); shared monitor key and context data types, with only byte-buffer wrapping, reading and canonical encoding of already supplied context fields | the items the check's data records under B-9; no monitor, formula translation, context derivation or state-key derivation function |
| B-10 | Locked-run mapping value | `fsl_eval_kernel::probabilistic` (only `MonitorVerdict`, the value type of `LOCKED_RUN_TERMINAL` in `fsl_eval::simulation::model`, B-6, FSpec FR-416 “How claims read a time-lock”) | data items only, restricted to the one recorded enum. No function that tests a condition or reads a subject. |
| B-11 | Replay services | `fsl_replay_certificate_check::request`, `fsl_replay_base::request`, `fsl_replay_base::bounds`, `fsl_replay_base::limits`, `fsl_replay_base::identity`, `fsl_replay::execute`, `fsl_replay_certificate_check::execute`, `fsl_replay_base::execute`, `fsl_replay::spine`, `fsl_replay_spine::spine`, `fsl_replay_base::spine`, `fsl_replay_engine::application`, `fsl_replay_base::model_check::identity`, `fsl_replay_base::model_check::limits`, `fsl_replay_outcome::outcome`, `fsl_replay_base::outcome`, `fsl_replay_spine::spine_eval_api` | type items |
| B-12 | Replay codecs and result data | `fsl_replay_base::reference_codec`, `fsl_replay_base::product_action`, `fsl_replay_outcome::outcome`, `fsl_replay_base::outcome`, `fsl_replay_base::outcome::counterexample`, `fsl_replay_certificate_check::probability_certificate::document`, `fsl_replay_base::probability_certificate::document`, `fsl_replay_certificate_check::probability_certificate::document::value_bounds`, `fsl_replay::result`, `fsl_replay_base::result`, `fsl_replay_base::result::terminal_data`, `fsl_replay::result::wire`, `fsl_replay_base::result::wire`, `fsl_replay::proof_result`, `fsl_replay_base::proof_result`, `fsl_replay_base::witness`, `fsl_replay_base::task_transition`, `fsl_replay_base::exact_probabilistic`, `fsl_replay_certificate_check::hybrid`, `fsl_replay_base::probability_certificate_data`, `fsl_replay_base::witness_payload`, `fsl_replay::protocol_analysis`, `fsl_replay_base::protocol_analysis`, `fsl_replay_base::model_check::counterexample`, `fsl_replay_base::model_check::hyper_counterexample`, `fsl_replay::model_check::graph_settle`, `fsl_replay_base::model_check::graph_settle`, `fsl_replay_base::model_check::outcome`, `fsl_replay_base::model_check::state_graph`, `fsl_replay_base::model_check::state_graph_certificate`, `fsl_replay_base::model_check::item`, `fsl_replay_certificate_check::not_digitisable`, `fsl_replay_base::not_digitisable`, `fsl_replay_base::written_operation`, `fsl_replay_base::shared_wire`, `fsl_replay_base::model_check::bound`, `fsl_replay_base::shared_wire::dbm`, `fsl_replay_base::model_check::graph_evidence`, `fsl_replay_base::contract_check`, `fsl_replay_base::shared_wire::rational`, `fsl_replay_base::shared_wire::state`, `fsl_replay_base::shared_wire::transition`, `fsl_replay_base::shared_wire::locus`, `fsl_replay_base::shared_wire::wire_values`, `fsl_replay_base::result::wire::witness_record`, `fsl_eval::temporal`, `fsl_eval_kernel::automaton::timed_claim_funding`, `fsl_eval_kernel::key`, `fsl_replay_base::model_check::subject_identity::settlement_scope` | type items, plus the individual plain-data evidence type `fsl_replay_certificate_check::certificate::zone_certificate::AbstractModelJoinSupply` |
| B-13 | Plan certificate evaluation | `fsl_eval::automaton::policy`, `fsl_eval::automaton::policy_native`, `fsl_eval::semantic_incomplete`, `fsl_eval::simulation::model::timed::weighted_plan_regions`, `fsl_eval::value::collections`, `fsl_eval::value::expression` | the items the check's data records |
| B-14 | Model key storage and kernel vocabulary | `fsl_eval_kernel` | the items the check's data records |
| B-15 | Shared task-transition data (narrows B-1) | `fsl_foundation::task_transition` | type items |
| B-16 | Temporal profile vocabulary (B-12 exact item) | `fsl_replay_engine::source_finite_subject` | the items the check's data records |
| B-17 | Route context and stop vocabulary | `fsl_eval::context`, `fsl_eval::value::stop`, `fsl_eval_kernel::probabilistic`, `fsl_replay_spine::route`, `fsl_replay_base::reference_budget` | the items the check's data records |
| B-18 | Checked proof intermediate representation reads | `fsl_proof_ir::term` | the items the check's data records |
| B-19 | Hybrid replay setting names | `fsl_replay_certificate_check::hybrid_replay::check` | the items the check's data records: the exact setting-name constants |

The S-6 entries for `DecisiveSearch`, `TemporalTrace`, `CaptureReading`,
`LetterStop`, `TemporalLetters`, `TemporalPosition`, `TimedTrace`,
`ComponentPosition`, `ComponentTrace` and `TupleLetters` were removed after
the current inventory found no checker/producer sharing sites for those
items. S-6 retains only evaluator behavior with actual shared sites.

B-18 records only the checked operation and function projections used by the
shared package readers. Proof-member preparation and result conversion remain
outside this row.

B-11's recorded `request::decoder::decode_model_subject` admits the
same request members as the source/package request readers and checks only
the supplied model selector against the supplied obligation identity. It
does not resolve that selector in a package, derive a subject or evaluate a
claim; those checks remain in the checker entry.

Named exception (B-10): the producer and the checker read one declared route
table and one locked-run value mapping. It is permanent and is not one of
the recorded temporary exceptions. A wrong row or entry is a defect both
sides carry; each side checks every row and entry against hand-written
expectations (FR-921-AC-5). The locked-run mapping is on main since the
admission table of QSL-3494 (FSL PR #4079): `LOCKED_RUN_TERMINAL` in
`fsl_eval::simulation::model` (B-6), whose value type
`fsl_eval_kernel::probabilistic::MonitorVerdict`, an enum, is the item the check's
data records under B-10.

The parts above are shared with producer code by design. A defect in them is
not caught by mutation; the false-claim corpus is the evidence against them.
`fsl_eval` has no other part in the base except the exact B-12 type items and the B-17 route context and stop items below: `automaton` outside B-9 and `policy`,
`probabilistic`, `fairness`, `hyper`, `smt`, `temporal`, `value`,
`execution`, `bare` and `policy_budget` are outside it.

#### Native automaton state data (B-9)

B-9 retains the following additional native type items as one data definition
for guard masks, local state addresses, bounded state variants and certificate
key configurations. This permits their stored fields, not their derivation:

- `fsl_eval_kernel::automaton::letter::Guard`
- `fsl_eval_kernel::automaton::key::SubjectKind`
- `fsl_eval_kernel::automaton::key::SafetyItem`
- `fsl_eval_kernel::automaton::key::SafetyState`
- `fsl_eval_kernel::automaton::key::KeyRefusal`
- `fsl_eval_kernel::automaton::key::NotTranslated`
- `fsl_eval_kernel::automaton::key::TranslationRefusal`
- `fsl_eval_kernel::automaton::bounded::BoundedKind`
- `fsl_eval_kernel::automaton::bounded::BoundedState`
- `fsl_eval_kernel::automaton::key_buchi::BuchiPhase`
- `fsl_eval_kernel::automaton::key_buchi::BuchiState`
- `fsl_eval_kernel::automaton::key_state::Configuration`
- `fsl_eval_kernel::automaton::key_state::DistanceBucket`
- `fsl_eval_kernel::automaton::key_state::HistoryOperand`
- `fsl_eval_kernel::automaton::key_state::Obligation`
- `fsl_eval_kernel::automaton::key_state::Occurrence`
- `fsl_eval_kernel::automaton::key_state::PastMemory`
- `fsl_eval_kernel::automaton::key_state::PastOperator`
- `fsl_eval_kernel::automaton::key_state::Polarity`
- `fsl_eval_kernel::automaton::key_state::Window`

The immutable discriminator `fsl_eval_kernel::automaton::key::AUTOMATON_STATE_KEY_V1`
is literal format data. Existing `Atom::index` and `Letter::bits` read raw
stored indices or bits; `Letter::from_bits` only wraps supplied bits. These
exact operations compute no translation, judgement, context or state key.
No other method is admitted by these type items: context derivation, key
derivation, translation and monitor construction, step and terminal rules
remain checker-owned.

#### Shared task-transition data (B-15)

B-15 admits the three plain task-transition data types shared by evaluator,
producer and replay. `fsl-foundation::task_transition` defines their fields
and variants only; evaluator validation and replay projection remain in their
own crates. The type-only extent admits no associated functions or trait
implementations.

- `fsl_foundation::task_transition::TaskProductTransition`
- `fsl_foundation::task_transition::TaskTransitionAction`
- `fsl_foundation::task_transition::TaskTransitionIdentity`

The checker guard tests that these types are accepted while a method on one
of them is still rejected. B-12 holds 149 type items and B-15 holds 3,
for a combined count of 152.

#### Native interface data (B-12)

B-12 additionally admits only these exact native type items, so query,
fairness, bounded-measure and hybrid-certificate producers and checkers retain one
interface data definition:

- `fsl_eval_kernel::automaton::capture_vector::CaptureBound`
- `fsl_eval_kernel::automaton::capture_vector::CaptureVector`
- `fsl_eval_kernel::automaton::capture_vector::CapturedLane`
- `fsl_replay_certificate_check::certificate::zone_certificate::AbstractModelJoinSupply`
- `fsl_eval::temporal::ActivationObservation`
- `fsl_eval_kernel::automaton::timed_claim_funding::TimedClaimError`
- `fsl_eval_kernel::key::StateKeyError`
- `fsl_replay_base::model_check::subject_identity::settlement_scope::ScopeProjectionError`
- `fsl_replay_base::target::ModelSubjectTarget`
- `fsl_replay_base::model_check::subject_identity::SubjectIdentity`
- `fsl_replay_base::model_check::hyper_smt_outcome::ProductMember`
- `fsl_replay_base::model_check::hyper_smt_outcome::HyperProductIdentity`
- `fsl_replay_base::target::ReplayTarget`
- `fsl_replay_settle::settle::premise::TransferPremiseValue`
- `fsl_replay_settle::settle::premise::PremiseDecision`
- `fsl_replay_certificate_check::hybrid_replay::certificate::wire::HybridCertificate`
- `fsl_replay_certificate_check::hybrid_replay::certificate::wire::Body`
- `fsl_replay_certificate_check::hybrid_replay::certificate::wire::WireStep`
- `fsl_replay_certificate_check::hybrid_replay::certificate::wire::WireBox`
- `fsl_eval::simulation::protocol::fairness::FairnessOrigin`
- `fsl_eval::simulation::protocol::fairness::ProtocolFairness`
- `fsl_eval::simulation::protocol::fairness::ProtocolFairnessError`
- `fsl_eval::simulation::protocol::fairness::ProtocolTarget`
- `fsl_eval_kernel::fairness::constraint::Constraint`
- `fsl_eval_kernel::fairness::constraint::Obligation`
- `fsl_eval_kernel::fairness::constraint::Strength`
- `fsl_eval_kernel::fairness::error::FairnessError`
- `fsl_eval_kernel::fairness::graph::Edge`
- `fsl_eval_kernel::fairness::graph::EdgeLabel`
- `fsl_eval_kernel::fairness::graph::Identity`
- `fsl_eval_kernel::fairness::graph::Vertex`
- `fsl_eval_kernel::fairness::lasso::LassoFairness`
- `fsl_eval_kernel::fairness::lasso::LoopStep`
- `fsl_eval::hyper::closed::ClosedVerdict`
- `fsl_eval::hyper::finite::FiniteFalseTuple`
- `fsl_eval::hyper::product::Property`
- `fsl_eval::hyper::product::HyperState`
- `fsl_eval::hyper::product::HyperReconstruction`
- `fsl_eval::hyper::product::PropertyReconstruction`
- `fsl_eval::hyper::product::WitnessMemberReconstruction`
- `fsl_eval::hyper::product::ModelComponentReconstruction`
- `fsl_eval::hyper::product::ComponentStep`
- `fsl_eval::hyper::product::HyperTransition`
- `fsl_eval::hyper::product::HyperKey`
- `fsl_eval::hyper::product::PropertyKey`
- `fsl_eval::hyper::product::HyperFinding`
- `fsl_eval::hyper::product::HyperProductHalt`
- `fsl_eval::hyper::seam::ParameterBinding`
- `fsl_eval::hyper::seam::StepLabel`
- `fsl_eval::hyper::seam::MatchReading`
- `fsl_eval::hyper::seam::MatchIncomplete`
- `fsl_eval::hyper::seam::HyperSlot`
- `fsl_eval::hyper::seam::MatchPart`
- `fsl_eval::hyper::witness::Partner`
- `fsl_eval::hyper::witness::WitnessMember`
- `fsl_eval::hyper::witness::WitnessSet`
- `fsl_eval::temporal::letters::AtomReading`
- `fsl_eval::temporal::letters::UndefinedCause`
- `fsl_eval::temporal::outcome::TemporalOutcome`
- `fsl_eval::temporal::outcome::TemporalRefusal`
- `fsl_eval::temporal::outcome::UndefinedEvaluation` — carries the original undefined atom's position and cause for the independent event-position plan reader.
- `fsl_eval::simulation::reduction::ConstraintValue`
- `fsl_eval::simulation::protocol::ProtocolLoopProofFailure`

- `fsl_eval::smt::kind::SmtQueryKind`
- `fsl_eval::smt::limits::SmtEncodingLimits`
- `fsl_eval::smt::query::SmtItem`
- `fsl_eval::smt::refinement::RefinementCertificateRequest`
- `fsl_eval::smt::refinement::RefinementQueryKind`
- `fsl_eval::smt::refusal::ExpressionLocus`
- `fsl_eval::smt::refusal::LifecycleLocus`
- `fsl_eval::smt::refusal::Measure`
- `fsl_eval::smt::refusal::Refusal`
- `fsl_eval::smt::refusal::SmtEncodingRefusal`
- `fsl_eval_kernel::probabilistic::MeasurePlan`
- `fsl_eval_kernel::probabilistic::MeasurePayoff`
- `fsl_eval_kernel::probabilistic::MeasureComparison`
- `fsl_eval_kernel::probabilistic::MeasureError`
- `fsl_eval_kernel::probabilistic::MonitorState`
- `fsl_eval_kernel::probabilistic::FormulaState`
- `fsl_eval_kernel::probabilistic::DeadlineKind`
- `fsl_eval_kernel::probabilistic::DeadlinePhase`
- `fsl_eval_kernel::probabilistic::TimedOperatorState`
- `fsl_eval_kernel::probabilistic::MeasurePhase`
- `fsl_eval_kernel::probabilistic::Accumulator`
- `fsl_eval_kernel::probabilistic::Amount`
- `fsl_eval_kernel::probabilistic::key::MeasureProductKey`
- `fsl_eval_kernel::probabilistic::key::RewardKey`
- `fsl_eval::simulation::model::task_automaton::AutomatonClock`
- `fsl_eval::simulation::model::task_automaton::AutomatonDiagonal`
- `fsl_eval::simulation::model::task_automaton::BoundedSubtraction`
- `fsl_eval::simulation::model::task_automaton::CertificationRefusal`
- `fsl_eval::simulation::model::task_automaton::ClockAtom`
- `fsl_eval::simulation::model::task_automaton::ClockCarry`
- `fsl_eval::simulation::model::task_automaton::ClockReset`
- `fsl_eval::simulation::model::task_automaton::ClockRole`
- `fsl_eval::simulation::model::task_automaton::EdgeKind`
- `fsl_eval::simulation::model::task_automaton::Guard`
- `fsl_eval::simulation::model::task_automaton::JobPhase`
- `fsl_eval::simulation::model::task_automaton::LiveJob`
- `fsl_eval::simulation::model::task_automaton::LocationInfo`
- `fsl_eval::simulation::model::task_automaton::Overflow`
- `fsl_eval::simulation::model::task_automaton::Successors`
- `fsl_eval::simulation::model::task_automaton::TaskAutomatonRefusal`
- `fsl_eval::simulation::model::task_automaton::TaskControl`
- `fsl_eval::simulation::model::task_automaton::TaskEdge`
- `fsl_eval::simulation::model::task_automaton::TaskLocation`
- `fsl_eval::simulation::model::task_automaton::TaskTemplate`
- `fsl_eval::simulation::model::task_product::AllowancePhase`
- `fsl_eval::simulation::model::task_product::CriticalityMode`
- `fsl_eval::simulation::model::task_product::TaskProductClock`
- `fsl_eval::simulation::model::task_product::TaskProductClockKind`
- `fsl_eval::simulation::model::task_product::TaskProductJob`
- `fsl_eval::simulation::model::task_product::TaskProductModeSwitch`
- `fsl_eval::simulation::model::task_product::TaskProductPlan`
- `fsl_eval::simulation::model::task_product::TaskProductPlanRefusal`
- `fsl_eval::simulation::model::task_product::TaskProductRelease`
- `fsl_eval::simulation::model::task_product::TaskProductReplayRefusal`
- `fsl_eval::simulation::model::task_product::TaskProductStateKeyRefusal`
- `fsl_eval::simulation::model::task_product::TaskProductTask`
- `fsl_eval::simulation::model::task_product::TaskProductTrace`
- `fsl_eval::value::collections::Sequence`
- `fsl_eval::value::composite::ConstructionSite`
- `fsl_eval::value::composite::FieldRead`
- `fsl_eval::value::expression::causes::NonintegralNarrowing`
- `fsl_eval::value::expression::causes::UnsupportedConstruct`
- `fsl_eval::value::expression::causes::OnlyNotOneCause`
- `fsl_eval::value::expression::causes::ModelQueryRefusal`
- `fsl_eval::value::expression::causes::NamedPopulationIncomplete`
- `fsl_eval::value::expression::causes::ObjectFieldIllTyped`
- `fsl_eval::value::expression::causes::HistoryUnresolved`
- `fsl_eval::value::expression::causes::NavigationRefusal`
- `fsl_eval::value::expression::causes::ClockOriginUnavailable`

#### Shared wire projections (B-12)

These exact helpers map stop records to their wire catalog codes, read the
allocator request carried by a stop, or construct the fixed-serialization
rational value. They do not decide a certificate or a terminal verdict.

- `fsl_replay_base::shared_wire::diagnostic::stop_record_catalog`
- `fsl_replay_base::shared_wire::diagnostic::stop_catalog`
- `fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog`
- `fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes`
- `fsl_replay_base::shared_wire::rational::whole_rational`

#### Plan certificate evaluator types (B-13)

These types carry checker-owned policy data, borrowed term views or typed
evaluation stops:

- `fsl_eval::automaton::policy::PolicyContext` — holds the checked clause node, claim occurrence, checked parameter and actual instance key supplied by the checker.
- `fsl_eval::automaton::policy::PolicyState` — represents one checker-owned policy monitor state.
- `fsl_eval::automaton::policy::PolicyStateError` — carries typed policy-evaluation refusals.
- `fsl_eval::automaton::policy::StepPolicy` — describes a supported policy compiled from the checked temporal clause.
- `fsl_eval::automaton::policy_native::PolicyTraceIndex` — indexes only the invoking reader's copied state keys and original timestamps.
- `fsl_eval::value::expression::evaluate::plan_nodes::PlanNode` and `fsl_eval::value::expression::plan_terms::PlanTerms` — borrow original checked bodies or authenticated native reader terms.
- `fsl_eval::value::expression::TemporalUseFailure` — retains an original predicate-use refusal.

#### Plan certificate evaluation functions (B-13)

These exact operations evaluate checked inputs or carry their typed
outcomes. They do not read producer search state or process-global state:

- `fsl_eval::automaton::policy::PolicyStateError::from` — converts a passed stop, stop record or claim error into the typed policy refusal.
- `fsl_eval::automaton::policy::StepPolicy::new` — compiles a policy from the checked temporal clause supplied by the checker.
- `fsl_eval::automaton::policy::StepPolicy::compare_states` — compares the checker-supplied policy states under caller-owned finite value and storage bounds and the cancellation handle; a reached bound returns its typed common stop.
- `fsl_eval::automaton::policy::StepPolicy::copy_states` — copies supplied policy monitor states for the producer/search-side checked plan reader under its owner storage bound and the caller's finite deadline/cancellation; a denied reservation preserves its typed stop.
- `fsl_eval::semantic_incomplete::snapshot` — reads only the catalog code and occurrence index from its passed incomplete-cause value, copies the catalog strings, and retains that same cause as the source; it reads no producer cache, search state or global state.
- `fsl_eval_kernel::collections::sum_exact` sums values under the original checked value type and caller-owned value and storage budgets. It preserves the typed collection result or stop.
- `fsl_eval::value::expression::evaluate_plan_node` — evaluates the supplied checked package node, scope and frame under caller-owned value/storage bounds and the finite deadline/cancellation handle; it creates a fresh evaluator over checked package data, reads no producer search state or global state and preserves common typed stops.

The invoking reader reserves copies against its owner storage bound, applies
the caller's value bounds and polls its finite deadline/cancellation handle.
A denied allocation or value operation preserves its original typed stop.

- `fsl_eval::automaton::policy_native::append_policy_stamp` — appends the caller's original timestamp under its storage allowance.
- `fsl_eval::automaton::policy_native::append_policy_state` — appends the supplied state under the original storage allowance.
- `fsl_eval::automaton::policy_native::copy_policy_delay` — copies an original exact delay under that allowance.
- `fsl_eval::automaton::policy_native::copy_policy_integer` — copies an original integer under that allowance.
- `fsl_eval::automaton::policy_native::copy_policy_stamps` — copies the caller's original timestamp word under its allowance.
- `fsl_eval::automaton::policy_native::copy_policy_trace` — copies the invoking reader's original trace prefix.
- `fsl_eval::automaton::policy_native::grow_policy_storage` — admits the original requested storage before growth.
- `fsl_eval::automaton::policy_native::retain_policy_trace` — retains that reader's original trace on its current ledger.

Four operations borrow the original checked time data and convert exact
coordinates. Five read original model state and invocation data. The
checker obtains all inputs from its own subject.

- `fsl_eval::automaton::policy_native::plan_clock_bound` — expresses an exact time comparison in the active coordinate system.
- `fsl_eval::automaton::policy_native::plan_clock_scale` — reads the exact coordinate scale from original clock bounds.
- `fsl_eval::automaton::policy_native::plan_clock_ratio` — expresses an original integer coordinate on its exact scale.
- `fsl_eval::automaton::policy_native::policy_tick_duration` — reads the admitted operation's original tick duration.
- `fsl_eval::automaton::policy_native::policy_plan_quiescence` — checks whether the caller's original final state admits idle continuation.
- `fsl_eval::automaton::policy_native::policy_states_equal` — compares original admitted model states.
- `fsl_eval::automaton::policy_native::policy_timed_initial` — reads original native initial states and clocks.
- `fsl_eval::automaton::policy_native::retain_complete_plan_actions` — retains the original native invocation distributions.
- `fsl_eval::simulation::model::timed::weighted_plan_regions::native_weighted_draw_regions` — reads the original guards, clock carries and resets for one draw and emits individual convex parts and draw-local successor lineage through the caller's zone operations and allowance. The checker derives positive-draw obligations, timestamp partitions and complete support.

Four operations inspect checked syntax and borrow original nodes. The
checker derives affine coefficients, cuts, endpoint admissibility and zone
partitions from its own terms. It checks weighted closure and certificates
using checker-owned zone operations.

- `fsl_eval::value::expression::evaluate::plan_classification::is_field` — reads a checked field selection from one supplied node.
- `fsl_eval::value::expression::evaluate::plan_classification::plan_reads_field` — locates field reads in the supplied checked plan expression.
- `fsl_eval::value::expression::evaluate::plan_classification::reads_field` — locates field reads in the supplied original subtree.
- `fsl_eval::value::expression::evaluate::plan_classification::step_sum_node` — borrows the supplied checked step-sum operand.

#### Moved model StateKey type (B-14)

These items store keys and clock constraints or declare a budget interface. The model key moved from
`fsl_eval::simulation` into the kernel crate.

- `fsl_eval_kernel::key::StateKey`
- `fsl_eval_kernel::key::IdentityMap`
- `fsl_eval_kernel::key::IdentitySet`
- `fsl_eval_kernel::key::StateKeySet`
- `fsl_eval_kernel::timed::PlaceConstraint`
- `fsl_eval_kernel::probabilistic::ProbabilisticKeyBudget`
- `fsl_eval_kernel::collections::Scope`
- `fsl_eval_kernel::collections::ValueCollectionHalt`
- `fsl_eval_kernel::collections::Shape`
- `fsl_eval_kernel::collections::Spec`
- `fsl_eval_kernel::collections::Iteration`
- `fsl_eval_kernel::collections::Absorbed`
- `fsl_eval_kernel::collections::Flow`
- `fsl_eval_kernel::collections::Finished`

ProbabilisticKeyBudget declares callbacks without
default bodies. No key derivation, constraint evaluation or probabilistic
product algorithm is granted by these entries.

#### Kernel data constructors (B-14)

- `fsl_eval_kernel::key::IdentityMap::default` makes an empty map.
- `fsl_eval_kernel::key::IdentitySet::default` makes an empty set.
- `fsl_eval_kernel::key::StateKey::from_canonical_bytes` wraps bytes the caller already encoded.
- `fsl_eval_kernel::timed::PlaceConstraint::new` stores the supplied place, operator and bound.
- `fsl_eval_kernel::collections::Spec::new` stores the checked iteration shape and value type.
- `fsl_eval_kernel::collections::ValueCollectionHalt::from` retains an exact stop in the typed collection halt.

#### Route context types (B-17)

A bounded run passes one execution context. Producer and checker each build
their own and read the same limits and cancellation handle through it.

- `fsl_eval::context::EvalContext` — holds the route's value limits, cancellation handle and storage ledgers.
- `fsl_eval::context::StorageSettings` — names the settings a storage stop reports.
- `fsl_replay_base::reference_budget::ReferenceResources` — borrows the caller's existing value bounds and storage budget for reference conversion.

#### Route context and stop operations (B-17)

These operations build a context, read or poll its limits, or move a stop
between its forms. None derives a member value or a verdict.

- `fsl_eval::context::EvalContext::route_root` — builds a context over the caller's limits and storage settings.
- `fsl_replay_spine::route::STORAGE_SETTINGS` — names the route settings used by each evaluator context.
- `fsl_replay_spine::route::route_bounds` — builds the route bounds over the caller's value limits and cancellation.
- `fsl_replay_spine::route::route_ctx` — builds the evaluator context over those bounds and the caller's storage limits.
- `fsl_replay_base::reference_budget::ReferenceResources::new` — pairs the same caller-owned bounds and storage budget without allocating or changing either one.
- `fsl_eval_kernel::probabilistic::MeasureError::from` — wraps the supplied kernel stop without changing its cause.
- `fsl_eval::context::EvalContext::bounds` — returns the held limits and cancellation handle.
- `fsl_eval::context::EvalContext::poll` — reports an observed cancellation as its stop record.
- `fsl_eval::value::stop::from_stop` — writes a result carrying a stop as the kernel outcome.
- `fsl_eval::value::stop::into_stop` — writes a kernel outcome as a result.
- `fsl_eval::value::stop::refused` — wraps a supplied refusal as a stop.
- `fsl_eval::value::stop::undefined` — wraps a supplied undefined cause as a stop.
- `fsl_eval::value::stop::admit_occurrences` — polls, then compares a supplied count with the value-occurrence bound.

#### Checked proof intermediate representation types (B-18)

The package reader receives the original checked operation projection type.

- `fsl_proof_ir::term::producer::CheckedOperation`

#### Checked proof intermediate representation reads (B-18)

The package reader shares only checked operation and function projections.

- `fsl_proof_ir::term::producer::CheckedOperation::context`
- `fsl_proof_ir::term::producer::CheckedOperation::operation`
- `fsl_proof_ir::term::producer::checked_function_parts`
- `fsl_proof_ir::term::producer::checked_operation`

#### Hybrid replay setting names (B-19)

B-19 records only these setting-name constants used in hybrid replay
limit diagnostics. They are data labels, not functions that construct limits
or refusal codes:

- `fsl_replay_certificate_check::hybrid_replay::check::MAX_BOXES`
- `fsl_replay_certificate_check::hybrid_replay::check::MAX_COEFFICIENT_BITS`
- `fsl_replay_certificate_check::hybrid_replay::check::MAX_CONSTRAINTS`
- `fsl_replay_certificate_check::hybrid_replay::check::MAX_REPLAY_STEPS`
- `fsl_replay_certificate_check::hybrid_replay::check::MAX_WITNESSES`

#### Temporal profile vocabulary (B-16)

- `fsl_replay_engine::source_finite_subject::profile_reads` supplies the constant profile reading without admitting the producer's other items.

#### Plan certificate transport data (B-12)

The producer and independent checker share this data-only representation.
These exact types carry the plan certificate to the checker; the
transport contains no producer rules or checker decisions:

- `fsl_replay_base::plan_certificate_transport::CertificateKind`
- `fsl_replay_base::plan_certificate_transport::CertificateObjective`
- `fsl_replay_base::plan_certificate_transport::CertificateNodeKey`
- `fsl_replay_base::plan_certificate_transport::CertificateStep`
- `fsl_replay_base::plan_certificate_transport::CertificateOutcomeState`
- `fsl_replay_base::plan_certificate_transport::CertificateScenario`
- `fsl_replay_base::plan_certificate_transport::PlanCertificateEntry`
- `fsl_replay_base::plan_certificate_transport::PlanCertificateCheckConfig`
- `fsl_replay_base::plan_certificate_transport::TimedCertificateCell`
- `fsl_replay_base::plan_certificate_transport::PlanCertificateTransport`

This is a type-only extent. It admits no other SMT or probabilistic type,
including `Term`, and no method or trait implementation, encoder, normalizer,
monitor, query derivation, measure transition, payoff, key validation or key
restoration. The native measure-key `Encode` implementation is not admitted.
The task entries above admit only supplied records, enum variants and refusal
data. They admit neither `TaskAutomaton` nor `TaskProductSystem`, nor task
selection, plan construction, scheduling, rank, lowering, transition, key or
replay methods. Producer and checker derive those rules independently over
the same native storage.
The exact fairness constructor `fsl_eval_kernel::fairness::graph::Vertex::new` is
C-2 supplied-member assembly: its body only stores the caller's index in the
native `Vertex`. It derives no graph membership, edge, fairness constraint or
judgement. No other `Vertex` or `Graph` method is admitted by this recording.
The exact functions `fsl_eval_kernel::fairness::graph::Identity::new` and
`fsl_eval_kernel::fairness::lasso::LoopStep::new` are also C-2 supplied-member
assembly. The former stores the supplied scalar; the latter stores the
supplied label and collects the supplied identities as a set. Neither derives
enabledness, a transition identity, an obligation or a fairness judgment.
This permits no semantic iterator, other method, graph analysis or loop
judgment, and supplies no collection-allocation owner, budget or cancellation
handle. Caller allocation and cancellation obligations remain separate.
`fsl_eval::simulation::protocol::fairness::ProtocolFairness::new` is C-2
supplied-member assembly: it stores the supplied kind, target, granularity and
origin. Its plain accessors `kind`, `target`, `granularity` and `origin` are C-3
reads. Neither derives a class, a constraint or a fairness set; the checker
rebuilds the set from its checked protocol and resolved memory.
The canonical JCS `impl Encode for ProtocolFairness` (recorded as the C-1
entry `fsl_eval::simulation::protocol::fairness::ProtocolFairness::encode_into`)
writes a member's four fields to canonical bytes; the checker orders and
deduplicates its rebuilt set by those bytes. It derives no member.
`fsl_replay_base::contract_check::vocabulary::DocumentLocus::new` is C-2 document assembly from
the supplied node and origin role/ordinal; it resolves no claim or occurrence.
`fsl_replay_base::model_check::replay::vocabulary::authored_induction_sidecars::AuthoredInductionSidecars::from_sha256`
is C-2 assembly from the two digests already computed by its caller; it only
spells those digests in the closed sidecar wire representation. The checker
binds the original handoff bytes independently.
`fsl_replay_certificate_check::certificate::zone::Zone::from_stored_bounds` is C-2 supplied-member
assembly: it checks that `dim * dim` bounds were supplied and stores them in the
zone's `2c` and `2c + 1` cell encoding, and it runs no closure and derives no
bound, so a checker accepts the stored zone only when `is_canonical`.
The value entries retain only supplied collection/composite state and typed
outcome payloads. They grant no collection transition, expression evaluator,
field projection, admission, classification constructor or `From` method.
Producer and checker derive expression meaning and collection transitions
independently; raw stored fields carry no evaluator or callback authority.
The replay target entries retain only the supplied selector data.
`ModelSubjectTarget::model_root` returns its stored root reference (C-3).
`ModelSubjectTarget::from_occurrence`, target resolution and other selector
derivation remain outside this type extent.
The hybrid certificate entries retain the original stored form, step and
box members. Their public aliases do not create another wire schema, and
`HybridCertificate::body` returns only its stored body reference (C-3).
Certificate parsing, model reading, interval evaluation, flowpipe probing
and rule judgement remain outside this data extent.
The hyper entries retain only component, property, witness and reconstruction
storage and typed atom/match outcomes. They admit no product or matcher engine,
letter evaluation, witness search, key derivation or reconstruction operation.
The temporal, reduction and protocol outcome entries admit only stored variants
and payloads, not category derivation, constraint evaluation or loop-proof
validation. Finite false tuples retain only supplied trace identities and position;
they admit no quantification or replay operation.
The exact C-4 function `fsl_replay_base::fault::contract` only builds a stable fault identity from the invariant name the caller supplies; it decides no acceptance and derives no member. The C-4 functions `fsl_replay_base::fault::identity` and `fsl_replay_certificate_check::refinement::step::refinement_step` build a stable fault identity or a refinement-step fault from the stage and invariant name the caller supplies and decide nothing. The C-1 functions `fsl_replay_base::outcome::counterexample::temporal_wire`, `protocol_temporal_wire` and `binding_wire` and `fsl_replay_base::shared_wire::transition::protocol_transition_wire` and `protocol_send_record_wire` only place members in canonical wire form: each is copied from the counterexample, transition, send record or reference passed in, and the members a document derives (`trace_position`, the written position of an undefined evaluation, the state a terminal stutter repeats) are supplied by the caller. The checker derives them itself from the payload it holds in `model_check::replay::native_wire`, and compares the document it writes with the supplied one; the writers derive nothing and decide no judgement. The C-1 function `fsl_replay_base::hybrid_replay::counterexample::HybridCounterexample::from_wire` reads a formula-kind hybrid counterexample wire value to its typed members, applying the FR-193 `admit` well-formedness refusals (inverted intervals, a loop before the last position, the initial mode); it resolves no locus and decides no judgement. The C-4 function `fsl_replay_base::outcome::accounting::AccountingCount::new` only admits a counter at or below the RFC 8785 exact-integer bound, its C-3 `get` returns the stored count and its C-1 `deserialize` reads a canonical integer through `new`. The C-2 function `fsl_replay_base::shared_wire::transition::TransitionIdentity::borrowed` wraps a supplied transition for writing and its C-3 `into_model` returns the held transition. The C-1 function `fsl_replay_base::result::wire::fairness::fairness_wire` writes a supplied fairness constraint to its canonical member bytes. None derives a fairness constraint, a transition identity or a judgement.
The exact C-4 function
`fsl_replay_certificate_check::model_check::replay::poll_cancel`
(origin QSL-4555) reads only the invocation's cancellation handle and returns
its typed cancellation refusal, or the existing fault if the observed poll
has no cause. Its unit success carries no subject or claim fact. Callers
only propagate the refusal; it is not a check entry and has no route role.
This entry does not admit `probability_certificate::poll_cancel`.
The exact C-4 function
`fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimits::interval_scalar_setting_with_scale`
projects the existing interval setting, its configured value and the scalar
expansion scale used to conservatively map a document's needed count. It
constructs no new caller budget and derives no claim or certificate member.
The exact C-4 function
`fsl_replay_certificate_check::certificate::task_product::replay::TaskProductTraceReplayRefusal::code`
maps an existing native refusal to its catalog code. It derives no certificate
member or verdict.
The exact C-1 functions
`fsl_replay_base::model_check::subject_identity::SubjectIdentity::to_settlement_scope`
and `fsl_replay_base::model_check::subject_identity::project_settlement_scope`
write supplied identity components through one private canonical metadata
encoder, funded by the invocation's borrowed output owner. These functions
are added by QSL-4555. They derive no member: sorting, deduplication and
universe concatenation, including funding of those inputs, belong to the
checker before it invokes the component writer. Identity constructors,
`SubjectIdentity::of`, `bound_key` and `universe` are not admitted by these
entries. `ProductMember` is B-12 data only.
`HyperProductIdentity` is also B-12 data only (origin QSL-4555); its exact
C-3 getters `clause`, `subjects` and `instance` return only the held member
references. Its constructors, `of`, `check_subjects`, `check_instance` and
encoding operations remain outside this admission.
The exact plain data types
`fsl_replay_settle::settle::premise::TransferPremiseValue` and
`fsl_replay_settle::settle::premise::PremiseDecision` are B-12 type-only
items (origin QSL-4519). The latter's C-3 getters `value`,
`transfer_context`, `matches_original` and `request_index` return only their
held fields. Its exact `native` and `observed` projection bodies are the
two items approved by coordinator ruling e90ee889: the former reads the
effective decision and unchanged custody from its borrowed concrete native
record; the latter reads only the observed decision and index and sets
custody absent and the match flag false. Neither accepts supplied label,
context or match data. They are not C-3, no type-wide constructor admission
follows, and `TransferPremiseValue::of` stays private. Original records and
their causes remain with the issuing owner outside settling entry inputs.
The exact C-1 functions
`fsl_replay_base::shared_wire::transition::protocol_transition_wire_with_budget`,
`fsl_replay_base::shared_wire::transition::protocol_send_record_wire_with_budget`
and `fsl_replay_base::shared_wire::transition::protocol_wire_from_native` share
only canonical wire conversion. The first two invoke the existing native
budgeted writers for a typed `ProtocolTransition` or `SendRecord`;
`protocol_wire_from_native` canonical-reads those native bytes and writes the
existing protocol wire shape under the caller's identity limits, budget and
cancellation handle. The producer enumerates its native transitions and the
checker independently enumerates and matches successors; these functions
choose no transition, occurrence, replay result or verdict. No other
`shared_wire::transition` function is included by this classification.

Any shared field-only wire encoding must be separately recorded as C-1;
producer and checker derive the encoded fields independently.
A stored-member
accessor is shared only when separately recorded under its actual codec class.
The C-2 function
`fsl_replay_base::exact_probabilistic::ProbabilitySubsystemCertificate::from_canonical_bytes`
only stores the bytes its caller admitted or wrote. The C-2 function
`fsl_replay_base::proof_result::failed_step::UndeterminedStep::from_parts` only
stores the cause and the evaluation outcome its checker caller supplies; it
derives neither.
The C-1 reader `fsl_model_intake::parse_neutral_document` decodes supplied
JSON syntax into the existing neutral package document and rejects duplicate
names and inexact numeric lexemes. It performs no FCD schema or model-unit
decision. The checker assembles package identity membership into the existing
neutral input type; model-unit compilation and FCD validation remain producer-
side, while FSL package selection performs its own semantic checks on the
neutral documents.
The C-1 functions `fsl_replay_base::outcome::counterexample::protocol_step_members_with`,
`fsl_replay_base::reference_codec::written_native_json_with_budget`,
`materialize_recording_document_with_budget`,
`materialize_recording_document_with_ordinary_items`,
`fsl_replay_base::shared_wire::join_pointer_with`,
`fsl_replay_base::shared_wire::state::StateLocus::read_with_budget`,
`fsl_replay_base::shared_wire::transition::protocol_transition_wire_with_budget`,
`protocol_send_record_wire_with_budget` and `protocol_wire_from_native` only
read or write their supplied canonical representation under the caller's
budget. The protocol step reader checks the wrapper's required and optional
members and discriminator, then returns the supplied post-state; it derives
no transition, state or claim.
The C-1 function
`fsl_replay_certificate_check::probability_certificate::document::scheduler_choice::write_scheduler_choice`
only writes the scheduler choice its caller supplies, with the same codec body
the public `ProbabilisticSchedulerChoice::to_bytes` method had. It copies the
supplied actions and weights into canonical JCS and reads the bytes back for
syntax, canonical form, positive distinct weights, scalar bits and total mass 1;
it derives no action, weight or model decision.
The exact C-2 builder `fsl_replay_base::reference_codec::clone_recording_json_with_budget`
recursively copies the caller-supplied JSON members to an owned tree under the
same caller budget; it reads no claim, schema or producer decision. The C-2
builder `fsl_replay_base::result::wire::witness_record::ProtocolWitnessWire::recording` stores only
the supplied deciding-element text, path and optional trace-position text.
Protocol family checks, native membership and canonical-position validation
remain in the checker replay path before the builder is called.
The C-1 function
`fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream::validate_catalog` checks
only the recorded stream's diagnostic catalog pair and the declared text shape
of its diagnostic payload; it derives no result or claim.
The checker constructs any semantic request fields from its own checked owner;
the shared storage does not grant a caller's readers or systems authority.

### No other shared semantics

The task-product wire discriminator and four wire readers and writers are
C-1. They transport the supplied document without deciding its queue bounds.
The hybrid locus coordinate reader decodes only a node and ordinal. The
handoff package reader admits submitted bytes and their dependency identities
through B-1 before any claim is evaluated. The source and package HybridInput
builders are C-2 because they borrow the admitted model and claim. The two
ConcreteTransition application accessors are C-3 because they borrow the
recorded operation. The fixed case limit and task refusal labels are C-4.
The reference codec resource methods retain the original byte limit,
cancellation handle and refusal through B-12.

The checker replays protocol actor identity and selects refinement history
operations independently. Its task-row matcher checks the submitted count
against both deadline inequalities without calling the candidate builder.
The checker exports file preserves facade paths only. Permission to name
a checker function is assessed at its defining owner for every caller.
The hybrid certificate, exact and static replay entries taking HybridInput
serve R-46, R-47 and R-48 respectively.

The exact C-2 builder
`fsl_replay_base::certificate::plan::checker::vocabulary::SourcePlanSelection::new`
verifies ownership of the declarations supplied by its caller and copies their
existing synthesis and policy occurrence identities. The checker resolves
these selections again in its actual subject.

- Outside the trusted base, no function or method SHALL be named both by
  checker code and by producer code.
- A function defined in checker code is judged only by the producer-call rule; the shared-semantics rule covers functions defined outside checker code.
- Producer code SHALL name checker code only through a check entry, a codec
  function or a type item of checker code.
- A codec function SHALL belong to one codec class: C-1 a reader or writer
  between a typed value and its canonical bytes; C-2 a builder that
  assembles a document from members its caller already computed; C-3 an
  accessor that returns a member, or a reference to one, without computing
  it; C-4 a constructor of limits or refusal codes. A function that
  derives a member value is in no codec class. A codec function may be
  named by both checker code and producer code: the one-type rule keeps it
  shared, and neither rule above counts it. That a codec function derives no member value is checked by the review of the change that records it.
  The exact C-3 task accessors `TaskLocation::source`, `source_key` and
  `control`, and `Guard::alternatives` in
  `fsl_eval::simulation::model::task_automaton`, return only their held
  members or references; no other task guard method is admitted.
  The exact C-3 accessors on
  `fsl_eval::simulation::model::PreparedClauseLetters` are `source` and
  `package_capture_atoms`. They return the held original clause occurrence
  and the held package indices whose authenticated Holds use binds a
  capture. The counted checker selects and evaluates its own letters.
  The exact C-3 accessors on
  `model_check::replay::observations::ModelTraceSettlement` are
  `observation` and `into_observation`; those on `ModelTraceReplayResult`
  are `settlement`, `hints`, `terminals` and `into_observations` (all in
  `fsl_replay_certificate_check`). They only borrow or move held members;
  none constructs a checker result or promotes an observation.
  The exact C-1 functions `product_action::Schedule::read_canonical`,
  `product_action::Schedule::read_canonical_with_budget`, and
  `product_action::Schedule::read_transition` read a supplied schedule triple
  or FR-181 transition and check its canonical bytes and member shapes only. They
  derive no operation, receiver, arguments, enabled choice or reset policy.
  A checker of a reset policy SHALL independently admit its Reset/Identity
  action form and retain the decoded native action; this codec grants no
  `Schedule::of`, general action parser or source-key derivation permission.
  The bounded reader borrows the caller's original identity policy, byte
  reservation and cancellation handle; it creates no policy default or
  additional caller resource allowance. Its listing supplies no caller-funding or first-denial
  qualification. This classification does not qualify physical allocation or
  change the enclosing operation's byte bounds or cancellation.
- A check entry is a public function of checker code that returns a
  checker's verdict on a certificate, witness or counterexample, and SHALL
  belong to at least one route.

### No producer objects

- A check entry SHALL take as evidence only the certificate (bytes or typed
  document), the checked package or byte provision, the claim and subject
  binding, the checker's limits and `&Cancel`.
- A check entry SHALL NOT take, as a parameter, as `self`, or through a field
  of any type it takes, a value of a producer-built type: a `ModelSystem`,
  `TimedSystem`, `ProtocolSystem`, `TaskProductSystem`, `ScheduleSubject`,
  `AbstractProtocolSystem`, `RefinementSystems` or `FiniteTracePopulation`;
  any implementation of `ModelLetters`, `TemporalLetters`, `HyperLetters`,
  `TupleLetters`, `StepMatch` or `ModelEvaluator`; a closure, function
  pointer or `dyn Fn*`; a value that carries behaviour of an S-1 to S-9 row,
  namely a `BoundedTranslation`, `SafetyTranslation`, `PropertyAutomaton`,
  `Monitor`, `QualifiedBoundedMonitor`, `MeasurePlan`, `HyperProduct`,
  `ProjectedProduct`, `WitnessProduct`, `CheckedStepMatch` or
  `CheckedHyperLetters`; or the quantifier list `FiniteQuantifier` of a finite
  hyper claim, a reading of the claim the checker must derive itself. The
  checker SHALL build its own from the checked package.
  A resolved `std::marker::PhantomData` or `core::marker::PhantomData`
  carries no runtime value; its type arguments are variance and ownership
  markers, not stored callbacks. A same-named workspace type has no such
  exemption, and real callback fields remain forbidden.
- A checker subject is not a producer object when (i) its subject
  constructors are its only constructors; (ii) its holding fields are
  private or `pub(in crate::probability_certificate)` (the module that
  defines it); (iii) no method or associated function, inherent or in a
  trait impl, returns a type that carries a producer-built type, and no
  associated type of its trait impls carries one; and (iv) no impl of it
  has a signature that takes a producer-built type (a `From<ModelSystem>` or
  `AsRef<ModelSystem>` impl, for example). A subject that breaks one of these
  is judged as a check entry that takes the producer-built type.
- Two implementations of those traits are not producer objects: the checked
  package (`CheckedPackage`, or `BarePackage` on the package route) and a type
  of checker code.
- A plain data type an S row concerns is not a producer object: it carries no
  behaviour the producer supplies and no value the checker must derive. These
  are allowed: `AutomatonStateKey` (a certificate member the checker
  recomputes and compares), `SmtEncodingLimits` (a checker limit),
  `RefinementCertificateRequest` (the package, refinement key and the two
  subjects: subject binding; producer and checker construct the request
  independently),
  `ParameterBinding` (the clause instance: claim binding), `FiniteFalseTuple`
  (the counterexample itself), `ProtocolFairness` (a member
  of the protocol assumption witness the replay checks) and `UndefinedCause`
  (a member of the contract counterexample the replay checks).

The exact-plan certificate entry independently validates the original native schedule and certificate; its initial-point derivation is private checker code. The schedule writer and producer derivation remain producer code. A cancellation SHALL NOT be reported as a malformed-certificate refusal.

### Replay decisions excluded from settlement inputs

A listed checked settlement entry SHALL NOT accept any of these replay
decision types, directly or transitively through a field, receiver, alias,
trait or associated type. This input rule does not restrict reading the
observations returned by an independent checker.

| Replay decision type |
| --- |
| `ModelTraceReplayResult` |
| `ModelTraceSettlement` |
| `ModelTraceObservation` |
| `GraphReplayResult` |
| `GraphReplaySettlement` |
| `ProtocolReplayResult` |
| `ProtocolReplaySettlement` |
| `RefinementTraceSettlement` |
| `RetainedRefinementTraceSettlement` |

### Route parity and admission

- The check records a semantic rule's canonical checker function and the
  source and package entry functions that serve it. A common checker entry
  may own the rules it applies as a set; an admission outside that common
  entry has its own row. A producer that applies the same admission is a
  third caller of that row, never a second owner. These records are data,
  not a second implementation of the rule.
- Over the resolved Rust call graph, every recorded caller SHALL reach the
  one recorded owner. A function name or import alone is not a call. The
  check SHALL fail on a missing or multiply defined owner, an owner outside
  checker code and the trusted base, or a caller that does not reach it,
  naming the rule and the source and package sites (and producer site when
  recorded). This catches a route that substitutes its own function or an
  inline copy; it does not claim to prove the function's semantics. Aliased
  free and associated function calls are resolved as in "Names and
  detection"; a registered method is called by its resolved associated path.
- The following source entries are defined in checker files of
  `fsl_replay_engine`. Their route identifiers and decisions are unchanged.
  The producer binds compilation privately. The independent checks over the
  resulting subjects remain in `fsl_replay_certificate_check`.

  | Module in `fsl_replay_engine` | Source entries |
  | --- | --- |
  | `probability_certificate::source` | `check_probability_certificate_source`, `check_probability_certificate_package` |
  | `probability_certificate_wire` | `check_probability_certificate` |
  | `certificate::closed_form::check` | `check_closed_form` |
  | `model_check::graph_replay` | `replay_model_graph`, `replay_model_graph_with_temporal_selections`, `replay_model_graph_with_cancel_and_temporal_selections` |
  | `model_check::replay` | `replay_model_trace`, `replay_model_trace_with_temporal_selections`, `replay_model_subject` |
  | `model_check::replay` | `replay_protocol_trace_from_model_subject`, `replay_protocol_model_subject_with_temporal_selections`, `replay_protocol_trace_with_temporal_selections` |

- The following independent decisions in `fsl_replay_certificate_check`
  use those same routes. Each takes a checked package and an opaque input
  issued only by its checker preflight. The preflight retains the decoded
  request, limits and evidence together. Callers cannot set the selector
  flag, replace the protocol occurrence or substitute a graph envelope.

  | Decision | Preflight | Routes |
  | --- | --- | --- |
  | `model_check::replay::check_model_trace` | `fsl_replay_certificate_check::model_check::replay::preflight_model_trace` | R-49, R-50 |
  | `model_check::replay::check_protocol_trace` | `fsl_replay_certificate_check::model_check::replay::preflight_protocol_trace` | R-51 |
  | `model_check::graph_replay::check_graph` | `fsl_replay_certificate_check::model_check::graph_replay::preflight_graph` | R-54 |

  These exact checker-owned request admissions and replay entries in
  `fsl_replay_certificate_check` serve the existing routes:

  | Entry | Routes |
  | --- | --- |
  | `certificate::clock_selection::requires_checked_source_replay` | R-49, R-50 |
  | `certificate::clock_selection::validate_retained_declaration` | R-49, R-50 |
  | `certificate::clock_selection::validate_settlement_clocks` | R-49, R-50, R-51, R-52 |
  | `certificate::clock_selection::validate_stutter_reading` | R-49, R-50 |
  | `model_check::refinement_replay::replay_initial_refinement_query` | R-58 |
  | `model_check::hyper_replay::check_smt_product_binding` | R-41, R-55 |
  | `model_check::replay::global_conformance::check_global_conformance_pending` | R-51 |
  | `model_check::replay::global_conformance::global_conformance_has_unchecked_premises` | R-51 |
  | `model_check::replay::global_conformance::replay_global_conformance` | R-51 |

  A producer uses their returned values only to refuse, skip work or pass
  the value to independent settlement; it does not select a proved or
  refuted terminal value from a checker return.

  `check_smt_product_binding` (origin QSL-4555) opens the existing private
  hyper preflight and compares the supplied product's clause, ordered subjects
  and exact instance with checker-owned components. Its only caller is
  `settle_hyper_smt`; a returned mismatch refuses `ProductMismatch` naming its
  member and never selects a verdict. The settlement uses one
  `HyperSettlementRequest`, validating every overlapping replay/model limit
  before use or publication of used-limit metadata. Replay byte limits remain
  a distinct reader domain. No production route or output owner is created.

- The registered rule sets and admissions are:

  | Rule | Canonical owner | Source and package entry family |
  | --- | --- | --- |
  | probability-certificate | `fsl_replay_engine::probability_certificate::source::check_recompiled` | probability source and package certificate checks |
  | model-trace | `fsl_replay_certificate_check::model_check::replay::settle` | model trace replay |
  | model-trace-fairness | `fsl_replay_certificate_check::model_check::replay::admit_replay_fairness` | model trace replay, including checked-source replay |
  | protocol-trace | `fsl_replay_certificate_check::model_check::replay::ProtocolReplay::settle` | protocol trace replay |
  | protocol-capacities | `fsl_replay_certificate_check::model_check::replay::admit_protocol_capacities` | protocol trace replay |
  | state-graph-evidence | `fsl_replay_certificate_check::model_check::graph_replay::replay_evidence` | state-graph replay |
  | state-graph-subject | `fsl_replay_certificate_check::model_check::graph_replay::admit_subject_part` | state-graph replay |
  | state-graph-reading | `fsl_replay_certificate_check::model_check::graph_replay::admit_graph_reading` | state-graph replay |
  | state-graph-timed-model | `fsl_replay_certificate_check::model_check::graph_replay::open_graph_timing` | state-graph replay |
  | state-graph-truth | `fsl_replay_certificate_check::model_check::graph_replay::state_graph_truth` | state-graph replay |
  | digital-closed-subject | `fsl_replay_certificate_check::not_digitisable::digital_closed_constraint` (B-12) | digital state-graph replay; producer `fsl_analyze::analyze::state_graph_item::run_digital` |

  Canonical paths in this table are fully qualified. The data and this table SHALL
  agree. Source/package decoding and data projection remain route-specific;
  they do not decide a semantic rule. New split-route rules extend this
  table and its data in the same change.
- The digital closed-subject admission reads the checked subject's clock
  constraints, including family guards and invariants, before reading any
  evidence form. A strict `<` or `>` constraint refuses with the first
  constraint's checked locus; a closed subject passes this admission on
  both routes. The producer formats that locus and the checker reports
  `digital_subject`; both use `digital_closed_constraint` to decide it.

- Each rule a checker applies to a claim, subject or witness SHALL be one
  checker-side function, and every route that serves the rule SHALL call that
  function: the source route and the package (byte) route of a check entry
  do not each carry a copy of a rule. A rule that one route applies and its
  sibling route omits is a defect of the sibling, not a difference between
  routes (the QSL-3414, QSL-2834 and QSL-3429 stage-limit class).
- A route admits a claim or subject form only when the theorem the route's
  checker rests on covers it. The checker SHALL derive that admission from
  the theorem's conditions, on the checker side, from the checked package
  and claim alone. The admission data of B-10 records the result for the
  trusted base; it is not a second place the rule is written.
- A refusal that only the producer applies before it writes a certificate
  (for example `digital_closed_refusal` in `fsl-analyze` state-graph
  analysis, a second copy of the checker's closed-subject rule) is not an
  admission rule. It SHALL be one checker-side or trusted-base (B-12)
  function that the producer calls and the checker applies, so the producer's refusal and the checker's
  rejection cannot differ. The function names a refused form; it derives no
  certificate member, so the one-type rule above does not forbid the producer
  calling it. `not_digitisable_from_state_graph` (FSpec FR-272's refusal
  payload, in the B-12 module `not_digitisable`) is such a function, recorded
  under B-12.
- One admission decision differs between the spec and main: FR-243-AC-6
  declines `always possible` and `unique path` under `digital-clocks`, and
  the producer decides them. Arch ruled (2026-11-26) that the spec stands and
  the producer declines. The change belongs to the timed consolidation
  (cons-timed, with the admission table of QSL-3494), not to QSL-3499; this
  requirement records the ruling and its owner and carries no part of it.

### Removal order

- Each exception row group (S, P and O) SHALL have its own removal ticket and
  a named owner; a row group with no owned ticket is a defect of this
  requirement. The exception table below lists exactly the rows that remain:
  S-1, S-5, S-6, S-9, S-12, P-11 and P-12. A row that is not in the table is
  removed and SHALL NOT be named by checker code outside the trusted base.
- The must-fix commits of QSL-3499 (QSL-3503, QSL-3506, QSL-3550, QSL-3551)
  remove no row through QSL-3501. QSL-3551 and QSL-3625 take the `dyn RefinementRead`
  and `dyn RefinementWorld` request fields out of `check_simulation_certificate`
  and add the claim's refinement name. QSL-3501 (the checker-subject part,
  PR 4497) removes the model evaluator from four entries:
  `check_simulation_certificate`, `check_product_closure`,
  `check_refinement_smt_proof` and `check_state_graph`. Each now reads its
  subjects' model input from the checked package. `check_simulation_certificate`
  takes no refinement object and no producer-built subject: it opens the
  refinement and both subjects from the checked package (source and package
  route), serves the abstract model of the declaring package only (a
  dependency abstract package, ADR-020 RM-1, is not served, so such a
  refinement does not open and no certificate of it is accepted), and
  refuses a certificate that does not name the refinement of the claim it
  settles (FR-149-AC-12). The zone checkers now read their model input and
  temporal clause letters from the checked package as well. Their obligation
  identity is read by checker code from the shared `ItemObligation` or the
  schedulability claim occurrence, with no producer-supplied callback; O-8
  and O-9 are removed. The model and protocol closure,
  SCC-components and SMT proof checkers read their model input, clause,
  letters and invariant name from the checked package: their request names
  the package and the item by its claim occurrence, and a clause the package
  does not list is refused. `RefinementCheckRequest`, the
  producer's request, keeps both `dyn` types; it is not a checker request. The first QSL-3501 group is P-1, P-2's
  untimed key builders, P-3, P-4, P-5, O-1 and O-7; it is a later commit of
  the block or a stacked follow-on and does not hold the must-fix commits.
  P-2's timed items (digital and region key encoders and digital clock
  decoding) are removed by QSL-3656, after QSL-3489 and QSL-3324. The EN-5 part of S-1 is removed by
  QSL-3896, following QSL-3654's specification. Every other S, P and O row is removed later,
  each group by its own dated ticket.
- S-1: the EN-5 checker derives its bounded monitor, admission, ranks,
  item context and complete state keys in checker code (QSL-3896). The
  shared certificate key and context remain one data type each under B-9;
  the checker calls no semantic method on those context values. The context
  byte codec accepts the caller's fields unchanged (C-1); it derives no
  occurrence, binding, profile or activation from a checked claim. No S-1
  item may be named from `probability_certificate/**`; the check fails,
  naming the item and site, for any such reference. Other checkers retain
  only the S-1 entries recorded for them.
- An exception entry that no call site of the code it concerns names is stale
  and fails the check (AC-7). The check records no count of call sites: a
  number a change can update to pass guards nothing the stale check does not
  already guard. A call site is a distinct file and line that names the item
  from the code the entry concerns (checker code for shared semantics,
  producer and settling code for a producer call, the check entry's
  parameters for a producer object).
  An O-10 entry records the producer-built type followed by `through` and
  its exact parameter/field path as well as the exact settlement entry.
  Each path is matched separately: another path through that entry, or the
  same path through another entry, remains a finding. Callback, trait and
  associated-type traversal is unchanged.

### Recorded exceptions

The sharing below exists on main and violates the rules above. Each row is
allowed only until its ticket removes it; the check's data records its items,
each entry naming the row. The change that removes a sharing SHALL delete
the row's entries, and the row when none is left, in the same change. No
other exception is allowed.

The check's data records items, not calling files, and no count of call
sites (AC-23).

| ID | Rule broken | Code it concerns | Sharing | Removed by |
| --- | --- | --- | --- | --- |
| S-1 | Shared semantics | `fsl_eval_kernel::automaton` outside B-9; `model_check::item`'s translations | The EN-1 product translations, which ADR-028 CE-7 no longer permits: property-automaton, safety and bounded monitor translations and their key contexts, used by the closure, SMT, zone, product-closure and hyper-replay checkers and by `fsl-analyze`; and the per-instance translations of a model-check item, built by the same code for both. EN-5 uses its own monitor and key derivation. AC-15 keeps CE-7 from permitting the shared translations again | QSL-4067 (2026-12-02) |
| S-5 | Shared semantics | `fsl_eval::hyper`; the copy symmetry of `fsl_eval::simulation` (`reduction.rs`); `fsl_eval::simulation::model`'s checked hyper letters (`hyper_letters.rs`) | The hyperproperty product, closed-execution search and step matching, and copy symmetry reduction, used by the product-closure and hyper-replay checkers and by `fsl-analyze` hyper search. The closed-execution state key, the state keys and variables of the first undefined reading, and the claim's instance tuples are not in this row: hyper replay and the product-closure checker derive them with their own code, and `fsl-analyze` with its own (QSL-3659). The `match` and atom finding of that reading is still the closed tuple judgement of this row (`judge_closed_tuple`), which hyper replay and `fsl-analyze` both call | QSL-4067 (2026-12-02) |
| S-6 | Shared semantics | `fsl_eval::temporal`, `fsl_eval::value`, `fsl_eval_kernel::collections` | Hyper search, hyper replay and the match-witness check share the SM-1 formula and model-relation evaluators. Native and JIT evaluation share the collection iteration state. Proof Program evaluation uses the same size, contains, conversion and flattening primitives as native evaluation. Each caller lends its original checked type, cancellation and storage authorities. Predicate reading belongs to B-8. | QSL-4067 (2026-12-02) |
| S-9 | Shared semantics | `fsl_eval::simulation::protocol`'s fairness and loop proof (`fairness.rs`, the loop-proof types of `protocol.rs`, `activates_on_each`) | The protocol loop proof, used by counterexample replay and `fsl-analyze`. Fairness class and constraint derivation and the fairness set are checker code, not shared. The memory members of the set are the records the B-7 memory model supplies through `MemoryModel::fairness`; the model builds them with the `fairness.rs` constructors `ProtocolFairness::memory_step` and `ProtocolFairness::visibility`; the checker takes the set's memory members from that B-7 trait method and names neither constructor, so the row records no `fairness.rs` function | QSL-4067 (2026-12-02) |
| S-12 | Shared semantics | `product_action.rs` | The canonical schedule action keys, derived by the same functions for `fsl-analyze` exact analysis and the EN-5 checker | QSL-4067 (2026-12-02) |
| P-11 | Producer call into checker | `hybrid_replay/**` | Residual native trace admission used by the replay arm (`execute.rs`), result wire code (`result/wire.rs`) and plugin-result reader (settling code); and the existing root `polynomial_class_gap` alias retained for the original external checker-class oracles. Producer model reading, class derivation, box arithmetic and flowpipe probing use the registered producer kernel. The exact-plan proof entry and its private derivation are checker code | QSL-4068 (2026-12-02) |
| P-12 | Producer call into checker | `fsl_replay_certificate_check::certificate::subject::subject_simulation` | Only the unchanged held `CheckedSubject` to `ModelSimulationRequest` projection called at the three native contract report sites: it retains the original package or source read, existing reference-budget Arc and identity, held snapshots, initial, universes and limits. It derives no predicate, identity, query, result or verdict. The body is unchanged by QSL-4519 (visibility only); a later computation is outside this row. This is no check entry or codec, grants no module/file or base-row extent, and leaves `subject_input` private (coordinator ruling 02308e88) | QSL-4519 (2026-12-15) |

#### Retained earlier-settlement premise findings (O-10)

QSL-4519 removes all five retained-premise exceptions. Transfer settlement
receives only the closed effective decision and owner-bound context; step
settlement receives only the selected hypothesis and row decisions. Original
records and parity causes remain with their issuing owners outside these
entries. No replay-result leaf exception remains. Exact-entry/path matching
and full callback, trait and associated-type traversal remain unchanged.

### Routes

A route is a checker profile or form together with the abstraction it checks
under. Each check entry in the check's data names the routes it serves.
"Reference" says whether the definitional reference's fragment covers the
route; a route it does not yet cover is tracked by QSL-3500.

| ID | Route | Reference |
| --- | --- | --- |
| R-1 to R-16 | EN-5 profiles `reachability/v1`, `state-predicate/v1`, `expected-reward/v1`, `dtmc-expected-reward/v1`, `cyclic-dtmc-eventual/v1`, `cyclic-mdp-eventual/v1`, `cyclic-dtmc-state-predicate/v1`, `cyclic-mdp-state-predicate/v1`, `cyclic-mdp-expected-reward/v1`, `bounded-fair-eventual/v1`, `cyclic-mdp-fair-eventual/v1`, `finite-horizon-measure/v1`, `value-bounds/v1`, `on-each-reachability/v1`, `dtmc-long-run/v1`, `dtmc-weighted-long-run/v1`, in that order | covered, except R-10, R-11 (fairness) and R-14 (on-each instances): not yet |
| R-17, R-18 | EN-5 `timed-product/v1`, digital route; region route | covered |
| R-19 to R-21 | Probability witness; undefined witness; on-each witness | covered, except R-21: not yet |
| R-22 to R-31 | Zone: clause safety and TT-2; deadlock freedom; time-lock freedom; refinement; `possible`; `always possible`; `unique path`; liveness; free delay; task product | covered, except R-25 (refinement): not yet |
| R-32 | Explicit state graph | covered |
| R-33 to R-37 | EN-1 closure; SCC components; components over the stutter closure; protocol closure; protocol components | covered, except R-36, R-37 (protocols): not yet |
| R-38 to R-41 | Product closure; model-relation closure; package hyper closure; hyper match witness | covered, except R-39 (model relations): not yet |
| R-42, R-43 | SMT proof; refinement SMT proof | covered, except R-43 (refinement): not yet |
| R-44 | Simulation relation | not yet (refinement) |
| R-45 | Closed form | covered |
| R-46 to R-48 | Hybrid claim and exact-plan certificates; hybrid exact replay; hybrid static replay | covered |
| R-49 to R-53 | Model trace replay, source route; byte route; protocol trace; timed counterexample; task-product trace | covered, except R-51 (protocols): not yet |
| R-54 | State-graph evidence and trap replay | covered |
| R-55 to R-57 | Hyper trace tuple; model relation; finite hyper refutation | covered, except R-56 (model relations): not yet |
| R-58 to R-61 | Refinement trace; timed refinement trace; free-delay refinement trace; protocol assumption witness | not yet (refinement, protocols) |
| R-62 | Operation-contract counterexample | not yet (contract claims) |
| R-63 | EN-5 `on-each-timed-window/v1` (kind `timed-windows`): per-instance time-window documents of an `on each` time-window claim under a workload, digital route | covered |
| R-64 | FR-650 plan certificate checker: potential certificates for optimal plans and closure certificates for infeasible plans over checked syntheses | `fsl_replay_certificate_check::certificate::plan` reads the checked package and validates the producer's data-only plan-certificate transport |
| R-65 | FR-1064 authored mathematical integer induction SMT proof | not yet (authored induction) |

The R-65 entries
`fsl_replay_certificate_check::certificate::smt::check_authored_induction_smt_proof`
and
`fsl_replay_certificate_check::certificate::smt::check_exact_authored_induction_smt_proof`
SHALL take the original requested property occurrence, the carried certificate,
and the caller's existing check limits and execution owner. The v2 entry takes
the strictly admitted v2 package and its checked dependency closure. The exact
entry takes the strictly admitted canonical package view with its checked
dependency closure and witnesses joined from the original `identities.json`
and `equality.json`. When verifying a persisted certificate, the caller SHALL
authenticate both sidecars against the certificate scope before invoking the
exact entry. During fresh publication, the caller SHALL use the original
admitted sidecars and record their digests in the certificate scope after the
proof check succeeds. The source route passes its own admitted emission; the
exact route requires canonical package bytes. Each checker SHALL identify the declaration
and read all four authored function roles from its admitted package. Its own
query reconstruction SHALL derive the two expected FR-1064 proof queries
before comparison. The producer's encoding, invocation, recorded scope, or
sidecar digests do not provide the checker with expected queries, role links,
or derived expressions.

The R-13 check entries
`fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_claim_bound`
and
`fsl_replay_certificate_check::probability_certificate::ExactProbabilityAcceptance::is_counterpart_of`
compute settlement verdicts from the role, obligation identity and ordered
roots held in checker-issued acceptance evidence. They are check entries,
not C-3 accessors. The `ExactProbabilityAcceptance` subject, including both
`self` and the `claim` parameter, SHALL satisfy all four checker-subject guards
in "No producer objects"; its construction and held provenance remain private
to checker code.

Checker code owns fairness constraint assembly, lasso judgment, component
traversal and fair-cycle refinement. The native fairness records are B-12 data
and the exact supplied-member constructors above are C-2. Checker code derives
the protocol fairness class key, constraints and set from its checked protocol;
S-9 covers the loop proof only. The closure checker owns its zero-progress
search (graph numbering, fair-component traversal), the replay checkers own
their identity reads and their choice of the first undefined site, and the zone
producers close their own DBMs and reach the core zone through a data
constructor that refuses a matrix that is not canonical. Graph replay explores
its own integer-clock graph from the timed port and `timed::model_constants`,
and the native-result reader reads a source transition through the shared
transition identity; the crate root does not re-export
`same_source_transition`.

### Rejection evidence by mutation

- Each route SHALL register at least one accepted certificate fixture with a
  mutation harness. The harness is a Rust test-support crate that is only a
  dev-dependency, has no `fsl-replay` dependency, and takes each
  registration's check as a closure from the fixture to a verdict.
- A route whose certificate has a canonical byte form, except R-27 and R-28,
  SHALL register its
  canonical document; the harness mutates the canonical tree, and the
  closure either calls the route's byte or source check entry (for EN-5, the
  source or package entry) or decodes the bytes with the route's codec reader
  and calls its typed entry (the task-product routes, through their codec
  reader and check entry). R-27 and R-28 use typed adapters over
  `ZoneCertificate` calling `check_zone_certificate`, since the zone wire
  reader does not read the `state_graph` member.
- A route whose certificate has only a typed form (state graph, EN-1
  closure, SCC components, closed form, simulation, SMT proof) SHALL register
  a typed adapter that applies each mutation kind to the typed value's
  members and returns the mutated value, and a closure that calls the
  route's typed check entry. The harness SHALL treat both kinds alike.
- A replay route SHALL register an accepted witness or counterexample; the
  harness mutates it the same way, and a mutation the replay still
  reproduces fails unless it is on the allowed-to-survive list.
- For every registered fixture, every single mutation the harness makes
  SHALL be refused or rejected by the route's check entry, except a mutation
  on the route's allowed-to-survive list.
- The mutations SHALL include, wherever the certificate has such a member: a
  value changed, a row removed, a row duplicated, a key changed, a rank
  changed by one, a scheduler choice changed, a bound side flipped and the
  identity changed.
- Each allowed-to-survive entry SHALL name the member, the mutation and the
  reason the mutated certificate still establishes the claim (for example a
  value raised on an `upper` row that still satisfies its inequality and the
  threshold).
- Until a route has a harness registration, its hand-written rejection tests
  (tests that assert a check entry of the route rejects or refuses a changed
  certificate) SHALL NOT be removed.

### Rejection evidence by false claims

- Each route SHALL have at least one corpus entry. For a proof route, the
  entry is a false claim together with a self-consistent certificate for it
  (committed, or built by the test so that it meets the checker's structural
  rules), and the semantic rejection rule it expects (a `CertificateRule` or
  route rule naming an obligation, not a decoding, identity or shape
  refusal); the route's check entry SHALL reject it with that rule, and
  analysis through that route SHALL NOT settle the claim `proved`. For a
  witness or counterexample route, the entry is a true claim together with a
  forged witness or counterexample for it, which the replay SHALL NOT
  reproduce.
- For a route the Routes table marks covered, the truth of each entry's
  claim SHALL be computed by the definitional reference. For a route marked
  not yet, the entry SHALL carry its truth value derived by hand, with the
  derivation written in the test, until QSL-3500 extends the reference to it.
  A replay-route entry's true claim may instead be established by a
  hand-derived argument written in the test (for example a reachable-graph
  and cycle enumeration by hand on the tiny model); the reference need not
  decide an unbounded universal claim true.
- The definitional reference is test code in its own crate, a dev-dependency
  only, that depends directly on `fsl-package`, `fsl-semantics`,
  `fsl-foundation` and the data crates `filament-exact`, `filament-checked`,
  `filament-contract-model` and `filament-semantic-value`, and on no other
  crate of this workspace (never `fsl-eval`, `fsl-analyze`, `fsl-replay` or
  `fsl-hybrid-reference`).
- The reference SHALL read the model from the `CheckedPackage`'s
  `CheckedGraph` (operation bodies and effects, the timed model's guards,
  resets and invariants, probabilistic supports, task sets, hybrid modes)
  with its own interpreter. When package checking needs an evaluator port,
  such as `RewardEvaluator`, the reference SHALL pass its own
  implementation, never one from `fsl-eval`.
- The reference SHALL accept only this fragment, and SHALL refuse, naming the
  construct, a corpus model or claim outside it:
  - state: finitely many fields of Boolean, enumeration or integer type with
    declared bounds, at most 2^16 valuations, in one model or a fixed set of
    instances;
  - operations: conjunctive guards of comparisons between a field and a
    literal or another field; effects that assign a literal, a field, or a
    field plus or minus a literal; `next`-state frames;
  - probabilistic choice: a finite support of literal rational weights;
    rewards and weights as literal rationals per operation or state;
  - clocks: rational valuations, guards and invariants that are conjunctions
    of `x ⋈ c` and `x - y ⋈ c` with integer `c`, and resets to zero; dense or
    digital time as the route declares;
  - task sets: periodic or sporadic tasks with integer periods, deadlines and
    worst-case execution times under the declared scheduling policy;
  - hybrid modes: constant rational rates, linear guards and invariants,
    resets to literals;
  - claims: Boolean combinations of field comparisons; `next`, `until`,
    `always`, `eventually` and their bounded windows; two-copy hyper formulas
    of these; probability, expected-reward, long-run and quantile bounds over
    every or some scheduler; `always possible`, `unique path`, deadlock
    freedom and time-lock freedom; task deadlines over a hyperperiod.
- The reference SHALL decide truth definitionally:
  - a claim bounded by a horizon, by enumerating every path to the horizon;
  - an unbounded probability, reward or long-run value over a finite chain,
    by its own exact rational solution of the defining equations;
  - a claim over every scheduler that is false, by one scheduler (with its
    delays where timed) that the corpus entry gives and the reference
    evaluates;
  - an unbounded reachability or expected total reward claim over some
    scheduler, by enumerating every memoryless deterministic scheduler;
  - a horizon-bounded reachability or reward claim over some scheduler, by
    enumerating every deterministic scheduler that depends on the state and
    the number of steps taken; any other claim over some scheduler it
    SHALL refuse;
  - a timed claim that needs every continuation from a state, by exploring
    its own Alur-Dill region quotient from that concrete state.

The corpus seeds are the false claims that reached `proved`. Each needs this
part of the fragment:

| Seed | Route | Model fragment | Claim and falsity witness |
| --- | --- | --- | --- |
| QSL-923 | R-38 product closure, two copies | finite fields, untimed, no probability | `forall a forall b { (not holds(l@a=1)) and eventually holds(l@a=1) }`; witness the lasso `step(0)` forever from `(0,0)` |
| QSL-3324 | R-18 timed product, region | one clock, dense time, closed guards: FR-204's `Step`, whose `step` runs at exactly 3 ms | `always[0 ms, 0 ms] eventually[2 ms, 2 ms] holds(not c.late)` from the initial state, `late` false; witness the only behaviour, with positions at 0 ms and 3 ms and stutters after 3 ms, none at 2 ms, value 0 |
| QSL-3414 | R-13 value bounds | finite fields, untimed, acyclic probabilistic choice, two initial states | a `>= c` quantile with initial value 0 and a reachable tight activation; exact value by path enumeration from the second initial state |
| QSL-3444 | R-18 timed product, region | two clocks `x`, `y`, dense time, strict guards | `eventually[0 ms, 4 ms] holds(c.late)` with probability `<= 0.999` over every scheduler; witness delays `1/2` ms then `6/5` ms, value 1 |
| QSL-3445 | R-18 timed product, region (the digital route declines this form) | two clocks, dense time, closed guards, a 1:1 draw | elapsed quantile `0.4 ... <= 1 ms` over every scheduler; witness `first` at `1/2` ms, value 0; forged region certificate (every row at the margin `1/10`), rejected `InequalityFails` at a product state of the document; the digital route declines this form with the ADR-038 reason `later-position` |
| QSL-3478 | R-27 `always possible`, R-28 `unique path` | two clocks, dense time | `always possible Done { c.phase >= 2 }` and `unique path Done from (c.phase = 1) to (c.phase >= 2)`; witness `first` at `1/2` ms, then the region quotient shows no run reaches phase 2 |

### Agreement evidence from external tools

The tools are Storm in exact mode for the probabilistic cases (PRISM, if
Storm's exact mode does not cover a case) and TChecker for the timed cases.
Each case has three legs: a hand answer written as a literal with its
derivation in the test, the verdicts of analysis, and the tool's answer on a
model exported from the definitional reference. An expected value SHALL NOT be
copied from the output of analysis or of a tool. A hand value is committed
with its derivation before the first run of a tool on its case; a later
change to it carries the corrected derivation in the same commit.

#### Named cases

| Tool | Route | Case |
| --- | --- | --- |
| Storm | R-1 | step-bounded reachability under a workload |
| Storm | R-5 | unbounded reachability on a cyclic chain |
| Storm | R-6 | minimum and maximum reachability on a cyclic decision process |
| Storm | R-4 | expected reward to a target on a chain |
| Storm | R-9 | expected reward to a target on a decision process, with a finite value and with an infinite value |
| Storm | R-15 | long-run fraction over a chain with two bottom components |
| TChecker | R-22 | clause safety: a strict bound that is unreachable and its non-strict sibling that is reachable; an invariant that blocks a guard and its looser sibling |
| TChecker | R-26 | `possible`: reachable through a clock reset, and unreachable in the sibling without it |

Where a hand answer is 0, 1, infinite or "unreachable", the case SHALL have a
sibling that differs in one guard, weight or bound and has a different hand
answer, so that an empty or mislabelled export cannot agree by accident.

#### Export

- The exporters are code of the definitional reference crate (so the
  dependency rule of that crate bounds them): they read the model with the
  reference's interpreter and write PRISM-language text for Storm and a
  TChecker system file for `tck-reach`.
- A probabilistic export holds the states reachable from one initial state. A
  state with no action is a terminal state and takes a self-loop of
  probability 1 and zero reward, which is FSpec FR-406's terminal stutter step
  ("Behaviours and their measure"); FSpec FR-407 "Time windows" counts that
  stutter position as a position, so one step of the exported model is one
  position for a step-bounded, a reachability, a reward and a long-run form
  alike. Where one draw has several post-states, FSpec FR-406 adds an
  intermediate state that is not a trace position; the export refuses it for
  every form.
- A timed export holds one process, one location for each data valuation
  reachable by the data steps, one edge for each data step with the
  operation's clock constraints and zero resets, and the invariants of its
  location. A time-lock adds no location to a reachability answer (FSpec
  FR-416 "Time-locks": its closing stutter repeats a position).
- The export SHALL refuse, naming the construct, each construct of the
  excluded table, and a target label that no state or location carries.

#### Excluded from the external cross-checks

| Construct or route | Reason |
| --- | --- |
| fairness sets (R-10, R-11 and fair profiles) | the exported language states no fairness set |
| observation-admissible schedulers | the tool's schedulers see the whole state |
| `on each` claims (R-14, R-21) | needs the per-instance product |
| quantiles, measures and value bounds (R-12, R-13) | needs the monitor and accumulator product |
| weighted long-run fraction (R-16) | the tool's weighted ratio is not shown to be this measure |
| windows other than `eventually[0, h] holds(P)` (nested, Boolean or lower-bounded) and `until` or `always` events and reachability | not exported; the first kind needs the monitor product |
| several post-states for one draw | the intermediate state is not a position |
| operation parameters that are not random | not read by the reference's weighted exploration |
| probabilistic timed claims (R-17, R-18) | digitizing here would share the theorem under test |
| deadlock freedom, time-lock freedom, refinement, `always possible`, `unique path`, liveness, free delay, task products (R-23 to R-25, R-27 to R-31) | not a reachability question of `tck-reach` |
| urgent operations, quantified clock families, clock collections, non-integer clock constants | not exported |
| diagonal clock constraints | not source syntax (ADR-026 "Alternatives Considered"); no named case has one |
| disjunctive timed guards, disjunctive time invariants, nonzero or selected clock resets, hybrid models beside the timed model, models of one state | not one TChecker edge or one exported state graph; refused by name |

#### Running

- The pins are one file: Storm's image digest and reported version, and the
  TChecker source revision as configured. `tck-reach` reports no version, so
  the local binary identity is not verified.
- A tool runs only as a child process on a copy of the exported text. Storm
  runs from the pinned image with no pull and no network, as an unprivileged
  user, with the model mounted read-only under a memory cap. No tool is linked
  or vendored, and the tests download nothing.
- The cross-checks are a separate test target that `make external-oracle`
  runs. `cargo test --workspace` does not run them and does not report them as
  passed. Within the target there is no skip: a missing tool, image or named
  case, a Storm version other than the pinned one, a non-zero exit, a
  timeout, output that is not the expected exact form, or a state or
  transition count other than the export's fails the run, naming the tool or
  the route. This differs on purpose from FSpec FR-818, whose export oracles
  skip an absent tool.
- The counts are compared for Storm only: `tck-reach` counts zone-graph nodes,
  not the locations of the export, so the label refusal and the sibling cases
  guard its vacuous answers.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1051-AC-1 | Over fixture crates, the arch-lint check fails when checker code names an item outside the trusted base and in no exception row, naming the file, line and the named item (for example a checker module that names `fsl_analyze::...` or `fsl_eval::probabilistic::MeasurePlan`), and passes when every named item is in the trusted base. | Test |
| FR-1051-AC-2 | Over fixture crates, the check fails when a function defined outside checker code and outside the trusted base is named both by checker code and by producer code, naming the item and one site on each side, including when the producer names it by an associated-function path `T::f`; with the function named on one side only, or when it is a codec function, it reports nothing for it. | Test |
| FR-1051-AC-3 | Over fixture crates, the check fails when producer code names a function or method of checker code that is neither a check entry nor a codec function, naming the item and the site; naming `check_probability_certificate_document`, `write_probability_certificate` or a checker type item passes. | Test |
| FR-1051-AC-4 | Over fixture crates, the check fails when a check entry or a listed checked settlement entry takes a producer-built value of "No producer objects" as a parameter, as `self` or through a field of any type it takes, including a closure parameter, naming the entry, the parameter or field and the type; and fails, over fixtures, for each of the four guards of a checker subject (a public constructor, a holding field that is `pub`, a method or trait-impl method returning a producer-built type, a trait impl whose signature or associated type carries one). | Test |
| FR-1051-AC-5 | Over fixture crates, the check reports a sharing whose only path is in code under `#[cfg(feature = "test-support")]`, one written inside a macro argument, one reached through a glob import and one through an `as` alias or a `pub use` re-export. | Test |
| FR-1051-AC-6 | Over fixture crates, the check fails, naming the crate or file, when a workspace member crate or a non-test file of `fsl-replay`, `fsl-replay-base`, `fsl-replay-spine` or `fsl-replay-certificate-check` is in no class of "Classes of code" or in two. | Test |
| FR-1051-AC-7 | On the repository, every finding of the check matches an entry of the check's data that names an exception row and the rule it breaks; a finding that matches no entry fails, naming the item and site. An exception entry that matches no finding fails as stale, naming the entry and its row. | Test |
| FR-1051-AC-8 | The check fails, naming the entry, when an entry of its data names an item that does not exist (an entry recorded as planned, such as B-10 before QSL-3494, is exempt until its item exists), names a row, route or codec class that is not in this requirement's tables, names an item defined outside the modules its row concerns (for an O row, a check entry defined outside them), or breaks a rule other than its row's; naming the row, when an exception row of this requirement has no entry and is not recorded as planned; and, naming the item, when an item recorded under B-10 is a function or method. | Test |
| FR-1051-AC-9 | A spec-consistency test reads this requirement's "Classes of code", Trusted base, exception, Routes, "Checked settlement entries", "Replay decisions excluded from settlement inputs" and "No producer objects" text and fails, naming the difference, when the check's class paths, base rows with their extents, exception row IDs with their modules and rules, route IDs, checked settlement entry list, excluded replay-decision type list or producer-built type list differ from them. | Test |
| FR-1051-AC-10 | The check fails, naming the entry, when a check entry of its data names no route, or a route of the Routes table has no check entry; and, naming the function, when producer code or settling code names a public checker-code function that is in none of its check-entry, subject-constructor or codec data. A producer-call exception entry for the function covers its producer and settling callers. | Test |
| FR-1051-AC-11 | For every registered fixture of every route, every single mutation that is not on the route's allowed-to-survive list is refused or rejected by the route's check entry (or not reproduced by a replay route); a mutation the entry accepts fails the harness, naming the route, the fixture, the member path and the mutation. Verified by the harness's own tests, including one where a deliberately weakened check closure accepts a changed value, run once over a canonical document and once through a typed adapter. | Test |
| FR-1051-AC-12 | An allowed-to-survive entry without a reason, or one whose mutation the harness no longer makes or the check entry now rejects, fails the harness as stale, naming the entry. | Test |
| FR-1051-AC-13 | The harness fails, naming each route, when a route of the Routes table has no registered accepted fixture, or when a registered fixture is not accepted by its check entry. The harness crate's manifest has no `fsl-replay` dependency and it is a dev-dependency only. The first registered routes are R-12 (finite-horizon measure), R-13 (value bounds), R-11 (cyclic-MDP fair), R-27 and R-28 (zone `always possible` and `unique path`, through typed adapters over `ZoneCertificate` calling `check_zone_certificate`, since the zone wire reader does not read `state_graph`) and R-50 (counterexample replay, byte route); R-32 (explicit state graph) registers through a typed adapter. | Test |
| FR-1051-AC-14 | A repository test holds, for each route without a harness registration, the names of its hand-written rejection tests as of this requirement. It fails, naming the route and the test, when a named test is no longer defined; it fails as stale, naming the route, when a route that has a harness registration still has a list. | Test |
| FR-1051-AC-15 | The spec-consistency test fails, naming ADR-028 CE-7, when the text of CE-7 does not say that the checker shares the concrete run alone, or says that the product construction is shared with EN-1. | Test |
| FR-1051-AC-16 | A test fails, naming each route, when a route of the Routes table has no corpus entry. For each proof-route entry, the route's check entry rejects the self-consistent certificate with the semantic rule the entry states, and the test fails on a rejection by any other rule or by a decoding, identity or shape refusal; analysis does not settle the claim `proved`. For each replay-route entry, the forged witness or counterexample is not reproduced. A covered route's entry has its truth from the reference or, for a replay route, a hand-derived argument; a not-yet route's entry carries a hand-derived value with its derivation. | Test |
| FR-1051-AC-17 | The corpus holds the six seeds of the seed table, each on its route with the model and witness given there; for each, the reference computes false, analysis does not settle `proved`, and the check entry for the claim's form rejects the self-consistent forged certificate with the semantic rule its corpus entry states. For QSL-3445 the definitional reference refuses the model (`timed guard with data or quantified clock access`, checked by a test that fails if the reference gains the construct), so the value 0 is the corpus entry's hand derivation and analysis replays the witness `first` at `1/2` ms with both measures `3/2` ms; its route is the region route (R-18): the forged region certificate is rejected `InequalityFails`, and the digital route declines the claim's form with a typed decline carrying the ADR-038 reason (`RegionCause::LaterPosition`, `later-position`), read from the claim's own route conditions. A `proved` result for any seed, a proving certificate for any seed, or an accepted forged certificate fails this criterion; on the digital route of QSL-3445 any certificate fails it, while on the region route the refutation certificate of FR-877-AC-14 is allowed. | Test |
| FR-1051-AC-18 | The reference crate's manifest has no direct dependency on a workspace crate other than `fsl-package`, `fsl-semantics` and `fsl-foundation`, and is a dev-dependency only; the arch-lint check fails on a reference fixture that names `fsl_eval::simulation::model::ModelSystem` or an `fsl-eval` path to a `RewardEvaluator` implementation. | Test |
| FR-1051-AC-19 | The reference refuses, naming the construct, a corpus model with an unbounded integer field, a guard that is a disjunction, a non-literal probability weight, a clock compared with a non-integer constant, or a hybrid mode with a non-constant rate, and a quantile claim over some scheduler; it returns no truth value for it. On a two-step MDP where the optimal choice at the first state depends on the steps left, its value for a horizon-bounded some-scheduler reachability claim equals the hand-derived optimum. | Test |
| FR-1051-AC-20 | For each rule that has a source route and a package route, one checker-side function implements the rule and both routes call it. Over fixture crates, the arch-lint check fails, naming the rule and both sites, when the two routes of a check entry each define or inline the rule, and a request that violates the rule is rejected by the source route and by the package route with the same rule. | Test |
| FR-1051-AC-21 | A route admits a form only when the checker derives the admission from the theorem's conditions: for each admission rule, a request outside the theorem is rejected by the check entry with the rule's name, and a request inside it is accepted, on both routes, with expected values written by hand. | Test |
| FR-1051-AC-22 | `digital_closed_refusal` and the checker's closed-subject rule are one checker-side function that the producer calls and the checker applies: over fixture crates, the check fails, naming the function and both sites, when the producer defines its own refusal of a form that a checker rule also refuses. The FR-243-AC-6 declining of `always possible` and `unique path` under `digital-clocks` is carried by the timed consolidation (cons-timed), not by this criterion. | Test |
| FR-1051-AC-23 | The arch-lint check's data records no call-site count for an exception entry; the check fails as stale, naming the entry, when an exception entry matches no call site, and passes a recorded entry whatever number of sites name it. | Test |
| FR-1051-AC-24 | On the source route (`from_checked`) and the package route (`from_package`), each check entry reached through `ProbabilityCheckSubject` gives the result its own rule states for the fixture's claim; an entry given a claim identity whose ordinal, node or owning model differs from the checked claim's, or a claim list other than the one the subject's system was built from, refuses it as an identity mismatch (`ClaimNotBound` on the reachability entry) and never checks the certificate over the subject. | Test |
| FR-1051-AC-25 | For each member of an EN-5 certificate the checker derives with its own code (the objective's strictness, threshold, level and optimization, the ranks, the values, the binding reference and monitor context of every key, and the fairness records), a certificate the analyzer wrote, changed in that one member consistently in every row and key, is refused or rejected by the in-process check entry with the rule FR-201 or `ProbabilityDocumentError` names for it. | Test |
| FR-1051-AC-26 | The producer's own subject readings (the expected-reward subject admission and the acyclicity reading) admit the fixture subjects with the profile written from their declarations, stop at the hand-counted state, edge and scalar ceilings with the typed limit, and refuse an identity ceiling and a cancellation with their typed causes. | Test |
| FR-1051-AC-27 | For each Storm row of "Named cases", the test holds the hand value `v` with its derivation, and analysis settles the claim at `v` `proved` and the claim 1/1000000 past `v` (`>= v + 1/1000000` for a lower bound, `<= v - 1/1000000` for an upper bound) `refuted`; a decision-process row does this for the minimum and the maximum; the infinite-value case settles an upper bound `refuted` and its finite sibling `proved`. A test fails, naming the route, when a Storm row has no case. | Test |
| FR-1051-AC-28 | For each Storm row of "Named cases", Storm in exact mode on the exported model returns the hand value, and the state and transition counts it reports equal the export's. | Test (external: `make external-oracle`; record Storm's reported version and image digest on the ticket) |
| FR-1051-AC-29 | The export of each named case equals a reviewed golden text; the export refuses, naming the construct, each of these: a fairness set, an `on each` claim, a window other than `eventually[0, h] holds(P)`, several post-states for one draw, an operation parameter that is not random, a model of one state, an urgent operation, a disjunctive timed guard, a nonzero or selected clock reset, and a target label on no state or location (the export also refuses a disjunctive time invariant and a hybrid model beside the timed model, but no test reaches them: an invariant has several alternatives only from `Option<Clock>` presences, and no hybrid fixture exists; the other rows of the excluded table are not exported and have no refusal test; a row the source language cannot express, such as an observation-admissible scheduler or a diagonal clock constraint, is outside this criterion); each case with a hand answer of 0, 1, infinite or "unreachable" has its sibling with a different hand answer. | Test |
| FR-1051-AC-30 | The runner fails, naming the tool, for a program that does not exist, a non-zero exit and a run past its time limit; it runs Storm by the pinned image digest with no pull, no network and a read-only mount. | Test |
| FR-1051-AC-31 | The runner fails, naming the tool, for a Storm version other than the pinned one, for output that is not the expected exact form (for Storm, a result with no exact rational) and for counts other than the export's. | Test |
| FR-1051-AC-32 | No workspace crate depends on or vendors Storm, PRISM or TChecker; the cross-check target alone executes them, each as a separate program. | Inspection |
| FR-1051-AC-33 | For each TChecker row of "Named cases", the test holds the hand answer with its derivation, and analysis settles the claim of the case as that answer requires. A test fails, naming the route, when a TChecker row has no case. | Test |
| FR-1051-AC-34 | For each TChecker row of "Named cases", `tck-reach` on the exported system answers reachability of the target label as the hand answer. | Test (external: `make external-oracle`; record the configured source revision with the wording "oracle source revision as configured; local binary identity not verified") |
| FR-1051-AC-35 | `make external-oracle` runs the cross-check target and `cargo test --workspace` does not run it; the target fails, naming the route, when a row of "Named cases" has no case. | Test (external: `make external-oracle`; record the configured source revision with the wording "oracle source revision as configured; local binary identity not verified") |
| FR-1051-AC-36 | A closed event-position universal hyper outcome, including a forged `HoldsClosed` or `HoldsReduced{ClosedExecutions}` for a refuted clause, settles `Uncertified`, never `Certified`. Genuine closed proofs keep their proof basis and reductions. With `require_certified`, the source item settles inconclusive `ProofNotCertified`. | Test |
| FR-1051-AC-37 | A vacuous operation-contract outcome settles native `Inconclusive(KaniVacuousProof)`, with no proof certification or counterexample; the source route retains the same vacuity cause. | Test |
| FR-1051-AC-38 | Closed existential witness settlement checks that there is an initial state, the path count and that each path's initial index equals its position before judging paths. No initial states, or missing, duplicate, out-of-order or out-of-range initial indices, never settle `Proved`; complete true witnesses still settle `Proved` after recomputation. | Test |
| FR-1051-AC-39 | `arch-lint trusted-base` inventories the closed hyper, operation-contract and closed existential settlement entries, reports their paths and rejects a missing entry or one outside the settling class. | Test |
| FR-1051-AC-40 | For the true event-position existential claim with body `true`, a forged `Trapped` outcome whose initial index is outside the admitted initial list is refused, including index zero when that list is empty; it never settles `Refuted`. A genuine trap for an admitted initial state still settles refuted after the closed execution judgement finds no witness there. | Test |
| FR-1051-AC-41 | External code cannot construct or mutate ModelTraceReplayResult or ModelTraceSettlement, including with test-support enabled; their observations, hints and terminal keys remain readable. No public observation-to-authority conversion exists. | Test |
| FR-1051-AC-42 | Each listed settlement family accepts replay request data and executes its independent checker, not a replay result or callback. External callback substitution fails at the intended parameter; a genuine counterexample still reproduces. arch-lint inventories each entry and checks nested fields, receivers, aliases, traits and associated types with the existing four checker-subject guards. | Test |
| FR-1051-AC-43 | Proof, replay and retained context use one selected owner, occurrence, item kind, binding, ordered initial scope, clocks and original resource handles. Foreign repeated transport members are refused before evidence publication; genuine inputs retain the existing result and typed resource/cancellation refusal. Proof provision remains lazy after stored-shape validation. | Test |
| FR-1051-AC-44 | Per-step Initial settlement is bound to its original SMT request and Base query. Only initial-only evidence of InitialNotAbstract at its matching original index refutes. Later failure, lasso, wrong index or binding, or absent evidence never refutes Initial; interruption retains its native cause, and a Step counterexample remains InductionNotClosed. | Test |
| FR-1051-AC-45 | No workspace crate manifest names `fsl-definitional-reference` under `[dependencies]`, `[build-dependencies]` or a target-specific form of either, as a direct entry, a renamed entry (`package = "fsl-definitional-reference"`) or a `workspace = true` entry, and no `[features]` entry of any crate enables it; the arch-lint check fails, naming the manifest and table, on a fixture workspace that does, and passes the same fixture with the entry under `[dev-dependencies]`. The reference computes under a process-wide context of its own, so only test builds may reach it. | Test |

### Settlement replay authority

A settlement that admits refuting evidence SHALL execute the independent
checker over request data. It SHALL NOT accept a caller-produced replay
result or a replay callback, directly or through a field, receiver or trait.
Proof checking, replay and retained transfer context SHALL use one selected
checked owner, claim occurrence and item kind, subject bindings, ordered
initial scope, clocks and original effective resource handles. Repeated
transport members SHALL agree before evidence is published. Proof-only
provision remains deferred until the stored proof shape is checked.

`ModelTraceReplayResult` and `ModelTraceSettlement` SHALL have checker-only
construction. Public observations SHALL remain readable but SHALL provide
no conversion into replay authority. These rules include test-support APIs,
model and stutter, protocol, hyper and relation, package, graph, refinement
and assumption, zone, timed refinement and per-step Initial settlement.
An Initial record SHALL refute only when its own SMT query's selected
initial state independently fails abstraction as `InitialNotAbstract` at
that same index; another failure, later step or lasso does not establish it.
Public zone and timed-refinement settlement use concrete serde_json::Value
scope metadata, rather than caller-defined Clone or Eq behavior. The existing
sealed zone-obligation reader and stored-certificate reader admit only the
inventoried closed data types; no generic subject type can add behavior to
these boundaries. Unit metadata remains JSON null and name metadata remains
the same JSON string.

SubjectIdentity's settlement metadata is a new concrete data encoding, not
a new semantic identity. It retains initial authority/identity pairs, universe
declaration keys with their ordered member keys, package identities and every
proof bound. Sets and map rows use their native canonical order; universe
member and variant-list order remain significant. Every domain and finite
bound carries its variant tag, exact integer magnitudes use decimal strings,
and absent versus present domain kinds remain distinct. Projection is funded
by the original output owner and retains its native denial. No public native
identity decoder is required by this projection.

Export trace settlement SHALL execute its own native replay; a helper that
accepts a replay observation is private to that implementation.

## Status

AC-1 to AC-10, AC-15 and AC-23 are met by `tools/arch-lint` (`trusted-base`). AC-11
to AC-14 and AC-16 to AC-19 were PLANNED when this requirement was written;
the definitional reference (AC-18, AC-19), the certificate mutation harness
(AC-11 to AC-14) and the first corpus (AC-16, AC-17) merged with PR #4054
(QSL-3500, QSL-3505). That change covers the routes marked covered in the
Routes table; the routes marked "not yet" still carry hand-derived truth in
the corpus, and the five timed, region and hyper reference procedures with
their seeds and AC-16 route coverage are QSL-3550, a later commit of the
block. AC-20 to AC-22 are implemented by the rule-owner call check, shared
checker admissions and paired source/package controls.
AC-23, the stale-entry check of the exception rows, is implemented; the call-site counts it once pinned were removed as a count pin that guarded nothing the stale check does not. AC-24 to
AC-26, the runtime checks of the checker subject and of the producer's own
derivations (QSL-3501), are implemented.

The exception rows record the sharing on origin/main as of this requirement.
The first QSL-3501 group is built: P-1, P-2's untimed key builders, P-3, P-4,
P-5, O-1 and O-7 (66 entries) are removed, and the rows P-1, P-3, P-4, P-5,
O-1 and O-7 with them; EN-5 is checked through `ProbabilityCheckSubject`.
S-5's post-spec growth (five entries) is removed (QSL-3659), and so is P-6's
and P-12's (five entries, QSL-3751).
S-8 is retired by QSL-4555 within QSL-4067's removal scope: task checking
and replay derive their own task behavior, including diagonal operation
selection; only the exact recorded C-3 field accessors remain shared. The
three native task producer files remain explicitly outside B-5 and B-6.
QSL-3656 removes P-2's remaining timed
key encoding and decoding entries and S-15's entries. EN-5's S-1
monitor group is removed (QSL-3896). The rows that remain are the rows of the exception table; S-2 is removed: the timed-product checker reads nested windows with its own
FR-196 window monitor (QSL-3324); the
locked-run mapping of B-10 is on main (QSL-3494, FSL PR #4079); the simulation checker's `dyn` refinement request fields are already
removed (QSL-3551 for the source route, QSL-3625 for the package route). The corpus holds six seeds with a forged certificate (QSL-923, QSL-3324, QSL-3414, QSL-3444, QSL-3445, QSL-3478), each rejected by the semantic rule its entry states and never settled `proved`.
QSL-3445's forged certificate is a region certificate (R-18): every row at the margin `1/10`, rejected `InequalityFails`; its digital route declines the elapsed form with the ADR-038 reason `later-position`, read from the claim's own route conditions. Its reference entry is the hand derivation (value 0) with the witness `first` at 1/2 ms replayed by analysis, because the definitional reference refuses the model's data guards (`timed guard with data or quantified clock access`); The AC-17 clause for QSL-3445 states this: the refusal is checked by a test, and the value 0 is the hand derivation with the replayed witness. QSL-3468 is not a seed, because "The corpus seeds are the false claims that reached `proved`", and QSL-3468 was a true claim certified refuted. All 62 routes have a corpus entry and the AC-16 gate test runs (QSL-3550); AC-16 is met. R-26 and R-28 carry the producer's own certificate, decided violated, rather than a forgery: for `always possible` and `unique path` the check entry decides the claim from the certificate of the real closed graph, and there is nothing to forge. R-29 (zone liveness) is covered by the strong-fairness certificate of FR-430-AC-4's `Blink` offered for its weakly fair twin (same product, same claim identity), rejected `WitnessFails` at component 0. R-37 (protocol components) is covered over the lossy channel of the R-36 fixture: the default unit's component certificate for `eventually holds(k.v = 1)` offered for the `scheduling adversarial` unit (same product, same claim), rejected `WitnessFails` at the first state of the loop component. The routes marked "not yet" in the Reference column keep hand-derived truth in their entries.

The agreement evidence (QSL-3502) is implemented: AC-27, AC-29, AC-30,
AC-32 and AC-33 need no external tool; AC-28, AC-31, AC-34 and AC-35 run in a
separate Cargo test target marked `test = false`, invoked by the explicit
`make external-oracle` target. The candidate Titan host-job run used source
commit `41ae8c7b4d837f211490da76a75d4a25b2c0db0d` from archive SHA-256
`c7abdad645484418962e2aafebb0234f14c34858639e8047671bbe6a0549e49a`; it ran
Storm 2.0.0 from OCI digest
`sha256:99d5a50daba4b814f34667d7383a720c723cde71fe7d572022443ab7ffd67eaf` and
TChecker source revision as configured: `fa36f8aa26bc642510d92b56def4b6220845a588`;
local binary identity was not verified. The run record is on QSL-3502/SWM-666.
The CI workflow remains unconfigured; the
accepted verification route is the host job.

## Dependencies

The frontmatter relationships are the links: FR-282 (the checkers, their
entries and inputs), FR-921 (item 7, generalised here), FR-170 (trap replay,
in checker code), FR-098 (recompilation, a trusted-base service), FR-284
(the qualified-core crates the base is drawn from), and ADR-028 CE-7 and
ADR-026 CF-6 (narrowed here).
