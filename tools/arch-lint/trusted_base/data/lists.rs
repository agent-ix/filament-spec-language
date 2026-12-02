// SPDX-License-Identifier: AGPL-3.0-or-later
//! The item-level lists of FR-1051: base recordings, loop-proof types, check
//! entries and codec functions.

pub(super) const B9: &[&str] = &[
    "fsl_eval::automaton::error::AutomatonError",
    "fsl_eval::automaton::key::AutomatonStateKey",
    "fsl_eval::automaton::key::AutomatonStateKey::as_bytes",
    "fsl_eval::automaton::key::AutomatonStateKey::imported",
    "fsl_eval::automaton::key::ContextActivation",
    "fsl_eval::automaton::key::ContextBinding",
    "fsl_eval::automaton::key::ContextBindingValue",
    "fsl_eval::automaton::key::ContextRoot",
    "fsl_eval::automaton::key::StateContext",
    "fsl_eval::automaton::key::StateContext::canonical_bytes",
    "fsl_eval::automaton::letter::Atom",
    "fsl_eval::automaton::letter::Atom::new",
    "fsl_eval::automaton::letter::Atom::index",
    "fsl_eval::automaton::letter::Letter",
    "fsl_eval::automaton::letter::Letter::bits",
    "fsl_eval::automaton::letter::Letter::from_bits",
    "fsl_eval::automaton::key::AUTOMATON_STATE_KEY_V1",
    "fsl_eval::automaton::state::StateId",
    "fsl_eval::automaton::timed_claim::ClockedEdge",
    "fsl_eval::automaton::timed_claim::position_automaton",
    "fsl_eval::automaton::timed_claim::PositionAutomaton",
    "fsl_eval::automaton::timed_window::Read",
    "fsl_eval::automaton::timed_window::Stamp",
    "fsl_eval::automaton::timed_window::WindowClaim",
    "fsl_eval::automaton::timed_window::WindowClaim::new",
    "fsl_eval::automaton::timed_window::WindowRefusal",
];
pub(super) const B9_NATIVE_STATE: &[&str] = &[
    "fsl_eval::automaton::letter::Guard",
    "fsl_eval::automaton::key::SubjectKind",
    "fsl_eval::automaton::bounded::BoundedKind",
    "fsl_eval::automaton::bounded::BoundedState",
    "fsl_eval::automaton::key_buchi::BuchiPhase",
    "fsl_eval::automaton::key_buchi::BuchiState",
    "fsl_eval::automaton::key_state::Configuration",
    "fsl_eval::automaton::key_state::DistanceBucket",
    "fsl_eval::automaton::key_state::HistoryOperand",
    "fsl_eval::automaton::key_state::Obligation",
    "fsl_eval::automaton::key_state::Occurrence",
    "fsl_eval::automaton::key_state::PastMemory",
    "fsl_eval::automaton::key_state::PastOperator",
    "fsl_eval::automaton::key_state::Polarity",
    "fsl_eval::automaton::key_state::Window",
];
pub(super) const B10: &[&str] = &["fsl_eval::probabilistic::MonitorVerdict"];
pub(super) const B11: &[&str] = &[
    "fsl_replay::bounds::BoundExceeded::check",
    "fsl_replay::execute::recompile",
    "fsl_replay::execute::recompile_with_temporal_selections",
    "fsl_replay::execute::request_limits",
    "fsl_replay::identity::DefinitionSourceRef::from_wire",
    "fsl_replay::identity::QualifiedName::new",
    "fsl_replay::limits::AccountingLimits::setting_of",
    "fsl_replay::limits::CallerLimits::from_operands",
    "fsl_replay::model_check::limits::DEFAULT_MAX_AUTOMATON_STATES",
    "fsl_replay::model_check::limits::meter_bound",
    "fsl_replay::outcome::WireLocus::of",
    "fsl_replay::model_check::limits::ExactProbLimits::default",
    "fsl_replay::request::ByteProvision::admit",
    "fsl_replay::request::package::ReplayPackage::read",
    "fsl_replay::request::ReplayRequest::decode",
    "fsl_replay::request::ReplayRequest::decode_package_route",
    "fsl_replay::spine::call::default_accounting",
    "fsl_replay::spine::native_result::temporal::undefined_cause",
    "fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT",
    "fsl_replay::spine::identity_form::is_effective_form",
    "fsl_replay::spine::lifecycle::check",
    "fsl_replay::spine::lifecycle::package",
    "fsl_replay::spine::lifecycle::parse",
    "fsl_replay::spine::lifecycle::parse_with_context",
    "fsl_replay::spine::lifecycle::select",
    "fsl_replay::spine::lifecycle::check_with_execution_points_and_source_inputs",
];
pub(super) const B12_NATIVE_QUERY: &[&str] = &[
    "fsl_eval::smt::kind::SmtQueryKind",
    "fsl_eval::smt::limits::SmtEncodingLimits",
    "fsl_eval::smt::query::SmtItem",
    "fsl_eval::smt::refinement::RefinementCertificateRequest",
    "fsl_eval::smt::refinement::RefinementQueryKind",
    "fsl_eval::smt::refusal::ExpressionLocus",
    "fsl_eval::smt::refusal::LifecycleLocus",
    "fsl_eval::smt::refusal::Measure",
    "fsl_eval::smt::refusal::Refusal",
    "fsl_eval::smt::refusal::SmtEncodingRefusal",
];

pub(super) const B12: &[&str] = &[
    "fsl_replay::model_check::counterexample::UndefinedEvaluation::of_contract",
    "fsl_replay::model_check::hyper_counterexample::HyperUndefined::of_closed",
    "fsl_replay::not_digitisable::NotDigitisable::of_state_graph",
    "fsl_replay::outcome::counterexample::state_key_wire",
    "fsl_replay::outcome::counterexample::task_source_transition_wire",
    "fsl_replay::outcome::OutcomeDocumentRead",
    "fsl_replay::outcome::OutcomeReadError",
    "fsl_replay::probability_certificate::document::ProbabilityDocumentError",
    "fsl_replay::probability_certificate::document::ProbabilityDocumentPathSegment",
    "fsl_replay::probability_certificate::document::ProbabilityDocumentWireLocus",
    "fsl_replay::outcome::counterexample::ProbabilisticValueSchema::new",
    "fsl_replay::probability_certificate::document::value_bounds::ValueBoundsMeasureCertificate",
    "fsl_replay::probability_certificate::document::value_bounds::ValueBoundsPolicyHint",
    "fsl_replay::probability_certificate::document::value_bounds::ValueBoundsProbabilityCertificate",
    "fsl_replay::probability_certificate::document::value_bounds::ValueBoundsProbabilityProofDocument",
    "fsl_replay::result::Verdict::from_category",
    "fsl_replay::result::wire::ProtocolWitnessWire::of",
    "fsl_replay::reference_codec::output::with_model_output_context",
    "fsl_replay::shared_wire::dbm::DbmBound::MEMBERS",
    "fsl_replay::shared_wire::dbm::DbmBound::read",
    "fsl_replay::shared_wire::dbm::DbmBound::read_with",
    "fsl_replay::shared_wire::dbm::DbmBound::value_with",
    "fsl_replay::shared_wire::rational::RationalObject::MEMBERS",
    "fsl_replay::shared_wire::rational::RationalObject::read",
    "fsl_replay::shared_wire::rational::RationalObject::read_with",
    "fsl_replay::shared_wire::rational::RationalObject::value",
    "fsl_replay::shared_wire::rational::RationalObject::value_with",
    "fsl_replay::shared_wire::state::state_key_from_text",
    "fsl_replay::shared_wire::state::state_key_text",
    "fsl_replay::shared_wire::state::StateLocus::from",
    "fsl_replay::shared_wire::state::StateLocus::into_key",
    "fsl_replay::shared_wire::state::StateLocus::read",
    "fsl_replay::shared_wire::state::StateLocus::read_with",
    "fsl_replay::shared_wire::state::StateLocus::value_with",
    "fsl_replay::shared_wire::transition::TransitionIdentity::owned",
    "fsl_replay::shared_wire::transition::TransitionIdentity::read_within",
    "fsl_replay::written_operation::WrittenOperation::from_wire",
    "fsl_replay::written_operation::OperationIdentities::from_identity_texts",
];

/// The loop-proof types of `fsl_eval::simulation::protocol` (row S-9).
pub(super) const LOOP_PROOF_TYPES: &[&str] = &[
    "fsl_eval::simulation::protocol::ProtocolLoopProofKind",
    "fsl_eval::simulation::protocol::ProtocolLoopProofTarget",
    "fsl_eval::simulation::protocol::ProtocolLoopProofFailure",
    "fsl_eval::simulation::protocol::ProtocolLoopProofViolation",
];

/// R-1 to R-18 and R-63: the EN-5 profiles and timed routes, through the
/// document, source and package entries.
pub(super) const EN5: &[&str] = &[
    "R-1", "R-2", "R-3", "R-4", "R-5", "R-6", "R-7", "R-8", "R-9", "R-10", "R-11", "R-12", "R-13",
    "R-14", "R-15", "R-16", "R-17", "R-18", "R-63",
];
const ZONE: &[&str] = &[
    "R-22", "R-23", "R-24", "R-25", "R-26", "R-27", "R-28", "R-29", "R-31",
];

/// The routes the subject constructors serve: the EN-5 routes and the
/// witness, undefined and `on each` replay routes R-19 to R-21, all reached
/// through the subject's methods.
pub(super) const SUBJECT_ROUTES: &[&str] = &[
    "R-1", "R-2", "R-3", "R-4", "R-5", "R-6", "R-7", "R-8", "R-9", "R-10", "R-11", "R-12", "R-13",
    "R-14", "R-15", "R-16", "R-17", "R-18", "R-19", "R-20", "R-21", "R-63",
];

pub(super) const CHECK_ENTRIES: &[(&str, &[&str])] = &[
    (
        "fsl_replay::probability_certificate::subject::ProbabilityCheckSubject::on_each_outcome",
        &["R-14", "R-21"],
    ),
    (
        "fsl_replay::probability_certificate::subject::ProbabilityCheckSubject::on_each_outcome_with_work_scope",
        &["R-14", "R-21"],
    ),
    (
        "fsl_replay::probability_certificate_wire::check_probability_certificate",
        EN5,
    ),
    (
        "fsl_replay::probability_certificate::source::check_probability_certificate_source",
        EN5,
    ),
    (
        "fsl_replay::probability_certificate::source::check_probability_certificate_package",
        EN5,
    ),
    (
        "fsl_replay::certificate::zone_certificate::check_zone_certificate",
        ZONE,
    ),
    (
        "fsl_replay::certificate::zone_certificate::check_state_graph_certificate",
        &["R-26", "R-27", "R-28"],
    ),
    (
        "fsl_replay::certificate::zone_certificate::check_free_delay_zone_certificate",
        &["R-30"],
    ),
    (
        "fsl_replay::certificate::state_graph::check_state_graph",
        &["R-32"],
    ),
    ("fsl_replay::certificate::closure::check_closure", &["R-33"]),
    ("fsl_replay::certificate::closure::check_components", &["R-34"]),
    (
        "fsl_replay::certificate::closure::check_components_over_stutter_closure",
        &["R-35"],
    ),
    (
        "fsl_replay::certificate::closure::check_protocol_closure",
        &["R-36"],
    ),
    (
        "fsl_replay::certificate::closure::check_protocol_components",
        &["R-37"],
    ),
    (
        "fsl_replay::certificate::product::check_product_closure",
        &["R-38"],
    ),
    (
        "fsl_replay::certificate::product::check_model_relation_closure",
        &["R-39"],
    ),
    (
        "fsl_replay::certificate::product::check_package_hyper_closure",
        &["R-40"],
    ),
    (
        "fsl_replay::model_check::hyper_replay::check_match_witness",
        &["R-41"],
    ),
    ("fsl_replay::certificate::smt::check_smt_proof", &["R-42"]),
    (
        "fsl_replay::certificate::smt::check_refinement_smt_proof",
        &["R-43"],
    ),
    (
        "fsl_replay::refinement_query::RefinementQueryRequest::check_smt_proof",
        &["R-43"],
    ),
    (
        "fsl_replay::certificate::simulation::check_simulation_certificate",
        &["R-44"],
    ),
    (
        "fsl_replay::certificate::closed_form::check::check_closed_form",
        &["R-45"],
    ),
    (
        "fsl_replay::certificate::closed_form::recompute::recompute",
        &["R-45"],
    ),
    (
        "fsl_replay::certificate::closed_form::settle::settle",
        &["R-45"],
    ),
    (
        "fsl_replay::hybrid_replay::certificate::check_certificate",
        &["R-46"],
    ),
    ("fsl_replay::hybrid_replay::exact_replay", &["R-47"]),
    ("fsl_replay::hybrid_replay::static_replay", &["R-48"]),
    (
        "fsl_replay::model_check::replay::replay_model_trace",
        &["R-49", "R-50"],
    ),
    (
        "fsl_replay::model_check::replay::replay_model_trace_with_temporal_selections",
        &["R-49", "R-50"],
    ),
    (
        "fsl_replay::model_check::replay::replay_checked_source_model_trace",
        &["R-49"],
    ),
    (
        "fsl_replay::model_check::replay::replay_model_trace_from_package",
        &["R-50"],
    ),
    (
        "fsl_replay::model_check::replay::replay_protocol_trace",
        &["R-51"],
    ),
    (
        "fsl_replay::model_check::replay::replay_protocol_trace_with_temporal_selections",
        &["R-51"],
    ),
    (
        "fsl_replay::model_check::replay::replay_protocol_trace_from_package",
        &["R-51"],
    ),
    (
        "fsl_replay::model_check::replay::replay_timed_counterexample",
        &["R-52"],
    ),
    (
        "fsl_replay::outcome::counterexample::replay_task_product_trace",
        &["R-53"],
    ),
    (
        "fsl_replay::model_check::replay::task_product::replay_task_product_counterexample",
        &["R-53"],
    ),
    (
        "fsl_replay::model_check::graph_replay::replay_model_graph",
        &["R-54"],
    ),
    (
        "fsl_replay::model_check::graph_replay::replay_model_graph_with_temporal_selections",
        &["R-54"],
    ),
    (
        "fsl_replay::model_check::graph_replay::replay_model_graph_with_cancel",
        &["R-54"],
    ),
    (
        "fsl_replay::model_check::graph_replay::replay_model_graph_with_cancel_and_temporal_selections",
        &["R-54"],
    ),
    (
        "fsl_replay::model_check::graph_replay::replay_model_graph_from_package",
        &["R-54"],
    ),
    (
        "fsl_replay::model_check::hyper_replay::replay_hyper_trace_tuple",
        &["R-55"],
    ),
    (
        "fsl_replay::model_check::hyper_replay::replay_model_relation_tuple",
        &["R-56"],
    ),
    (
        "fsl_replay::model_check::hyper_replay::replay_model_relation_input",
        &["R-56"],
    ),
    (
        "fsl_replay::model_check::finite_hyper_replay::replay_finite_hyper_refutation",
        &["R-57"],
    ),
    (
        "fsl_replay::model_check::finite_hyper_replay::reproduce_finite_hyper_refutation",
        &["R-57"],
    ),
    (
        "fsl_replay::model_check::refinement_replay::replay_refinement_trace",
        &["R-58"],
    ),
    (
        "fsl_replay::model_check::refinement_replay::replay_refinement_trace_accounted",
        &["R-58"],
    ),
    (
        "fsl_replay::model_check::refinement_replay::replay_timed_refinement_trace",
        &["R-59"],
    ),
    (
        "fsl_replay::model_check::refinement_replay::replay_free_delay_refinement_trace",
        &["R-60"],
    ),
    (
        "fsl_replay::model_check::refinement_replay::replay_protocol_assumption_witness",
        &["R-61"],
    ),
    ("fsl_replay::contract_check::entry::replay_contract_counterexample", &["R-62"]),
    ("fsl_replay::contract_check::entry::read_contract_counterexample_document", &["R-62"]),
];

pub(super) const CODEC: &[(&str, &str)] = &[
    ("fsl_replay::certificate::product::product_state_key", "C-1"),
    ("fsl_replay::model_check::item::CheckItemData::into_owned", "C-2"),
    ("fsl_replay::model_check::item::CheckItemData::as_ref", "C-3"),
    ("fsl_replay::model_check::settle::checked_subject", "C-2"),
    ("fsl_replay::probability_certificate::document::general_long_run::envelope::read_general_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::general_long_run::envelope::write_general_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::key::ModelKeyScope::new", "C-4"),
    ("fsl_replay::product_action::Schedule::from_node_with_scope", "C-1"),
    ("fsl_replay::product_action::Schedule::read_pending_with_budget", "C-1"),
    ("fsl_replay::limits::AccountingLimits::default", "C-4"),
    ("fsl_replay::outcome::read_outcome_document", "C-1"),
    ("fsl_replay::probability_certificate::digital_probability_product_key", "C-1"),
    ("fsl_replay::probability_certificate::monitor_member::MonitorMember::into_value", "C-1"),
    ("fsl_replay::probability_certificate::document::timed::digital_key_clocks", "C-1"),
    ("fsl_replay::model_check::graph_evidence_read::read_item_evidence", "C-1"),
    ("fsl_replay::outcome::counterexample::probabilistic_undefined_wire", "C-1"),
    ("fsl_replay::shared_wire::bound::ProbabilisticBound::read", "C-1"),
    ("fsl_replay::probability_certificate::ProbabilityProductKey::from_canonical_bytes", "C-1"),
    ("fsl_replay::probability_certificate::document::read_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::value_bounds::read_value_bounds_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::write_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::write_fair_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::instances::write_on_each_window_document", "C-1"),
    ("fsl_replay::probability_certificate::document::timed::timed_certificate_model_state", "C-1"),
    ("fsl_replay::probability_certificate::document::timed::is_digital_timed_key", "C-1"),
    ("fsl_replay::probability_certificate::document::write_elapsed_quantile_subsystem", "C-1"),
    ("fsl_replay::probability_certificate::document::fairness::Record::from_canonical_bytes", "C-1"),
    ("fsl_replay::probability_certificate::document::fairness::Record::new", "C-2"),
    ("fsl_replay::probability_certificate::document::long_run::read_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::long_run::read_weighted_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::long_run::write_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::long_run::write_weighted_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::reset_long_run::read_reset_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::reset_long_run::write_reset_long_run_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::mdp::read_probability_proof_document", "C-1"),
    ("fsl_replay::probability_certificate::document::value_bounds::read_value_bounds_probability_proof_document", "C-1"),
    ("fsl_replay::probability_certificate::document::mdp::write_probability_proof_document", "C-1"),
    ("fsl_replay::probability_certificate::document::mdp::write_probability_proof_document_with_work_scope", "C-1"),
    ("fsl_replay::probability_certificate::document::measure::read_measure_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::value_bounds::read_value_bounds_measure_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::measure::write_measure_probability_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::value_bounds::write_value_bounds_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::value_bounds::write_value_bounds_measure_certificate", "C-1"),
    ("fsl_replay::probability_certificate::document::value_bounds::write_value_bounds_proof_document", "C-1"),
    ("fsl_replay::probability_certificate::witness::ProbabilitySubsystemCertificate::from_document", "C-1"),
    ("fsl_replay::probability_certificate::witness::ProbabilitySubsystemCertificate::from_bytes", "C-1"),
    ("fsl_replay::probability_certificate::witness::ProbabilitySubsystemCertificate::from_long_run", "C-1"),
    ("fsl_replay::probability_certificate::witness::ProbabilitySubsystemCertificate::from_weighted_long_run", "C-1"),
    ("fsl_replay::probability_certificate::witness::ProbabilitySubsystemCertificate::from_reset_long_run", "C-1"),
    ("fsl_replay::probability_certificate::witness::ProbabilitySubsystemCertificate::from_value_bound", "C-2"),
    ("fsl_replay::probability_certificate::document::measure::conditional_measure_probability_certificate", "C-2"),
    ("fsl_replay::probability_certificate::document::measure::assemble_measure_probability_document", "C-2"),
    ("fsl_replay::probability_certificate::document::mdp::assemble_probability_proof_document", "C-2"),
    ("fsl_replay::probability_certificate::document::ProbabilityDocumentError::from", "C-4"),
    ("fsl_replay::probability_certificate::document::ProbabilityDocumentIoLimits::default", "C-4"),
    ("fsl_replay::probability_certificate::document::ProbabilityDocumentLimits::for_exact", "C-4"),
    ("fsl_replay::probability_certificate::document::ProbabilityDocumentLimits::for_interval", "C-4"),
    ("fsl_replay::probability_certificate::document::ProbabilityDocumentLimits::interval_scalar_setting", "C-4"),
    ("fsl_replay::probability_certificate::key_admission::ProbabilityKeyAdmission::new", "C-4"),
    ("fsl_replay::probability_certificate::witness::ProbabilityWitnessError::from", "C-4"),
    ("fsl_replay::certificate::zone_certificate::ZoneCertificate::from_wire", "C-1"),
    ("fsl_replay::certificate::zone_certificate::ZoneCertificate::from_wire_with_source", "C-1"),
    ("fsl_replay::certificate::zone_certificate::CertificateCheckLimits::default", "C-4"),
    ("fsl_replay::certificate::zone_certificate::UNDEFINED_POSITION_STATE", "C-1"),
    ("fsl_replay::certificate::task_product::wire::ACTIONS", "C-1"),
    ("fsl_replay::certificate::task_product::wire::action_name", "C-1"),
    ("fsl_replay::certificate::task_product::wire::rational", "C-1"),
    ("fsl_replay::hybrid_replay::certificate::wire::read_certificate", "C-1"),
    ("fsl_replay::hybrid_replay::trace::ExactInterval::new", "C-2"),
    ("fsl_replay::hybrid_replay::trace::ExactInterval::point", "C-2"),
    ("fsl_replay::hybrid_replay::HybridReplayMeter::new", "C-4"),
    ("fsl_replay::model_check::identity::node_occurrence", "C-3"),
    ("fsl_replay::refinement::read::RefinementRead::name", "C-3"),
];
