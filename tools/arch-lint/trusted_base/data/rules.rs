// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051's rule ownership across source, package and producer entry points.

use super::super::RouteRule;

const GRAPH_SOURCE: &[&str] = &[
    "fsl_replay_certificate_check::model_check::graph_replay::check_graph",
    "fsl_replay_engine::model_check::graph_replay::replay_model_graph",
    "fsl_replay_engine::model_check::graph_replay::replay_model_graph_with_temporal_selections",
    "fsl_replay_engine::model_check::graph_replay::replay_model_graph_with_cancel_and_temporal_selections",
];
const GRAPH_PACKAGE: &[&str] =
    &["fsl_replay_certificate_check::model_check::graph_replay::replay_model_graph_from_package"];
const MODEL_SOURCE: &[&str] = &[
    "fsl_replay_certificate_check::model_check::replay::check_model_trace",
    "fsl_replay_engine::model_check::replay::replay_model_trace",
    "fsl_replay_engine::model_check::replay::replay_model_trace_with_temporal_selections",
    "fsl_replay_certificate_check::model_check::replay::replay_checked_source_model_trace",
    "fsl_replay_engine::model_check::replay::replay_model_subject",
];
const MODEL_PACKAGE: &[&str] = &[
    "fsl_replay_certificate_check::model_check::replay::replay_model_trace_from_package",
    "fsl_replay_certificate_check::model_check::replay::replay_model_subject_from_package",
];

pub(super) const RULES: &[RouteRule] = &[
    RouteRule {
        id: "probability-certificate",
        owner: "fsl_replay_engine::probability_certificate::source::check_recompiled",
        source: &[
            "fsl_replay_engine::probability_certificate::source::check_probability_certificate_source",
        ],
        package: &[
            "fsl_replay_engine::probability_certificate::source::check_probability_certificate_package",
        ],
        producer: &[],
    },
    RouteRule {
        id: "model-trace",
        owner: "fsl_replay_certificate_check::model_check::replay::settle",
        source: MODEL_SOURCE,
        package: MODEL_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "model-trace-fairness",
        owner: "fsl_replay_certificate_check::model_check::replay::admit_replay_fairness",
        source: MODEL_SOURCE,
        package: MODEL_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "protocol-trace",
        owner: "fsl_replay_certificate_check::model_check::replay::ProtocolReplay::settle",
        source: &[
            "fsl_replay_certificate_check::model_check::replay::check_protocol_trace",
            "fsl_replay_engine::model_check::replay::replay_protocol_trace_with_temporal_selections",
        ],
        package: &["fsl_replay_certificate_check::model_check::replay::replay_protocol_trace_from_package"],
        producer: &[],
    },
    RouteRule {
        id: "protocol-capacities",
        owner: "fsl_replay_certificate_check::model_check::replay::admit_protocol_capacities",
        source: &[
            "fsl_replay_certificate_check::model_check::replay::check_protocol_trace",
            "fsl_replay_engine::model_check::replay::replay_protocol_trace_with_temporal_selections",
        ],
        package: &["fsl_replay_certificate_check::model_check::replay::replay_protocol_trace_from_package"],
        producer: &[],
    },
    RouteRule {
        id: "state-graph-evidence",
        owner: "fsl_replay_certificate_check::model_check::graph_replay::replay_evidence",
        source: GRAPH_SOURCE,
        package: GRAPH_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "state-graph-subject",
        owner: "fsl_replay_certificate_check::model_check::graph_replay::admit_subject_part",
        source: GRAPH_SOURCE,
        package: GRAPH_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "state-graph-reading",
        owner: "fsl_replay_certificate_check::model_check::graph_replay::admit_graph_reading",
        source: GRAPH_SOURCE,
        package: GRAPH_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "state-graph-timed-model",
        owner: "fsl_replay_certificate_check::model_check::graph_replay::open_graph_timing",
        source: GRAPH_SOURCE,
        package: GRAPH_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "state-graph-truth",
        owner: "fsl_replay_certificate_check::model_check::graph_replay::state_graph_truth",
        source: GRAPH_SOURCE,
        package: GRAPH_PACKAGE,
        producer: &[],
    },
    RouteRule {
        id: "digital-closed-subject",
        owner: "fsl_replay_certificate_check::not_digitisable::digital_closed_constraint",
        source: GRAPH_SOURCE,
        package: GRAPH_PACKAGE,
        producer: &["fsl_analyze::analyze::state_graph_item::run_digital"],
    },
];
