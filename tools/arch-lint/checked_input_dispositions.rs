// SPDX-License-Identifier: AGPL-3.0-or-later
use super::{Finding, Rule};

pub(super) struct FindingDisposition {
    file: &'static str,
    function: &'static str,
    rule: Rule,
    named: &'static str,
    reason: &'static str,
}

/// Exact checked-input uses retained by design. Each entry names the one
/// stage whose contract needs the already-admitted value or independent read.
pub(super) const FINDING_DISPOSITIONS: [FindingDisposition; 14] = [
    FindingDisposition {
        file: "fsl-replay-base/src/proof_result.rs",
        function: "CertificationPolicy::for_assurance_selections",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedSelection",
        reason: "consumes the already-checked selection to choose assurance policy",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/package_finite_subject.rs",
        function: "admitted_binding",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedPackageV2",
        reason: "binds the package admitted by the finite replay request",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/package_finite_subject/context.rs",
        function: "PackageSubjectContext::use_failure_at_slot",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedUseLocationSlot",
        reason: "reports a slot from the admitted package context",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/package_finite_subject/context.rs",
        function: "PackageSubjectContext::refused_at_slot",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedUseLocationSlot",
        reason: "reports a slot from the admitted package context",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/run_binding.rs",
        function: "RunBinding::of_admitted",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedPackageV2",
        reason: "binds the package already admitted by the request",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/run_binding.rs",
        function: "RunBinding::of_admitted_package",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedPackageV2",
        reason: "binds the package already admitted by the request",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/run_binding.rs",
        function: "RunBinding::of_admitted_state_clause",
        rule: Rule::Signature,
        named: "filament_contract_model::CheckedPackageV2",
        reason: "binds the package already admitted by the request",
    },
    FindingDisposition {
        file: "fsl-replay-certificate-check/src/model_check/graph_hyper.rs",
        function: "replay_evidence",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "the certificate checker independently verifies graph evidence",
    },
    FindingDisposition {
        file: "fsl-replay-settle/src/model_check/graph_settle.rs",
        function: "settle_timed_graph_completion",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "settlement independently rechecks the timed graph model",
    },
    FindingDisposition {
        file: "fsl-replay-settle/src/model_check/graph_settle.rs",
        function: "settle_graph_refutation",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "settlement independently rechecks the graph refutation model",
    },
    FindingDisposition {
        file: "fsl-replay-settle/src/model_check/graph_settle.rs",
        function: "settle_state_graph",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "settlement independently rechecks the state graph model",
    },
    FindingDisposition {
        file: "fsl-replay-engine/src/model_check/digital_graph_execution.rs",
        function: "execute_digital_graph",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "the `.check` call is GraphReplayData::check on replay evidence; this source-only route does not rebuild checked input",
    },
    FindingDisposition {
        file: "fsl-replay-base/src/product_action/key_scope.rs",
        function: "ModelKeyScope::integer",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "the `.check` call is Bounds::check on a scalar's bit width; no input is rebuilt",
    },
    FindingDisposition {
        file: "fsl-replay-planner/src/plan_certificate/reader.rs",
        function: "copy_text",
        rule: Rule::Reconstruction,
        named: "PackageDeclarations::check",
        reason: "the `.check` call is Bounds::check on a text length; no input is rebuilt",
    },
];

pub(super) fn disposition(finding: &Finding) -> Option<&'static str> {
    FINDING_DISPOSITIONS
        .iter()
        .find(|entry| {
            entry.file == finding.file
                && entry.function == finding.function
                && entry.rule == finding.rule
                && finding.named == entry.named
        })
        .map(|entry| entry.reason)
}
