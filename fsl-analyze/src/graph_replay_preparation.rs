// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original producer acquisition of graph replay DATA, before independent checking.

use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_package::CheckedPackage;
use fsl_package_base::ObligationIdentity;
use fsl_replay::{GraphReplayData, ReplayRefusal, TraceReplayRoute};
use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
use fsl_replay_base::identity::ProfileSelection;
use fsl_replay_base::model_check::graph_replay_request::GraphRunRequest;
use fsl_replay_base::model_check::state_graph::{GraphEvidence, GraphEvidenceEnvelope};
use fsl_replay_base::model_check::subject_identity::SubjectIdentity;
use fsl_replay_base::source_provision::SourceProvision;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use ix_trace_rs::implements;

fn portable_stop_refusal(
    exec: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Box<ReplayRefusal> {
    match exec.portable_stop(stop, None) {
        Ok(record) => Box::new(ReplayRefusal::Stopped(record)),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            Box::new(ReplayRefusal::ValueMaterialization(stop))
        }
    }
}

/// Original source provision or strict package handoff, without prepared replay
/// observations or caller behavior. Acquisition remains at its native demand point.
#[derive(Clone, Copy)]
pub(crate) enum GraphReplaySource<'a> {
    /// Checked source package and its original source bytes.
    Checked {
        package: &'a CheckedPackage,
        provision: &'a SourceProvision,
    },
    /// Original admitted package bytes and handoff supply.
    Bytes {
        /// Original canonical package bytes.
        package_bytes: &'a [u8],
        /// Original dependency/equality/definition handoff.
        supply: fsl_replay_base::model_check::replay::vocabulary::HandoffSupply<'a>,
        /// Original admitted package input.
        input: &'a PackageModelInput<'a>,
    },
}

/// Prepare the original graph replay request from its fixed native codecs.
/// This does not decide replay or issue a terminal record.
#[allow(
    clippy::too_many_arguments,
    reason = "the original checked graph selection and distinct acquisition domains"
)]
#[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
pub(crate) fn prepare_graph_replay_data<'a>(
    request: GraphRunRequest<'_, 'a>,
    source: GraphReplaySource<'a>,
    evidence: &GraphEvidence,
    certificate: Option<
        fsl_replay_base::certificate::zone_certificate::vocabulary::StoredZoneCertificate<
            ItemObligation<()>,
        >,
    >,
    reductions: fsl_route::reductions::ObligationReductions,
    limits: fsl_replay_base::bounds::ReplayLimits,
    stage_limits: std::collections::BTreeMap<String, u64>,
    exec: &mut EvalContext<'_>,
) -> Result<GraphReplayData<'a>, Box<ReplayRefusal>> {
    let (method, claim) = (request.method, request.claim);
    let fault = |cause| Box::new(ReplayRefusal::Fault(InternalFault::new("analyze", cause)));
    match (source, request.package) {
        (
            GraphReplaySource::Checked { package, .. },
            SubjectPackage::Source { package: own, .. },
        ) if std::ptr::eq(package, own) => {}
        (GraphReplaySource::Bytes { input, .. }, SubjectPackage::Package(own))
            if std::ptr::eq(input, own) => {}
        _ => return Err(fault("graph-checked-owner")),
    }
    let occurrence = claim
        .occurrence()
        .cloned()
        .ok_or_else(|| fault("graph-claim-occurrence"))?;
    let node = occurrence.node().clone();
    let obligation = ObligationIdentity::new(node.clone(), None, 0);
    let stopped_record = |stop: fsl_foundation::stop_record::StopRecord| {
        Box::new(ReplayRefusal::Stopped(Box::new(stop)))
    };
    let proof_bounds = request
        .proof_bounds
        .iter()
        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|stop| portable_stop_refusal(exec, stop))?;
    let subject_obligation = ItemObligation {
        subject: SubjectIdentity::of(
            &ModelSubject {
                simulation: request.simulation(),
                proof_bounds,
            },
            exec.bounds(),
            exec.builder(),
        )
        .map_err(|stop| portable_stop_refusal(exec, stop))?,
        kind: ObligationKind::StateGraphAuthored(occurrence.clone()),
        reductions,
    };
    let bounds = (*exec.bounds()).clone();
    let storage = (*exec.builder()).clone();
    let locus = match source {
        GraphReplaySource::Checked { package, .. } => {
            fsl_replay_base::outcome::counterexample::graph_undefined_occurrence(
                package,
                evidence,
                claim.occurrence(),
            )
        }
        GraphReplaySource::Bytes { input, .. } => {
            fsl_replay_base::outcome::counterexample::package_graph_undefined_occurrence(
                input,
                evidence,
                claim.occurrence(),
                &bounds,
                &storage,
            )
            .map_err(|stop| portable_stop_refusal(exec, stop))?
        }
    };
    let system = ModelSystem::new(request.simulation(), exec)
        .map_err(|error| Box::new(ReplayRefusal::Admission(error)))?
        .with_identity_limits(method.limits.identity);
    let over = match (claim.over(), evidence.over().first()) {
        (Some(parameter), Some(instance)) => Some(
            system
                .written_reference(
                    parameter.object().clone(),
                    instance,
                    &bounds,
                    &storage,
                )
                .map_err(stopped_record)?
                .map_err(|_| fault("graph-over-reference"))?,
        ),
        _ => None,
    };
    let form = match claim.form().view() {
        filament_checked::model::state_graph::StateGraphFormView::Possible { .. } => {
            fsl_replay_base::model_check::state_graph::StateGraphPropertyForm::Possible
        }
        filament_checked::model::state_graph::StateGraphFormView::AlwaysPossible { .. } => {
            fsl_replay_base::model_check::state_graph::StateGraphPropertyForm::AlwaysPossible
        }
        filament_checked::model::state_graph::StateGraphFormView::UniquePath { .. } => {
            fsl_replay_base::model_check::state_graph::StateGraphPropertyForm::UniquePath
        }
    };
    let document = fsl_replay_base::outcome::counterexample::graph_evidence_wire(
        evidence,
        form,
        claim.over().map(|over| over.name()),
        over.as_ref(),
        locus.as_ref(),
    )
    .map_err(|_| fault("graph-evidence-wire"))?;
    let document = filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| fault("graph-evidence-bytes"))?;
    let mut envelope = GraphEvidenceEnvelope::new(
        obligation,
        subject_obligation,
        occurrence,
        node,
        Vec::<ProfileSelection>::new(),
        *bounds.limits(),
        Vec::new(),
        fsl_foundation::BackendId::new(fsl_route::tie::EN1),
        document,
    );
    if let Some(certificate) = certificate {
        envelope = envelope.with_zone_certificate(certificate);
    }
    let route = match source {
        GraphReplaySource::Checked { package, provision } => TraceReplayRoute::Source {
            bytes: provision.wire_entries(),
            dependencies: crate::source_acquisition::dependency_wires(package),
            emission_selections: crate::source_acquisition::acquire_clock_selections(
                package, provision,
            ),
        },
        GraphReplaySource::Bytes {
            package_bytes,
            supply,
            ..
        } => TraceReplayRoute::Package {
            bytes: package_bytes,
            supply,
        },
    };
    Ok(GraphReplayData {
        expected_over: None,
        envelope,
        route,
        limits,
        stage_limits,
    })
}
