// SPDX-License-Identifier: AGPL-3.0-or-later
//! Graph evidence acquisition bound to the settlement's checked owner.

use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::certificate::subject::vocabulary::{CheckedSubject, ModelTraceSubject, SubjectPackage, TimedReplay};
use fsl_replay_base::request::package::ReplayPackage;
use fsl_replay_base::result::{ReplayResult, ReplaySource};
use fsl_replay_base::result::replay_values::GraphReplayResult;
use fsl_replay_certificate_check::execute::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;

/// Plain graph witness and transport data. No replay decision is accepted.
pub struct GraphReplayData<'a> {
    /// Original request transport and evidence document.
    pub envelope: fsl_replay_base::model_check::state_graph::GraphEvidenceEnvelope,
    /// Original source or strict package acquisition.
    pub route: crate::settlement_replay::TraceReplayRoute<'a>,
    /// Original native reader ceilings.
    pub stage_limits: std::collections::BTreeMap<String, u64>,
    /// Original replay ceilings.
    pub limits: ReplayLimits,
    /// Original native timing selection for the graph run.
    pub timed: Option<TimedReplay>,
}

fn fault(cause: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new("replay", cause))
}

impl GraphReplayData<'_> {
    /// Check the evidence with the settlement's owner, binding and resources.
    ///
    /// # Errors
    /// Preserves native source provision, reader, allocation and replay errors.
    pub fn check(
        self,
        selected: &CheckedSubject<'_>,
        instance: Option<&fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
        claim: &OccurrenceKey,
        clocks: &[fsl_package_base::TemporalClockSelection],
        identity: IdentityLimits,
        cancel: &Cancel,
        owner: &mut OutputAdmission,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        fsl_replay_certificate_check::model_check::replay::poll_cancel(cancel)?;
        use crate::settlement_replay::TraceReplayRoute;
        if self.envelope.occurrence_key() != claim {
            return Err(ReplayRefusal::ModelGraphMismatch { member: "claim_identity" });
        }
        let subject = ModelTraceSubject {
            initial: selected.binding.initial.clone(), universes: selected.binding.universes.clone(),
            expansion: selected.limits.expansion, timed: self.timed, stutter_closure: false,
        };
        let provision = match (&self.route, selected.package) {
            (TraceReplayRoute::Source { .. }, SubjectPackage::Source { package, .. }) => Some(
                fsl_package::provide_package(package, clocks, selected.limits.emit, cancel)
                    .map_err(|error| ReplayRefusal::Provision(Box::new(error)))?),
            (TraceReplayRoute::Package { .. }, SubjectPackage::Package(_)) => None,
            _ => return Err(fault("graph-route-matches-checked-owner")),
        };
        let (bytes, dependencies, byte_provision) = match (&self.route, &provision) {
            (TraceReplayRoute::Source { bytes, dependencies }, Some(provision)) => {
                let fsl_package_base::AnalysisEmission::Complete(emission) = &provision.emission else {
                    return Err(fault("graph-source-package-emission"));
                };
                (emission.package().bytes(), dependencies.clone(), bytes.clone())
            }
            (TraceReplayRoute::Package { bytes, .. }, None) => {
                let SubjectPackage::Package(package) = selected.package else { unreachable!() };
                if Some(*bytes) != package.package().canonical_bytes() {
                    return Err(ReplayRefusal::Request(fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch));
                }
                (*bytes, Vec::new(), Vec::new())
            }
            _ => return Err(fault("graph-provision-matches-route")),
        };
        let envelope = self.envelope;
        let wire = ReplayRequestWire {
            package: ReplayPackage::read(bytes, self.limits.input_bytes).map_err(|_| fault("graph-package-read"))?,
            obligation_identity: envelope.claim_triple().clone(),
            profile_selections: envelope.profile_selections().to_vec(),
            declared_domains: envelope.declared_domains().to_vec(),
            backend: envelope.backend().as_str().to_owned(),
            dependencies, byte_provision,
            source: ReplaySource::ModelGraph(Box::new(envelope)),
            accounting_limits: selected.limits.meter, stage_limits: self.stage_limits,
            documents: crate::settlement_replay::documents(selected, &[], owner)?,
            certificate: None, replay_target: Default::default(), invocation: None, observation: None,
            source_invocation: None, state_environment: fsl_replay_base::request::StateEnvironment::new(Vec::new()),
            supplied_limits: None, object_environment: None,
        };
        let result = match self.route {
            TraceReplayRoute::Source { .. } => crate::source_replay::replay_model_graph_with_cancel_and_temporal_selections(
                wire, selected.binding.packages, &subject, clocks,
                provision.as_ref().ok_or_else(|| fault("graph-source-provision"))?,
                instance,
                selected.reference_budget.clone(), identity, self.limits, cancel,
            )?,
            TraceReplayRoute::Package { supply, .. } => fsl_replay_certificate_check::model_check::graph_replay::replay_model_graph_from_package(
                wire, selected.binding.packages, supply, &subject,
                instance,
                selected.reference_budget.clone(), identity, self.limits, cancel,
            )?,
        };
        match result {
            ReplayResult::ModelGraph(result) => Ok(result),
            _ => Err(fault("graph-replay-result")),
        }
    }
}
