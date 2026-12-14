// SPDX-License-Identifier: AGPL-3.0-or-later
//! Graph evidence acquisition bound to the settlement's checked owner.

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::certificate::subject::vocabulary::{
    CheckedSubject, ModelTraceSubject, SubjectPackage, TimedReplay,
};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::request::package::ReplayPackage;
use fsl_replay_base::result::replay_values::GraphReplayResult;
use fsl_replay_base::result::{ReplayResult, ReplaySource};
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
}

fn fault(cause: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
        "replay", cause,
    ))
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
        reading: Option<&TimedReplay>,
        model_limits: ModelCheckLimits,
        cancel: &Cancel,
        owner: &mut OutputAdmission,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        fsl_replay_certificate_check::model_check::replay::poll_cancel(cancel)?;
        use crate::settlement_replay::TraceReplayRoute;
        if self.envelope.occurrence_key() != claim {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            });
        }
        let subject = ModelTraceSubject {
            initial: selected.binding.initial.clone(),
            universes: selected.binding.universes.clone(),
            expansion: selected.limits.expansion,
            timed: reading.cloned(),
            stutter_closure: false,
        };
        let (provision, source_transport, package_transport) = match (self.route, selected.package)
        {
            (
                TraceReplayRoute::Source {
                    bytes,
                    dependencies,
                    emission_selections,
                },
                SubjectPackage::Source { package, .. },
            ) => {
                let emission_selections =
                    emission_selections.map_err(|refusal| ReplayRefusal::Recompile {
                        refusal,
                        pointer: None,
                    })?;
                let provision = fsl_package::provide_package(
                    package,
                    &emission_selections,
                    selected.limits.emit,
                    cancel,
                )
                .map_err(|error| ReplayRefusal::Provision(Box::new(error)))?;
                (
                    Some(provision),
                    Some((bytes, dependencies, emission_selections)),
                    None,
                )
            }
            (TraceReplayRoute::Package { bytes, supply }, SubjectPackage::Package(package)) => {
                if Some(bytes) != package.package().canonical_bytes() {
                    return Err(ReplayRefusal::Request(
                        fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
                    ));
                }
                (None, None, Some((bytes, supply)))
            }
            _ => return Err(fault("graph-route-matches-checked-owner")),
        };
        let bytes = if let Some(provision) = &provision {
            match &provision.emission {
                fsl_package_base::AnalysisEmission::Complete(emission) => {
                    emission.package().bytes()
                }
                fsl_package_base::AnalysisEmission::GraphOnly { refusal, .. }
                | fsl_package_base::AnalysisEmission::Refused(refusal) => {
                    return Err(ReplayRefusal::Provision(Box::new(
                        fsl_package::ImportViewRefusal::RootEmission {
                            refusal: Box::new(refusal.clone()),
                        },
                    )))
                }
            }
        } else {
            package_transport
                .as_ref()
                .ok_or_else(|| fault("graph-package-transport"))?
                .0
        };
        let (byte_provision, dependencies, emission_selections) =
            source_transport.unwrap_or_default();
        // Only these model settings belong to graph replay's wire domain. The
        // other stage entries retain their original reader/certificate owners.
        let mut stage_limits = self.stage_limits;
        let model_settings = [
            (
                "model_check.max_states",
                u64::try_from(model_limits.limits.max_states).unwrap_or(u64::MAX),
            ),
            (
                "model_check.max_transitions",
                u64::try_from(model_limits.limits.max_transitions).unwrap_or(u64::MAX),
            ),
            (
                "model_check.max_automaton_states",
                model_limits.max_automaton_states,
            ),
            ("identity.input_bytes", model_limits.identity.input_bytes),
        ];
        for (name, value) in model_settings {
            if let Some(claimed) = stage_limits.get(name) {
                if *claimed != value {
                    return Err(ReplayRefusal::Request(
                        fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
                    ));
                }
                continue;
            }
            owner
                .admit_work(1)
                .map_err(ReplayRefusal::OutputAdmission)?;
            let requested = name
                .len()
                .checked_add(std::mem::size_of::<(String, u64)>())
                .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
            owner
                .admit_output_materialization(requested)
                .map_err(ReplayRefusal::OutputAdmission)?;
            let mut owned_name = String::new();
            owned_name.try_reserve_exact(name.len()).map_err(|_| {
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested }
            })?;
            owned_name.push_str(name);
            stage_limits.insert(owned_name, value);
        }
        let envelope = self.envelope;
        let wire = ReplayRequestWire {
            package: ReplayPackage::read(bytes, self.limits.input_bytes)
                .map_err(|_| fault("graph-package-read"))?,
            obligation_identity: envelope.claim_triple().clone(),
            profile_selections: envelope.profile_selections().to_vec(),
            declared_domains: envelope.declared_domains().to_vec(),
            backend: envelope.backend().as_str().to_owned(),
            dependencies,
            byte_provision,
            source: ReplaySource::ModelGraph(Box::new(envelope)),
            accounting_limits: selected.limits.meter,
            stage_limits,
            documents: crate::settlement_replay::documents(selected, &[], owner)?,
            certificate: None,
            replay_target: Default::default(),
            invocation: None,
            observation: None,
            source_invocation: None,
            state_environment: fsl_replay_base::request::StateEnvironment::new(Vec::new()),
            supplied_limits: None,
            object_environment: None,
        };
        let result = match package_transport {
            None => crate::source_replay::replay_model_graph_with_cancel_and_temporal_selections(
                wire, selected.binding.packages, &subject, &emission_selections,
                provision.as_ref().ok_or_else(|| fault("graph-source-provision"))?,
                instance,
                selected.reference_budget.clone(), model_limits.identity, self.limits, cancel,
            )?,
            Some((_, supply)) => fsl_replay_certificate_check::model_check::graph_replay::replay_model_graph_from_package(
                wire, selected.binding.packages, supply, &subject,
                instance,
                selected.reference_budget.clone(), model_limits.identity, self.limits, cancel,
            )?,
        };
        match result {
            ReplayResult::ModelGraph(result) => Ok(result),
            _ => Err(fault("graph-replay-result")),
        }
    }
}
