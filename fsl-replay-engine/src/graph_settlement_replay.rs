// SPDX-License-Identifier: AGPL-3.0-or-later
//! Graph evidence acquisition bound to the settlement's checked owner.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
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
use ix_trace_rs::implements;

/// Plain graph witness and transport data. No replay decision is accepted.
pub struct GraphReplayData<'a> {
    /// An original native completion's instance, when its checker owns that
    /// binding independently of a producer exploration row. `Some(None)`
    /// binds an uninstanced claim; `None` leaves the existing row binding in charge.
    pub expected_over: Option<Option<&'a filament_exact::ObjectReference>>,
    /// Original request transport and evidence document.
    pub envelope: fsl_replay_base::model_check::state_graph::GraphEvidenceEnvelope,
    /// Original source or strict package acquisition.
    pub route: crate::settlement_replay::TraceReplayRoute<'a>,
    /// Original native reader ceilings.
    pub stage_limits: std::collections::BTreeMap<String, u64>,
    /// Original replay ceilings.
    pub limits: ReplayLimits,
}

/// Borrowed graph evidence bound to the original checked owner.
pub struct GraphReplaySelection<'s, 'p, 'i, 'c, 'r> {
    /// Original checked subject and its resources.
    pub selected: &'s CheckedSubject<'p>,
    /// Original expected native instance, when present.
    pub instance: Option<&'i fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    /// Original claim occurrence.
    pub claim: &'c OccurrenceKey,
    /// Original selected timing, when present.
    pub reading: Option<&'r TimedReplay>,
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
    #[implements("FR-1051-AC-42", "FR-1051-AC-43")]
    pub fn check(
        self,
        selection: GraphReplaySelection<'_, '_, '_, '_, '_>,
        model_limits: ModelCheckLimits,
        ctx: &mut EvalContext<'_>,
        owner: &mut OutputAdmission,
    ) -> Result<GraphReplayResult, ReplayRefusal> {
        let GraphReplaySelection {
            selected,
            instance,
            claim,
            reading,
        } = selection;
        fsl_replay_certificate_check::model_check::replay::poll_cancel(ctx)?;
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
                    ctx.bounds().cancel(),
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
        let mut wire_storage = ctx
            .builder()
            .reserve(0)
            .map_err(ReplayRefusal::ValueMaterialization)?;
        let stage_limits = bind_model_limits(
            self.stage_limits,
            model_limits,
            owner,
            ctx,
            &mut wire_storage,
        )?;
        let stage_limits =
            bind_subject_limits(stage_limits, selected.limits, owner, ctx, &mut wire_storage)?;
        let envelope = self.envelope;
        let wire = ReplayRequestWire {
            package: ReplayPackage::read(bytes, self.limits.input_bytes)
                .map_err(ReplayRefusal::PackageWireRead)?,
            obligation_identity: envelope.claim_triple().clone(),
            profile_selections: envelope.profile_selections().to_vec(),
            declared_domains: envelope
                .declared_domains()
                .iter()
                .map(|domain| domain.checked_copy(ctx.bounds(), ctx.builder()))
                .collect::<Result<_, _>>()
                .map_err(|stop| {
                    fsl_replay_certificate_check::model_check::replay::stop_refusal(ctx, stop)
                })?,
            backend: envelope.backend().as_str().to_owned(),
            dependencies,
            byte_provision,
            value_limits: envelope.run_limits(),
            source: std::sync::Arc::new(ReplaySource::ModelGraph(Box::new(envelope))),
            stage_limits,
            documents: crate::settlement_replay::documents(
                selected,
                &[],
                owner,
                ctx,
                &mut wire_storage,
            )?,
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
                wire,
                crate::source_replay::GraphSourceReplayEvidence {
                    packages: selected.binding.packages,
                    subject: &subject,
                    provision: provision.as_ref().ok_or_else(|| fault("graph-source-provision"))?,
                    expected: instance,
                },
                &emission_selections,
                self.expected_over,
                fsl_replay_certificate_check::model_check::graph_replay::GraphReplayControls {
                    reference_budget: selected.reference_budget.clone(),
                    identity: model_limits.identity,
                    replay_limits: self.limits,
                    ctx,
                },
            )?,
            Some((_, supply)) => fsl_replay_certificate_check::model_check::graph_replay::replay_model_graph_from_package(
                fsl_replay_certificate_check::model_check::replay::ReplayRequestInput {
                    wire,
                    packages: selected.binding.packages,
                },
                supply,
                &subject,
                instance,
                self.expected_over,
                fsl_replay_certificate_check::model_check::graph_replay::GraphReplayControls {
                    reference_budget: selected.reference_budget.clone(),
                    identity: model_limits.identity,
                    replay_limits: self.limits,
                    ctx,
                },
            )?,
        };
        match result {
            ReplayResult::ModelGraph(result) => Ok(result),
            _ => Err(fault("graph-replay-result")),
        }
    }
}

/// Bind the settings this replay domain consumes without replacing stage owners.
#[implements("FR-1051-AC-43")]
fn bind_model_limits(
    mut stage_limits: std::collections::BTreeMap<String, u64>,
    model_limits: ModelCheckLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    storage: &mut filament_exact::StorageLease,
) -> Result<std::collections::BTreeMap<String, u64>, ReplayRefusal> {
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
    bind_settings(&mut stage_limits, &model_settings, owner, ctx, storage)?;
    Ok(stage_limits)
}

/// Model admission consumes these numeric subject fields on both routes.
/// Reader, certificate and compiler-only settings retain their own domains.
#[implements("FR-1051-AC-43")]
pub(crate) fn bind_subject_limits(
    mut stage_limits: std::collections::BTreeMap<String, u64>,
    subject: fsl_eval::simulation::model::SubjectRunLimits,
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    storage: &mut filament_exact::StorageLease,
) -> Result<std::collections::BTreeMap<String, u64>, ReplayRefusal> {
    use fsl_foundation::Setting;
    let n = subject.normalization;
    let o = subject.observation;
    let settings = [
        (
            Setting::ModelDeclarationRecords.name(),
            n.declaration_records,
        ),
        (Setting::ModelDerivationFacts.name(), n.derivation_facts),
        (
            Setting::ModelEffectiveDeclarations.name(),
            n.effective_declarations,
        ),
        (
            Setting::ModelDispatchCandidates.name(),
            n.dispatch_candidates,
        ),
        (Setting::ModelSteps.name(), n.steps),
        (Setting::ModelAncestorSteps.name(), n.ancestor_steps),
        (Setting::ModelFamilySteps.name(), n.family_steps),
        (Setting::IntakeInputBytes.name(), n.intake.input_bytes),
        (
            Setting::ModelSequenceMaximum.name(),
            u64::from(n.intake.sequence_maximum),
        ),
        (Setting::ObservationInputBytes.name(), o.document_bytes),
        (Setting::ObservationObjects.name(), o.objects_per_document),
        (Setting::ObservationValues.name(), o.values_per_document),
    ];
    bind_settings(&mut stage_limits, &settings, owner, ctx, storage)?;
    Ok(stage_limits)
}

/// Repeated owned settings agree exactly; absent values are funded and
/// derived from their original typed owner before constructing the wire.
#[implements("FR-1051-AC-43")]
pub(crate) fn bind_settings(
    stage_limits: &mut std::collections::BTreeMap<String, u64>,
    settings: &[(&'static str, u64)],
    owner: &mut OutputAdmission,
    ctx: &EvalContext<'_>,
    storage: &mut filament_exact::StorageLease,
) -> Result<(), ReplayRefusal> {
    for &(name, value) in settings {
        fsl_replay_certificate_check::model_check::replay::poll_cancel(ctx)?;
        if let Some(claimed) = stage_limits.get(name) {
            if *claimed != value {
                return Err(ReplayRefusal::Request(
                    fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
                ));
            }
            continue;
        }
        owner
            .admit_projected_nodes(1)
            .map_err(ReplayRefusal::OutputAdmission)?;
        let requested = name
            .len()
            .checked_add(std::mem::size_of::<(String, u64)>())
            .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
        crate::settlement_replay::reserve_wire_storage(storage, requested)?;
        let mut owned_name = String::new();
        owned_name
            .try_reserve_exact(name.len())
            .map_err(|_| ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested })?;
        owned_name.push_str(name);
        stage_limits.insert(owned_name, value);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn subject_limits() -> fsl_eval::simulation::model::SubjectRunLimits {
        fsl_eval::simulation::model::SubjectRunLimits {
            normalization: Default::default(),
            observation: Default::default(),
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 97 },
            emit: fsl_package_base::EmitLimits::fixture(),
        }
    }

    #[test]
    #[trace("FR-1051-AC-43", "FR-255-AC-57")]
    fn graph_subject_limit_binding_reaches_the_actual_reader_without_replacing_other_domains() {
        let mut subject = subject_limits();
        subject.normalization.steps = 31;
        subject.normalization.intake.sequence_maximum = 37;
        subject.observation.document_bytes = 41;
        subject.observation.objects_per_document = 43;
        subject.observation.values_per_document = 47;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 100,
        });
        let ctx = fixture_context();
        let mut storage = ctx.builder().reserve(0).unwrap();
        let stage = bind_subject_limits(
            BTreeMap::from([
                (fsl_foundation::Setting::I2Nodes.name().to_owned(), 53),
                (
                    fsl_foundation::Setting::CertificateCheckMaxCertificateBytes
                        .name()
                        .to_owned(),
                    59,
                ),
            ]),
            subject,
            &mut owner,
            &ctx,
            &mut storage,
        )
        .unwrap();
        use fsl_replay_base::limits::spine_limits::StageLimitsExt;
        let stage =
            fsl_replay_base::limits::spine_limits::StageLimits::decode(stage, true).unwrap();
        let caller = fsl_replay_certificate_check::execute::recompile::request_limits(
            &stage,
            fsl_replay_base::test_support::scalar_limits(),
            ReplayLimits::default(),
        )
        .unwrap();
        assert_eq!(caller.spine.model, subject.normalization);
        assert_eq!(
            (
                caller.observation.document_bytes,
                caller.observation.objects_per_document,
                caller.observation.values_per_document
            ),
            (41, 43, 47)
        );
        assert_eq!(caller.spine.imports.nodes, 53);
        assert_eq!(
            stage.bound(fsl_foundation::Setting::CertificateCheckMaxCertificateBytes),
            Some(59)
        );
    }

    #[test]
    #[trace("FR-1051-AC-43")]
    fn graph_subject_limit_binding_refuses_competing_normalization_and_observation_claims() {
        use fsl_foundation::SettingLimits;
        let subject = subject_limits();
        for setting in [
            fsl_foundation::Setting::ModelSteps,
            fsl_foundation::Setting::ObservationValues,
        ] {
            let mut stage = subject
                .normalization
                .bounds()
                .into_iter()
                .chain(subject.observation.bounds())
                .map(|(name, value)| (name.name().to_owned(), value))
                .collect::<BTreeMap<_, _>>();
            *stage.get_mut(setting.name()).unwrap() += 1;
            let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
            let ctx = fixture_context();
            let mut storage = ctx.builder().reserve(0).unwrap();
            assert!(matches!(
                bind_subject_limits(stage, subject, &mut owner, &ctx, &mut storage),
                Err(ReplayRefusal::Request(
                    fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch
                ))
            ));
        }
    }

    #[test]
    #[trace("FR-1051-AC-43", "FSpec-FR-331-AC-87")]
    fn graph_subject_limit_binding_preserves_the_original_output_owner_exhaustion() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 3 });
        let ctx = fixture_context();
        let mut storage = ctx.builder().reserve(0).unwrap();
        owner.admit_projected_nodes(3).unwrap();
        assert!(matches!(
            bind_subject_limits(
                BTreeMap::new(),
                subject_limits(),
                &mut owner,
                &ctx,
                &mut storage
            ),
            Err(ReplayRefusal::OutputAdmission(
                OutputAdmissionFailure::ProjectedNodes {
                    limit: 3,
                    consumed: 3,
                    requested: 1
                }
            ))
        ));
    }

    #[test]
    #[trace("FR-1051-AC-43")]
    fn graph_limit_binding_preserves_nondefault_model_and_unrelated_reader_settings() {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 17;
        limits.limits.max_transitions = 29;
        limits.max_automaton_states = 31;
        limits.identity.input_bytes = 37;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 10,
        });
        let ctx = fixture_context();
        let mut storage = ctx.builder().reserve(0).unwrap();
        let stage = bind_model_limits(
            BTreeMap::from([("s1.input_bytes".to_owned(), 43)]),
            limits,
            &mut owner,
            &ctx,
            &mut storage,
        )
        .expect("the original model settings are admitted");
        assert_eq!(stage["model_check.max_states"], 17);
        assert_eq!(stage["model_check.max_transitions"], 29);
        assert_eq!(stage["model_check.max_automaton_states"], 31);
        assert_eq!(stage["identity.input_bytes"], 37);
        assert_eq!(stage["s1.input_bytes"], 43);
        assert!(!stage.contains_key("model_check.max_witness_set"));
    }

    #[test]
    #[trace("FR-1051-AC-43")]
    fn graph_limit_binding_refuses_a_competing_transport_ceiling() {
        let mut limits = ModelCheckLimits::default();
        limits.limits.max_states = 17;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let ctx = fixture_context();
        let mut storage = ctx.builder().reserve(0).unwrap();
        assert!(matches!(
            bind_model_limits(
                BTreeMap::from([("model_check.max_states".to_owned(), 18)]),
                limits,
                &mut owner,
                &ctx,
                &mut storage,
            ),
            Err(ReplayRefusal::Request(
                fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch
            ))
        ));
    }

    #[test]
    #[trace("FR-1051-AC-43", "FSpec-FR-331-AC-87")]
    fn graph_limit_binding_keeps_the_original_cumulative_owner_denial() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 2 });
        let ctx = fixture_context();
        let mut storage = ctx.builder().reserve(0).unwrap();
        owner
            .admit_projected_nodes(2)
            .expect("prior nodes use the same owner");
        assert!(matches!(
            bind_model_limits(
                BTreeMap::new(),
                ModelCheckLimits::default(),
                &mut owner,
                &ctx,
                &mut storage
            ),
            Err(ReplayRefusal::OutputAdmission(
                OutputAdmissionFailure::ProjectedNodes {
                    limit: 2,
                    consumed: 2,
                    requested: 1,
                }
            ))
        ));
    }

    fn fixture_context() -> EvalContext<'static> {
        fsl_replay_spine::route::route_ctx(
            fsl_replay_base::test_support::fixture_bounds(),
            filament_eval::StorageLimits::default(),
        )
    }
}
