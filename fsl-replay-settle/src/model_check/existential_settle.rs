// SPDX-License-Identifier: AGPL-3.0-or-later
//! HP-5 settlement with independently checked closure and replayed lassos.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_exact::ValueType;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{LettersRefusal, ModelSystem, NoClaimInstances};
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_certificate_check::certificate::product::ProductInputs as _;
use ix_trace_rs::implements;

use super::graph_settle::{record_of, StateGraphMethod, StateGraphRecord};
use super::settle::{
    row_failed, row_inconclusive, row_proof, row_proved, row_refused, row_refuted, row_stopped_run,
    row_stopped_shared_run, Row,
};
use fsl_replay_base::model_check::counterexample::UndefinedLocus;
use fsl_replay_base::model_check::existential_outcome::{
    ExistentialInstanceOutcome, ExistentialOutcome,
};
use fsl_replay_base::model_check::state_graph::{
    GraphEvidence, GraphUndefined, RunEnd, TrapClosure, WitnessPath, WitnessSource,
};
use fsl_replay_base::proof_result::SharedCertificateLocus;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, TerminalValue,
};
use fsl_replay_base::result::replay_values::GraphReplaySettlement;
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};
use fsl_replay_certificate_check::certificate::product::{
    ProductClosureCheck, ProductClosureRefusal, ProductClosureRequest,
};
use fsl_semantics::model::observation::AdmissionFailure;

/// A settlement refusal, keeping producer-owned instance retention outside
/// the checker refusal type.
#[derive(Debug, thiserror::Error)]
pub enum ExistentialSettlementRefusal {
    /// A refusal from the checked product certificate or its reconstruction.
    #[error(transparent)]
    Product(#[from] ProductClosureRefusal),
    /// The supplied instance binding does not match its checked parameters.
    #[error("hyper certificate input does not admit: HP-5-instance")]
    InvalidInstance {
        /// The untouched producer result, including its certificate and counts.
        instance: Box<ExistentialInstanceOutcome>,
    },
}

/// A single-existential settlement and the evidence that its replay reproduced.
pub struct ExistentialRecord {
    /// The FR-169 terminal record.
    pub record: StateGraphRecord,
    /// The original input binding, in parameter order and with its admitted key text.
    pub instance: Vec<(String, String)>,
    /// A reproduced lasso tuple or refuting product trap/undefined prefix.
    pub evidence: Option<GraphEvidence>,
    original: Option<ExistentialInstanceOutcome>,
}

impl ExistentialRecord {
    /// Consume this settlement to restore its original `Witnessed` source.
    ///
    /// The original binding moves back from the record. The native certificate,
    /// lasso vector, samples and exploration counts remain in their source slot.
    /// Other outcome variants do not retain a source and return `None`.
    #[implements("FR-181-AC-8")]
    pub fn into_source(self) -> Option<ExistentialInstanceOutcome> {
        let mut original = self.original?;
        original.instance = self.instance;
        Some(original)
    }
}

/// Settle one HP-5 object binding over the original checked subject.
///
/// ```compile_fail,E0308
/// use fsl_foundation::budget::OutputAdmission;
/// use fsl_replay_settle::model_check::existential_settle::settle_existential;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(owner: &mut OutputAdmission) {
///     let _ = settle_existential(&|| unreachable!(), todo!(), todo!(), owner, todo!());
/// }
/// ```
///
/// # Errors
///
/// Refuses an inconsistent subject, binding or missing proof certificate.
/// An invalid binding returns `InvalidExistentialInstance` with its original source.
#[implements("FR-181-AC-5", "FR-181-AC-12")]
#[implements("FR-259-AC-7")]
pub fn settle_existential(
    request: &ProductClosureRequest<'_>,
    instance: ExistentialInstanceOutcome,
    method: &StateGraphMethod,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ExistentialRecord, ExistentialSettlementRefusal> {
    settle_existential_from(request, instance, method, output_owner, ctx)
}

/// Settle an HP-5 binding from admitted package bytes and package model facts.
///
/// ```compile_fail,E0308
/// use fsl_foundation::budget::OutputAdmission;
/// use fsl_replay_settle::model_check::existential_settle::settle_package_existential;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(owner: &mut OutputAdmission) {
///     let _ = settle_package_existential(&|| unreachable!(), todo!(), todo!(), owner, todo!());
/// }
/// ```
///
/// # Errors
/// Refuses an inconsistent package form, binding or missing proof certificate.
#[implements("FR-940-AC-17")]
#[implements("FR-259-AC-7")]
pub fn settle_package_existential(
    request: &fsl_replay_certificate_check::certificate::product::PackageHyperClosureRequest<'_>,
    instance: ExistentialInstanceOutcome,
    method: &StateGraphMethod,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ExistentialRecord, ExistentialSettlementRefusal> {
    settle_existential_from(request, instance, method, output_owner, ctx)
}

/// Publish the exact HP-5 producer's terminal row and original concrete finding.
///
/// # Errors
/// Returns the original typed refusal if the instance binding cannot be read
/// from the admitted model.
#[implements("FR-181-AC-5", "FR-181-AC-12")]
pub fn settle_existential_unchecked(
    system: &ModelSystem<'_>,
    clause: &CheckedHyperClause,
    instance: ExistentialInstanceOutcome,
    method: &StateGraphMethod,
    ctx: &EvalContext<'_>,
) -> Result<ExistentialRecord, ExistentialSettlementRefusal> {
    let (instance, over) = bind_checked(instance, clause, |ty| {
        system.claim_instances(ty, ctx.bounds(), ctx.builder())
    })?;
    let mut evidence = None;
    let mut end = None;
    let mut undefined = None;
    let row = match instance.outcome {
        ExistentialOutcome::Witnessed { lassos } => {
            let sources = lassos
                .iter()
                .map(|witness| witness.source.clone())
                .collect();
            evidence = Some(GraphEvidence::Witness {
                paths: lassos
                    .into_iter()
                    .map(|witness| (WitnessPath::Lasso(witness.lasso), witness.source))
                    .collect(),
                over,
            });
            row_proof(
                ProofBasis::Witness { sources },
                Certification::Uncertified,
                SettlementBasis::DecisiveWitness,
            )
        }
        ExistentialOutcome::WitnessedUnchecked {
            lassos,
            end: run_end,
            ..
        } => {
            end = Some(run_end);
            let sources = lassos
                .iter()
                .map(|witness| witness.source.clone())
                .collect();
            evidence = Some(GraphEvidence::Witness {
                paths: lassos
                    .into_iter()
                    .map(|witness| (WitnessPath::Lasso(witness.lasso), witness.source))
                    .collect(),
                over,
            });
            row_inconclusive(InconclusiveCause::WellDefinednessUnchecked { sources })
        }
        ExistentialOutcome::ClosedWitnessed { paths } => {
            let sources = vec![WitnessSource::Explored; paths.len()];
            evidence = Some(GraphEvidence::Witness {
                paths: paths
                    .into_iter()
                    .map(|path| (WitnessPath::Path(path), WitnessSource::Explored))
                    .collect(),
                over,
            });
            row_proof(
                ProofBasis::Witness { sources },
                Certification::Uncertified,
                SettlementBasis::DecisiveWitness,
            )
        }
        ExistentialOutcome::Trapped { stem } => {
            evidence = Some(GraphEvidence::Trap {
                stem,
                closure: TrapClosure::Product,
                over,
            });
            row_refuted(SettlementBasis::EngineFinding)
        }
        ExistentialOutcome::Undefined {
            stem,
            undefined: finding,
        } => {
            let found = graph_undefined(clause, finding, |name| {
                contract_location(system.input().source, name)
            });
            undefined = Some(found.clone());
            evidence = Some(GraphEvidence::Undefined {
                stem,
                undefined: found,
                over,
            });
            row_refuted(SettlementBasis::EngineFinding)
        }
        outcome => undecided_row(outcome, method),
    };
    Ok(ExistentialRecord {
        record: record_of(row, instance.walks_stopped, method, end, undefined),
        instance: instance.instance,
        evidence,
        original: None,
    })
}

#[derive(Clone, Copy)]
struct ExistentialRequest<'r, 'a> {
    original: &'r ProductClosureRequest<'a>,
    clause: &'r CheckedHyperClause,
}

impl ExistentialRequest<'_, '_> {
    fn clause(&self) -> Result<&CheckedHyperClause, ProductClosureRefusal> {
        Ok(self.clause)
    }

    fn checked_package(&self) -> Option<&fsl_package::CheckedPackage> {
        match self.original.subject.subjects.first()?.package {
            fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                package,
                ..
            } => Some(package),
            fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Package(_) => None,
        }
    }

    fn check_certificate(
        &self,
        certificate: &fsl_replay_base::model_check::outcome::ProductClosureCertificate,
        limits: &fsl_replay_base::limits::model_check_limits::ModelCheckLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        fsl_replay_certificate_check::certificate::product::ProductClosureCheck,
        ProductClosureRefusal,
    > {
        fsl_replay_certificate_check::certificate::product::check_product_closure(
            self.original,
            certificate,
            limits,
            ctx,
        )
    }

    fn contract_location(
        &self,
        name: &str,
    ) -> Option<filament_semantic_value::location::ExpressionLocation> {
        contract_location(self.checked_package(), name)
    }
}

fn contract_location(
    package: Option<&fsl_package::CheckedPackage>,
    name: &str,
) -> Option<filament_semantic_value::location::ExpressionLocation> {
    package?
        .checked()
        .state_clauses()
        .iter()
        .find(|candidate| candidate.name() == name)
        .map(|candidate| candidate.body().root().location().clone())
}

fn graph_undefined(
    clause: &CheckedHyperClause,
    finding: fsl_replay_base::model_check::counterexample::UndefinedEvaluation,
    contract_location: impl FnOnce(
        &str,
    ) -> Option<filament_semantic_value::location::ExpressionLocation>,
) -> GraphUndefined {
    use filament_checked::model::state_graph::PredicateRole;
    let contract = matches!(finding.site.locus, UndefinedLocus::Contract(_));
    GraphUndefined {
        predicate: (!contract).then_some(PredicateRole::Target),
        transition: finding.site.transition,
        state_key: finding.site.state_key,
        locus: match finding.site.locus {
            UndefinedLocus::Atom(atom) => clause
                .condition(atom)
                .map(|condition| condition.body().root().location().clone()),
            UndefinedLocus::Contract(name) => contract_location(&name),
            _ => None,
        },
        cause: finding.cause,
    }
}

/// A kernel stop raised settling under `ctx`, carried as the product check's
/// stop: its portable record, or the original kernel stop when it is no route
/// stop.
pub(super) fn product_stop(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> ProductClosureRefusal {
    match stop {
        filament_exact::Stop::Cancelled { cause } => {
            ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                stop: Box::new(crate::settling::cancellation_stop(cause)),
            })
        }
        other => match ctx.portable_stop(other, None) {
            Ok(stop) => ProductClosureRefusal::Stopped(IncompleteCause::Stopped { stop }),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                ProductClosureRefusal::NativeConstruction(
                    fsl_eval::simulation::ExpansionFailure::from_stop(stop),
                )
            }
        },
    }
}

fn closed_stop_row(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Result<Row, ProductClosureRefusal> {
    match product_stop(ctx, stop) {
        ProductClosureRefusal::Stopped(cause) => Ok(row_stopped_run(cause, None)),
        refusal => Err(refusal),
    }
}

/// The row of a closed judgement that returned no truth: a stop settles
/// incomplete; every other refusal is returned as itself, so a checker fault
/// or refused input never reads as a spent resource.
#[implements("FR-127-AC-3")]
fn unjudged_row(refusal: ProductClosureRefusal) -> Result<Row, ProductClosureRefusal> {
    match refusal {
        ProductClosureRefusal::Stopped(cause) => Ok(row_stopped_run(cause, None)),
        refusal => Err(refusal),
    }
}

/// Bounded copies of `items` as witness paths: the list is reserved before it
/// grows and each path is copied under `ctx`'s bounds and builder storage.
fn witness_paths<T>(
    items: &[T],
    ctx: &EvalContext<'_>,
    copy: impl Fn(&T, &EvalContext<'_>) -> Result<(WitnessPath, WitnessSource), filament_exact::Stop>,
) -> Result<Vec<(WitnessPath, WitnessSource)>, ProductClosureRefusal> {
    let mut paths = Vec::new();
    if paths.try_reserve_exact(items.len()).is_err() {
        return Err(ProductClosureRefusal::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(
                items
                    .len()
                    .saturating_mul(std::mem::size_of::<(WitnessPath, WitnessSource)>()),
            ),
        ));
    }
    for item in items {
        ctx.bounds()
            .poll()
            .map_err(|stop| product_stop(ctx, stop))?;
        paths.push(copy(item, ctx).map_err(|stop| product_stop(ctx, stop))?);
    }
    Ok(paths)
}

/// A bounded copy of a lasso witness as a witness path.
fn lasso_path(
    witness: &fsl_replay_base::model_check::state_graph::LassoWitness,
    ctx: &EvalContext<'_>,
) -> Result<(WitnessPath, WitnessSource), filament_exact::Stop> {
    Ok((
        WitnessPath::Lasso(witness.lasso.copy_within(ctx.bounds(), ctx.builder())?),
        witness.source.clone(),
    ))
}

#[implements("FR-1051-AC-4", "FR-181-AC-5", "FR-181-AC-12", "FR-940-AC-17")]
fn settle_existential_from(
    original: &ProductClosureRequest<'_>,
    instance: ExistentialInstanceOutcome,
    method: &StateGraphMethod,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ExistentialRecord, ExistentialSettlementRefusal> {
    // Closed finite outcomes use the existing finite evaluator. Graph evidence
    // always goes through the checker's own alias, including instance binding.
    if matches!(
        &instance.outcome,
        ExistentialOutcome::ClosedWitnessed { .. } | ExistentialOutcome::Trapped { .. }
    ) {
        let clause = original.hyper_clause(ctx)?;
        if clause.profile()
            == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        {
            let owned = original.model_subjects(ctx)?;
            let [subject] = owned.as_slice() else {
                return Err(ProductClosureRefusal::Input("HP-5-subject").into());
            };
            let alias = clause
                .identity()
                .aliases()
                .first()
                .ok_or(ProductClosureRefusal::Input("HP-5-subject"))?;
            let system = ModelSystem::for_hyper_alias(
                subject.simulation.clone(),
                &clause,
                alias.as_str(),
                ctx,
            )
            .map_err(|failure| match failure {
                AdmissionFailure::Stopped(stop) => product_stop(ctx, stop),
                AdmissionFailure::Recorded(record) => {
                    ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                        stop: Box::new(record),
                    })
                }
                AdmissionFailure::Refused(_)
                | AdmissionFailure::Incomplete(_)
                | AdmissionFailure::Fault(_) => ProductClosureRefusal::Input("HP-5-subject"),
            })?;
            let (instance, over) = bind_checked(instance, &clause, |ty| {
                system.claim_instances(ty, ctx.bounds(), ctx.builder())
            })?;
            let request = ExistentialRequest {
                original,
                clause: &clause,
            };
            return Ok(settle_closed(
                request, &system, over, instance, method, ctx,
            )?);
        }
    }
    let checked = fsl_replay_certificate_check::model_check::graph_hyper::ExistentialCheckSubject::from_request(original, ctx)?;
    let request = ExistentialRequest {
        original,
        clause: checked.clause(),
    };
    settle_existential_read(request, &checked, instance, method, output_owner, ctx)
}

#[implements("FR-181-AC-8")]
fn bind_checked(
    instance: ExistentialInstanceOutcome,
    clause: &CheckedHyperClause,
    mut admitted: impl FnMut(
        &ValueType,
    )
        -> Result<fsl_eval::simulation::model::ClaimInstances, NoClaimInstances>,
) -> Result<
    (
        ExistentialInstanceOutcome,
        Vec<fsl_eval::model_subject::ModelInstance>,
    ),
    ExistentialSettlementRefusal,
> {
    bind_instance(instance, clause.parameters(), |parameter| {
        admitted(&ValueType::Reference(parameter.object().clone())).map_err(|refusal| match refusal
        {
            NoClaimInstances::NotSimulated(refusal) => match refusal.allocation_requested() {
                Some(requested) => ProductClosureRefusal::NativeConstruction(
                    fsl_eval::simulation::ExpansionFailure::allocation(requested),
                ),
                None => ProductClosureRefusal::Input("HP-5-universe"),
            },
            NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                ProductClosureRefusal::Input("HP-5-instance")
            }
        })
    })
}

/// Resolve a binding without consuming any native source on binding refusal.
#[implements("FR-181-AC-8")]
fn bind_instance(
    instance: ExistentialInstanceOutcome,
    parameters: &[filament_checked::model::hyper::ObjectParameter],
    mut admitted_for: impl FnMut(
        &filament_checked::model::hyper::ObjectParameter,
    ) -> Result<
        fsl_eval::simulation::model::ClaimInstances,
        ProductClosureRefusal,
    >,
) -> Result<
    (
        ExistentialInstanceOutcome,
        Vec<fsl_eval::model_subject::ModelInstance>,
    ),
    ExistentialSettlementRefusal,
> {
    if parameters.len() != instance.instance.len() {
        return Err(ExistentialSettlementRefusal::InvalidInstance {
            instance: Box::new(instance),
        });
    }
    let over = parameters
        .iter()
        .zip(&instance.instance)
        .map(|(parameter, (name, key))| {
            if name != parameter.name() {
                return Err(ProductClosureRefusal::Input("HP-5-instance"));
            }
            admitted_for(parameter)?
                .as_slice()
                .iter()
                .find(|admitted| &admitted.key == key)
                .cloned()
                .ok_or(ProductClosureRefusal::Input("HP-5-instance"))
        })
        .collect::<Result<Vec<_>, _>>();
    match over {
        Ok(over) => Ok((instance, over)),
        Err(ProductClosureRefusal::Input("HP-5-instance")) => {
            Err(ExistentialSettlementRefusal::InvalidInstance {
                instance: Box::new(instance),
            })
        }
        Err(refusal) => Err(refusal.into()),
    }
}

#[implements("FR-181-AC-5", "FR-181-AC-12", "FR-940-AC-17", "FR-090-AC-27")]
fn settle_existential_read(
    request: ExistentialRequest<'_, '_>,
    checked: &fsl_replay_certificate_check::model_check::graph_hyper::ExistentialCheckSubject<'_>,
    instance: ExistentialInstanceOutcome,
    method: &StateGraphMethod,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ExistentialRecord, ExistentialSettlementRefusal> {
    let clause = request.clause()?;
    let (instance, over) = bind_checked(instance, clause, |ty| checked.claim_instances(ty, ctx))?;
    let mut evidence = None;
    let mut undefined = None;
    let mut end = None;
    let ExistentialInstanceOutcome {
        certificate,
        instance: binding,
        outcome,
        sampled,
        walks_stopped,
        stats,
    } = instance;
    let mut original = None;
    let mut replay = |candidate: GraphEvidence,
                      decided: Row,
                      contract_name: Option<&str>,
                      ctx: &mut EvalContext<'_>|
     -> Result<Row, ProductClosureRefusal> {
        let replayed = checked.replay(contract_name, &candidate, &method.limits, ctx);
        Ok(match replayed {
            Ok(result) => match result.settlement {
                GraphReplaySettlement::Reproduced => {
                    evidence = Some(candidate);
                    decided
                }
                GraphReplaySettlement::Inconclusive(cause) => {
                    row_inconclusive(InconclusiveCause::ReplayParity(cause))
                }
                GraphReplaySettlement::Stopped(reached) => {
                    row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached))
                }
            },
            Err(refusal) => row_refused(refusal)?,
        })
    };
    let row = match outcome {
        ExistentialOutcome::Witnessed { lassos } => {
            let proof = certificate
                .as_ref()
                .ok_or(ProductClosureRefusal::Input("HP-5-certificate"))?;
            if proof.instance != binding {
                return Err(ProductClosureRefusal::Input("HP-5-certificate-instance").into());
            }
            let row = match request.check_certificate(proof, &method.limits, ctx)? {
                ProductClosureCheck::Accepted => replay(
                    GraphEvidence::Witness {
                        paths: witness_paths(lassos.as_slice(), ctx, lasso_path)?,
                        over: over.clone(),
                    },
                    row_proof(
                        ProofBasis::Witness {
                            sources: lassos
                                .iter()
                                .map(|witness| witness.source.clone())
                                .collect(),
                        },
                        Certification::Certified,
                        SettlementBasis::DecisiveWitness,
                    ),
                    None,
                    ctx,
                )?,
                ProductClosureCheck::Rejected(rejection) => {
                    let fsl_replay_base::certificate::closure::vocabulary::CertificateRejection {
                        rule,
                        at,
                    } = rejection;
                    let at = match SharedCertificateLocus::try_new(at, ctx.bounds(), ctx.builder())
                    {
                        Ok(at) => at,
                        Err((at, failure)) => {
                            return Err(ProductClosureRefusal::OutputAdmission {
                                rejection: fsl_replay_base::certificate::closure::vocabulary::CertificateRejection { rule, at },
                                failure,
                            }
                            .into());
                        }
                    };
                    row_inconclusive(InconclusiveCause::CertificateRejected { rule, at })
                }
                ProductClosureCheck::Stopped { cause, .. } => row_stopped_run(cause, None),
                ProductClosureCheck::FamilyIncomplete(cause) => row_stopped_run(
                    IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                    None,
                ),
            };
            original = Some(ExistentialInstanceOutcome {
                certificate,
                instance: Vec::new(),
                outcome: ExistentialOutcome::Witnessed { lassos },
                sampled,
                walks_stopped,
                stats,
            });
            row
        }
        ExistentialOutcome::WitnessedUnchecked {
            lassos,
            end: run_end,
            ..
        } => {
            end = Some(run_end);
            replay(
                GraphEvidence::Witness {
                    paths: witness_paths(lassos.as_slice(), ctx, lasso_path)?,
                    over: over.clone(),
                },
                row_inconclusive(InconclusiveCause::WellDefinednessUnchecked {
                    sources: lassos
                        .iter()
                        .map(|witness| witness.source.clone())
                        .collect(),
                }),
                None,
                ctx,
            )?
        }
        ExistentialOutcome::ClosedWitnessed { .. } => {
            return Err(ProductClosureRefusal::Input("HP-5-closed-witness").into());
        }
        ExistentialOutcome::Trapped { stem } => replay(
            GraphEvidence::Trap {
                stem: stem
                    .copy_within(ctx.bounds(), ctx.builder())
                    .map_err(|stop| product_stop(ctx, stop))?,
                closure: TrapClosure::Product,
                over: over.clone(),
            },
            row_refuted(SettlementBasis::ClosedScope),
            None,
            ctx,
        )?,
        ExistentialOutcome::Undefined {
            stem,
            undefined: finding,
        } => {
            let contract_name = match &finding.site.locus {
                UndefinedLocus::Contract(name) => Some(name.clone()),
                _ => None,
            };
            let found = graph_undefined(clause, finding, |name| request.contract_location(name));
            undefined = Some(found.clone());
            replay(
                GraphEvidence::Undefined {
                    stem: stem
                        .copy_within(ctx.bounds(), ctx.builder())
                        .map_err(|stop| product_stop(ctx, stop))?,
                    undefined: found,
                    over: over.clone(),
                },
                row_refuted(SettlementBasis::DecisiveCounterexample),
                contract_name.as_deref(),
                ctx,
            )?
        }
        outcome => undecided_row(outcome, method),
    };
    if !matches!(row.value.native_value(), TerminalValue::Refuted) {
        undefined = None;
    }
    Ok(ExistentialRecord {
        record: record_of(row, walks_stopped, method, end, undefined),
        instance: binding,
        evidence,
        original,
    })
}

fn undecided_row(outcome: ExistentialOutcome, method: &StateGraphMethod) -> Row {
    match outcome {
        ExistentialOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
        } => row_inconclusive(InconclusiveCause::FingerprintCollisionBound {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
        }),
        ExistentialOutcome::NoInitialState => row_inconclusive(InconclusiveCause::NoInitialState),
        ExistentialOutcome::NoDecision {
            end: RunEnd::Stopped(stop),
            ..
        } => row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop)),
        ExistentialOutcome::NoDecision {
            end: RunEnd::StoppedShared { stop },
            ..
        } => row_stopped_run(
            IncompleteCause::ResourceExhausted,
            Some(stop.as_ref().as_ref().clone()),
        ),
        ExistentialOutcome::NoDecision {
            end: RunEnd::Incomplete(cause),
            ..
        } => row_stopped_run(cause, None),
        ExistentialOutcome::NoDecision {
            end: RunEnd::IncompleteShared { cause },
            ..
        } => row_stopped_shared_run(&cause, None),
        ExistentialOutcome::NoDecision {
            end: RunEnd::Completed,
            open,
        } => {
            if open
                .contains(&fsl_replay_base::model_check::state_graph::OpenCause::UndecidedSuccessor)
            {
                row_inconclusive(InconclusiveCause::UndecidedSuccessor)
            } else if let Some(depth) = method.max_depth {
                row_inconclusive(InconclusiveCause::BoundReached { depth })
            } else {
                row_failed()
            }
        }
        _ => row_failed(),
    }
}

/// Settle an event-position HP-5 binding over closed finite executions (FR-173
/// "Event-position form"): the closed search is run again and read with the
/// closed-tuple judgement, so a witness counts only when its own execution is
/// found and holds the body, and a trap only when no execution from the initial
/// state does.
#[implements("FR-181-AC-12", "FR-940-AC-17")]
#[implements("FR-1051-AC-38")]
#[implements("FR-1051-AC-40")]
fn settle_closed(
    request: ExistentialRequest<'_, '_>,
    system: &ModelSystem<'_>,
    over: Vec<fsl_eval::model_subject::ModelInstance>,
    instance: ExistentialInstanceOutcome,
    method: &StateGraphMethod,
    ctx: &mut EvalContext<'_>,
) -> Result<ExistentialRecord, ProductClosureRefusal> {
    use fsl_eval::hyper::{
        closed_executions, horizon, judge_closed_tuple, CheckedHyperLetters, CheckedStepMatch,
        ClosedInputs, ClosedStop, ClosedVerdict, ParameterBinding,
    };
    let clause = request.clause()?;
    let evaluator_clause = clause;
    let binding: Vec<ParameterBinding> = clause
        .parameters()
        .iter()
        .zip(&over)
        .map(|(parameter, found)| ParameterBinding {
            parameter: parameter.name().to_owned(),
            instance: found.clone(),
        })
        .collect();
    let letters = CheckedHyperLetters::for_evaluator(
        system.input().evaluator,
        evaluator_clause,
        vec![system],
        ctx,
    )
    .map_err(|failure| match failure {
        LettersRefusal::Stopped(stop) => ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
            stop: Box::new(stop),
        }),
        _ => ProductClosureRefusal::Input("HP-5-letters"),
    })?;
    let matcher = CheckedStepMatch::for_evaluator(system.input().evaluator, evaluator_clause);
    let depth =
        horizon(evaluator_clause.formula()).ok_or(ProductClosureRefusal::Input("HP-5-horizon"))?;
    let mut evidence = None;
    let row = match closed_executions(
        system,
        depth,
        method.limits.limits.max_states,
        &std::collections::BTreeSet::new(),
        ctx,
    ) {
        Err(ClosedStop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
            requested,
        })) => {
            return Err(fsl_eval::simulation::ExpansionFailure::allocation(requested).into());
        }
        Err(ClosedStop::Encoding(_)) => row_failed(),
        // A witness or trap past a contract conjunction with no value is no
        // result (ADR-018 UE-6): the engine's outcome disagrees with this
        // recomputation.
        Err(ClosedStop::Undefined { .. }) => row_failed(),
        Err(ClosedStop::Refused) => row_inconclusive(InconclusiveCause::UndecidedSuccessor),
        Err(ClosedStop::Expansion(stop)) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => row_stopped_run(
                IncompleteCause::Stopped {
                    stop: Box::new(record),
                },
                None,
            ),
            failure @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                return Err(failure.into());
            }
            fsl_eval::simulation::ExpansionFailure::Fault(_) => {
                row_inconclusive(InconclusiveCause::UndecidedSuccessor)
            }
        },
        Err(ClosedStop::Executions { limit }) => row_stopped_run(
            IncompleteCause::ResourceExhausted,
            Some(
                ModelCheckLimit::MaxStates
                    .stop_record(u64::try_from(limit).unwrap_or(u64::MAX), None),
            ),
        ),
        Err(ClosedStop::Cancelled(stop)) => closed_stop_row(ctx, stop)?,
        Ok(executions) => {
            let inputs = ClosedInputs {
                clause: evaluator_clause,
                instance: &binding,
                letters: &letters,
                matcher: &matcher,
            };
            let judged = |initial: usize,
                          steps: Option<
                &[fsl_replay_base::model_check::counterexample::ModelStep],
            >,
                          ctx: &mut EvalContext<'_>| {
                let mut found = false;
                for execution in executions
                    .iter()
                    .filter(|candidate| candidate.initial == initial)
                {
                    match judge_closed_tuple(&inputs, &[execution], ctx) {
                        ClosedVerdict::Holds => {
                            let same = steps.is_none_or(|steps| {
                                steps.len() == execution.steps.len()
                                    && steps.iter().zip(&execution.steps).all(|(step, own)| {
                                        step.transition == own.transition
                                            && step.post_state == own.post_state
                                    })
                            });
                            if same {
                                found = true;
                                break;
                            }
                        }
                        ClosedVerdict::UniversalUnmatched
                        | ClosedVerdict::ExistentialUnmatched
                        | ClosedVerdict::Violated { .. } => {}
                        ClosedVerdict::NativeConstruction(outcome) => match *outcome {
                            fsl_eval::simulation::model::ClauseOutcome::Allocation {
                                requested,
                                ..
                            } => {
                                return Err(ProductClosureRefusal::NativeConstruction(
                                    fsl_eval::simulation::ExpansionFailure::allocation(requested),
                                ));
                            }
                            _ => {
                                return Err(ProductClosureRefusal::Recompute(
                                    "HP-5-closed-judgement",
                                ));
                            }
                        },
                        ClosedVerdict::Stopped { stop, .. } => return Err(product_stop(ctx, stop)),
                        ClosedVerdict::Incomplete(stop) => {
                            return Err(ProductClosureRefusal::Stopped(IncompleteCause::Stopped {
                                stop,
                            }))
                        }
                        _ => return Err(ProductClosureRefusal::Recompute("HP-5-closed-judgement")),
                    }
                }
                Ok(found)
            };
            let initial_count =
                fsl_eval::simulation::TransitionSystem::try_initial(system, ctx)?.len();
            match &instance.outcome {
                ExistentialOutcome::ClosedWitnessed { paths } => {
                    if initial_count == 0
                        || paths.len() != initial_count
                        || paths
                            .iter()
                            .enumerate()
                            .any(|(index, path)| usize::try_from(path.initial).ok() != Some(index))
                    {
                        return Err(ProductClosureRefusal::Input("HP-5-witness-initials"));
                    }
                    let mut all = Ok(true);
                    for path in paths {
                        let initial = usize::try_from(path.initial).unwrap_or(usize::MAX);
                        all = match judged(initial, Some(&path.steps), ctx) {
                            Ok(true) => all,
                            other => other,
                        };
                        if !matches!(all, Ok(true)) {
                            break;
                        }
                    }
                    match all {
                        Ok(true) => {
                            evidence = Some(GraphEvidence::Witness {
                                paths: witness_paths(paths.as_slice(), ctx, |path, ctx| {
                                    Ok((
                                        WitnessPath::Path(
                                            path.copy_within(ctx.bounds(), ctx.builder())?,
                                        ),
                                        WitnessSource::Explored,
                                    ))
                                })?,
                                over: over.clone(),
                            });
                            // A possibility proof is its witnesses, as a
                            // lasso proof is, one source per initial state.
                            row_proved(
                                ProofBasis::Witness {
                                    sources: vec![WitnessSource::Explored; paths.len()],
                                },
                                SettlementBasis::DecisiveWitness,
                            )
                        }
                        Err(refusal) => unjudged_row(refusal)?,
                        _ => row_failed(),
                    }
                }
                ExistentialOutcome::Trapped { stem } => {
                    let initial = usize::try_from(stem.initial).unwrap_or(usize::MAX);
                    if initial >= initial_count {
                        return Err(ProductClosureRefusal::Input("HP-5-trap-initial"));
                    }
                    match judged(initial, None, ctx) {
                        Ok(false) => {
                            evidence = Some(GraphEvidence::Trap {
                                stem: stem
                                    .copy_within(ctx.bounds(), ctx.builder())
                                    .map_err(|stop| product_stop(ctx, stop))?,
                                closure: TrapClosure::Product,
                                over: over.clone(),
                            });
                            row_refuted(SettlementBasis::ClosedScope)
                        }
                        Ok(true) => row_failed(),
                        Err(refusal) => unjudged_row(refusal)?,
                    }
                }
                // `settle_existential` diverts only the two closed outcomes here.
                _ => return Err(ProductClosureRefusal::Input("HP-5-closed-outcome")),
            }
        }
    };
    Ok(ExistentialRecord {
        record: StateGraphRecord {
            transfer_context: None,
            independently_checked: false,
            replay_reproduced: false,
            value: row.value,
            state_constraint: method.state_constraint,
            label: row.label,
            basis: row.basis,
            execution: row.execution,
            truth: row.truth,
            method: super::settle::EXPLICIT_STATE,
            max_depth: method.max_depth,
            limits: method.limits.used(),
            seed: method.seed,
            witness_samples: method.limits.witness_samples,
            walks_stopped: instance.walks_stopped,
            end: None,
            undefined: None,
        },
        instance: instance.instance,
        evidence,
        original: None,
    })
}

#[cfg(test)]
mod source_refusal_tests {
    use super::*;
    use fsl_replay_base::model_check::state_graph::{LassoWitness, ModelLasso, ModelPath};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-127-AC-3")]
    fn a_checker_fault_in_the_closed_judgement_is_not_a_spent_resource() {
        for refusal in [
            ProductClosureRefusal::Recompute("HP-5-closed-judgement"),
            ProductClosureRefusal::Input("HP-5-letters"),
        ] {
            assert!(matches!(
                unjudged_row(refusal),
                Err(ProductClosureRefusal::Recompute(_) | ProductClosureRefusal::Input(_))
            ));
        }
        let stopped = unjudged_row(ProductClosureRefusal::Stopped(
            IncompleteCause::ResourceExhausted,
        ));
        assert!(matches!(
            stopped,
            Ok(Row {
                value: TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
                ..
            })
        ));
    }

    #[test]
    #[trace("FR-181-AC-8")]
    fn invalid_binding_returns_original_witness_storage() {
        let instance = ExistentialInstanceOutcome {
            certificate: Some(
                fsl_replay_base::model_check::outcome::ProductClosureCertificate {
                    form: filament_checked::model::hyper::HyperForm::Universal,
                    instance: vec![("v".to_owned(), "original".to_owned())],
                    reduction: None,
                    closure: fsl_replay_base::model_check::outcome::ProductClosure::Product(
                        Vec::new(),
                    ),
                    components: None,
                },
            ),
            instance: vec![("v".to_owned(), "original".to_owned())],
            outcome: ExistentialOutcome::Witnessed {
                lassos: vec![LassoWitness {
                    lasso: ModelLasso {
                        path: ModelPath {
                            initial: 2,
                            steps: Vec::new(),
                        },
                        loop_entry: 0,
                    },
                    source: WitnessSource::Explored,
                }],
            },
            sampled: vec![None],
            walks_stopped: 9,
            stats: fsl_replay_base::model_check::outcome::RunStats {
                product_states: 7,
                ..fsl_replay_base::model_check::outcome::RunStats::default()
            },
        };
        let binding = instance.instance.as_ptr();
        let key = instance.instance[0].1.as_ptr();
        let samples = instance.sampled.as_ptr();
        let certificate_key = instance.certificate.as_ref().unwrap().instance[0]
            .1
            .as_ptr();
        let ExistentialOutcome::Witnessed { lassos } = &instance.outcome else {
            unreachable!()
        };
        let witnesses = lassos.as_ptr();
        let refusal = bind_instance(instance, &[], |_| panic!("arity refusal precedes lookup"))
            .expect_err("a nonempty binding cannot match an empty parameter scope");
        let ExistentialSettlementRefusal::InvalidInstance { instance } = refusal else {
            panic!("the exact source must accompany its typed invalid binding refusal")
        };
        assert_eq!(instance.instance.as_ptr(), binding);
        assert_eq!(instance.instance[0].1.as_ptr(), key);
        assert_eq!(instance.instance[0].1, "original");
        assert_eq!(instance.sampled.as_ptr(), samples);
        assert_eq!(instance.sampled.len(), 1);
        assert!(instance.sampled[0].is_none());
        assert_eq!(
            instance.certificate.as_ref().unwrap().instance[0]
                .1
                .as_ptr(),
            certificate_key
        );
        assert_eq!(instance.walks_stopped, 9);
        assert_eq!(instance.stats.product_states, 7);
        let ExistentialOutcome::Witnessed { lassos } = instance.outcome else {
            panic!("the original witness variant must return")
        };
        assert_eq!(lassos.as_ptr(), witnesses);
        assert_eq!(lassos.len(), 1);
        assert_eq!(lassos[0].lasso.path.initial, 2);
        assert_eq!(lassos[0].lasso.loop_entry, 0);
        assert!(lassos[0].lasso.path.steps.is_empty());
        assert!(matches!(lassos[0].source, WitnessSource::Explored));
    }
}
