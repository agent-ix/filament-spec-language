// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 (ADR-018 LA-3, PC-6): the facade entry through which CG's SMT
//! backend builds the proof queries it sends to the solver and FR-314's
//! checker rebuilds the queries a certificate claims to refute. The encoding
//! is `fsl-eval`'s ([`fsl_eval::smt`]); this entry maps the item the engine
//! decides onto it and adds nothing.

use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::smt::SmtItem;
pub use fsl_eval::smt::{Refusal, SmtEncodingLimits, SmtEncodingRefusal, SmtQueryKind};
use ix_trace_rs::implements;

use fsl_replay_base::model_check::item::{CheckItem, ModelCheckItem};
use fsl_replay_certificate_check::certificate::subject::{CheckedSubject, SubjectPackage};

/// A subject FR-315's facade encodes an item's proof query over: a model
/// subject with the engine's item, or a certificate request's checked
/// subject with its letterless item (FR-1051 "No producer objects"), whose
/// clause is the one the checked package lists at the item's claim.
pub trait SmtQuerySubject<I> {
    /// FR-315's proof query `kind` of `item` over this subject.
    ///
    /// # Errors
    ///
    /// As [`encode_smt_query`].
    #[implements("FR-315-AC-1", "FR-315-AC-2", "FR-315-AC-20")]
    fn encode_query(
        &self,
        item: I,
        kind: SmtQueryKind,
        limits: &SmtEncodingLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<u8>, SmtEncodingRefusal>;
}

impl<'i> SmtQuerySubject<ModelCheckItem<'i>> for ModelSubject<'_> {
    #[implements("FR-315-AC-1", "FR-315-AC-2", "FR-315-AC-20")]
    fn encode_query(
        &self,
        item: ModelCheckItem<'i>,
        kind: SmtQueryKind,
        limits: &SmtEncodingLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<u8>, SmtEncodingRefusal> {
        let item = match item {
            ModelCheckItem::Clause { clause, .. } => SmtItem::Clause(clause),
            ModelCheckItem::DeadlockFreedom => SmtItem::DeadlockFreedom,
            ModelCheckItem::RaceFreedom => return Err(Refusal::RaceOverModel.into()),
            // FR-315 gives an invariant item (FR-951) no proof query.
            ModelCheckItem::Invariant { .. } => return Err(invariant()),
            ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. } => {
                return Err(loop_proof());
            }
        };
        fsl_eval::smt::encode_smt_query(self, item, kind, limits, ctx)
    }
}

impl<'i> SmtQuerySubject<CheckItem<'i>> for CheckedSubject<'_> {
    #[implements("FR-315-AC-1", "FR-315-AC-2", "FR-315-AC-20")]
    fn encode_query(
        &self,
        item: CheckItem<'i>,
        kind: SmtQueryKind,
        limits: &SmtEncodingLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<u8>, SmtEncodingRefusal> {
        let mut input = match self.package {
            SubjectPackage::Source { package, read } => {
                let mut input = fsl_eval::simulation::model::ModelCheckInput::source(package);
                input.source_read = read;
                input
            }
            SubjectPackage::Package(owner) => owner.input(),
        };
        if let Some((budget, identity)) = &self.reference_budget {
            input = input.with_reference_budget(std::sync::Arc::clone(budget), *identity);
        }
        let subject = ModelSubject {
            simulation: fsl_eval::simulation::model::ModelSimulationRequest {
                input,
                packages: self.binding.packages,
                snapshots: self.binding.snapshots,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                limits: self.limits,
            },
            proof_bounds: self
                .proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(ctx.bounds(), ctx.builder()))
                .collect::<Result<_, _>>()?,
        };
        match item {
            CheckItem::Clause { claim } => {
                let unlisted = || {
                    SmtEncodingRefusal::Refused(Refusal::ItemForm {
                        form: "a clause its package does not list",
                    })
                };
                let read;
                let clause = match self.package {
                    SubjectPackage::Source { package, .. } => package
                        .checked()
                        .temporal_clauses()
                        .iter()
                        .find(|node| {
                            node.identity() == claim.node() && node.claim() == claim.origin()
                        })
                        .ok_or_else(unlisted)?
                        .clause(),
                    SubjectPackage::Package(owner) => {
                        let read_clause = owner.temporal_clause_with_source(
                            claim,
                            filament_semantic_value::checking::CheckingLimits::default().nodes(),
                            ctx.bounds(),
                            ctx.builder(),
                        );
                        read = match read_clause {
                            Ok((clause, _)) => clause,
                            Err(fsl_eval::simulation::model::PendingClauseForm::Read(
                                fsl_package::BareClauseRefusal::Stopped(stop),
                            )) => return Err(stop.into()),
                            Err(_) => return Err(unlisted()),
                        };
                        &read
                    }
                };
                fsl_eval::smt::encode_smt_query(
                    &subject,
                    SmtItem::Clause(clause),
                    kind,
                    limits,
                    ctx,
                )
            }
            CheckItem::DeadlockFreedom => fsl_eval::smt::encode_smt_query(
                &subject,
                SmtItem::DeadlockFreedom,
                kind,
                limits,
                ctx,
            ),
            CheckItem::RaceFreedom => Err(Refusal::RaceOverModel.into()),
            CheckItem::Invariant { .. } => Err(invariant()),
            CheckItem::LoopInvariant { .. } | CheckItem::LoopTermination { .. } => {
                Err(loop_proof())
            }
        }
    }
}

fn invariant() -> SmtEncodingRefusal {
    Refusal::ItemForm {
        form: "an invariant item",
    }
    .into()
}

fn loop_proof() -> SmtEncodingRefusal {
    Refusal::ItemForm {
        form: "a protocol loop-proof item",
    }
    .into()
}

/// FR-315: encode the proof query `kind` of `item` over `subject` as an
/// SMT-LIB 2 script in canonical printing. Equal inputs give byte-equal
/// scripts.
///
/// # Errors
///
/// [`SmtEncodingRefusal`] naming the construct, with its locus, when the item
/// or the subject uses a construct the encoding has no form for; no script is
/// written.
#[implements("FR-315-AC-1", "FR-315-AC-2", "FR-315-AC-20")]
pub fn encode_smt_query<I, S: SmtQuerySubject<I> + ?Sized>(
    subject: &S,
    item: I,
    kind: SmtQueryKind,
    limits: &SmtEncodingLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    subject.encode_query(item, kind, limits, ctx)
}

/// Encode a temporal clause's proof query without requiring model-check
/// letters, which do not affect the FR-315 query.
pub fn encode_temporal_smt_query(
    subject: &ModelSubject<'_>,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    kind: SmtQueryKind,
    limits: &SmtEncodingLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    fsl_eval::smt::encode_smt_query(subject, SmtItem::Clause(clause), kind, limits, ctx)
}
