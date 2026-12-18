// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own fairness-record derivation (FR-1051 P-3, FR-201
//! "fairness records"): each checked constraint of a claim resolved to its
//! operation's actual declaring model type, written as the closed
//! model-operation target record, ordered by its complete RFC 8785 octets
//! and de-duplicated. The checker derives the same records with its own
//! code; neither calls the other. The records are the wire octets the
//! certificate carries: the producer keeps no record type of its own.
//!
//! The derivation charges the item's work per constraint and per
//! declaration-key, identity and encoding step, and its storage per retained
//! record. It does no round-based analysis.

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use filament_canonical::{Encode, Sink, Writer};
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, Identifier, Meter, NodeKey, NodePathIter};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_eval::simulation::model::{ModelKeyError, ModelSystem};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use fsl_replay::{
    FairnessRecord, ProbabilityDocumentError, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
    ProbabilityKeyAdmission,
};
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use ix_trace_rs::implements;

use super::model_graph::poll;

test_support_public!(pub(super),
/// Whether `claim` is one of the fair profiles a fairness set may ride on:
/// non-empty fairness under every scheduler, with the temporal profile its
/// form needs. The checker reads the same form with its own code before it
/// reads the records; neither calls the other.
///
/// # Errors
/// `Unsupported` for any other claim.
#[implements("FR-201-AC-48")]
fn admit_fair_profile(
    claim: fsl_replay::ClaimRef<'_>,
) -> Result<(), ProbabilityDocumentError> {
    let profile = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity());
    let fair = !claim.fairness().is_empty() && matches!(claim.scheduler(), ProbScheduler::Every);
    let admitted = match &claim.form() {
        ProbForm::MeanTime { .. }
        | ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        } => fair && profile == Some(TemporalProfile::InfiniteTrace),
        ProbForm::Quantile { .. }
        | ProbForm::MeanOfFraction { .. }
        | ProbForm::Probability {
            event: Event::Compare { .. },
            ..
        } => fair && profile == Some(TemporalProfile::EventPositionFalseExtension),
        ProbForm::Probability {
            event:
                Event::Formula {
                    formula,
                    timed_horizon: None,
                    ..
                },
            ..
        } => {
            fair && profile.is_some_and(|profile| {
                fsl_eval::automaton::QualifiedBoundedMonitor::supports(
                    formula.formula(),
                    profile,
                )
            }) && matches!(
                formula
                    .formula()
                    .nodes()
                    .get(formula.formula().root().index()),
                Some(FormulaNode::Unary {
                    operator: UnaryTemporal::Eventually,
                    ..
                })
            )
        }
        _ => false,
    };
    if admitted {
        Ok(())
    } else {
        Err(ProbabilityDocumentError::Unsupported)
    }
}
);

/// The claim's fairness set as canonical record octets, strictly ascending.
///
/// # Errors
/// As `fair_records`.
#[cfg(feature = "test-support")]
#[implements("FR-201-AC-48")]
pub fn fairness_records(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut Meter,
    storage: &mut u64,
) -> Result<Vec<Vec<u8>>, ProbabilityDocumentError> {
    Ok(rows(system, claim, limits, cancel, meter, storage)?
        .into_iter()
        .map(|(octets, _)| octets)
        .collect())
}

/// The claim's fairness set as the shared record type, strictly ascending by
/// canonical record octets, without duplicates. Each record is assembled from
/// the members derived here; nothing is read back from its octets.
///
/// # Errors
/// `Unsupported` for an operation with no declaring model type; the key
/// owner's storage or work refusal; the byte ceiling; or the cancellation
/// cause.
#[implements("FR-201-AC-48")]
pub(super) fn fair_records(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut Meter,
    storage: &mut u64,
) -> Result<Vec<FairnessRecord>, ProbabilityDocumentError> {
    Ok(rows(system, claim, limits, cancel, meter, storage)?
        .into_iter()
        .map(|(_, record)| record)
        .collect())
}

/// Each distinct record of the claim's fairness set with its canonical
/// octets, ascending by those octets. The work and storage charged are the
/// derivation's: per constraint, per declaration-key, identity and encoding
/// step, per row comparison, and the retained rows' and records' storage.
fn rows(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut Meter,
    storage: &mut u64,
) -> Result<Vec<(Vec<u8>, FairnessRecord)>, ProbabilityDocumentError> {
    let mut cx = Charges {
        limits,
        cancel,
        meter,
        storage,
    };
    let mut rows: Vec<(Vec<u8>, FairnessRecord)> = Vec::new();
    for constraint in claim.fairness() {
        cx.work(1)?;
        poll(cancel)?;
        let operation = constraint.operation();
        let key = system
            .declaration_key_with_work(&operation.declaring_type(), &mut |work| cx.work(work))?
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        cx.work(
            u64::try_from(
                key.package
                    .len()
                    .saturating_add(key.node.len())
                    .saturating_add(operation.name().len()),
            )
            .unwrap_or(u64::MAX),
        )?;
        let identity = fsl_semantics::model::key::ModelNodeIdentity::new(
            &key.package,
            "model",
            "object_type",
            &key.node,
        )
        .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
        identity.project(&mut cx)?;
        let identity = cx.encoded(&identity)?;
        let declaration = cx.declaration(
            std::str::from_utf8(&identity)
                .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?,
        )?;
        cx.reserve(operation.name().len())?;
        poll(cancel)?;
        let name = Identifier::new(operation.name())
            .map_err(|_| ProbabilityDocumentError::MalformedMember("objective"))?;
        let octets = RecordOctets {
            kind: constraint.kind(),
            granularity: constraint.granularity(),
            declaration: &declaration,
            name: name.as_str(),
        };
        project_node_key(octets.declaration, &mut cx)?;
        cx.work(u64::try_from(octets.name.len()).unwrap_or(u64::MAX))?;
        let bytes = cx.encoded(&octets)?;
        cx.grow(&mut rows)?;
        let mut at = rows.len();
        while at > 0 {
            cx.work(
                u64::try_from(bytes.len().min(rows[at - 1].0.len()))
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            )?;
            if rows[at - 1].0 <= bytes {
                break;
            }
            at -= 1;
        }
        if at > 0 && rows[at - 1].0 == bytes {
            continue;
        }
        let record = FairnessRecord::new(
            constraint.kind(),
            constraint.granularity(),
            declaration,
            name,
        );
        rows.insert(at, (bytes, record));
    }
    cx.reserve(
        rows.len()
            .saturating_mul(std::mem::size_of::<FairnessRecord>()),
    )?;
    Ok(rows)
}

#[cfg(feature = "test-support")]
test_support_public!(pub(super),
/// Write the expected-elapsed `document` of the fair timed `claim` with the
/// producer's own fairness records in its objective (FR-198, FR-201 "fairness
/// records"). The records are derived here, under a fresh meter on the
/// certificate's accounting, and only encoded by the shared codec.
///
/// # Errors
/// `ObjectiveMismatch` for a document that is not an expected-elapsed one
/// or a claim with no fairness; `Unsupported` for a claim outside the fair
/// profiles; the records' refusal; or the writer's refusal.
#[implements("FR-201-AC-48")]
fn write_timed_fair_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    document: &fsl_replay::ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let work = filament_exact::WorkScope::new(limits.accounting);
    write_timed_fair_document_in_scope(system, claim, document, limits, cancel, &work)
}
);

#[implements("FR-201-AC-48", "FR-203-AC-29")]
pub(super) fn write_timed_fair_document_in_scope(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    document: &fsl_replay::ProbabilityCertificateDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: &filament_exact::WorkScope,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if !matches!(
        document.timed.as_ref().map(|timed| timed.form),
        Some(fsl_replay::TimedProbabilityForm::ExpectedElapsed)
    ) || claim.fairness().is_empty()
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    admit_fair_profile(claim)?;
    let mut meter = work.meter().with_cancel(cancel.clone());
    let mut storage = 0;
    let records = fair_records(system, claim, limits, cancel, &mut meter, &mut storage)?;
    fsl_replay::write_fair_probability_certificate(document, &records, limits, cancel)
}

/// FR-201's record: `{fairness_kind, granularity, target: {declaration,
/// kind: "operation", name}}`, members in RFC 8785 order.
struct RecordOctets<'a> {
    kind: FairnessKind,
    granularity: FairnessGranularity,
    declaration: &'a NodeKey,
    name: &'a str,
}

impl Encode for RecordOctets<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        out: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        out.begin_object()?;
        out.name("fairness_kind")?;
        out.string(match self.kind {
            FairnessKind::Weak => "weak",
            FairnessKind::Strong => "strong",
        })?;
        out.name("granularity")?;
        out.string(match self.granularity {
            FairnessGranularity::Whole => "whole",
            FairnessGranularity::Each => "each",
        })?;
        out.name("target")?;
        out.begin_object()?;
        out.name("declaration")?;
        fsl_foundation::node_wire::encode_node_key(self.declaration, out)?;
        out.name("kind")?;
        out.string("operation")?;
        out.name("name")?;
        out.string(self.name)?;
        out.end_object()?;
        out.end_object()
    }
}

/// The item's work and storage, admitted by the key owner's budget.
struct Charges<'a> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a mut Meter,
    storage: &'a mut u64,
}

impl Charges<'_> {
    fn admission(&mut self) -> ProbabilityKeyAdmission<'_> {
        ProbabilityKeyAdmission::new(
            self.meter,
            self.storage,
            self.limits.storage_bytes,
            self.cancel,
        )
    }

    fn work(&mut self, amount: u64) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)?;
        let mut admission = self.admission();
        filament_exact::IntegerDecimalBudget::work(&mut admission, amount)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))
    }

    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        let mut admission = self.admission();
        filament_exact::Reservation::reserve(&mut admission, bytes)
            .map_err(|_| admission.refusal(ModelKeyError::Denied))
    }

    fn grow<T>(&mut self, rows: &mut Vec<T>) -> Result<(), ProbabilityDocumentError> {
        if rows.len() == rows.capacity() {
            let capacity = rows.capacity().saturating_mul(2).max(4);
            self.reserve(
                capacity
                    .checked_mul(std::mem::size_of::<T>())
                    .ok_or(ProbabilityDocumentError::KeySizeOverflow)?,
            )?;
            rows.try_reserve_exact(capacity - rows.len())
                .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?;
        }
        Ok(())
    }

    fn declaration(&mut self, text: &str) -> Result<NodeKey, ProbabilityDocumentError> {
        let mut admission = self.admission();
        fsl_foundation::node_wire::node_key_from_text_with_budget(text, &mut admission).map_err(
            |error| match error {
                fsl_foundation::node_wire::NodeWireError::Denied => {
                    admission.refusal(ModelKeyError::Denied)
                }
                _ => ProbabilityDocumentError::MalformedMember("objective"),
            },
        )
    }

    /// `value`'s canonical octets, each staged or written byte charged as
    /// work and storage.
    fn encoded(&mut self, value: &impl Encode) -> Result<Vec<u8>, ProbabilityDocumentError> {
        let bytes = self.limits.bytes;
        let mut admission = self.admission();
        struct Charged<'a, 'b>(&'a mut ProbabilityKeyAdmission<'b>);
        impl filament_canonical::Reservation for Charged<'_, '_> {
            fn reserve(
                &mut self,
                bytes: usize,
            ) -> Result<(), filament_canonical::ReservationDenied> {
                filament_exact::IntegerDecimalBudget::work(
                    self.0,
                    u64::try_from(bytes).unwrap_or(u64::MAX),
                )
                .map_err(|_| filament_canonical::ReservationDenied)?;
                filament_exact::Reservation::reserve(self.0, bytes)
                    .map_err(|_| filament_canonical::ReservationDenied)
            }
        }
        super::keys::encode_charged(value, bytes, &mut Charged(&mut admission)).map_err(|error| {
            match error {
                filament_canonical::Error::ReservationDenied { .. } => {
                    admission.refusal(ModelKeyError::Denied)
                }
                filament_canonical::Error::Limit(limit) => ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::Bytes,
                    bound: limit.bound,
                    actual: limit.required,
                },
                _ => ProbabilityDocumentError::MalformedMember("objective"),
            }
        })
    }
}

impl NodeIdentitySink for Charges<'_> {
    type Error = ProbabilityDocumentError;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.work(1)
    }
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn name(&mut self, _: &'static str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn ordinal(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        self.work(u64::try_from(text.len()).unwrap_or(u64::MAX))
    }
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        self.grow(stack)?;
        stack.push(path);
        Ok(())
    }
}
