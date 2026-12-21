// SPDX-License-Identifier: AGPL-3.0-or-later
//! D-6 construction of a protocol certificate request from producer-owned
//! model and item data.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelSubject, ProtocolSubject};
#[cfg(any(test, feature = "test-support"))]
use fsl_package_base::PackageProvision;
use fsl_package_base::TemporalClockSelection;
use fsl_replay_base::model_check::item::ModelCheckItem;
use ix_trace_rs::implements;

/// The protocol capacity bounds retained in a certificate request.
pub struct ProtocolCertificateBounds {
    /// The request's optional store-buffer bound.
    pub max_store_buffer: Option<u64>,
    /// The request's optional message bound.
    pub max_messages: Option<u64>,
    /// The request's optional live-instance bound.
    pub max_live_instances: Option<u64>,
}

/// Build a protocol certificate request from plain subject data. A source
/// clause is resolved to its checked-package occurrence; package routes pass
/// their already resolved occurrence in `claim`.
#[implements("FR-1051-AC-4")]
pub fn protocol_certificate_request<'a>(
    subject_builder: for<'s, 'c> fn(
        &ModelSubject<'s>,
        &EvalContext<'c>,
    ) -> Result<
        Option<fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'s>>,
        filament_exact::Stop,
    >,
    subject: ProtocolSubject<'a>,
    exec: &EvalContext<'_>,
    temporal_clock_selections: &'a [TemporalClockSelection],
    item: ModelCheckItem<'_>,
    bounds: ProtocolCertificateBounds,
    claim: Option<&OccurrenceKey>,
) -> Result<
    Option<fsl_replay_base::certificate::closure::vocabulary::ProtocolCertificateRequest<'a>>,
    filament_exact::Stop,
> {
    let ProtocolCertificateBounds {
        max_store_buffer,
        max_messages,
        max_live_instances,
    } = bounds;
    let source_claim = match item {
        ModelCheckItem::Clause { clause, .. } => clause_claim(&subject.model, clause),
        _ => None,
    };
    let Some(item) = check_item(&item, claim.or(source_claim.as_ref())) else {
        return Ok(None);
    };
    let item = item.into_owned();
    let Some(model) = subject_builder(&subject.model, exec)? else {
        return Ok(None);
    };
    Ok(Some(
        fsl_replay_base::certificate::closure::vocabulary::ProtocolCertificateRequest {
            subject: fsl_replay_base::certificate::subject::vocabulary::ProtocolCheckSubject {
                model,
                protocol: subject.protocol,
                over: subject.over,
                roles: subject.roles,
                capacities: subject.capacities,
                memory: subject.memory,
            },
            temporal_clock_selections,
            package_provision: Ok(None),
            item,
            max_store_buffer,
            max_messages,
            max_live_instances,
        },
    ))
}

/// Build the source-route package bytes and dependency closure for a checker
/// request. Package-route subjects need no producer emission.
#[implements("FR-1051-AC-4")]
#[cfg(any(test, feature = "test-support"))]
pub fn package_provision_for_subject(
    subject: &ModelSubject<'_>,
    temporal_clock_selections: &[TemporalClockSelection],
) -> Result<Option<PackageProvision>, fsl_package::ImportViewRefusal> {
    let Some(package) = subject.simulation.source_package() else {
        return Ok(None);
    };
    fsl_package::provide_package(
        package,
        temporal_clock_selections,
        subject.simulation.limits.emit,
        &filament_exact::Cancel::new(),
    )
    .map(Some)
}

/// Resolve a source clause to the occurrence that names it in its package.
pub fn clause_claim(
    subject: &ModelSubject<'_>,
    clause: &CheckedTemporalClause,
) -> Option<OccurrenceKey> {
    subject
        .simulation
        .source_package()?
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause() == clause)
        .map(fsl_replay_base::model_check::identity::node_occurrence)
}

/// Convert a producer item to the plain item named by a certificate request.
#[implements("FR-1051-AC-4")]
pub fn check_item<'i>(
    item: &ModelCheckItem<'i>,
    claim: Option<&'i OccurrenceKey>,
) -> Option<fsl_replay_base::model_check::item::CheckItem<'i>> {
    Some(match *item {
        ModelCheckItem::Clause { .. } => {
            fsl_replay_base::model_check::item::CheckItem::Clause { claim: claim? }
        }
        ModelCheckItem::DeadlockFreedom => {
            fsl_replay_base::model_check::item::CheckItem::DeadlockFreedom
        }
        ModelCheckItem::RaceFreedom => fsl_replay_base::model_check::item::CheckItem::RaceFreedom,
        ModelCheckItem::Invariant { clause } => {
            fsl_replay_base::model_check::item::CheckItem::Invariant {
                node: clause.node,
                claim: clause.claim,
            }
        }
        ModelCheckItem::LoopInvariant { repeat } => {
            fsl_replay_base::model_check::item::CheckItem::LoopInvariant { repeat }
        }
        ModelCheckItem::LoopTermination { repeat } => {
            fsl_replay_base::model_check::item::CheckItem::LoopTermination { repeat }
        }
    })
}
