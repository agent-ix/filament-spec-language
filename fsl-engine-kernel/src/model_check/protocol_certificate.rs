// SPDX-License-Identifier: AGPL-3.0-or-later
//! D-6 construction of a protocol certificate request from producer-owned
//! model and item data.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::{ModelSubject, ProtocolSubject};
use fsl_package_base::{PackageProvision, TemporalClockSelection};
use fsl_replay::ModelCheckItem;
use ix_trace_rs::implements;

/// Build a protocol certificate request from plain subject data. A source
/// clause is resolved to its checked-package occurrence; package routes pass
/// their already resolved occurrence in `claim`.
#[implements("FR-1051-AC-4")]
pub fn protocol_certificate_request<'a>(
    subject_builder: for<'s> fn(&ModelSubject<'s>) -> Option<fsl_replay::CheckedSubject<'s>>,
    subject: ProtocolSubject<'a>,
    temporal_clock_selections: &'a [TemporalClockSelection],
    item: ModelCheckItem<'_>,
    max_store_buffer: Option<u64>,
    max_messages: Option<u64>,
    max_live_instances: Option<u64>,
    claim: Option<&OccurrenceKey>,
) -> Option<fsl_replay::ProtocolCertificateRequest<'a>> {
    let source_claim = match item {
        ModelCheckItem::Clause { clause, .. } => clause_claim(&subject.model, clause),
        _ => None,
    };
    let item = check_item(&item, claim.or(source_claim.as_ref()))?.into_owned();
    let package_provision =
        package_provision_for_subject(&subject.model, temporal_clock_selections);
    Some(fsl_replay::ProtocolCertificateRequest {
        subject: fsl_replay::ProtocolCheckSubject {
            model: subject_builder(&subject.model)?,
            protocol: subject.protocol,
            over: subject.over,
            roles: subject.roles,
            capacities: subject.capacities,
            memory: subject.memory,
        },
        temporal_clock_selections,
        package_provision,
        item,
        max_store_buffer,
        max_messages,
        max_live_instances,
    })
}

/// Build the source-route package bytes and dependency closure for a checker
/// request. Package-route subjects need no producer emission.
#[implements("FR-1051-AC-4")]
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
        subject.simulation.emit,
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
        .map(fsl_replay::node_occurrence)
}

/// Convert a producer item to the plain item named by a certificate request.
#[implements("FR-1051-AC-4")]
pub fn check_item<'i>(
    item: &ModelCheckItem<'i>,
    claim: Option<&'i OccurrenceKey>,
) -> Option<fsl_replay::CheckItem<'i>> {
    Some(match *item {
        ModelCheckItem::Clause { .. } => fsl_replay::CheckItem::Clause { claim: claim? },
        ModelCheckItem::DeadlockFreedom => fsl_replay::CheckItem::DeadlockFreedom,
        ModelCheckItem::RaceFreedom => fsl_replay::CheckItem::RaceFreedom,
        ModelCheckItem::Invariant { clause } => fsl_replay::CheckItem::Invariant {
            node: clause.node,
            claim: clause.claim,
        },
        ModelCheckItem::LoopInvariant { repeat } => fsl_replay::CheckItem::LoopInvariant { repeat },
        ModelCheckItem::LoopTermination { repeat } => {
            fsl_replay::CheckItem::LoopTermination { repeat }
        }
    })
}
