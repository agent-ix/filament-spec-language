// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-895 duplicate effects on one exact occurrence.

use super::{
    causal_prefix::causal_extension, observation_subject, CheckedProtocol, ObservationKind,
    Occurrence, PublicationKey, RecordingCause, RecordingDocument, RecordingEffectOccurrence,
    RecordingFact, RecordingObligation, RecordingObligationId, RecordingRefusal, RecordingVerdict,
    Subject,
};
use filament_contract_model::NativeJoinChargeKind::{self as Charge, Work};
use ix_trace_rs::implements;
use serde::Deserialize;
use std::collections::BTreeMap;

type Meter<'a> = dyn FnMut(Charge, u128) -> Result<(), RecordingRefusal> + 'a;

// Compare runtime identities as opaque bytes. Decimal JSON spellings would
// put byte 10 before byte 2. Scalar recording keys use their exact text.
#[derive(Deserialize, Eq, PartialEq, Ord, PartialOrd)]
#[serde(untagged, deny_unknown_fields)]
enum EffectKey<'a> {
    Text(&'a str),
    Runtime {
        authority: &'a str,
        kind: &'a str,
        identity: Vec<u8>,
    },
}

/// Drain every ready nonmember before choosing the least ready effect.
/// This projects causality through intermediate observations (including
/// replay aliases) without letting their array positions decide a tie.
#[implements("FR-895-AC-71", "FSpec-FR-059-AC-16")]
fn effect_extension(
    document: &RecordingDocument,
    members: &BTreeMap<usize, EffectKey<'_>>,
    charge: &mut Meter<'_>,
) -> Result<Vec<usize>, RecordingRefusal> {
    let (mut extension, _) = causal_extension(
        document.observations.len(),
        |visit| {
            for order in document.local_order.values() {
                for pair in order.windows(2) {
                    visit(pair[0], pair[1])?;
                }
            }
            for pair in &document.correlations {
                visit(pair.send, pair.receive)?;
            }
            Ok(())
        },
        |left, right| members.get(&left) < members.get(&right),
        &mut |kind, amount| charge(kind, amount),
    )?;
    extension.retain(|position| members.contains_key(position));
    Ok(extension)
}

#[implements("FR-894-AC-2", "FR-894-AC-4", "FR-895-AC-71")]
#[implements("FR-990-AC-21", "FSpec-FR-059-AC-16")]
pub(super) fn assess(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    facts: &mut Vec<RecordingFact>,
    charge: &mut Meter<'_>,
) -> Result<Vec<RecordingObligation>, RecordingRefusal> {
    let mut groups = BTreeMap::new();
    for (position, observation) in document.observations.iter().enumerate() {
        if observation.kind != ObservationKind::Effect {
            continue;
        }
        let (Some(instance), Some(occurrence)) = (&observation.instance, &observation.occurrence)
        else {
            return Err(RecordingRefusal::fault(
                "effect-occurrence",
                "missing admitted occurrence",
            ));
        };
        charge(Work, 1)?;
        let key = (
            instance,
            &observation.node,
            occurrence.path.to_string(),
            occurrence.ordinal,
        );
        groups
            .entry(key)
            .or_insert_with(|| (&occurrence.path, Vec::new()))
            .1
            .push(position);
    }
    let mut rows = Vec::new();
    for ((instance, node, _, ordinal), (path, positions)) in groups {
        if positions.len() < 2 {
            continue;
        }
        let mut counts = BTreeMap::new();
        for position in positions {
            let observation = &document.observations[position];
            *counts
                .entry(observation.replay_of.unwrap_or(position))
                .or_insert(0usize) += 1;
        }
        let occurrence = || RecordingEffectOccurrence {
            instance: instance.clone(),
            node: node.clone(),
            path: path.clone(),
            ordinal,
        };
        let identity =
            |position: usize| document.observations[position].keys["business_effect"].clone();
        let mut members = BTreeMap::new();
        for (&position, &observations) in &counts {
            if counts.len() > 1 {
                let value = &document.observations[position].keys["business_effect"];
                let key = EffectKey::deserialize(value).map_err(|_| {
                    RecordingRefusal::new(
                        "invalid-value",
                        "expected a business-effect identity",
                        Some(position),
                    )
                    .at_recording(format!("/observations/{position}/keys/business_effect"))
                })?;
                members.insert(position, key);
            }
            if observations > 1 {
                facts.push(RecordingFact::ReplayedObservation {
                    subject_kind: "business-effect".to_owned(),
                    identity: identity(position),
                    occurrence: occurrence(),
                    observations,
                });
            }
        }
        if members.len() < 2 {
            continue;
        }
        let extension = effect_extension(document, &members, charge)?;
        let Some((&first, later)) = extension.split_first() else {
            continue;
        };
        for (rank, &duplicate) in later.iter().enumerate() {
            let witness = vec![first, duplicate];
            facts.push(RecordingFact::DuplicateBusinessEffect {
                registration: document.observations[first]
                    .keys
                    .get("registration")
                    .cloned(),
                occurrence: occurrence(),
                business_effect_keys: vec![identity(first), identity(duplicate)],
                observations: witness.clone(),
                value: "duplicate".to_owned(),
            });
            rows.push(RecordingObligation {
                publication_key: PublicationKey::new(
                    Subject::DuplicateEffect(observation_subject(protocol, node)?),
                    Occurrence::DuplicateEffect {
                        first,
                        rank,
                        duplicate,
                    },
                ),
                obligation: RecordingObligationId {
                    kind: "duplicate-effect".to_owned(),
                    node: Some(node.clone()),
                    instance: Some(instance.clone()),
                    role_instance: None,
                },
                verdict: RecordingVerdict::Violated,
                cause: Some(RecordingCause::Duplicated),
                witness,
                attempt_outcomes: None,
                violations: Vec::new(),
                awaiting: Vec::new(),
            });
        }
    }
    Ok(rows)
}
