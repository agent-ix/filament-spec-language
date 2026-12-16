// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-895 duplicate effects on one exact occurrence.

use super::{
    causal_prefix::{causal_extension, causal_graph, causal_storage},
    observation_subject, CheckedProtocol, ObservationKind, Occurrence, PublicationKey,
    RecordingCause, RecordingDocument, RecordingEffectOccurrence, RecordingFact,
    RecordingObligation, RecordingObligationId, RecordingRefusal, RecordingVerdict, Subject,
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
pub(super) enum EffectKey {
    Text(String),
    Runtime {
        authority: String,
        kind: String,
        identity: Vec<u8>,
    },
}

#[implements("FR-895-AC-71", "FSpec-FR-059-AC-16")]
pub(super) fn read_key(
    value: &serde_json::Value,
    position: usize,
) -> Result<EffectKey, RecordingRefusal> {
    let invalid = || {
        RecordingRefusal::new(
            "invalid-value",
            "expected a business-effect identity",
            Some(position),
        )
        .at_recording(format!("/observations/{position}/keys/business_effect"))
    };
    let key = EffectKey::deserialize(value).map_err(|_| invalid())?;
    match &key {
        EffectKey::Text(text) if !text.is_empty() => Ok(key),
        EffectKey::Runtime {
            authority,
            kind,
            identity,
        } if !authority.is_empty() && kind == "business-effect" && !identity.is_empty() => Ok(key),
        _ => Err(invalid()),
    }
}

/// Project paths through nonmembers onto the occurrence before sorting.
/// A cycle upstream of the occurrence cannot block its own linear extension.
#[implements("FR-895-AC-71", "FSpec-FR-059-AC-16")]
fn effect_extension(
    document: &RecordingDocument,
    members: &BTreeMap<usize, &EffectKey>,
    charge: &mut Meter<'_>,
) -> Result<Vec<usize>, RecordingRefusal> {
    let (outgoing, _, mut seen) = causal_graph(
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
        &mut |kind, amount| charge(kind, amount),
    )?;
    let mut positions = causal_storage::<usize>(members.len(), &mut |kind, n| charge(kind, n))?;
    positions.extend(members.keys().copied());
    let mut stack = causal_storage::<usize>(outgoing.len(), &mut |kind, n| charge(kind, n))?;
    let meter = std::cell::RefCell::new(charge);
    let (mut extension, _) = causal_extension(
        positions.len(),
        |visit| {
            for (source, &start) in positions.iter().enumerate() {
                meter.borrow_mut()(Work, seen.len() as u128)?;
                seen.fill(false);
                stack.push(start);
                while let Some(current) = stack.pop() {
                    for &target in &outgoing[current] {
                        meter.borrow_mut()(Work, 1)?;
                        if std::mem::replace(&mut seen[target], true) {
                            continue;
                        }
                        // The projected graph supplies the remainder of a path
                        // from the next representative onwards.
                        if let Ok(next) = positions.binary_search(&target) {
                            visit(source, next)?;
                        } else {
                            stack.push(target);
                        }
                    }
                }
            }
            Ok(())
        },
        |left, right| members[&positions[left]] < members[&positions[right]],
        &mut |kind, amount| meter.borrow_mut()(kind, amount),
    )?;
    for index in &mut extension {
        *index = positions[*index];
    }
    Ok(extension)
}

#[implements("FR-894-AC-2", "FR-894-AC-4", "FR-895-AC-71")]
#[implements("FR-990-AC-21", "FSpec-FR-059-AC-16")]
pub(super) fn assess(
    protocol: &CheckedProtocol,
    document: &RecordingDocument,
    keys: &BTreeMap<usize, EffectKey>,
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
            members.insert(position, &keys[&position]);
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

#[cfg(test)]
mod tests {
    use super::super::{
        decisive_obligation_before_publication, lifecycle, walk_tests::protocol,
        RecordingAssessment, RecordingClosure, RecordingGlobalResult,
    };
    use super::*;
    use crate::protocol_analysis::obligation_order::NodeSubject;
    use filament_exact::{NodeKey, PathSegment};
    use fsl_foundation::WorkflowInstanceKey;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-895-AC-61", "FR-895-AC-71", "FR-990-AC-21")]
    fn duplicate_effect_decisive_owner_remaps_every_reference_or_refuses() {
        let instance = WorkflowInstanceKey::try_new("test".into(), vec![1]).unwrap();
        let anchor = NodeKey::new("fixture", vec![PathSegment::Text("Paid".into())], 0).unwrap();
        let row = RecordingObligation {
            publication_key: PublicationKey::new(
                Subject::DuplicateEffect(NodeSubject {
                    anchor: anchor.clone(),
                    member: None,
                }),
                Occurrence::DuplicateEffect {
                    first: 2,
                    rank: 0,
                    duplicate: 0,
                },
            ),
            obligation: RecordingObligationId {
                kind: "duplicate-effect".into(),
                node: Some("P::Paid".into()),
                instance: Some(instance.clone()),
                role_instance: None,
            },
            verdict: RecordingVerdict::Violated,
            cause: Some(RecordingCause::Duplicated),
            witness: vec![2, 0],
            attempt_outcomes: None,
            violations: vec![],
            awaiting: vec![],
        };
        let obligations = vec![row];
        let decisive_obligation = decisive_obligation_before_publication(&obligations);
        let mut assessment = RecordingAssessment {
            trace_position: decisive_obligation.and_then(|i| obligations[i].deciding_position()),
            decisive_obligation,
            obligations,
            closure: RecordingClosure {
                state: "open".into(),
                premises: vec![],
                producer: "recording",
            },
            facts: vec![RecordingFact::DuplicateBusinessEffect {
                registration: None,
                occurrence: RecordingEffectOccurrence {
                    instance,
                    node: "P::Paid".into(),
                    path: json!([]),
                    ordinal: 0,
                },
                business_effect_keys: vec![json!("z"), json!("a")],
                observations: vec![2, 0],
                value: "duplicate".into(),
            }],
            global: RecordingGlobalResult {
                label: "refuted".into(),
                basis: "decisive-counterexample".into(),
                complete: false,
                cause: None,
            },
            closure_scope_complete: false,
            decisive_finish_absence: false,
            native: None,
            safe_output: None,
            checked_counterexample: std::sync::OnceLock::new(),
        };
        assert_eq!(assessment.trace_position, Some(0));
        let mut missing = assessment.clone();
        missing.obligations.clear();
        let refusal =
            lifecycle::remap_assessment_to_original(&mut missing, &[1, 3], &mut |_, _| Ok(()))
                .unwrap_err();
        assert_eq!(refusal.cause(), "recording-original-indices");

        lifecycle::remap_assessment_to_original(&mut assessment, &[1, 3, 6], &mut |_, _| Ok(()))
            .unwrap();
        assert_eq!(assessment.trace_position, Some(1));
        let row = assessment.decisive_obligation().unwrap();
        assert_eq!(row.witness, [6, 1]);
        assert_eq!(
            row.publication_key.occurrence,
            Occurrence::DuplicateEffect {
                first: 6,
                rank: 0,
                duplicate: 1
            }
        );
        assert!(
            matches!(&assessment.facts[0],RecordingFact::DuplicateBusinessEffect{observations,..} if observations == &[6,1])
        );
        assert_eq!(
            lifecycle::deciding_key_legacy(&assessment, &protocol(vec![])),
            Some(&anchor)
        );
    }
}
