// SPDX-License-Identifier: AGPL-3.0-or-later
//! Standard metadata admission and qualification-only coverage assessments.

use std::collections::{BTreeMap, BTreeSet};

use filament_semantic_value::catalog::Category;
use filament_specification::{
    CapabilityClass, ConformancePolicyBinding, CorpusConsumerType, CorpusSubject,
    InventoryCapability, PolicyPreflightError, PreflightedPolicyBinding, UnsupportedVectorPolicy,
};
use serde::Serialize;
use serde_json::Value;
use ix_trace_rs::implements;

use super::{ConsumerType, Corpus, Subject, Vector};
use crate::error::{Error, QualificationCause, Result};

pub(crate) type Metadata<'a> = (
    &'a [InventoryCapability<'a>],
    &'a [ConformancePolicyBinding<'a>],
);

pub(super) type Observation = (Option<bool>, Option<Category>, Vec<Option<Category>>);

#[implements("FR-350-AC-30", "FR-350-AC-31")]
pub(super) fn native_observation(value: &crate::qualify::NativeOutcomeAssessment) -> Observation {
    let whole = if matches!(&value.0, Ok(Ok(_))) {
        value.1.and_then(|root| {
            value
                .2
                .iter()
                .try_fold(root == Category::Unsupported, |whole, item| {
                    let item = (*item)?;
                    Some(whole && item == Category::Unsupported)
                })
        })
    } else {
        None
    };
    (whole, value.1, value.2.clone())
}

#[implements("FR-352-AC-7", "FR-353-AC-9")]
pub(super) fn published() -> Metadata<'static> {
    (
        filament_specification::V1_CAPABILITIES,
        filament_specification::V1_CONFORMANCE_POLICY_BINDINGS,
    )
}

#[derive(Debug, Serialize)]
pub(super) struct InventoryGap {
    capability_id: String,
    reason: &'static str,
    instance_path: String,
}

#[derive(Debug, Serialize)]
pub(super) struct FullInventory {
    status: &'static str,
    gaps: Vec<InventoryGap>,
}

impl FullInventory {
    #[implements("FR-352-AC-7", "FR-351-AC-6")]
    pub(super) fn assess(value: &Value, inventory: &[InventoryCapability<'_>]) -> Self {
        let primary = value.pointer("/coverage/primary").and_then(Value::as_array);
        let mut gaps = inventory
            .iter()
            .filter(|capability| {
                !primary.is_some_and(|rows| {
                    rows.iter().any(|row| row["capability_id"] == capability.id)
                })
            })
            .map(|capability| InventoryGap {
                capability_id: capability.id.to_owned(),
                reason: "missing-primary",
                instance_path: "/coverage/primary".to_owned(),
            })
            .collect::<Vec<_>>();
        gaps.sort_by(|left, right| left.capability_id.cmp(&right.capability_id));
        Self {
            status: if gaps.is_empty() {
                "metadata-complete"
            } else {
                "incomplete"
            },
            gaps,
        }
    }

    #[implements("FR-352-AC-7", "FR-353-AC-8")]
    pub(super) fn invalid_applicability(
        &mut self,
        value: &Value,
        pointer: &str,
        inventory: &[InventoryCapability<'_>],
    ) {
        let Some(rest) = pointer.strip_prefix("/coverage/primary/") else {
            return;
        };
        let Some((index, member)) = rest.split_once('/') else {
            return;
        };
        if member != "applicability" && !member.starts_with("applicability/") {
            return;
        }
        let Some(id) = index
            .parse::<usize>()
            .ok()
            .and_then(|index| value.pointer("/coverage/primary")?.as_array()?.get(index))
            .and_then(|row| row.get("capability_id"))
            .and_then(Value::as_str)
        else {
            return;
        };
        if !inventory.iter().any(|capability| capability.id == id) {
            return;
        }
        self.gaps.push(InventoryGap {
            capability_id: id.to_owned(),
            reason: "invalid-applicability",
            instance_path: pointer.to_owned(),
        });
        self.gaps.sort_by(|left, right| {
            (&left.capability_id, left.reason, &left.instance_path).cmp(&(
                &right.capability_id,
                right.reason,
                &right.instance_path,
            ))
        });
        self.gaps.dedup_by(|left, right| {
            left.capability_id == right.capability_id
                && left.reason == right.reason
                && left.instance_path == right.instance_path
        });
        self.status = "incomplete";
    }

    #[implements("FR-352-AC-7", "FR-353-AC-7")]
    pub(super) fn complete(&self) -> bool {
        self.gaps.is_empty()
    }

    #[implements("FR-352-AC-7", "FR-353-AC-8")]
    pub(super) fn has_invalid_applicability(&self) -> bool {
        self.gaps
            .iter()
            .any(|gap| gap.reason == "invalid-applicability")
    }

    #[implements("FR-353-AC-7")]
    pub(super) fn failures(&self) -> impl Iterator<Item = String> + '_ {
        self.gaps
            .iter()
            .map(|gap| format!("inventory/{}/{}", gap.capability_id, gap.reason))
    }
}

#[derive(Debug, Serialize)]
pub(super) struct RequiredGap {
    pub(super) capability_id: String,
    pub(super) vector_id: String,
    kind: &'static str,
    basis: &'static str,
    item_index: Option<usize>,
    ticket: Option<String>,
}

#[derive(Debug, Serialize)]
pub(super) struct Assessment {
    pub(super) full_inventory: FullInventory,
    pub(super) required_gaps: Vec<RequiredGap>,
}

impl Assessment {
    #[implements("FR-352-AC-8", "FR-353-AC-8")]
    pub(super) fn refusal(&self, cause: QualificationCause, locus: String) -> Error {
        Error::QualificationAssessedRefusal {
            cause,
            locus,
            assessment: serde_json::to_value(self).expect("assessment holds JSON scalars"),
        }
    }

    #[implements("FR-351-AC-5", "FR-352-AC-8")]
    pub(super) fn record(
        &mut self,
        vector: &Vector,
        basis: &'static str,
        observation: &Observation,
        permission: Option<UnsupportedVectorPolicy<'_>>,
    ) {
        let ticket = permission.map(|policy| match policy {
            UnsupportedVectorPolicy::RequiredException { ticket }
            | UnsupportedVectorPolicy::IntentionalNegative { ticket, .. } => {
                ticket.as_str().to_owned()
            }
        });
        let mut push = |kind, item_index| {
            self.required_gaps.push(RequiredGap {
                capability_id: vector.capability_id.clone(),
                vector_id: vector.id.clone(),
                kind,
                basis,
                item_index,
                ticket: ticket.clone(),
            })
        };
        if observation.1 == Some(Category::Unsupported)
            && !matches!(
                permission,
                Some(UnsupportedVectorPolicy::IntentionalNegative { .. })
            )
        {
            push("unserved-root", None);
        }
        if observation.0.is_none() && observation.1.is_none() {
            push("unclassified-outcome", None);
        }
        for (index, category) in observation.2.iter().enumerate() {
            match category {
                Some(Category::Unsupported) => push("unserved-item", Some(index)),
                None => push("unclassified-outcome", Some(index)),
                _ => {}
            }
        }
        if observation.0.is_none()
            && observation.1.is_some()
            && observation.2.iter().all(Option::is_some)
        {
            push("unclassified-outcome", None);
        }
    }

    #[implements("FR-351-AC-5")]
    pub(super) fn adverse_only(
        &mut self,
        vector: &Vector,
        permission: UnsupportedVectorPolicy<'_>,
    ) {
        let ticket = match permission {
            UnsupportedVectorPolicy::RequiredException { ticket }
            | UnsupportedVectorPolicy::IntentionalNegative { ticket, .. } => {
                ticket.as_str().to_owned()
            }
        };
        self.required_gaps.push(RequiredGap {
            capability_id: vector.capability_id.clone(),
            vector_id: vector.id.clone(),
            kind: "adverse-only",
            basis: "actual",
            item_index: None,
            ticket: Some(ticket),
        });
    }

    #[implements("FR-352-AC-9")]
    pub(super) fn sort(&mut self) {
        self.required_gaps.sort_by(|left, right| {
            (
                &left.capability_id,
                &left.vector_id,
                left.basis,
                left.item_index,
                left.kind,
            )
                .cmp(&(
                    &right.capability_id,
                    &right.vector_id,
                    right.basis,
                    right.item_index,
                    right.kind,
                ))
        });
    }
}

#[implements("FR-350-AC-29")]
pub(super) fn subject(subject: &Subject) -> CorpusSubject<'_> {
    CorpusSubject {
        consumer_type: match subject.consumer_type {
            ConsumerType::Language => CorpusConsumerType::Language,
            ConsumerType::Runtime => CorpusConsumerType::Runtime,
            ConsumerType::Tool => CorpusConsumerType::Tool,
            ConsumerType::Monitor => CorpusConsumerType::Monitor,
            ConsumerType::AnalyzerBackend => CorpusConsumerType::AnalyzerBackend,
            ConsumerType::ConsumingSystem => CorpusConsumerType::ConsumingSystem,
        },
        operation: subject.operation.as_str(),
    }
}

#[implements("FR-350-AC-29", "FR-353-AC-8")]
pub(super) fn preflight<'a>(
    corpus: &Corpus,
    corpus_file: &str,
    scope: &[String],
    metadata: Metadata<'a>,
    assessment: &mut Assessment,
    mut classify: impl FnMut(&Vector) -> std::result::Result<Observation, QualificationCause>,
) -> Result<BTreeMap<String, PreflightedPolicyBinding<'a>>> {
    let mut admitted = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for binding in metadata
        .1
        .iter()
        .filter(|binding| binding.corpus == corpus_file)
    {
        let locus = format!("{}#{}", binding.corpus, binding.vector_id);
        let vector = corpus
            .vectors
            .iter()
            .find(|vector| vector.id == binding.vector_id);
        let capability = metadata
            .0
            .iter()
            .find(|row| row.id == binding.capability_id);
        if vector.is_none()
            || capability.is_none()
            || !seen.insert(binding.vector_id)
            || vector.is_some_and(|vector| {
                vector.capability_id != binding.capability_id
                    || subject(&vector.subject) != binding.subject
            })
            || matches!(
                (capability.map(|row| row.class), binding.policy),
                (
                    Some(CapabilityClass::Integrity),
                    UnsupportedVectorPolicy::RequiredException { .. }
                )
            )
        {
            return Err(assessment.refusal(QualificationCause::InvalidPolicyBinding, locus));
        }
        let vector = vector.expect("binding references were checked");
        if !scope.contains(&vector.capability_id)
            || !super::is_fsl_subject(&vector.subject)
            || !vector
                .applicability
                .consumer_types
                .contains(&vector.subject.consumer_type)
        {
            continue;
        }
        if matches!(
            binding.policy,
            UnsupportedVectorPolicy::IntentionalNegative { .. }
        ) && !std::ptr::eq(
            metadata.1,
            filament_specification::V1_CONFORMANCE_POLICY_BINDINGS,
        ) {
            return Err(Error::QualificationRefusal(format!(
                "{locus}: raw intentional-negative metadata requires authoritative standard criterion validation"
            )));
        }
        let observation =
            classify(vector).map_err(|cause| assessment.refusal(cause, locus.clone()))?;
        if capability.is_some_and(|row| row.class == CapabilityClass::Required) {
            assessment.record(vector, "expected", &observation, Some(binding.policy));
            assessment.sort();
        }
        let staged = binding.preflight(|_| observation.0).map_err(|error| {
            assessment.refusal(
                match error {
                    PolicyPreflightError::NotUnsupported => {
                        QualificationCause::NonUnsupportedPolicyTarget
                    }
                    PolicyPreflightError::Unclassified => {
                        QualificationCause::UnclassifiedExpectedOutcome
                    }
                },
                locus,
            )
        })?;
        admitted.insert(vector.id.clone(), staged);
    }
    assessment.required_gaps.clear();
    Ok(admitted)
}
