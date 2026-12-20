// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-claim validation for the FR-410 statistical result bound.

use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use super::{Decision, UndecidedCause, VerdictBound};
use fsl_replay_base::model_check::bound::ProbabilisticBound;
use fsl_replay_base::shared_wire::LocatedReason;

/// Why a statistical result's claim bound could not be trusted.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum StatisticalBoundReadError {
    /// The kernel stopped reading the checked claim's bound under the
    /// caller's bounds.
    #[error("reading the statistical result bound stopped: {0:?}")]
    Stopped(filament_exact::Stop),
    /// The result has no `bound` member.
    #[error("the statistical result has no bound")]
    Missing,
    /// The `bound` member does not have the FR-413 shape or valid rational
    /// values.
    #[error("the statistical result bound is malformed")]
    Malformed,
    /// The well-formed bound differs from the checked claim.
    #[error("the statistical result bound differs from the checked claim")]
    Mismatch,
}

/// The typed decision and checked claim bound read from one FR-410 verdict.
#[derive(Debug, Eq, PartialEq)]
pub struct StatisticalVerdictRead {
    decision: Decision,
    bound: ProbabilisticBound,
}

impl StatisticalVerdictRead {
    /// The measured decision, including the undecided cause when present.
    pub const fn decision(&self) -> Decision {
        self.decision
    }

    /// The typed bound carried by the verdict and matched to the checked claim.
    pub const fn bound(&self) -> &ProbabilisticBound {
        &self.bound
    }
}

/// Why the published FR-410 schema could not be loaded.
#[derive(Debug, thiserror::Error)]
pub enum SchemaDefinitionError {
    /// The pinned backend-provider schema is not published.
    #[error("the pinned backend-provider schema is not published")]
    BackendProviderUnpublished,
    /// The backend-provider schema is not JSON.
    #[error("the published schema is invalid JSON: {0}")]
    BackendProviderJson(serde_json::Error),
    /// The backend-provider schema has no `StatisticalVerdict` definition.
    #[error("the published schema has no StatisticalVerdict definition")]
    NoVerdictDefinition,
    /// The pinned checked-package schema is not published.
    #[error("the pinned checked-package schema is not published")]
    CheckedPackageUnpublished,
    /// The checked-package schema is not JSON.
    #[error("the published checked-package schema is invalid JSON: {0}")]
    CheckedPackageJson(serde_json::Error),
    /// The `StatisticalVerdict` schema does not compile.
    #[error("the StatisticalVerdict schema cannot compile: {reason}")]
    Compile {
        /// The compiler's reason.
        reason: String,
    },
}

/// Why one FR-410 statistical verdict could not be read against its claim.
#[derive(Debug, thiserror::Error)]
pub enum StatisticalVerdictReadError {
    /// Its bound is absent, malformed or differs from the checked claim.
    #[error(transparent)]
    Bound(#[from] StatisticalBoundReadError),
    /// The verdict violates the pinned FSpec FR-410 schema.
    #[error("FR-410 schema violation at {0}")]
    Schema(LocatedReason),
    /// The published FR-410 schema is unavailable or cannot be compiled.
    #[error("the published FR-410 schema could not be loaded: {0}")]
    SchemaDefinition(SchemaDefinitionError),
}

impl StatisticalVerdictReadError {
    /// The JSON pointer of the rejected wire member, or the empty pointer
    /// when the pinned schema itself could not be loaded.
    pub fn wire_path(&self) -> &str {
        match self {
            Self::Bound(_) => "/bound",
            Self::Schema(located) => &located.at,
            Self::SchemaDefinition(_) => "",
        }
    }
}

/// Strict-read a wire FR-410 verdict against the bound of its checked claim.
///
/// This API decodes only the measured decision and typed claim bound. Callers
/// retain the complete verdict JSON in their `OutcomeDocumentRead` payload.
///
/// # Errors
/// Returns a typed bound refusal, a schema violation, or a schema load error.
#[implements("FR-192-AC-9")]
#[implements("FSpec-FR-410-AC-12")]
pub fn read_statistical_verdict(
    value: &Value,
    checked_claim: &VerdictBound,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<StatisticalVerdictRead, StatisticalVerdictReadError> {
    verify_statistical_result_bound(value, checked_claim, bounds, storage)
        .map_err(StatisticalVerdictReadError::Bound)?;

    let schema = statistical_verdict_schema()?;
    if let Err(errors) = schema.validate(value) {
        let error = errors
            .into_iter()
            .next()
            .expect("a failed schema validation has at least one error");
        return Err(StatisticalVerdictReadError::Schema(LocatedReason::new(
            error.instance_path.to_string(),
            error.to_string(),
        )));
    }

    let decision = read_decision(value).ok_or_else(|| {
        StatisticalVerdictReadError::Schema(LocatedReason::new(
            "/decision".to_owned(),
            "the FR-410 decision has no recognized measured spelling".to_owned(),
        ))
    })?;
    let bound = value
        .as_object()
        .and_then(|object| object.get("bound"))
        .ok_or(StatisticalBoundReadError::Missing)
        .map_err(StatisticalVerdictReadError::Bound)?;
    let bound = ProbabilisticBound::read(bound)
        .map_err(|_| StatisticalBoundReadError::Malformed)
        .map_err(StatisticalVerdictReadError::Bound)?;
    Ok(StatisticalVerdictRead { decision, bound })
}

/// The FR-410 `decision` member; an undecided one carries its `cause`.
#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "lowercase")]
enum DecisionWire {
    Accepted,
    Rejected,
    Undecided { cause: UndecidedCause },
}

#[implements("FR-192-AC-9")]
fn read_decision(value: &Value) -> Option<Decision> {
    let decision = DecisionWire::deserialize(value.as_object()?.get("decision")?).ok()?;
    Some(match decision {
        DecisionWire::Accepted => Decision::Accepted,
        DecisionWire::Rejected => Decision::Rejected,
        DecisionWire::Undecided { cause } => Decision::Undecided(cause),
    })
}

#[implements("FR-192-AC-9")]
#[implements("FSpec-FR-410-AC-12")]
fn statistical_verdict_schema() -> Result<jsonschema::JSONSchema, StatisticalVerdictReadError> {
    compile_statistical_verdict_schema().map_err(StatisticalVerdictReadError::SchemaDefinition)
}

/// The published `StatisticalVerdict` schema, compiled for one read: the
/// reader keeps no process-wide cache (FR-284-AC-4).
fn compile_statistical_verdict_schema() -> Result<jsonschema::JSONSchema, SchemaDefinitionError> {
    let bytes = filament_specification::published_file("proposals/backend-provider-v1/schema.json")
        .ok_or(SchemaDefinitionError::BackendProviderUnpublished)?;
    let published: Value =
        serde_json::from_slice(bytes).map_err(SchemaDefinitionError::BackendProviderJson)?;
    if published
        .get("$defs")
        .and_then(|definitions| definitions.get("StatisticalVerdict"))
        .is_none()
    {
        return Err(SchemaDefinitionError::NoVerdictDefinition);
    }
    let checked_package_bytes =
        filament_specification::published_file("proposals/checked-package-v2/schema.json")
            .ok_or(SchemaDefinitionError::CheckedPackageUnpublished)?;
    let checked_package: Value = serde_json::from_slice(checked_package_bytes)
        .map_err(SchemaDefinitionError::CheckedPackageJson)?;
    let mut options = jsonschema::JSONSchema::options();
    options
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:backend-provider:v1".to_owned(), published)
        .with_document(
            "urn:filament:checked-package:v2".to_owned(),
            checked_package,
        );
    options
        .compile(&json!({
            "$ref": "urn:filament:backend-provider:v1#/$defs/StatisticalVerdict"
        }))
        .map_err(|error| SchemaDefinitionError::Compile {
            reason: error.to_string(),
        })
}

/// Verify a serialized FR-410 statistical result's `bound` against the
/// bound of the checked claim that requested it.
///
/// This is deliberately a validation step at the result-reading boundary:
/// a well-formed bound is still refused when it names another claim. The
/// input is the verdict object (the value containing `decision`, `bound`,
/// `basis`, and the remaining FR-410 members).
pub fn verify_statistical_result_bound(
    result: &Value,
    checked_claim: &VerdictBound,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), StatisticalBoundReadError> {
    let bound = result
        .as_object()
        .ok_or(StatisticalBoundReadError::Malformed)?
        .get("bound")
        .ok_or(StatisticalBoundReadError::Missing)?;
    // A `level` on the wrong form is a shape fault, not another claim.
    if bound.get("level").is_some() != checked_claim.level.is_some() {
        return Err(StatisticalBoundReadError::Malformed);
    }
    let written =
        ProbabilisticBound::read(bound).map_err(|_| StatisticalBoundReadError::Malformed)?;
    let checked = ProbabilisticBound::of_verdict(checked_claim, bounds, storage)
        .map_err(StatisticalBoundReadError::Stopped)?;
    if written != checked {
        return Err(StatisticalBoundReadError::Mismatch);
    }
    Ok(())
}

#[cfg(test)]
mod located_reason_tests {
    use super::StatisticalVerdictReadError;
    use fsl_replay_base::shared_wire::LocatedReason;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-3306", "FR-1067-AC-6")]
    fn a_statistical_schema_violation_renders_pointer_then_message_and_names_its_wire_path() {
        let error =
            StatisticalVerdictReadError::Schema(LocatedReason::new("/decision", "no spelling"));
        assert_eq!(
            error.to_string(),
            "FR-410 schema violation at /decision: no spelling"
        );
        assert_eq!(error.wire_path(), "/decision");
    }
}
