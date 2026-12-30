// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-190, FSL FR-752: the one declared type of the
//! `native-model-based-test-result/1` document (ADR-037).
//!
//! The record is FR-190 "Result record": the writer builds these types and
//! the strict reader decodes the same types. A member present in every
//! record is required, a member defined only for some records is omitted
//! elsewhere and never `null`, and a nullable member is required and may be
//! `null`. A state-model trace counterexample is FR-364's form, and an
//! operation contract clause's is FR-485's document.

use std::collections::BTreeMap;

use fsl_eval::simulation::model::{
    ModelBasedCoverage, ModelBasedPartitionCoverage, ModelBasedTestDiscardCount,
    ModelBasedTestDiscardReason, ModelBasedTestEvidence, ModelBoundaryKind,
    ModelOperationCoverageEntry,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
pub use fsl_foundation::node_wire::WireNodeId;
use fsl_foundation::node_wire::{node_key_from_json, node_key_to_json};
use fsl_foundation::serde_object::{omitted_not_null, required_nullable as nullable};
use fsl_foundation::wire_format::WireFormat;
use fsl_replay::contract_check::{ContractCounterexampleDocument, DocumentLocus};
use fsl_replay::spine::{
    read_route_result, FormatMarker, Label, Labelled, NativeRunLimits, NativeRunReadError,
    RouteResult,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

/// The marker of [`WireFormat::ModelBasedTestResult`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModelBasedTestMarker;

impl FormatMarker for ModelBasedTestMarker {
    const FORMAT: WireFormat = WireFormat::ModelBasedTestResult;
}

/// The `native-model-based-test-result/1` document.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBasedTestDocument {
    /// The document's catalog label.
    pub format: Label<ModelBasedTestMarker>,
    /// The result record of the selected clause.
    pub model_based_test: ModelBasedTestResultRecord,
}

/// Whether the command independently checked optional evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CheckingStatus {
    /// This model-test route does not expose an independent evidence checker.
    NotChecked,
}

/// A bounded result-document projection failure. Kernel Stops stay typed
/// across the wire boundary; JSON encoding failures remain distinct.
#[derive(Debug, thiserror::Error)]
pub enum BoundedModelResultWriteError {
    /// A node-key projection stopped under the supplied execution context.
    #[error("bounded result projection stopped")]
    Stopped(filament_exact::Stop),
    /// The request's projected-node ceiling was reached.
    #[error("projected-node output limit reached")]
    ProjectedNodes(OutputAdmissionFailure),
    /// A plain JSON member could not be encoded.
    #[error("result member could not be encoded: {0}")]
    Json(#[from] serde_json::Error),
}

impl ModelBasedTestDocument {
    /// Build the result JSON while projecting every structural node key under
    /// the caller's bounds and storage owner.
    #[implements(
        "FR-752-AC-21",
        "FSpec-FR-190-AC-24",
        "FSpec-FR-190-AC-36",
        "FR-1074-AC-6"
    )]
    pub fn to_json_bounded(
        &self,
        bounds: &filament_exact::Bounds,
        output: &mut OutputAdmission,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, BoundedModelResultWriteError> {
        let mut root = serde_json::Map::new();
        root.insert("format".to_owned(), json(&self.format)?);
        root.insert(
            "model_based_test".to_owned(),
            self.model_based_test
                .to_json_bounded(bounds, output, storage)?,
        );
        Ok(serde_json::Value::Object(root))
    }
}

impl ModelBasedTestResultRecord {
    /// Project a model based test step using the enclosing result's owner.
    pub(crate) fn to_json_bounded(
        &self,
        bounds: &filament_exact::Bounds,
        output: &mut OutputAdmission,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, BoundedModelResultWriteError> {
        let record = self;
        let mut body = serde_json::Map::new();
        body.insert(
            "package".to_owned(),
            serde_json::Value::String(record.package.clone()),
        );
        body.insert(
            "clause".to_owned(),
            project_node(&record.clause, bounds, output, storage)?,
        );
        body.insert("profile".to_owned(), json(&record.profile)?);
        body.insert("result".to_owned(), json(&record.result)?);
        if let Some(checking) = record.checking {
            body.insert("checking".to_owned(), json(&checking)?);
        }
        if let Some(cause) = &record.cause {
            body.insert(
                "cause".to_owned(),
                cause_json(cause, bounds, output, storage)?,
            );
        }
        if let Some(diagnostic) = &record.diagnostic {
            body.insert("diagnostic".to_owned(), json(diagnostic)?);
        }
        if let Some(counterexample) = &record.counterexample {
            body.insert(
                "counterexample".to_owned(),
                counterexample_json(counterexample, bounds, output, storage)?,
            );
        }
        if let Some(retained) = &record.retained {
            body.insert("retained".to_owned(), json(retained)?);
        }
        body.insert("cases".to_owned(), json(&record.cases)?);
        body.insert("checks".to_owned(), json(&record.checks)?);
        body.insert("limits".to_owned(), json(&record.limits)?);
        body.insert(
            "provenance".to_owned(),
            provenance_json(&record.provenance, bounds, output, storage)?,
        );
        body.insert(
            "partitions".to_owned(),
            serde_json::Value::Array(
                record
                    .partitions
                    .iter()
                    .map(|partition| partition_json(partition, bounds, output, storage))
                    .collect::<Result<_, _>>()?,
            ),
        );
        body.insert(
            "partition_coverage".to_owned(),
            json(&record.partition_coverage)?,
        );
        if let Some(operations) = &record.operations {
            body.insert("operations".to_owned(), json(operations)?);
        }
        if let Some(coverage) = &record.coverage {
            body.insert("coverage".to_owned(), json(coverage)?);
        }
        if let Some(guided) = &record.guided {
            body.insert("guided".to_owned(), json(guided)?);
        }
        Ok(serde_json::Value::Object(body))
    }
}

fn json<T: Serialize>(value: &T) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    serde_json::to_value(value).map_err(BoundedModelResultWriteError::Json)
}

fn project_node(
    node: &WireNodeId,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    project_node_key(&node.0, bounds, output, storage)
}

fn project_node_key(
    node: &filament_exact::NodeKey,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    output
        .admit_projected_nodes(1)
        .map_err(BoundedModelResultWriteError::ProjectedNodes)?;
    node_key_to_json(node, bounds, storage).map_err(BoundedModelResultWriteError::Stopped)
}

fn cause_json(
    cause: &Cause,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    match cause {
        Cause::UndefinedEvaluation { at, cause, detail } => {
            let mut written = serde_json::json!({
                "type": "undefined-evaluation",
                "where": { "locus": locus_json(&at.locus, bounds, output, storage)? },
                "cause": cause,
            });
            if let Some(detail) = detail {
                written["detail"] = json(detail)?;
            }
            Ok(written)
        }
        _ => json(cause),
    }
}

fn locus_json(
    locus: &DocumentLocus,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    Ok(serde_json::json!({
        "node": project_node_key(&locus.node.0, bounds, output, storage)?,
        "occurrence": json(&locus.occurrence)?,
    }))
}

fn counterexample_json(
    counterexample: &Counterexample,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    match counterexample {
        Counterexample::Assignments(assignments) => {
            let values = assignments
                .values
                .iter()
                .map(|assigned| {
                    Ok(serde_json::json!({
                        "parameter": project_node(&assigned.parameter, bounds, output, storage)?,
                        "value": assigned.value,
                    }))
                })
                .collect::<Result<Vec<_>, BoundedModelResultWriteError>>()?;
            Ok(serde_json::json!({ "type": assignments.kind, "values": values }))
        }
        Counterexample::Trace(trace) => Ok(trace.0.clone()),
        Counterexample::Contract(document) => {
            contract_counterexample_json(document, bounds, output, storage)
        }
    }
}

fn contract_counterexample_json(
    document: &ContractCounterexampleDocument,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    let executions = document
        .executions
        .iter()
        .map(|execution| {
            let mut value = serde_json::Map::new();
            value.insert(
                "operation".to_owned(),
                match &execution.operation {
                    Some(node) => project_node_key(&node.0, bounds, output, storage)?,
                    None => serde_json::Value::Null,
                },
            );
            value.insert(
                "context_object".to_owned(),
                json(&execution.context_object)?,
            );
            value.insert("pre_state".to_owned(), json(&execution.pre_state)?);
            value.insert("arguments".to_owned(), json(&execution.arguments)?);
            value.insert("result".to_owned(), json(&execution.result)?);
            value.insert("post_state".to_owned(), json(&execution.post_state)?);
            if let Some(concrete) = &execution.concrete {
                value.insert("concrete".to_owned(), json(concrete)?);
            }
            if let Some(arguments) = &execution.abstract_arguments {
                value.insert("abstract_arguments".to_owned(), json(arguments)?);
            }
            Ok(serde_json::Value::Object(value))
        })
        .collect::<Result<Vec<_>, BoundedModelResultWriteError>>()?;
    Ok(serde_json::json!({
        "type": document.kind,
        "obligation": document.obligation,
        "violated": locus_json(&document.violated, bounds, output, storage)?,
        "bound": document.bound,
        "executions": executions,
    }))
}

fn provenance_json(
    provenance: &Provenance,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    let roots = provenance
        .size_bounded
        .iter()
        .map(|entry| {
            Ok(serde_json::json!({
                "root": root_json(&entry.root, bounds, output, storage)?,
                "measures": entry.measures,
                "values": entry.values,
            }))
        })
        .collect::<Result<Vec<_>, BoundedModelResultWriteError>>()?;
    let mut value = serde_json::Map::new();
    value.insert("seed".to_owned(), json(&provenance.seed)?);
    value.insert(
        "max_value_bits".to_owned(),
        json(&provenance.max_value_bits)?,
    );
    value.insert("size_bounded".to_owned(), serde_json::Value::Array(roots));
    if let Some(cuts) = &provenance.value_bound_cuts {
        value.insert("value_bound_cuts".to_owned(), json(cuts)?);
    }
    Ok(serde_json::Value::Object(value))
}

fn root_json(
    root: &Root,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    Ok(serde_json::json!({
        "node": project_node(&root.node, bounds, output, storage)?,
        "path": root.path,
    }))
}

fn partition_json(
    partition: &Partition,
    bounds: &filament_exact::Bounds,
    output: &mut OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedModelResultWriteError> {
    let mut value = match partition {
        Partition::Covered {
            root,
            kind,
            value,
            first_case,
        } => serde_json::json!({
            "status": "covered", "root": root_json(root, bounds, output, storage)?,
            "kind": kind, "value": value, "first_case": first_case,
        }),
        Partition::Refused {
            root,
            kind,
            value,
            first_case,
        } => serde_json::json!({
            "status": "refused", "root": root_json(root, bounds, output, storage)?,
            "kind": kind, "value": value, "first_case": first_case,
        }),
        Partition::Uncovered {
            root,
            kind,
            value,
            reason,
            bounds: limits,
            stopped_by,
        } => {
            serde_json::json!({
                "status": "uncovered", "root": root_json(root, bounds, output, storage)?,
                "kind": kind, "value": value, "reason": reason,
                "bounds": limits, "stopped_by": stopped_by,
            })
        }
    };
    if let Some(object) = value.as_object_mut() {
        object.retain(|_, member| !member.is_null());
    }
    Ok(value)
}

impl Labelled for ModelBasedTestDocument {
    const FORMAT: WireFormat = WireFormat::ModelBasedTestResult;
}

/// A canonical unsigned decimal string: no sign, no leading zero.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct UnsignedDecimal(String);

impl UnsignedDecimal {
    /// The decimal spelling of `value`.
    pub fn of(value: u64) -> Self {
        Self(value.to_string())
    }

    /// The spelled number.
    pub fn get(&self) -> u64 {
        self.0.parse().unwrap_or(u64::MAX)
    }
}

/// The refusal of a spelled number that is not a canonical unsigned decimal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("`{0}` is not a canonical unsigned decimal string")]
pub struct NotCanonicalUnsignedDecimal(pub String);

impl TryFrom<String> for UnsignedDecimal {
    type Error = NotCanonicalUnsignedDecimal;

    fn try_from(text: String) -> Result<Self, NotCanonicalUnsignedDecimal> {
        let canonical = !text.is_empty()
            && text.bytes().all(|byte| byte.is_ascii_digit())
            && (text.len() == 1 || !text.starts_with('0'))
            && text.parse::<u64>().is_ok();
        if canonical {
            Ok(Self(text))
        } else {
            Err(NotCanonicalUnsignedDecimal(text))
        }
    }
}

impl From<UnsignedDecimal> for String {
    fn from(value: UnsignedDecimal) -> Self {
        value.0
    }
}

/// An FR-331 `Count`: an integer from 0 to 2^53 - 1.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "u64", into = "u64")]
pub struct Count(u64);

/// The refusal of a count above 2^53 - 1.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("a count is at most 2^53 - 1")]
pub struct CountAboveMaximum;

impl TryFrom<u64> for Count {
    type Error = CountAboveMaximum;

    fn try_from(value: u64) -> Result<Self, CountAboveMaximum> {
        if value <= fsl_eval::simulation::model::MAX_CASES_COUNT {
            Ok(Self(value))
        } else {
            Err(CountAboveMaximum)
        }
    }
}

impl From<Count> for u64 {
    fn from(value: Count) -> Self {
        value.0
    }
}

impl Count {
    /// The count's value.
    pub fn get(self) -> u64 {
        self.0
    }
}

/// The generator profile's FR-322 `DefinitionRef`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    /// Publishing authority.
    pub authority: String,
    /// Definition identity.
    pub identity: String,
}

/// A cause: an FR-331 cause object discriminated by `type`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Cause {
    /// No generated case reached an evaluated check point.
    NoEvaluatedCase,
    /// A limit stopped the run.
    LimitReached {
        /// The limit's name.
        limit: String,
        /// The configured limit.
        value: u64,
        /// The setting that raises the limit.
        setting: String,
    },
    /// The generator or shrinker disagreed with native admission or replay.
    ToolFailure {
        /// The failed consistency check.
        defect: Defect,
    },
    /// The retained case of a value clause has no value.
    UndefinedEvaluation {
        /// Where it has none.
        #[serde(rename = "where")]
        at: UndefinedWhere,
        /// The catalogued reason.
        cause: String,
        /// The required scalar index for a malformed number.
        #[serde(
            default,
            deserialize_with = "fsl_foundation::serde_object::present",
            skip_serializing_if = "Option::is_none"
        )]
        detail: Option<fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail>,
    },
}

/// The `where` of a value clause's `undefined-evaluation` cause. The state
/// model form (`position`, `state_key`, `locus`) is not written here, and the
/// reader refuses that disposition over a state model (QSL-3670).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UndefinedWhere {
    /// The innermost undefined expression.
    #[serde(deserialize_with = "document_locus")]
    pub locus: DocumentLocus,
}

/// A native-oracle consistency failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Defect {
    /// Native admission accepted a value the generator classified as refused.
    OracleDisagreement,
    /// A retained shrink left its domain or changed the failing clause.
    InvalidShrink,
}

/// The diagnostic of an `unsupported` record (FR-272).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBasedTestDiagnostic {
    /// The diagnostic code.
    pub code: String,
    /// The diagnostic cause.
    pub cause: String,
    /// The diagnostic detail.
    pub detail: DiagnosticDetail,
}

/// The detail of the diagnostic.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiagnosticDetail {
    /// The item kind.
    pub kind: String,
    /// The contract form.
    pub form: String,
    /// The reason the form is unsupported.
    pub reason: String,
}

impl ModelBasedTestDiagnostic {
    /// FR-485 "Frame": the diagnostic of a frame item with no implementation
    /// binding.
    pub fn no_contract_level_reading() -> Self {
        Self::operation_contract("frame", "no-contract-level-reading")
    }

    /// FR-485 "Clause": the diagnostic of a bound clause item whose
    /// implementation cannot be run.
    pub fn no_implementation_engine() -> Self {
        Self::operation_contract("clause", "no-implementation-engine")
    }

    fn operation_contract(form: &str, reason: &str) -> Self {
        Self {
            code: "unsupported_projection".to_owned(),
            cause: "unsupported-requested-capability".to_owned(),
            detail: DiagnosticDetail {
                kind: "operation-contract".to_owned(),
                form: form.to_owned(),
                reason: reason.to_owned(),
            },
        }
    }
}

/// The case counts, with the discards by reason.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cases {
    /// Cases drawn.
    pub generated: u64,
    /// Cases that passed.
    pub passed: u64,
    /// Cases that failed.
    pub failed: u64,
    /// Cases discarded.
    pub discarded: u64,
    /// Discarded cases by reason.
    pub discarded_by: BTreeMap<ModelBasedTestDiscardReason, ModelBasedTestDiscardCount>,
}

/// The check points skipped, by the premise that was false.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Skipped {
    /// Points skipped because a precondition was false.
    #[serde(rename = "precondition-false")]
    pub precondition_false: u64,
    /// Points skipped because an invariant was false.
    #[serde(rename = "invariant-false")]
    pub invariant_false: u64,
}

/// The check points evaluated and skipped.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Checks {
    /// Check points evaluated.
    pub evaluated: u64,
    /// Check points skipped.
    pub skipped: Skipped,
}

/// The run's limits.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBasedTestRequestLimits {
    /// The requested number of cases.
    pub max_cases: Count,
    /// The requested trace length, for a clause over a state model.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub max_trace_length: Option<UnsignedDecimal>,
}

/// A partition or size-bounded root.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Root {
    /// The declaration node the root is under.
    #[serde(deserialize_with = "wire_node_id")]
    pub node: WireNodeId,
    /// The root's path.
    pub path: Vec<u32>,
}

/// One root admitted from a size-bounded domain.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SizeBounded {
    /// The root.
    pub root: Root,
    /// The root type's measures.
    pub measures: Vec<String>,
    /// The number of values in the domain.
    pub values: String,
}

/// The first value-bound cut.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FirstCut {
    /// The index of the prefix's initial state.
    pub initial_state: u64,
    /// The FR-181 transition identities of the prefix.
    pub prefix: Vec<serde_json::Value>,
    /// The cut application's FR-181 transition identity.
    pub transition: serde_json::Value,
}

/// The value-bound cuts observed.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValueBoundCuts {
    /// The number of cuts.
    pub count: u64,
    /// The first cut, `null` when `count` is 0.
    #[serde(deserialize_with = "nullable")]
    pub first: Option<FirstCut>,
}

/// Sampling provenance of the run.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Provenance {
    /// The generator seed.
    pub seed: UnsignedDecimal,
    /// The value-size bound, `null` when none.
    #[serde(deserialize_with = "nullable")]
    pub max_value_bits: Option<u64>,
    /// The size-bounded roots.
    pub size_bounded: Vec<SizeBounded>,
    /// The value-bound cuts, for a clause over a state model.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub value_bound_cuts: Option<ValueBoundCuts>,
}

/// An FR-181 typed value a partition holds.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "lowercase", deny_unknown_fields)]
pub enum TypedValue {
    /// An integer, as its decimal spelling.
    Integer {
        /// The decimal spelling.
        value: String,
    },
    /// A text value.
    Text {
        /// The text.
        value: String,
    },
}

/// The FR-331 incomplete cause that stopped a coverage exploration: the one
/// type the operation entries share.
pub use fsl_eval::simulation::model::ModelStoppedBy as StoppedBy;

/// Why a partition has no covering case.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UncoveredReason {
    /// No state enables the operation argument.
    PreconditionFalse,
    /// No state holds the value.
    Unreachable,
    /// No state within the bound holds the value.
    UnreachableWithinBound,
    /// No case was generated for it.
    NotGenerated,
    /// The exploration stopped first.
    Undetermined,
}

/// One generated boundary partition, `status` choosing the members beside it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "lowercase", deny_unknown_fields)]
pub enum Partition {
    /// A case held the value at the root.
    Covered {
        /// The root the value is at.
        root: Root,
        /// The boundary the value represents.
        kind: ModelBoundaryKind,
        /// The generated value.
        value: TypedValue,
        /// The first covering case.
        first_case: u64,
    },
    /// Native admission refused the value as required.
    Refused {
        /// The root the value is at.
        root: Root,
        /// The boundary the value represents.
        kind: ModelBoundaryKind,
        /// The generated value.
        value: TypedValue,
        /// The refusing case.
        first_case: u64,
    },
    /// No case established coverage.
    Uncovered {
        /// The root the value is at.
        root: Root,
        /// The boundary the value represents.
        kind: ModelBoundaryKind,
        /// The generated value.
        value: TypedValue,
        /// Why no case covers it.
        reason: UncoveredReason,
        /// The limits that bounded the claim.
        bounds: Vec<String>,
        /// The exploration stop of an `undetermined` entry.
        #[serde(
            default,
            skip_serializing_if = "Option::is_none",
            deserialize_with = "omitted_not_null"
        )]
        stopped_by: Option<StoppedBy>,
    },
}

/// The only `minimality` of a counterexample.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Minimality {
    /// Removing any step removes the failure.
    #[serde(rename = "1-minimal")]
    OneMinimal,
}

/// The only `replay` of a counterexample.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Replay {
    /// The failure reproduced.
    Reproduced,
}

/// The failing disposition every accepted shrink step preserved.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ModelBasedTestDisposition {
    /// A value clause or pure Boolean predicate is false.
    PredicateFalse,
    /// A state clause is false at a state of the trace.
    InvariantViolated,
    /// The failing case evaluated undefined.
    UndefinedEvaluation,
    /// A temporal clause fails on the trace or a contract clause fails.
    ModelCheckFailed,
}

/// What the shrinking guarantee established for the counterexample.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Retained {
    /// Always `1-minimal`.
    pub minimality: Minimality,
    /// Always `reproduced`.
    pub replay: Replay,
    /// The preserved failing disposition.
    pub disposition: ModelBasedTestDisposition,
}

/// An FSpec FR-364 `TemporalCounterexample` of a test trace, the shared
/// document replay writes and reads: the reader refuses it exactly where
/// replay's strict model-alphabet reader does.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(transparent)]
pub struct TraceCounterexample(pub serde_json::Value);

impl<'de> Deserialize<'de> for TraceCounterexample {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let document = serde_json::Value::deserialize(deserializer)?;
        // The model-trace reader reads no `over` binding, which a state
        // clause's test trace names by its typed reference: that is read
        // here by the shared binding reader.
        let mut unbound = document.clone();
        if let Some(over) = unbound.get_mut("over_binding") {
            if !over.is_null() {
                fsl_replay::spine::ModelBindingRead::deserialize(&*over).map_err(|error| {
                    serde::de::Error::custom(format!("counterexample over_binding: {error}"))
                })?;
                *over = serde_json::Value::Null;
            }
        }
        fsl_replay::replay_model_trace_document(
            &unbound,
            fsl_replay::TraceAlphabet::Model,
            &fsl_replay::OperationIdentities::default(),
            |_| Ok(true),
        )
        .map_err(|refusal| serde::de::Error::custom(format!("counterexample: {refusal:?}")))?;
        Ok(Self(document))
    }
}

/// The only `type` of an assignments counterexample.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum AssignmentsTag {
    /// FR-331 canonical assignments.
    Assignments,
}

/// One `{parameter, value}` of an assignments counterexample.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssignedValue {
    /// The parameter's node.
    #[serde(deserialize_with = "wire_node_id")]
    pub parameter: WireNodeId,
    /// The value in FR-181 typed form.
    pub value: serde_json::Value,
}

/// FR-331 canonical assignments.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssignmentsCounterexample {
    /// Always `assignments`.
    #[serde(rename = "type")]
    pub kind: AssignmentsTag,
    /// One entry per parameter, in declaration order.
    pub values: Vec<AssignedValue>,
}

/// The retained counterexample.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(untagged)]
pub enum Counterexample {
    /// FR-331 assignments of a value clause.
    Assignments(AssignmentsCounterexample),
    /// A trace over a model.
    Trace(TraceCounterexample),
    /// An FR-485 contract counterexample of an operation contract clause.
    Contract(ContractCounterexampleDocument),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ContractExecutionWire {
    #[serde(deserialize_with = "nullable")]
    operation: Option<serde_json::Value>,
    #[serde(deserialize_with = "nullable")]
    context_object: Option<serde_json::Value>,
    pre_state: serde_json::Value,
    arguments: Vec<fsl_replay::contract_check::DocumentArgument>,
    #[serde(deserialize_with = "nullable")]
    result: Option<serde_json::Value>,
    #[serde(deserialize_with = "nullable")]
    post_state: Option<serde_json::Value>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    concrete: Option<Box<fsl_replay::contract_check::ConcreteContractExecutionDocument>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    abstract_arguments: Option<Vec<fsl_replay::contract_check::DocumentArgument>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ContractCounterexampleWire {
    #[serde(rename = "type")]
    kind: fsl_replay::contract_check::ContractCounterexampleTag,
    obligation: fsl_replay::contract_check::ContractObligation,
    #[serde(deserialize_with = "document_locus")]
    violated: DocumentLocus,
    bound: bool,
    executions: Vec<ContractExecutionWire>,
}

impl<'de> Deserialize<'de> for Counterexample {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        use serde::de::{Error as _, IntoDeserializer as _};
        let value = serde_json::Value::deserialize(deserializer)?;
        if value.get("type").and_then(serde_json::Value::as_str) == Some("contract-counterexample")
        {
            let wire: ContractCounterexampleWire =
                serde_json::from_value(value).map_err(D::Error::custom)?;
            let executions = wire
                .executions
                .into_iter()
                .map(|execution| {
                    let operation = execution
                        .operation
                        .as_ref()
                        .map(|value| {
                            read_wire_node(value)
                                .map_err(|stop| D::Error::custom(format_args!("{stop:?}")))
                        })
                        .transpose()?;
                    Ok(fsl_replay::contract_check::ContractExecutionDocument {
                        operation,
                        context_object: execution.context_object,
                        pre_state: execution.pre_state,
                        arguments: execution.arguments,
                        result: execution.result,
                        post_state: execution.post_state,
                        concrete: execution.concrete,
                        abstract_arguments: execution.abstract_arguments,
                    })
                })
                .collect::<Result<Vec<_>, D::Error>>()?;
            return Ok(Self::Contract(ContractCounterexampleDocument {
                kind: wire.kind,
                obligation: wire.obligation,
                violated: wire.violated,
                bound: wire.bound,
                executions,
            }));
        }

        #[derive(Deserialize)]
        #[serde(untagged)]
        enum NonContract {
            Assignments(AssignmentsCounterexample),
            Trace(TraceCounterexample),
        }
        match NonContract::deserialize(value.into_deserializer()).map_err(D::Error::custom)? {
            NonContract::Assignments(value) => Ok(Self::Assignments(value)),
            NonContract::Trace(value) => Ok(Self::Trace(value)),
        }
    }
}

fn read_wire_node(value: &serde_json::Value) -> Result<WireNodeId, filament_exact::Stop> {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    node_key_from_json(value, bounds, storage).map(WireNodeId)
}

fn wire_node_id<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<WireNodeId, D::Error> {
    use serde::de::Error as _;
    let value = serde_json::Value::deserialize(deserializer)?;
    read_wire_node(&value).map_err(|stop| D::Error::custom(format_args!("{stop:?}")))
}

fn document_locus<'de, D: serde::Deserializer<'de>>(
    deserializer: D,
) -> Result<DocumentLocus, D::Error> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Wire {
        node: serde_json::Value,
        occurrence: fsl_replay::contract_check::DocumentOccurrence,
    }
    use serde::de::Error as _;
    let wire = Wire::deserialize(deserializer)?;
    Ok(DocumentLocus {
        node: read_wire_node(&wire.node)
            .map_err(|stop| D::Error::custom(format_args!("{stop:?}")))?,
        occurrence: wire.occurrence,
    })
}

/// A member that is `null` when the exploration did not run and omitted for a
/// clause with no state model.
mod operations_member {
    use serde::{Deserialize, Deserializer};

    pub(super) fn deserialize<'de, D, T>(deserializer: D) -> Result<Option<Option<T>>, D::Error>
    where
        D: Deserializer<'de>,
        T: Deserialize<'de>,
    {
        Option::<T>::deserialize(deserializer).map(Some)
    }
}

/// The result record of a model-based test run.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub struct ModelBasedTestResultRecord {
    /// The package the run is over.
    pub package: String,
    /// The selected clause.
    #[serde(deserialize_with = "wire_node_id")]
    pub clause: WireNodeId,
    /// The generator profile.
    pub profile: Profile,
    /// The FR-331 result value.
    pub result: ModelBasedTestEvidence,
    /// Whether the retained finding was independently checked. Older records
    /// omit this member and do not establish a checking status.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub checking: Option<CheckingStatus>,
    /// The settlement cause, by result.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub cause: Option<Cause>,
    /// The FR-272 diagnostic of an `unsupported` record.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub diagnostic: Option<ModelBasedTestDiagnostic>,
    /// The retained counterexample of a `refuted` record.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub counterexample: Option<Counterexample>,
    /// What the shrink established, with `counterexample`.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "omitted_not_null"
    )]
    pub retained: Option<Retained>,
    /// The case counts.
    pub cases: Cases,
    /// The check points.
    pub checks: Checks,
    /// The run's limits.
    pub limits: ModelBasedTestRequestLimits,
    /// The sampling provenance.
    pub provenance: Provenance,
    /// The boundary partitions.
    pub partitions: Vec<Partition>,
    /// The coverage of the partitions.
    pub partition_coverage: ModelBasedPartitionCoverage,
    /// One entry per declared operation; `null` when the record settled
    /// before the coverage exploration, absent for a value clause.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "operations_member::deserialize"
    )]
    pub operations: Option<Option<Vec<ModelOperationCoverageEntry>>>,
    /// The coverage summary, `null` exactly when `operations` is.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "operations_member::deserialize"
    )]
    pub coverage: Option<Option<ModelBasedCoverage>>,
    /// Result of the optional guided seeded suite.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub guided: Option<GuidedSuiteResult>,
}

/// Typed disposition of a guided suite run.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum GuidedSuiteStatus {
    /// The finite closure and suite completed within their declared bounds.
    Bounded,
    /// A declared finite bound prevented completion.
    Incomplete,
    /// Cancellation or native expansion failure stopped execution.
    Stopped,
}

/// Exact public result of the guided suite request.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GuidedSuiteResult {
    /// The typed execution disposition.
    pub status: GuidedSuiteStatus,
    /// Stable machine-readable cause, null when the finite run completed.
    pub cause: Option<GuidedSuiteCause>,
    /// Zero-based ordinals selected by the guided route.
    pub selected_ordinals: Vec<String>,
    /// Bounded feasibility and observed-coverage counts.
    pub coverage: GuidedCoverageResult,
}

/// Exact bounded coverage summary emitted by a guided suite.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GuidedCoverageResult {
    /// Maximum transitions in the finite denominator.
    pub horizon: usize,
    /// Number of feasible concrete edges.
    pub feasible_edges: String,
    /// Number of observed concrete edges.
    pub observed_edges: String,
    /// Number of feasible consecutive edge pairs.
    pub feasible_pairs: String,
    /// Number of observed consecutive edge pairs.
    pub observed_pairs: String,
}

/// Stable causes for guided-suite incompletion or stop.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum GuidedSuiteCause {
    /// Bounded closure stopped at its context limit.
    ClosureContextLimit,
    /// Bounded closure stopped at its transition limit.
    ClosureTransitionLimit,
    /// Bounded report reached its byte limit.
    ReportByteLimit,
    /// The requested suite exceeded its path limit.
    SuitePathLimit,
    /// The requested suite exceeded its step limit.
    SuiteStepLimit,
    /// A walk reached its finite horizon.
    WalkBound,
    /// The run was cancelled.
    Cancelled,
    /// Native expansion failed.
    NativeExpansionFailure,
}

impl Serialize for ModelBasedTestResultRecord {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Self::serialize(self, serializer)
    }
}

impl<'de> Deserialize<'de> for ModelBasedTestResultRecord {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let record = Self::deserialize(deserializer)?;
        record.check_presence().map_err(serde::de::Error::custom)?;
        Ok(record)
    }
}

/// Whether the state-model members are present beside a refused member.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateModelBeside {
    /// `limits.max_trace_length` is present.
    Present,
    /// `limits.max_trace_length` is absent.
    Absent,
}

impl std::fmt::Display for StateModelBeside {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::Present => "`limits.max_trace_length` is present",
            Self::Absent => "`limits.max_trace_length` is absent",
        })
    }
}

fn beside_suffix(beside: &Option<StateModelBeside>) -> String {
    beside.map_or_else(String::new, |beside| format!(": {beside}"))
}

/// A refused FR-190 presence rule of a result record.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PresenceError {
    /// A member the record needs is missing.
    #[error("missing member `{member}`{}", beside_suffix(.beside))]
    Missing {
        /// The member.
        member: &'static str,
        /// The state-model condition the rule rests on, if any.
        beside: Option<StateModelBeside>,
    },
    /// A member the record must not carry is present.
    #[error("unexpected member `{member}`{}", beside_suffix(.beside))]
    Unexpected {
        /// The member.
        member: &'static str,
        /// The state-model condition the rule rests on, if any.
        beside: Option<StateModelBeside>,
    },
    /// Only one of `operations` and `coverage` is `null`.
    #[error("`operations` and `coverage` are `null` together")]
    NullTogether,
    /// The counterexample is of the wrong form for the record.
    #[error("unexpected member `counterexample` of this form: {beside}")]
    CounterexampleForm {
        /// The state-model condition.
        beside: StateModelBeside,
    },
    /// `cases.discarded_by` does not hold its four reasons.
    #[error("`cases.discarded_by` holds each of its four reasons")]
    DiscardedByReasons,
    /// `limits.max_cases` is zero.
    #[error("`limits.max_cases` is at least 1")]
    MaxCasesZero,
    /// An undefined-evaluation disposition in a state-model record.
    #[error("`retained.disposition` `undefined-evaluation` is not read: {beside}")]
    UndefinedDispositionNotRead {
        /// The state-model condition.
        beside: StateModelBeside,
    },
    /// The `cause` does not belong to the `result`.
    #[error("unexpected member `cause` for this `result`")]
    CauseForResult,
    /// A malformed-number cause lacks its scalar index or another cause carries it.
    #[error("only `malformed-number` carries required `cause.detail.scalar_index`")]
    UndefinedDetail,
}

impl PresenceError {
    fn beside(self, condition: StateModelBeside) -> Self {
        match self {
            Self::Missing { member, .. } => Self::Missing {
                member,
                beside: Some(condition),
            },
            Self::Unexpected { member, .. } => Self::Unexpected {
                member,
                beside: Some(condition),
            },
            other => other,
        }
    }
}

impl ModelBasedTestResultRecord {
    /// FSpec FR-190 "Result record" presence rules that span members: the
    /// state-model members come together, `retained` and the concrete
    /// `counterexample` come with `refuted`, and `cause` and `diagnostic`
    /// follow the result.
    /// The refusal names the member.
    fn check_presence(&self) -> Result<(), PresenceError> {
        let state_model = self.limits.max_trace_length.is_some();
        let present = |member: &'static str, found: bool, wanted: bool| {
            if found == wanted {
                Ok(())
            } else if wanted {
                Err(PresenceError::Missing {
                    member,
                    beside: None,
                })
            } else {
                Err(PresenceError::Unexpected {
                    member,
                    beside: None,
                })
            }
        };
        let beside = if state_model {
            StateModelBeside::Present
        } else {
            StateModelBeside::Absent
        };
        let state_member = |member: &'static str, found: bool| {
            present(member, found, state_model).map_err(|error| error.beside(beside))
        };
        state_member("operations", self.operations.is_some())?;
        state_member("coverage", self.coverage.is_some())?;
        state_member(
            "provenance.value_bound_cuts",
            self.provenance.value_bound_cuts.is_some(),
        )?;
        let operations_null = matches!(self.operations, Some(None));
        let coverage_null = matches!(self.coverage, Some(None));
        if operations_null != coverage_null {
            return Err(PresenceError::NullTogether);
        }
        let refuted = self.result == ModelBasedTestEvidence::Refuted;
        present("retained", self.retained.is_some(), refuted)?;
        present("counterexample", self.counterexample.is_some(), refuted)?;
        if let Some(counterexample) = &self.counterexample {
            let over_a_model = !matches!(counterexample, Counterexample::Assignments(_));
            if over_a_model != state_model {
                return Err(PresenceError::CounterexampleForm { beside });
            }
        }
        if self.cases.discarded_by.len() != 4 {
            return Err(PresenceError::DiscardedByReasons);
        }
        if self.limits.max_cases.get() == 0 {
            return Err(PresenceError::MaxCasesZero);
        }
        let unsupported = self.result == ModelBasedTestEvidence::Unsupported;
        present("diagnostic", self.diagnostic.is_some(), unsupported)?;
        if let Some(Cause::UndefinedEvaluation { cause, detail, .. }) = &self.cause {
            if (cause == "malformed-number") != detail.is_some() {
                return Err(PresenceError::UndefinedDetail);
            }
        }
        let cause_result = match self.cause {
            None => None,
            Some(Cause::NoEvaluatedCase) => Some(ModelBasedTestEvidence::Inconclusive),
            Some(Cause::LimitReached { .. }) => Some(ModelBasedTestEvidence::Incomplete),
            Some(Cause::ToolFailure { .. }) => Some(ModelBasedTestEvidence::Failed),
            Some(Cause::UndefinedEvaluation { .. }) => Some(ModelBasedTestEvidence::Refuted),
        };
        let undefined = self.retained.is_some_and(|retained| {
            retained.disposition == ModelBasedTestDisposition::UndefinedEvaluation
        });
        if undefined && state_model {
            return Err(PresenceError::UndefinedDispositionNotRead { beside });
        }
        present(
            "cause",
            self.cause.is_some(),
            undefined
                || matches!(
                    self.result,
                    ModelBasedTestEvidence::Inconclusive
                        | ModelBasedTestEvidence::Incomplete
                        | ModelBasedTestEvidence::Failed
                ),
        )?;
        if cause_result.is_some_and(|result| result != self.result) {
            return Err(PresenceError::CauseForResult);
        }
        Ok(())
    }
}

/// Read the result of a direct model-based test run: its own document, or the
/// `native-run-result/2` command error of a refused request.
///
/// # Errors
///
/// [`NativeRunReadError`] for another label, a refused bound, or an unknown,
/// missing or mistyped member, naming that member.
#[implements("FR-752-AC-21", "FSpec-FR-190-AC-24", "FSpec-FR-190-AC-36")]
pub fn read_model_based_test_result(
    bytes: &[u8],
    limits: NativeRunLimits,
) -> Result<RouteResult<ModelBasedTestDocument>, NativeRunReadError> {
    read_route_result(bytes, limits)
}

#[cfg(test)]
mod typed_error_tests {
    use super::{
        Count, CountAboveMaximum, NotCanonicalUnsignedDecimal, PresenceError, StateModelBeside,
        UnsignedDecimal,
    };
    use ix_trace_rs::trace;

    /// A spelled number that is not canonical is the typed refusal.
    #[test]
    #[trace("FSpec-FR-190-AC-28")]
    fn a_non_canonical_decimal_is_the_typed_refusal() {
        assert_eq!(
            UnsignedDecimal::try_from("01".to_owned()),
            Err(NotCanonicalUnsignedDecimal("01".to_owned()))
        );
    }

    /// A count above 2^53 - 1 is the typed refusal.
    #[test]
    #[trace("FSpec-FR-190-AC-9")]
    fn a_count_above_the_maximum_is_the_typed_refusal() {
        assert_eq!(
            Count::try_from(fsl_eval::simulation::model::MAX_CASES_COUNT + 1),
            Err(CountAboveMaximum)
        );
    }

    /// A refused member names the state-model condition it rests on.
    #[test]
    #[trace("FSpec-FR-190-AC-24")]
    fn a_missing_member_carries_the_state_model_condition() {
        let missing = PresenceError::Missing {
            member: "operations",
            beside: None,
        };
        assert_eq!(missing.to_string(), "missing member `operations`");
        assert_eq!(
            missing.beside(StateModelBeside::Present),
            PresenceError::Missing {
                member: "operations",
                beside: Some(StateModelBeside::Present),
            }
        );
    }
}
