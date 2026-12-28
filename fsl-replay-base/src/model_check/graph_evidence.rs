// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-393's `graph-evidence` document: the one declared type the
//! state-graph evidence writer serializes and the replay checker reads. The
//! type states the members and their kinds only; which members each arm takes,
//! and whether their values name anything of the subject, is the reader's
//! check against the recompiled package.

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::model_check::state_graph::WitnessSourceWire;
use crate::shared_wire::model_step::{ModelStepRead, ModelTransitionRead};
use crate::shared_wire::{StateGraphInstance, StateLocus, WireLocus};

/// The document's `type`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum GraphEvidenceTag {
    /// `graph-evidence`.
    #[serde(rename = "graph-evidence")]
    GraphEvidence,
}

/// The document's `arm`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum GraphArm {
    /// A witness path per initial state.
    Witness,
    /// A path to a trap.
    Trap,
    /// A stem and two distinct paths.
    PathPair,
    /// A stem to an undefined evaluation.
    Undefined,
}

/// FSpec FR-393's `GraphEvidence`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphEvidenceDocument {
    /// The document's `type`.
    #[serde(rename = "type")]
    pub kind: GraphEvidenceTag,
    /// Which arm the document is.
    pub arm: GraphArm,
    /// The binding of the claim's object parameters.
    pub instance: GraphInstanceDocument,
    /// The `witness` arm's paths, one per initial state.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub paths: Option<Vec<GraphWitnessDocument>>,
    /// The path the `trap`, `path-pair` and `undefined` arms start from.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stem: Option<ModelPathDocument>,
    /// The `path-pair` arm's first path.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub first: Option<Vec<ModelStepRead>>,
    /// The `path-pair` arm's second path.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub second: Option<Vec<ModelStepRead>>,
    /// The `undefined` arm's evaluation.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub undefined: Option<GraphUndefinedDocument>,
}

/// The document's `instance`: one binding, or FSpec FR-400's list for two or
/// more object parameters.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(untagged)]
pub enum GraphInstanceDocument {
    /// `{type: "instance", parameter, key}`.
    Single(StateGraphInstance),
    /// One `{parameter, key}` per object parameter, in declaration order.
    List(Vec<GraphBinding>),
}

/// One binding of a list instance.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphBinding {
    /// The object parameter.
    pub parameter: String,
    /// The bound object in typed canonical form.
    pub key: Value,
}

/// One witness path with how it was found.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphWitnessDocument {
    /// The path.
    pub path: ModelPathDocument,
    /// How it was found.
    pub source: WitnessSourceWire,
    /// The position a lasso's loop returns to, as a decimal.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub loop_entry: Option<String>,
}

/// A model path's `type`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ModelPathTag {
    /// `model-path`.
    #[serde(rename = "model-path")]
    ModelPath,
}

/// FSpec FR-393's `ModelPath`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelPathDocument {
    /// The path's `type`.
    #[serde(rename = "type")]
    pub kind: ModelPathTag,
    /// The initial state's index, as a decimal.
    pub initial: String,
    /// The steps, each a `{type: "step"}` object.
    pub steps: Vec<ModelStepRead>,
}

/// An undefined evaluation's `type`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum UndefinedEvaluationTag {
    /// `undefined-evaluation`.
    #[serde(rename = "undefined-evaluation")]
    UndefinedEvaluation,
}

/// FSpec FR-391's `UndefinedEvaluation`.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphUndefinedDocument {
    /// The object's `type`.
    #[serde(rename = "type")]
    pub kind: UndefinedEvaluationTag,
    /// Where the evaluation has no value.
    #[serde(rename = "where")]
    pub at: GraphWhereDocument,
    /// The catalogued reason.
    pub cause: String,
    /// The required scalar index when the cause is malformed-number.
    #[serde(
        default,
        deserialize_with = "fsl_foundation::serde_object::present",
        skip_serializing_if = "Option::is_none"
    )]
    pub detail: Option<crate::shared_wire::diagnostic::MalformedNumberDetail>,
}

/// The claim predicate letter of an undefined evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum PredicateLetter {
    /// The target of `possible` and `always possible`.
    P,
    /// The `from` predicate of `always possible`.
    Q,
    /// The `from` predicate of `unique path`.
    X,
    /// The `to` predicate of `unique path`.
    Y,
}

/// The `where` of an undefined evaluation.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphWhereDocument {
    /// The number of steps of the stem.
    pub position: u64,
    /// The state's key.
    pub state_key: StateLocus,
    /// The `{node, occurrence}` of the expression with no value.
    pub locus: WireLocus,
    /// The claim predicate with no value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub predicate: Option<PredicateLetter>,
    /// The transition whose guard has no value.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub transition: Option<ModelTransitionRead>,
}
