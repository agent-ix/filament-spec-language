// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120's model-graph step as written and read: the step tag, its transition
//! identity and its post state.

use filament_semantic_value::model_transition::ModelTransition;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::{StateLocus, TransitionIdentity};

/// One structurally checked model step: the transition identity and its
/// post-state key. FSpec FR-393's graph step also writes `type`, and a timed
/// path's step its `delay`; FR-267's temporal result steps write neither.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelStepRead {
    /// A graph step's `type`.
    #[serde(rename = "type", default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<StepTag>,
    /// The source operation, task transition or terminal stutter identity.
    pub transition: ModelTransitionRead,
    /// The recorded post-state key, without successor authentication.
    pub post_state: StateLocus,
    /// The time that passes before the transition, as a `Rational` object.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub delay: Option<serde_json::Value>,
}

/// A graph step's `type`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum StepTag {
    /// `step`.
    Step,
}

/// The transition identities a model step names.
#[derive(Clone, Debug)]
pub enum ModelTransitionRead {
    /// The existing closed, typed source-operation identity.
    Transition(ModelTransition),
    /// FSpec FR-181's task-transition identity.
    Task(Box<crate::shared_wire::TaskTransitionWire>),
    /// The one terminal stutter identity, which carries no other members.
    TerminalStutter,
}

impl<'de> Deserialize<'de> for ModelTransitionRead {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let value = serde_json::Value::deserialize(decoder)?;
        if value.get("type").and_then(serde_json::Value::as_str) == Some("terminal-stutter") {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Terminal {
                #[serde(rename = "type")]
                kind: TerminalTag,
            }
            #[derive(Deserialize)]
            enum TerminalTag {
                #[serde(rename = "terminal-stutter")]
                TerminalStutter,
            }
            let terminal: Terminal =
                serde_json::from_value(value).map_err(serde::de::Error::custom)?;
            let TerminalTag::TerminalStutter = terminal.kind;
            return Ok(Self::TerminalStutter);
        }
        if value.get("type").and_then(serde_json::Value::as_str) == Some("task-transition") {
            return serde_json::from_value(value)
                .map(|task| Self::Task(Box::new(task)))
                .map_err(serde::de::Error::custom);
        }
        TransitionIdentity::read_within(&value, filament_canonical::Limits::new(1 << 20), true)
            .map(|identity| Self::Transition(identity.into_model()))
            .map_err(serde::de::Error::custom)
    }
}

impl Serialize for ModelTransitionRead {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Transition(transition) => {
                TransitionIdentity::borrowed(transition).serialize(serializer)
            }
            Self::Task(task) => task.serialize(serializer),
            Self::TerminalStutter => {
                let mut written = serializer.serialize_struct("TerminalStutter", 1)?;
                written.serialize_field("type", "terminal-stutter")?;
                written.end()
            }
        }
    }
}
