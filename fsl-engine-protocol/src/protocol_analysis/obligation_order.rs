// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked subjects retained until FR-990 publication, independently of assessment order.

use std::cmp::Ordering;

use filament_checked::model::protocol::EdgeKind;
use filament_checked::model::protocol::Port;
use filament_exact::NodeKey;
use ix_trace_rs::implements;

use super::recording::RecordingRoleInstance;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum NodeMember {
    Label(String),
    Then,
    Timeout,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct NodeSubject {
    pub anchor: NodeKey,
    pub member: Option<NodeMember>,
}

// Variant order is the subject-class order, not the rendered kind vocabulary.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Subject {
    Communication {
        source: NodeSubject,
        target: NodeSubject,
    },
    CompiledEdge {
        source: NodeSubject,
        source_port: Port,
        target: NodeSubject,
        target_port: Port,
        kind: EdgeKind,
    },
    Enabledness(NodeSubject),
    /// An additional distinct business effect at the same checked node.
    DuplicateEffect(NodeSubject),
    Channel(NodeKey),
    Constraint(NodeSubject),
    Control(NodeSubject),
    Window {
        node: NodeSubject,
        declaring: NodeKey,
    },
    Compensation {
        effect: NodeSubject,
        template: NodeKey,
    },
    Requirement(NodeKey),
    ClosureFact(NodeKey),
    Closure,
}

impl Subject {
    #[implements("FR-990-AC-14", "FR-990-AC-21")]
    fn anchor(&self) -> Option<&NodeKey> {
        match self {
            Self::Communication { source, .. } | Self::CompiledEdge { source, .. } => {
                Some(&source.anchor)
            }
            Self::Enabledness(node)
            | Self::DuplicateEffect(node)
            | Self::Constraint(node)
            | Self::Control(node)
            | Self::Window { node, .. }
            | Self::Compensation { effect: node, .. } => Some(&node.anchor),
            Self::Channel(node) | Self::Requirement(node) | Self::ClosureFact(node) => Some(node),
            Self::Closure => None,
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Occurrence {
    Static,
    NoObservation,
    Observed(usize),
    Communication {
        send: usize,
        receive: usize,
    },
    EdgeObserved {
        source: usize,
        target: usize,
    },
    /// One additional business effect, in semantic publication order.
    DuplicateEffect {
        /// First witness in the supplied observation array.
        first: usize,
        /// Zero-based rank among duplicates in the causal extension.
        rank: usize,
        /// Later witness in the supplied observation array.
        duplicate: usize,
    },
}

impl Occurrence {
    /// Remap only observation references. The extension rank stays unchanged.
    #[implements("FR-895-AC-61", "FR-895-AC-71")]
    pub(super) fn remap<E>(
        &mut self,
        mut index: impl FnMut(&mut usize) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Observed(value) => index(value),
            Self::Communication {
                send: first,
                receive: second,
            }
            | Self::EdgeObserved {
                source: first,
                target: second,
            }
            | Self::DuplicateEffect {
                first,
                duplicate: second,
                ..
            } => {
                index(first)?;
                index(second)
            }
            Self::Static | Self::NoObservation => Ok(()),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PublicationKey {
    pub subject: Subject,
    pub occurrence: Occurrence,
}

impl PublicationKey {
    pub fn new(subject: Subject, occurrence: Occurrence) -> Self {
        Self {
            subject,
            occurrence,
        }
    }

    #[implements("FR-990-AC-12", "FR-990-AC-13", "FR-990-AC-14")]
    pub fn compare(
        &self,
        instance: Option<&fsl_foundation::WorkflowInstanceKey>,
        role_instance: Option<&RecordingRoleInstance>,
        other: &Self,
        other_instance: Option<&fsl_foundation::WorkflowInstanceKey>,
        other_role_instance: Option<&RecordingRoleInstance>,
    ) -> Ordering {
        let anchors = match (self.subject.anchor(), other.subject.anchor()) {
            (Some(left), Some(right)) => left.cmp(right),
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (None, None) => Ordering::Equal,
        };
        anchors
            .then_with(|| instance.cmp(&other_instance))
            .then_with(|| role_instance.cmp(&other_role_instance))
            .then_with(|| self.subject.cmp(&other.subject))
            .then_with(|| self.occurrence.cmp(&other.occurrence))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn subject(name: &str) -> NodeSubject {
        NodeSubject {
            anchor: NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text(name.to_owned())],
                0,
            )
            .expect("fixture structural identity"),
            member: None,
        }
    }

    #[trace("FR-990-AC-13", "FR-990-AC-14")]
    #[test]
    fn publication_keys_compare_owner_subjects_instances_and_real_occurrences() {
        let workflow_a =
            fsl_foundation::WorkflowInstanceKey::try_new("test".into(), vec![1]).unwrap();
        let workflow_b =
            fsl_foundation::WorkflowInstanceKey::try_new("test".into(), vec![2]).unwrap();
        let workflow_z =
            fsl_foundation::WorkflowInstanceKey::try_new("test".into(), vec![255]).unwrap();
        let node = subject("a");
        let key = |occurrence| PublicationKey::new(Subject::Constraint(node.clone()), occurrence);
        assert_eq!(
            key(Occurrence::Static).compare(
                None,
                None,
                &key(Occurrence::NoObservation),
                None,
                None
            ),
            Ordering::Less
        );
        assert_eq!(
            key(Occurrence::NoObservation).compare(
                None,
                None,
                &key(Occurrence::Observed(0)),
                None,
                None
            ),
            Ordering::Less
        );
        assert_eq!(
            key(Occurrence::Observed(2)).compare(
                None,
                None,
                &key(Occurrence::Observed(10)),
                None,
                None
            ),
            Ordering::Less
        );
        assert_eq!(
            key(Occurrence::Observed(10)).compare(
                Some(&workflow_a),
                None,
                &key(Occurrence::Observed(2)),
                Some(&workflow_b),
                None
            ),
            Ordering::Less
        );
        let earlier =
            PublicationKey::new(Subject::Enabledness(node.clone()), Occurrence::Observed(20));
        let later =
            PublicationKey::new(Subject::Enabledness(subject("b")), Occurrence::Observed(0));
        assert_eq!(
            earlier.compare(Some(&workflow_z), None, &later, Some(&workflow_a), None),
            Ordering::Less
        );
        let closure = PublicationKey::new(Subject::Closure, Occurrence::Static);
        assert_eq!(
            later.compare(Some(&workflow_z), None, &closure, None, None),
            Ordering::Less
        );
        let mut case = node.clone();
        case.member = Some(NodeMember::Label("yes".to_owned()));
        let enabled_case = PublicationKey::new(Subject::Enabledness(case), Occurrence::Observed(0));
        let control = PublicationKey::new(Subject::Control(node.clone()), Occurrence::Static);
        assert_eq!(
            enabled_case.compare(None, None, &control, None, None),
            Ordering::Less
        );
        let communication = PublicationKey::new(
            Subject::Communication {
                source: node.clone(),
                target: subject("b"),
            },
            Occurrence::Communication {
                send: 3,
                receive: 1,
            },
        );
        let edge = PublicationKey::new(
            Subject::CompiledEdge {
                source: node.clone(),
                source_port: Port::Exit,
                target: subject("b"),
                target_port: Port::Enter,
                kind: EdgeKind::Message,
            },
            Occurrence::EdgeObserved {
                source: 3,
                target: 1,
            },
        );
        assert_eq!(
            communication.compare(None, None, &edge, None, None),
            Ordering::Less
        );
        let member_a = RecordingRoleInstance {
            authority: "test".to_owned(),
            identity: "a".to_owned(),
        };
        let member_b = RecordingRoleInstance {
            authority: "test".to_owned(),
            identity: "b".to_owned(),
        };
        assert_eq!(
            key(Occurrence::Observed(10)).compare(
                None,
                Some(&member_a),
                &key(Occurrence::Observed(2)),
                None,
                Some(&member_b)
            ),
            Ordering::Less
        );
    }
}
