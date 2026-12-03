// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native plan reading without a recursive Serde owner traversal.

use core::{convert::Infallible, marker::PhantomData};

use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use ix_trace_rs::implements;
use quire_canonical::{Items, Members, Node, NodeRef};
use serde::{de::DeserializeOwned, Serialize};
use serde_json::ser::{CompactFormatter, Formatter};

use super::{
    VerificationPlan, VerificationPlanClaim, VerificationPlanNode, VerificationPlanNodeIdentity,
    VerificationPlanPathSegment, VerificationPlanRefusal,
};

#[cfg(test)]
mod structural_tests;

fn invalid(reason: impl Into<String>) -> VerificationPlanRefusal {
    VerificationPlanRefusal::InvalidDocument {
        reason: reason.into(),
    }
}

fn missing<T>(value: Option<T>, name: &str) -> Result<T, VerificationPlanRefusal> {
    value.ok_or_else(|| invalid(format!("missing field `{name}`")))
}

fn object(node: NodeRef<'_>) -> Result<Members<'_>, VerificationPlanRefusal> {
    match node.node() {
        Node::Object(members) => Ok(members),
        _ => Err(invalid("expected a plan object")),
    }
}

fn array(node: NodeRef<'_>) -> Result<Items<'_>, VerificationPlanRefusal> {
    match node.node() {
        Node::Array(items) => Ok(items),
        _ => Err(invalid("expected a sequence")),
    }
}

/// Parse the supplied document's typed shape; semantic validation remains
/// with the same plan owner that validates direct typed callers.
#[implements("FR-753-AC-5")]
pub(super) fn read(bytes: &[u8]) -> Result<VerificationPlan, VerificationPlanRefusal> {
    let limit = u64::try_from(bytes.len()).map_err(|_| invalid("plan input length exceeds u64"))?;
    let document =
        quire_canonical::read(bytes, limit).map_err(|error| invalid(error.to_string()))?;
    let (mut format, mut package, mut plan, mut profile, mut nodes, mut edges) =
        (None, None, None, None, None, None);
    for (name, value) in object(document.root())? {
        match name {
            "format" => format = Some(fixed(value)?),
            "package" => package = Some(fixed(value)?),
            "plan" => plan = Some(fixed(value)?),
            "profile" => profile = Some(fixed(value)?),
            "nodes" => {
                nodes = Some(
                    array(value)?
                        .map(read_node)
                        .collect::<Result<Vec<_>, _>>()?,
                )
            }
            "edges" => edges = Some(fixed(value)?),
            _ => {
                return Err(invalid(format!(
                    "unknown field `{name}` in verification plan"
                )))
            }
        }
    }
    Ok(VerificationPlan {
        format: missing(format, "format")?,
        package: missing(package, "package")?,
        plan: missing(plan, "plan")?,
        profile: missing(profile, "profile")?,
        nodes: missing(nodes, "nodes")?,
        edges: missing(edges, "edges")?,
    })
}

#[implements("FR-753-AC-5")]
fn read_node(value: NodeRef<'_>) -> Result<VerificationPlanNode, VerificationPlanRefusal> {
    let (mut name, mut claim, mut method, mut domain, mut bound) = (None, None, None, None, None);
    for (field, value) in object(value)? {
        match field {
            "name" => name = Some(fixed(value)?),
            "claim" => claim = Some(read_claim(value)?),
            "method" => method = Some(fixed(value)?),
            "domain" => domain = Some(fixed(value)?),
            "bound" => bound = fixed(value)?,
            _ => return Err(invalid(format!("unknown field `{field}` in plan node"))),
        }
    }
    Ok(VerificationPlanNode {
        name: missing(name, "name")?,
        claim: missing(claim, "claim")?,
        method: missing(method, "method")?,
        domain: missing(domain, "domain")?,
        bound,
    })
}

#[implements("FR-753-AC-5")]
fn read_claim(value: NodeRef<'_>) -> Result<VerificationPlanClaim, VerificationPlanRefusal> {
    let (mut node, mut occurrence) = (None, None);
    for (field, value) in object(value)? {
        match field {
            "node" => node = Some(read_identity(value)?),
            "occurrence" => occurrence = Some(fixed(value)?),
            _ => return Err(invalid(format!("unknown field `{field}` in plan claim"))),
        }
    }
    Ok(VerificationPlanClaim {
        node: missing(node, "node")?,
        occurrence: missing(occurrence, "occurrence")?,
    })
}

struct StructuralIdentity<'a>(PhantomData<&'a CheckedNodeId>);

impl<'a> Fold for StructuralIdentity<'a> {
    type Node = &'a CheckedNodeId;
    type Frame = &'a CheckedNodeId;
    type Out = Option<VerificationPlanNodeIdentity>;
    type Err = Infallible;

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn enter(
        &mut self,
        identity: Self::Node,
        children: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Infallible> {
        children.extend(identity.path.iter().filter_map(|segment| match segment {
            CheckedNodePathSegment::Name(_) => None,
            CheckedNodePathSegment::Node(node) => Some(node.as_ref()),
            CheckedNodePathSegment::Index(_)
            | CheckedNodePathSegment::Operand(_)
            | CheckedNodePathSegment::Dependency { .. } => {
                unreachable!("structural_id emits only name and structural-node segments")
            }
        }));
        Ok(Entered::Open(identity))
    }

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn exit(
        &mut self,
        identity: Self::Frame,
        children: &mut [Self::Out],
    ) -> Result<Self::Out, Infallible> {
        let mut children = children.iter_mut();
        let path = identity
            .path
            .iter()
            .map(|segment| match segment {
                CheckedNodePathSegment::Name(name) => {
                    VerificationPlanPathSegment::Name(name.to_string())
                }
                CheckedNodePathSegment::Node(_) => VerificationPlanPathSegment::Node(Box::new(
                    children
                        .next()
                        .and_then(Option::take)
                        .expect("each structural child has its fold result"),
                )),
                CheckedNodePathSegment::Index(_)
                | CheckedNodePathSegment::Operand(_)
                | CheckedNodePathSegment::Dependency { .. } => {
                    unreachable!("structural_id emits only name and structural-node segments")
                }
            })
            .collect();
        Ok(Some(VerificationPlanNodeIdentity {
            package: identity.package.to_string(),
            path,
            ordinal: identity.ordinal,
        }))
    }
}

/// The input is the native structural_id producer's Name/Node form, never
/// an unresolved document or node-held identity.
#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub(super) fn from_structural(identity: &CheckedNodeId) -> VerificationPlanNodeIdentity {
    fold(&mut StructuralIdentity(PhantomData), identity)
        .unwrap_or_else(|never| match never {})
        .expect("a structural identity has a root result")
}

#[implements("FR-753-AC-3", "FR-356-AC-14")]
pub(super) fn write(plan: &VerificationPlan) -> Result<Vec<u8>, serde_json::Error> {
    let mut text = NodeText {
        bytes: Vec::new(),
        document: PhantomData,
    };
    let mut formatter = CompactFormatter;
    formatter
        .begin_object(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    text.field("format", &plan.format, true)?;
    text.field("package", &plan.package, false)?;
    text.field("plan", &plan.plan, false)?;
    text.field("profile", &plan.profile, false)?;
    text.key("nodes", false)?;
    formatter
        .begin_array(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    for (index, node) in plan.nodes.iter().enumerate() {
        formatter
            .begin_array_value(&mut text.bytes, index == 0)
            .map_err(serde_json::Error::io)?;
        formatter
            .begin_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.field("name", &node.name, true)?;
        text.key("claim", false)?;
        formatter
            .begin_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.key("node", true)?;
        fold(&mut text, JsonAction::Identity(&node.claim.node))?;
        formatter
            .end_object_value(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.field("occurrence", &node.claim.occurrence, false)?;
        formatter
            .end_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        formatter
            .end_object_value(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        text.field("method", &node.method, false)?;
        text.field("domain", &node.domain, false)?;
        if let Some(bound) = &node.bound {
            text.field("bound", bound, false)?;
        }
        formatter
            .end_object(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
        formatter
            .end_array_value(&mut text.bytes)
            .map_err(serde_json::Error::io)?;
    }
    formatter
        .end_array(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    formatter
        .end_object_value(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    text.field("edges", &plan.edges, false)?;
    formatter
        .end_object(&mut text.bytes)
        .map_err(serde_json::Error::io)?;
    Ok(text.bytes)
}

#[derive(Default)]
struct IdentityParts {
    package: Option<String>,
    path: Option<Vec<VerificationPlanPathSegment>>,
    ordinal: Option<u64>,
}

enum ReadIdentity<'d> {
    Open(NodeRef<'d>),
    Field(&'d str, NodeRef<'d>),
    Segment(NodeRef<'d>),
}

enum IdentityFrame {
    Close,
    AppendNode,
    Done,
}

struct IdentityReader<'d> {
    pending: Vec<IdentityParts>,
    result: Option<VerificationPlanNodeIdentity>,
    document: PhantomData<NodeRef<'d>>,
}

impl IdentityReader<'_> {
    fn current(&mut self) -> Result<&mut IdentityParts, VerificationPlanRefusal> {
        self.pending
            .last_mut()
            .ok_or_else(|| invalid("missing identity frame"))
    }

    fn push(&mut self, value: VerificationPlanPathSegment) -> Result<(), VerificationPlanRefusal> {
        self.current()?
            .path
            .as_mut()
            .ok_or_else(|| invalid("missing identity path"))?
            .push(value);
        Ok(())
    }
}

impl<'d> Fold for IdentityReader<'d> {
    type Node = ReadIdentity<'d>;
    type Frame = IdentityFrame;
    type Out = ();
    type Err = VerificationPlanRefusal;

    #[implements("FR-753-AC-5")]
    fn enter(
        &mut self,
        node: ReadIdentity<'d>,
        children: &mut Kids<'_, '_, ReadIdentity<'d>>,
    ) -> Result<Entered<IdentityFrame, ()>, VerificationPlanRefusal> {
        let frame = match node {
            ReadIdentity::Open(node) => {
                let members = object(node)?;
                self.pending.push(IdentityParts::default());
                children.extend(members.map(|(name, value)| ReadIdentity::Field(name, value)));
                IdentityFrame::Close
            }
            ReadIdentity::Field(name, value) => {
                let result = match name {
                    "package" => fixed(value).and_then(|value| {
                        self.current()?.package = Some(value);
                        Ok(())
                    }),
                    "ordinal" => fixed(value).and_then(|value| {
                        self.current()?.ordinal = Some(value);
                        Ok(())
                    }),
                    "path" => array(value).and_then(|items| {
                        self.current()?.path = Some(Vec::new());
                        children.extend(items.map(ReadIdentity::Segment));
                        Ok(())
                    }),
                    _ => Err(invalid(format!("unknown field `{name}` in plan identity"))),
                };
                if let Err(error) = result {
                    return Err(error);
                }
                IdentityFrame::Done
            }
            ReadIdentity::Segment(node) => match node.node() {
                Node::String(name) => {
                    if let Err(error) = self.push(VerificationPlanPathSegment::Name(name.into())) {
                        return Err(error);
                    }
                    IdentityFrame::Done
                }
                Node::Object(_) => {
                    children.push(ReadIdentity::Open(node));
                    IdentityFrame::AppendNode
                }
                _ => return Err(invalid(
                    "data did not match any variant of untagged enum VerificationPlanPathSegment",
                )),
            },
        };
        Ok(Entered::Open(frame))
    }

    #[implements("FR-753-AC-5")]
    fn exit(
        &mut self,
        frame: IdentityFrame,
        _children: &mut [()],
    ) -> Result<(), VerificationPlanRefusal> {
        let result = match frame {
            IdentityFrame::Done => Ok(()),
            IdentityFrame::AppendNode => self
                .result
                .take()
                .ok_or_else(|| invalid("missing completed identity"))
                .and_then(|node| self.push(VerificationPlanPathSegment::Node(Box::new(node)))),
            IdentityFrame::Close => self
                .pending
                .pop()
                .ok_or_else(|| invalid("missing identity frame"))
                .and_then(|parts| {
                    self.result = Some(VerificationPlanNodeIdentity {
                        package: missing(parts.package, "package")?,
                        path: missing(parts.path, "path")?,
                        ordinal: missing(parts.ordinal, "ordinal")?,
                    });
                    Ok(())
                }),
        };
        match result {
            Ok(()) => Ok(()),
            Err(error) => Err(error),
        }
    }
}

#[implements("FR-753-AC-5")]
fn read_identity(
    node: NodeRef<'_>,
) -> Result<VerificationPlanNodeIdentity, VerificationPlanRefusal> {
    let mut reader = IdentityReader {
        pending: Vec::new(),
        result: None,
        document: PhantomData,
    };
    fold(&mut reader, ReadIdentity::Open(node))?;
    reader
        .result
        .ok_or_else(|| invalid("missing root identity"))
}

// These types have schema-fixed depth. Writing the arena's original numeric
// tokens avoids converting a u64 through an IEEE754 canonical number.
#[implements("FR-753-AC-5")]
fn fixed<T: DeserializeOwned>(node: NodeRef<'_>) -> Result<T, VerificationPlanRefusal> {
    let mut text = NodeText {
        bytes: Vec::new(),
        document: PhantomData,
    };
    fold(&mut text, JsonAction::Value(node)).map_err(|error| invalid(error.to_string()))?;
    serde_json::from_slice(&text.bytes).map_err(|error| invalid(error.to_string()))
}

enum JsonAction<'d> {
    Value(NodeRef<'d>),
    Member(&'d str, NodeRef<'d>, bool),
    Element(NodeRef<'d>, bool),
    Identity(&'d VerificationPlanNodeIdentity),
    IdentitySegment(&'d VerificationPlanPathSegment, bool),
}

enum JsonFrame {
    Object,
    Array,
    Member,
    Element,
    Done,
    Identity(u64),
}

struct NodeText<'d> {
    bytes: Vec<u8>,
    document: PhantomData<NodeRef<'d>>,
}

impl NodeText<'_> {
    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn key(&mut self, name: &str, first: bool) -> Result<(), serde_json::Error> {
        let mut formatter = CompactFormatter;
        formatter
            .begin_object_key(&mut self.bytes, first)
            .map_err(serde_json::Error::io)?;
        serde_json::to_writer(&mut self.bytes, name)?;
        formatter
            .end_object_key(&mut self.bytes)
            .map_err(serde_json::Error::io)?;
        formatter
            .begin_object_value(&mut self.bytes)
            .map_err(serde_json::Error::io)
    }

    #[implements("FR-753-AC-3", "FR-356-AC-14")]
    fn field<T: Serialize + ?Sized>(
        &mut self,
        name: &str,
        value: &T,
        first: bool,
    ) -> Result<(), serde_json::Error> {
        self.key(name, first)?;
        serde_json::to_writer(&mut self.bytes, value)?;
        CompactFormatter
            .end_object_value(&mut self.bytes)
            .map_err(serde_json::Error::io)
    }
}

impl<'d> Fold for NodeText<'d> {
    type Node = JsonAction<'d>;
    type Frame = JsonFrame;
    type Out = ();
    type Err = serde_json::Error;

    #[implements("FR-753-AC-5", "FR-753-AC-3", "FR-356-AC-14")]
    fn enter(
        &mut self,
        node: JsonAction<'d>,
        children: &mut Kids<'_, '_, JsonAction<'d>>,
    ) -> Result<Entered<JsonFrame, ()>, serde_json::Error> {
        let mut formatter = CompactFormatter;
        let result =
            (|| -> Result<JsonFrame, serde_json::Error> {
                match node {
                    JsonAction::Identity(identity) => {
                        formatter
                            .begin_object(&mut self.bytes)
                            .map_err(serde_json::Error::io)?;
                        self.field("package", &identity.package, true)?;
                        self.key("path", false)?;
                        formatter
                            .begin_array(&mut self.bytes)
                            .map_err(serde_json::Error::io)?;
                        children.extend(identity.path.iter().enumerate().map(
                            |(index, segment)| JsonAction::IdentitySegment(segment, index == 0),
                        ));
                        Ok(JsonFrame::Identity(identity.ordinal))
                    }
                    JsonAction::IdentitySegment(segment, first) => {
                        formatter
                            .begin_array_value(&mut self.bytes, first)
                            .map_err(serde_json::Error::io)?;
                        match segment {
                            VerificationPlanPathSegment::Name(name) => {
                                serde_json::to_writer(&mut self.bytes, name)?
                            }
                            VerificationPlanPathSegment::Node(node) => {
                                children.push(JsonAction::Identity(node))
                            }
                        }
                        Ok(JsonFrame::Element)
                    }
                    JsonAction::Member(name, value, first) => {
                        formatter
                            .begin_object_key(&mut self.bytes, first)
                            .map_err(serde_json::Error::io)?;
                        serde_json::to_writer(&mut self.bytes, name)?;
                        formatter
                            .end_object_key(&mut self.bytes)
                            .map_err(serde_json::Error::io)?;
                        formatter
                            .begin_object_value(&mut self.bytes)
                            .map_err(serde_json::Error::io)?;
                        children.push(JsonAction::Value(value));
                        Ok(JsonFrame::Member)
                    }
                    JsonAction::Element(value, first) => {
                        formatter
                            .begin_array_value(&mut self.bytes, first)
                            .map_err(serde_json::Error::io)?;
                        children.push(JsonAction::Value(value));
                        Ok(JsonFrame::Element)
                    }
                    JsonAction::Value(value) => match value.node() {
                        Node::Object(members) => {
                            formatter
                                .begin_object(&mut self.bytes)
                                .map_err(serde_json::Error::io)?;
                            children.extend(members.enumerate().map(|(at, (name, value))| {
                                JsonAction::Member(name, value, at == 0)
                            }));
                            Ok(JsonFrame::Object)
                        }
                        Node::Array(items) => {
                            formatter
                                .begin_array(&mut self.bytes)
                                .map_err(serde_json::Error::io)?;
                            children.extend(
                                items
                                    .enumerate()
                                    .map(|(at, value)| JsonAction::Element(value, at == 0)),
                            );
                            Ok(JsonFrame::Array)
                        }
                        Node::Null => {
                            formatter
                                .write_null(&mut self.bytes)
                                .map_err(serde_json::Error::io)?;
                            Ok(JsonFrame::Done)
                        }
                        Node::Bool(value) => {
                            formatter
                                .write_bool(&mut self.bytes, value)
                                .map_err(serde_json::Error::io)?;
                            Ok(JsonFrame::Done)
                        }
                        Node::String(value) => {
                            serde_json::to_writer(&mut self.bytes, value)?;
                            Ok(JsonFrame::Done)
                        }
                        Node::Number(value) => {
                            formatter
                                .write_number_str(&mut self.bytes, value.text())
                                .map_err(serde_json::Error::io)?;
                            Ok(JsonFrame::Done)
                        }
                    },
                }
            })();
        match result {
            Ok(frame) => Ok(Entered::Open(frame)),
            Err(error) => Err(error),
        }
    }

    #[implements("FR-753-AC-5", "FR-753-AC-3", "FR-356-AC-14")]
    fn exit(&mut self, frame: JsonFrame, _children: &mut [()]) -> Result<(), serde_json::Error> {
        let mut formatter = CompactFormatter;
        let result = match frame {
            JsonFrame::Identity(ordinal) => {
                formatter
                    .end_array(&mut self.bytes)
                    .map_err(serde_json::Error::io)?;
                formatter
                    .end_object_value(&mut self.bytes)
                    .map_err(serde_json::Error::io)?;
                self.field("ordinal", &ordinal, false)?;
                formatter.end_object(&mut self.bytes)
            }
            JsonFrame::Object => formatter.end_object(&mut self.bytes),
            JsonFrame::Array => formatter.end_array(&mut self.bytes),
            JsonFrame::Member => formatter.end_object_value(&mut self.bytes),
            JsonFrame::Element => formatter.end_array_value(&mut self.bytes),
            JsonFrame::Done => Ok(()),
        };
        match result {
            Ok(()) => Ok(()),
            Err(error) => Err(serde_json::Error::io(error)),
        }
    }
}
