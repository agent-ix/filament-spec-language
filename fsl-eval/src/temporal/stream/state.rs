// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state form of a [`ClauseStream`]: canonical JSON bytes.
//!
//! A residual ([`Res`]) nests as deep as the formula does, so the state form
//! is written as text from an explicit stack and read back from the
//! reader's arena tree, never through a recursive serde path or a
//! `serde_json::Value` (ADR-030 D-1.1, D-4.5). The JSON is the shape the
//! derived serde encoding gave: externally tagged variants (`{"Not": ...}`),
//! unit variants as strings, tuples as arrays, members by name in name
//! order, counts as exact decimal integers of any `u64`.

use std::collections::VecDeque;

use filament_canonical::{Items, Node, NodeRef};

use super::{Carry, ClauseStream, Ended, Open, Res};
use crate::temporal::engine::Tri;

/// Every field of the stream's state form, named as the form names it.
const FIELDS: [&str; 11] = [
    "admitted",
    "carries",
    "cells",
    "failed",
    "insufficient",
    "len",
    "opens",
    "stopped",
    "unknown",
    "violated",
    "window_limit",
];
const MONITOR_FIELDS: [&str; 12] = [
    "admitted",
    "carries",
    "cells",
    "failed",
    "insufficient",
    "len",
    "monitor_opens",
    "opens",
    "stopped",
    "unknown",
    "violated",
    "window_limit",
];

/// One pending step of writing a residual.
enum Step<'a> {
    Value(&'a Res),
    Text(&'static str),
}

/// The state form's text, written in member-name order (the order the
/// derived encoding's map gave). Counts are decimal text, so a count of any
/// `u64` is written exactly; every name and string is fixed ASCII.
struct Out(Vec<u8>);

impl Out {
    fn text(&mut self, text: &str) {
        self.0.extend_from_slice(text.as_bytes());
    }

    fn count(&mut self, value: u64) {
        self.text(&value.to_string());
    }

    fn optional(&mut self, value: Option<u64>) {
        match value {
            Some(value) => self.count(value),
            None => self.text("null"),
        }
    }

    fn flag(&mut self, value: bool) {
        self.text(if value { "true" } else { "false" });
    }

    /// `items` as an array, each written by `item`.
    fn array<T>(&mut self, items: impl IntoIterator<Item = T>, mut item: impl FnMut(&mut Self, T)) {
        self.text("[");
        for (index, value) in items.into_iter().enumerate() {
            if index > 0 {
                self.text(",");
            }
            item(self, value);
        }
        self.text("]");
    }

    /// `root` as one JSON value, from an explicit stack.
    fn res(&mut self, root: &Res) {
        let mut steps = vec![Step::Value(root)];
        while let Some(step) = steps.pop() {
            let res = match step {
                Step::Text(text) => {
                    self.text(text);
                    continue;
                }
                Step::Value(res) => res,
            };
            match res {
                Res::Tri(value) => {
                    self.text("{\"Tri\":\"");
                    self.text(tri_name(*value));
                    self.text("\"}");
                }
                Res::Not(inner) => {
                    self.text("{\"Not\":");
                    steps.push(Step::Text("}"));
                    steps.push(Step::Value(inner));
                }
                Res::And(parts) | Res::Or(parts) => {
                    self.text(if matches!(res, Res::And(_)) {
                        "{\"And\":["
                    } else {
                        "{\"Or\":["
                    });
                    steps.push(Step::Text("]}"));
                    for (index, part) in parts.iter().enumerate().rev() {
                        steps.push(Step::Value(part));
                        if index > 0 {
                            steps.push(Step::Text(","));
                        }
                    }
                }
                Res::Scan { node, lower, upper } => {
                    self.text("{\"Scan\":{\"lower\":");
                    self.count(*lower);
                    self.text(",\"node\":");
                    self.count(*node as u64);
                    self.text(",\"upper\":");
                    self.optional(*upper);
                    self.text("}}");
                }
            }
        }
    }

    fn list<'a>(&mut self, cells: impl IntoIterator<Item = &'a Res>) {
        self.array(cells, Self::res);
    }

    fn carry(&mut self, carry: &Carry) {
        match carry {
            Carry::None => self.text("\"None\""),
            Carry::Window { witness, guard } => {
                self.text("{\"Window\":{\"guard\":");
                self.list(guard);
                self.text(",\"witness\":");
                self.list(witness);
                self.text("}}");
            }
            Carry::Running {
                witness,
                guard,
                value,
            } => {
                self.text("{\"Running\":{\"guard\":");
                self.list(guard);
                self.text(",\"value\":");
                match value {
                    Some(res) => self.res(res),
                    None => self.text("null"),
                }
                self.text(",\"witness\":");
                self.list(witness);
                self.text("}}");
            }
        }
    }

    fn stream(&mut self, stream: &ClauseStream) {
        self.text("{\"admitted\":");
        self.flag(stream.admitted);
        self.text(",\"carries\":");
        self.array(&stream.carries, Self::carry);
        self.text(",\"cells\":");
        self.list(&stream.cells);
        self.text(",\"failed\":");
        self.flag(matches!(stream.ended, Some(Ended::Fault(_))));
        self.text(",\"insufficient\":");
        match &stream.insufficient {
            Some(short) => {
                self.text("[");
                self.count(short.at.index());
                self.text(",");
                self.count(short.atom.index() as u64);
                self.text(",");
                self.count(short.data.count);
                self.text(",");
                self.count(short.data.min_count);
                self.text("]");
            }
            None => self.text("null"),
        }
        self.text(",\"len\":");
        self.count(stream.len);
        if let Some(opens) = &stream.monitor_opens {
            self.text(",\"monitor_opens\":");
            self.array(opens, Self::open);
        }
        self.text(",\"opens\":");
        self.array(&stream.opens, Self::open);
        self.text(",\"stopped\":");
        self.optional(stream.stopped);
        self.text(",\"unknown\":");
        self.flag(stream.unknown);
        self.text(",\"violated\":");
        self.optional(stream.violated);
        self.text(",\"window_limit\":");
        match &stream.ended {
            Some(Ended::WindowLimit(limit)) => {
                self.text("[");
                self.count(limit.limit);
                self.text(",");
                self.count(limit.value);
                self.text(",");
                self.count(limit.position.index());
                self.text("]");
            }
            _ => self.text("null"),
        }
        self.text("}");
    }

    fn open(&mut self, open: &Open) {
        self.text("{\"first\":");
        self.count(open.first);
        self.text(",\"res\":");
        self.res(&open.res);
        self.text("}");
    }
}

fn tri_name(value: Tri) -> &'static str {
    match value {
        Tri::False => "False",
        Tri::Unknown => "Unknown",
        Tri::True => "True",
    }
}

/// The bytes of `stream`'s state form: the JSON the derived serde encoding
/// wrote, with members in name order and every count exact.
pub(super) fn encode(stream: &ClauseStream) -> Vec<u8> {
    let mut out = Out(Vec::new());
    out.stream(stream);
    out.0
}

/// The decoded state form, before it is checked against a clause.
pub(super) struct Carried {
    pub(super) cells: Vec<Res>,
    pub(super) carries: Vec<Carry>,
    pub(super) len: u64,
    pub(super) opens: Vec<Open>,
    pub(super) monitor_opens: Option<Vec<Open>>,
    pub(super) violated: Option<u64>,
    pub(super) unknown: bool,
    pub(super) admitted: bool,
    pub(super) stopped: Option<u64>,
    pub(super) insufficient: Option<(u64, usize, u64, u64)>,
    pub(super) window_limit: Option<(u64, u64, u64)>,
    pub(super) failed: bool,
}

fn count(node: NodeRef<'_>) -> Option<u64> {
    match node.node() {
        Node::Number(number) => number.text().parse().ok(),
        _ => None,
    }
}

fn optional(node: NodeRef<'_>) -> Option<Option<u64>> {
    match node.node() {
        Node::Null => Some(None),
        _ => count(node).map(Some),
    }
}

fn flag(node: NodeRef<'_>) -> Option<bool> {
    match node.node() {
        Node::Bool(value) => Some(value),
        _ => None,
    }
}

fn items(node: NodeRef<'_>) -> Option<Items<'_>> {
    match node.node() {
        Node::Array(items) => Some(items),
        _ => None,
    }
}

/// The one member of an object of exactly one member.
fn only_member(node: NodeRef<'_>) -> Option<(&str, NodeRef<'_>)> {
    match node.node() {
        Node::Object(mut members) if members.len() == 1 => members.next(),
        _ => None,
    }
}

/// The members of an object named exactly `names`, in `names` order.
fn members<'d, const N: usize>(node: NodeRef<'d>, names: [&str; N]) -> Option<[NodeRef<'d>; N]> {
    let Node::Object(found) = node.node() else {
        return None;
    };
    if found.len() != N {
        return None;
    }
    let mut slots: [Option<NodeRef<'d>>; N] = [None; N];
    for (name, value) in found {
        let at = names.iter().position(|expected| *expected == name)?;
        slots[at] = Some(value);
    }
    let mut out = Vec::with_capacity(N);
    for slot in slots {
        out.push(slot?);
    }
    out.try_into().ok()
}

fn counts<const N: usize>(node: NodeRef<'_>) -> Option<[u64; N]> {
    let items = items(node)?;
    if items.len() != N {
        return None;
    }
    items
        .map(count)
        .collect::<Option<Vec<_>>>()?
        .try_into()
        .ok()
}

/// One residual being read: the join whose parts are still arriving, or a
/// negation waiting for its operand.
enum Frame<'d> {
    Not,
    Join {
        conj: bool,
        done: Vec<Res>,
        rest: Items<'d>,
    },
}

/// Read the residual at `root`, from an explicit stack.
fn read_res(root: NodeRef<'_>) -> Option<Res> {
    let mut frames: Vec<Frame<'_>> = Vec::new();
    let mut next = Some(root);
    let mut finished: Option<Res> = None;
    loop {
        if let Some(node) = next.take() {
            let (tag, body) = only_member(node)?;
            match tag {
                "Tri" => {
                    let Node::String(name) = body.node() else {
                        return None;
                    };
                    finished = Some(Res::Tri(match name {
                        "False" => Tri::False,
                        "Unknown" => Tri::Unknown,
                        "True" => Tri::True,
                        _ => return None,
                    }));
                }
                "Scan" => {
                    let [node, lower, upper] = members(body, ["node", "lower", "upper"])?;
                    finished = Some(Res::Scan {
                        node: usize::try_from(count(node)?).ok()?,
                        lower: count(lower)?,
                        upper: optional(upper)?,
                    });
                }
                "Not" => {
                    frames.push(Frame::Not);
                    next = Some(body);
                    continue;
                }
                "And" | "Or" => {
                    let conj = tag == "And";
                    let mut rest = items(body)?;
                    match rest.next() {
                        Some(first) => {
                            frames.push(Frame::Join {
                                conj,
                                done: Vec::with_capacity(rest.len() + 1),
                                rest,
                            });
                            next = Some(first);
                            continue;
                        }
                        None => {
                            finished = Some(if conj {
                                Res::And(Vec::new())
                            } else {
                                Res::Or(Vec::new())
                            });
                        }
                    }
                }
                _ => return None,
            }
        }
        let res = finished.take()?;
        match frames.pop() {
            None => return Some(res),
            Some(Frame::Not) => finished = Some(Res::Not(Box::new(res))),
            Some(Frame::Join {
                conj,
                mut done,
                mut rest,
            }) => {
                done.push(res);
                match rest.next() {
                    Some(part) => {
                        frames.push(Frame::Join { conj, done, rest });
                        next = Some(part);
                    }
                    None => {
                        finished = Some(if conj { Res::And(done) } else { Res::Or(done) });
                    }
                }
            }
        }
    }
}

fn read_list(node: NodeRef<'_>) -> Option<VecDeque<Res>> {
    items(node)?.map(read_res).collect()
}

fn read_carry(node: NodeRef<'_>) -> Option<Carry> {
    if let Node::String(name) = node.node() {
        return (name == "None").then_some(Carry::None);
    }
    let (tag, body) = only_member(node)?;
    match tag {
        "Window" => {
            let [witness, guard] = members(body, ["witness", "guard"])?;
            Some(Carry::Window {
                witness: read_list(witness)?,
                guard: read_list(guard)?,
            })
        }
        "Running" => {
            let [witness, guard, value] = members(body, ["witness", "guard", "value"])?;
            Some(Carry::Running {
                witness: read_list(witness)?,
                guard: read_list(guard)?,
                value: match value.node() {
                    Node::Null => None,
                    _ => Some(read_res(value)?),
                },
            })
        }
        _ => None,
    }
}

fn read_open(node: NodeRef<'_>) -> Option<Open> {
    let [first, res] = members(node, ["first", "res"])?;
    Some(Open {
        first: count(first)?,
        res: read_res(res)?,
    })
}

/// The state form `bytes` hold; `None` when they are not one.
pub(super) fn decode(bytes: &[u8]) -> Option<Carried> {
    let document = filament_canonical::read(bytes, u64::try_from(bytes.len()).ok()?).ok()?;
    let (fields, monitor_opens) = if let Some(
        [admitted, carries, cells, failed, insufficient, len, monitor, opens, stopped, unknown, violated, window_limit],
    ) = members(document.root(), MONITOR_FIELDS)
    {
        (
            [
                admitted,
                carries,
                cells,
                failed,
                insufficient,
                len,
                opens,
                stopped,
                unknown,
                violated,
                window_limit,
            ],
            Some(items(monitor)?.map(read_open).collect::<Option<_>>()?),
        )
    } else {
        (members(document.root(), FIELDS)?, None)
    };
    let [admitted, carries, cells, failed, insufficient, len, opens, stopped, unknown, violated, window_limit] =
        fields;
    Some(Carried {
        cells: read_list(cells)?.into(),
        carries: items(carries)?.map(read_carry).collect::<Option<_>>()?,
        len: count(len)?,
        opens: items(opens)?.map(read_open).collect::<Option<_>>()?,
        monitor_opens,
        violated: optional(violated)?,
        unknown: flag(unknown)?,
        admitted: flag(admitted)?,
        stopped: optional(stopped)?,
        insufficient: match insufficient.node() {
            Node::Null => None,
            _ => {
                let [at, atom, held, min_count] = counts(insufficient)?;
                Some((at, usize::try_from(atom).ok()?, held, min_count))
            }
        },
        window_limit: match window_limit.node() {
            Node::Null => None,
            _ => {
                let [limit, value, position] = counts(window_limit)?;
                Some((limit, value, position))
            }
        },
        failed: flag(failed)?,
    })
}
