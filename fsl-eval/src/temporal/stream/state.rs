// SPDX-License-Identifier: AGPL-3.0-or-later
//! The state form of a [`ClauseStream`]: canonical JSON bytes.
//!
//! A residual ([`Res`]) nests as deep as the formula does, so the state form
//! is written as events from an explicit stack and read back from the
//! reader's arena tree, never through a recursive serde path or a
//! `serde_json::Value` (ADR-030 D-1.1, D-4.5). The JSON is the shape the
//! derived serde encoding gave: externally tagged variants (`{"Not": ...}`),
//! unit variants as strings, tuples as arrays, members by name.

use std::collections::VecDeque;

use quire_canonical::{Items, Limits, Node, NodeRef, Writer};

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

type Written = Result<(), quire_canonical::Error>;

/// One pending step of writing a residual.
enum Step<'a> {
    Value(&'a Res),
    EndObject,
    EndArray,
}

/// Write `root` as one JSON value, from an explicit stack.
fn write_res(writer: &mut Writer<'_, Vec<u8>>, root: &Res) -> Written {
    let mut steps = vec![Step::Value(root)];
    while let Some(step) = steps.pop() {
        match step {
            Step::EndObject => writer.end_object()?,
            Step::EndArray => writer.end_array()?,
            Step::Value(res) => match res {
                Res::Tri(value) => {
                    writer.begin_object()?;
                    writer.name("Tri")?;
                    writer.string(tri_name(*value))?;
                    writer.end_object()?;
                }
                Res::Not(inner) => {
                    writer.begin_object()?;
                    writer.name("Not")?;
                    steps.push(Step::EndObject);
                    steps.push(Step::Value(inner));
                }
                Res::And(parts) | Res::Or(parts) => {
                    writer.begin_object()?;
                    writer.name(if matches!(res, Res::And(_)) {
                        "And"
                    } else {
                        "Or"
                    })?;
                    writer.begin_array()?;
                    steps.push(Step::EndObject);
                    steps.push(Step::EndArray);
                    steps.extend(parts.iter().rev().map(Step::Value));
                }
                Res::Scan { node, lower, upper } => {
                    writer.begin_object()?;
                    writer.name("Scan")?;
                    writer.begin_object()?;
                    writer.name("node")?;
                    write_count(writer, *node as u64)?;
                    writer.name("lower")?;
                    write_count(writer, *lower)?;
                    writer.name("upper")?;
                    write_optional(writer, *upper)?;
                    writer.end_object()?;
                    writer.end_object()?;
                }
            },
        }
    }
    Ok(())
}

fn tri_name(value: Tri) -> &'static str {
    match value {
        Tri::False => "False",
        Tri::Unknown => "Unknown",
        Tri::True => "True",
    }
}

fn write_count(writer: &mut Writer<'_, Vec<u8>>, value: u64) -> Written {
    writer.integer(i128::from(value))
}

fn write_optional(writer: &mut Writer<'_, Vec<u8>>, value: Option<u64>) -> Written {
    match value {
        Some(value) => write_count(writer, value),
        None => writer.null(),
    }
}

fn write_list<'a>(
    writer: &mut Writer<'_, Vec<u8>>,
    cells: impl IntoIterator<Item = &'a Res>,
) -> Written {
    writer.begin_array()?;
    for res in cells {
        write_res(writer, res)?;
    }
    writer.end_array()
}

fn write_carry(writer: &mut Writer<'_, Vec<u8>>, carry: &Carry) -> Written {
    match carry {
        Carry::None => writer.string("None"),
        Carry::Window { witness, guard } => {
            writer.begin_object()?;
            writer.name("Window")?;
            writer.begin_object()?;
            writer.name("witness")?;
            write_list(writer, witness)?;
            writer.name("guard")?;
            write_list(writer, guard)?;
            writer.end_object()?;
            writer.end_object()
        }
        Carry::Running {
            witness,
            guard,
            value,
        } => {
            writer.begin_object()?;
            writer.name("Running")?;
            writer.begin_object()?;
            writer.name("witness")?;
            write_list(writer, witness)?;
            writer.name("guard")?;
            write_list(writer, guard)?;
            writer.name("value")?;
            match value {
                Some(res) => write_res(writer, res)?,
                None => writer.null()?,
            }
            writer.end_object()?;
            writer.end_object()
        }
    }
}

fn write_stream(writer: &mut Writer<'_, Vec<u8>>, stream: &ClauseStream) -> Written {
    writer.begin_object()?;
    writer.name("cells")?;
    write_list(writer, &stream.cells)?;
    writer.name("carries")?;
    writer.begin_array()?;
    for carry in &stream.carries {
        write_carry(writer, carry)?;
    }
    writer.end_array()?;
    writer.name("len")?;
    write_count(writer, stream.len)?;
    writer.name("opens")?;
    writer.begin_array()?;
    for Open { first, res } in &stream.opens {
        writer.begin_object()?;
        writer.name("first")?;
        write_count(writer, *first)?;
        writer.name("res")?;
        write_res(writer, res)?;
        writer.end_object()?;
    }
    writer.end_array()?;
    writer.name("violated")?;
    write_optional(writer, stream.violated)?;
    writer.name("unknown")?;
    writer.bool(stream.unknown)?;
    writer.name("admitted")?;
    writer.bool(stream.admitted)?;
    writer.name("stopped")?;
    write_optional(writer, stream.stopped)?;
    writer.name("insufficient")?;
    match &stream.insufficient {
        Some(short) => {
            writer.begin_array()?;
            write_count(writer, short.at.index())?;
            write_count(writer, short.atom.index() as u64)?;
            write_count(writer, short.data.count)?;
            write_count(writer, short.data.min_count)?;
            writer.end_array()?;
        }
        None => writer.null()?,
    }
    writer.name("window_limit")?;
    match &stream.ended {
        Some(Ended::WindowLimit(limit)) => {
            writer.begin_array()?;
            write_count(writer, limit.limit)?;
            write_count(writer, limit.value)?;
            write_count(writer, limit.position.index())?;
            writer.end_array()?;
        }
        _ => writer.null()?,
    }
    writer.name("failed")?;
    writer.bool(matches!(stream.ended, Some(Ended::Fault(_))))?;
    writer.end_object()
}

/// The canonical bytes of `stream`'s state form; `None` when they cannot be
/// written (a count past 2^53, or memory).
pub(super) fn encode(stream: &ClauseStream) -> Option<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut writer = Writer::new(&mut bytes, Limits::new(u64::MAX));
    write_stream(&mut writer, stream).ok()?;
    writer.finish().ok()?;
    Some(bytes)
}

/// The decoded state form, before it is checked against a clause.
pub(super) struct Carried {
    pub(super) cells: Vec<Res>,
    pub(super) carries: Vec<Carry>,
    pub(super) len: u64,
    pub(super) opens: Vec<Open>,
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
    let document = quire_canonical::read(bytes, u64::try_from(bytes.len()).ok()?).ok()?;
    let [admitted, carries, cells, failed, insufficient, len, opens, stopped, unknown, violated, window_limit] =
        members(document.root(), FIELDS)?;
    Some(Carried {
        cells: read_list(cells)?.into(),
        carries: items(carries)?.map(read_carry).collect::<Option<_>>()?,
        len: count(len)?,
        opens: items(opens)?.map(read_open).collect::<Option<_>>()?,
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
