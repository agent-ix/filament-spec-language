// SPDX-License-Identifier: AGPL-3.0-or-later
//! The derived `Debug` form of a recursive type, written from a heap stack.
//!
//! A derived `Debug` recurses once per level of nesting. A type that writes
//! its form through [`debug_tree`] instead describes one node at a time as a
//! [`DebugNode`], and the nested nodes wait on an explicit stack, so a value
//! of any depth is written on a small fixed native stack. The text is the
//! derived text in the plain form (`{:?}`), the alternate form (`{:#?}`,
//! four spaces per level, a comma after every field) and the hexadecimal
//! forms of their values (`{:x?}`, `{:X?}`).

use alloc::format;
use alloc::vec::Vec;
use core::fmt;
use ix_trace_rs::implements;

/// One field of a node's derived `Debug` form.
pub enum DebugField<'a, N> {
    /// A value written by its own `Debug`.
    Value(&'a dyn fmt::Debug),
    /// A nested node.
    Node(N),
    /// A list of nested nodes, written as a derived `Vec` is: `[a, b]`.
    Nodes(Vec<N>),
}

/// One node of a recursive value as its derived `Debug` writes it.
pub struct DebugNode<'a, N> {
    name: &'static str,
    braced: bool,
    fields: Vec<(&'static str, DebugField<'a, N>)>,
}

impl<'a, N> DebugNode<'a, N> {
    /// A unit variant or struct: `Name`.
    pub fn unit(name: &'static str) -> Self {
        Self {
            name,
            braced: false,
            fields: Vec::new(),
        }
    }

    /// A tuple variant or struct: `Name(a, b)`.
    pub fn tuple(name: &'static str, fields: impl IntoIterator<Item = DebugField<'a, N>>) -> Self {
        Self {
            name,
            braced: false,
            fields: fields.into_iter().map(|field| ("", field)).collect(),
        }
    }

    /// A struct variant or struct: `Name { a: x, b: y }`.
    pub fn record(
        name: &'static str,
        fields: impl IntoIterator<Item = (&'static str, DebugField<'a, N>)>,
    ) -> Self {
        Self {
            name,
            braced: true,
            fields: fields.into_iter().collect(),
        }
    }
}

/// What remains to be written, last first.
enum Pending<'a, N> {
    Text(&'static str),
    /// A line break and `levels` of indent, in the alternate form only.
    Line(usize),
    /// A separator between plain-form items, `", "`, absent in the
    /// alternate form (whose items end with a comma instead).
    Separator,
    /// A comma after an alternate-form item.
    Comma,
    Value(&'a dyn fmt::Debug, usize),
    Node(N, usize),
}

/// Write `root` in its derived `Debug` form, `describe` giving each node.
///
/// # Errors
///
/// The formatter's error, as a derived `Debug` returns it.
#[implements("FR-356-AC-11")]
pub fn debug_tree<'a, N>(
    f: &mut fmt::Formatter<'_>,
    root: N,
    mut describe: impl FnMut(N) -> DebugNode<'a, N>,
) -> fmt::Result {
    let pretty = f.alternate();
    let mut pending = Vec::from([Pending::Node(root, 0)]);
    while let Some(next) = pending.pop() {
        match next {
            Pending::Text(text) => f.write_str(text)?,
            Pending::Line(levels) => {
                if pretty {
                    f.write_str("\n")?;
                    for _ in 0..levels {
                        f.write_str("    ")?;
                    }
                }
            }
            Pending::Separator => {
                if !pretty {
                    f.write_str(", ")?;
                }
            }
            Pending::Comma => {
                if pretty {
                    f.write_str(",")?;
                }
            }
            Pending::Value(value, level) => {
                if pretty {
                    // The value's own alternate form, each further line
                    // indented to this level.
                    let text = format!("{value:#?}");
                    for (at, line) in text.split('\n').enumerate() {
                        if at > 0 {
                            f.write_str("\n")?;
                            for _ in 0..level {
                                f.write_str("    ")?;
                            }
                        }
                        f.write_str(line)?;
                    }
                } else {
                    fmt::Debug::fmt(value, f)?;
                }
            }
            Pending::Node(node, level) => {
                let node = describe(node);
                f.write_str(node.name)?;
                if node.fields.is_empty() {
                    continue;
                }
                let mut parts = Vec::new();
                parts.push(Pending::Text(if node.braced { " {" } else { "(" }));
                let count = node.fields.len();
                for (at, (name, field)) in node.fields.into_iter().enumerate() {
                    parts.push(Pending::Line(level + 1));
                    if node.braced {
                        parts.push(Pending::Text(if at == 0 && !pretty { " " } else { "" }));
                        parts.push(Pending::Text(name));
                        parts.push(Pending::Text(": "));
                    }
                    match field {
                        DebugField::Value(value) => parts.push(Pending::Value(value, level + 1)),
                        DebugField::Node(child) => parts.push(Pending::Node(child, level + 1)),
                        DebugField::Nodes(children) if children.is_empty() => {
                            parts.push(Pending::Text("[]"));
                        }
                        DebugField::Nodes(children) => {
                            parts.push(Pending::Text("["));
                            let items = children.len();
                            for (index, child) in children.into_iter().enumerate() {
                                parts.push(Pending::Line(level + 2));
                                parts.push(Pending::Node(child, level + 2));
                                parts.push(Pending::Comma);
                                if index + 1 < items {
                                    parts.push(Pending::Separator);
                                }
                            }
                            parts.push(Pending::Line(level + 1));
                            parts.push(Pending::Text("]"));
                        }
                    }
                    parts.push(Pending::Comma);
                    if at + 1 < count {
                        parts.push(Pending::Separator);
                    }
                }
                parts.push(Pending::Line(level));
                parts.push(Pending::Text(if node.braced {
                    if pretty {
                        "}"
                    } else {
                        " }"
                    }
                } else {
                    ")"
                }));
                pending.extend(parts.into_iter().rev());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::string::String;
    use alloc::vec;
    use ix_trace_rs::trace;

    use super::*;

    /// A recursive type with every shape a derived `Debug` writes, and its
    /// derived mirror.
    #[derive(Debug)]
    enum Mirror {
        Leaf,
        Value(u32, Option<u8>),
        Pair(Box<Mirror>, Box<Mirror>),
        Many(Vec<Mirror>),
        Named {
            tag: &'static str,
            inner: Box<Mirror>,
            items: Vec<Mirror>,
        },
    }

    struct Hand<'m>(&'m Mirror);

    impl fmt::Debug for Hand<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            debug_tree(f, self.0, |node| match node {
                Mirror::Leaf => DebugNode::unit("Leaf"),
                Mirror::Value(number, small) => DebugNode::tuple(
                    "Value",
                    [DebugField::Value(number), DebugField::Value(small)],
                ),
                Mirror::Pair(left, right) => DebugNode::tuple(
                    "Pair",
                    [DebugField::Node(&**left), DebugField::Node(&**right)],
                ),
                Mirror::Many(items) => {
                    DebugNode::tuple("Many", [DebugField::Nodes(items.iter().collect())])
                }
                Mirror::Named { tag, inner, items } => DebugNode::record(
                    "Named",
                    [
                        ("tag", DebugField::Value(tag)),
                        ("inner", DebugField::Node(&**inner)),
                        ("items", DebugField::Nodes(items.iter().collect())),
                    ],
                ),
            })
        }
    }

    fn sample() -> Mirror {
        Mirror::Named {
            tag: "t",
            inner: Box::new(Mirror::Pair(
                Box::new(Mirror::Value(255, Some(10))),
                Box::new(Mirror::Many(vec![Mirror::Leaf, Mirror::Many(Vec::new())])),
            )),
            items: vec![Mirror::Value(1, None), Mirror::Leaf],
        }
    }

    /// The written form equals the derived one in the plain, alternate and
    /// hexadecimal forms.
    #[trace("FR-356-AC-11")]
    #[test]
    fn the_tree_is_written_as_derive_writes_it() {
        let mirror = sample();
        let hand = Hand(&mirror);
        assert_eq!(format!("{hand:?}"), format!("{mirror:?}"));
        assert_eq!(format!("{hand:#?}"), format!("{mirror:#?}"));
        assert_eq!(format!("{hand:x?}"), format!("{mirror:x?}"));
        assert_eq!(format!("{hand:X?}"), format!("{mirror:X?}"));
    }

    /// A tree 100,000 deep is written on a 512 KiB stack.
    #[trace("FR-356-AC-11")]
    #[test]
    fn a_deep_tree_is_written_on_a_small_stack() {
        let text = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut mirror = Mirror::Leaf;
                for _ in 0..100_000 {
                    mirror = Mirror::Pair(Box::new(mirror), Box::new(Mirror::Leaf));
                }
                let text: String = format!("{:?}", Hand(&mirror));
                // The mirror's own drop recurses; take it apart by hand.
                let mut pending = vec![mirror];
                while let Some(node) = pending.pop() {
                    if let Mirror::Pair(left, right) = node {
                        pending.push(*left);
                        pending.push(*right);
                    }
                }
                text
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
        assert_eq!(text.len(), 100_000 * "Pair(, Leaf)".len() + "Leaf".len());
    }
}
