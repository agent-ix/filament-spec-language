// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statement operations preserve binding order without recursive aggregates.

use core::fmt;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::Statement;

enum Pair<'a> {
    Statement(&'a Statement, &'a Statement),
    Binding(&'a (&'static str, Statement), &'a (&'static str, Statement)),
}

impl PartialEq for Statement {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![Pair::Statement(self, other)];
        while let Some(pair) = pending.pop() {
            let (left, right) = match pair {
                Pair::Statement(left, right) => (left, right),
                Pair::Binding(left, right) => {
                    if left.0 != right.0 {
                        return false;
                    }
                    pending.push(Pair::Statement(&left.1, &right.1));
                    continue;
                }
            };
            match (left, right) {
                (Self::Text(left), Self::Text(right)) if left == right => {}
                (Self::Ref(left), Self::Ref(right)) if left == right => {}
                (
                    Self::Formula {
                        root: left_root,
                        nodes: left_nodes,
                    },
                    Self::Formula {
                        root: right_root,
                        nodes: right_nodes,
                    },
                ) if left_root == right_root && left_nodes == right_nodes => {}
                (
                    Self::Exact {
                        kind: left_kind,
                        ty: left_ty,
                        text: left_text,
                    },
                    Self::Exact {
                        kind: right_kind,
                        ty: right_ty,
                        text: right_text,
                    },
                ) if left_kind == right_kind && left_ty == right_ty && left_text == right_text => {}
                (Self::Aggregate(left), Self::Aggregate(right)) if left.len() == right.len() => {
                    pending.extend(
                        left.iter()
                            .zip(right)
                            .rev()
                            .map(|(left, right)| Pair::Binding(left, right)),
                    )
                }
                _ => return false,
            }
        }
        true
    }
}

enum Shown<'a> {
    Statement(&'a Statement),
    Binding(&'a (&'static str, Statement)),
}

impl fmt::Debug for Statement {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, Shown::Statement(self), |node| match node {
            Shown::Binding(binding) => DebugNode::tuple(
                "",
                [
                    DebugField::Value(&binding.0),
                    DebugField::Node(Shown::Statement(&binding.1)),
                ],
            ),
            Shown::Statement(statement) => match statement {
                Self::Text(text) => DebugNode::tuple("Text", [DebugField::Value(text)]),
                Self::Ref(key) => DebugNode::tuple("Ref", [DebugField::Value(key)]),
                Self::Formula { root, nodes } => DebugNode::record(
                    "Formula",
                    [
                        ("root", DebugField::Value(root)),
                        ("nodes", DebugField::Value(nodes)),
                    ],
                ),
                Self::Exact { kind, ty, text } => DebugNode::record(
                    "Exact",
                    [
                        ("kind", DebugField::Value(kind)),
                        ("ty", DebugField::Value(ty)),
                        ("text", DebugField::Value(text)),
                    ],
                ),
                Self::Aggregate(bindings) => DebugNode::tuple(
                    "Aggregate",
                    [DebugField::Nodes(
                        bindings.iter().map(Shown::Binding).collect(),
                    )],
                ),
            },
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{NodeKey, PathSegment};
    use ix_trace_rs::trace;

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Derived {
        Text(String),
        Ref(NodeKey),
        Formula {
            root: NodeKey,
            nodes: Vec<NodeKey>,
        },
        Exact {
            kind: &'static str,
            ty: NodeKey,
            text: String,
        },
        Aggregate(Vec<(&'static str, Self)>),
    }

    fn mirrored(value: &Statement) -> Derived {
        match value {
            Statement::Text(text) => Derived::Text(text.clone()),
            Statement::Ref(key) => Derived::Ref(key.clone()),
            Statement::Formula { root, nodes } => Derived::Formula {
                root: root.clone(),
                nodes: nodes.clone(),
            },
            Statement::Exact { kind, ty, text } => Derived::Exact {
                kind,
                ty: ty.clone(),
                text: text.clone(),
            },
            Statement::Aggregate(bindings) => Derived::Aggregate(
                bindings
                    .iter()
                    .map(|(name, child)| (*name, mirrored(child)))
                    .collect(),
            ),
        }
    }

    fn key(name: &str) -> NodeKey {
        crate::check::test_exact::node_key_of(
            "test/statement",
            vec![PathSegment::Text(name.into())],
            0,
        )
        .expect("valid node identity")
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn statement_pairs_and_debug_match_the_prior_derived_contract() {
        let mut cases = vec![
            Statement::Text("escaped\"\\\n".into()),
            Statement::Text("different".into()),
            Statement::Ref(key("reference")),
            Statement::Ref(key("different-reference")),
            Statement::Formula {
                root: key("root"),
                nodes: vec![key("first"), key("second")],
            },
            Statement::Formula {
                root: key("different-root"),
                nodes: vec![key("first"), key("second")],
            },
            Statement::Formula {
                root: key("root"),
                nodes: vec![key("first"), key("different-second")],
            },
            Statement::Exact {
                kind: "rational",
                ty: key("type"),
                text: "2/3".into(),
            },
            Statement::Exact {
                kind: "integer",
                ty: key("type"),
                text: "2/3".into(),
            },
            Statement::Exact {
                kind: "rational",
                ty: key("different-type"),
                text: "2/3".into(),
            },
            Statement::Exact {
                kind: "rational",
                ty: key("type"),
                text: "3/4".into(),
            },
            Statement::Aggregate(Vec::new()),
        ];
        for depth in 0..10 {
            let generated = Statement::Aggregate(vec![
                ("head", Statement::Text(depth.to_string())),
                (
                    "tail",
                    cases
                        .last()
                        .expect("the fixture has prior statements")
                        .clone(),
                ),
            ]);
            cases.push(generated);
        }
        for left in &cases {
            let expected = mirrored(left);
            assert_eq!(format!("{left:?}"), format!("{expected:?}"));
            assert_eq!(format!("{left:#?}"), format!("{expected:#?}"));
            assert_eq!(format!("{left:x?}"), format!("{expected:x?}"));
            assert_eq!(format!("{left:X?}"), format!("{expected:X?}"));
            assert_eq!(format!("{left:#x?}"), format!("{expected:#x?}"));
            assert_eq!(format!("{left:#X?}"), format!("{expected:#X?}"));
            for right in &cases {
                assert_eq!(left == right, expected == mirrored(right));
            }
        }
        for (left, right) in [
            (
                Statement::Aggregate(vec![("a", Statement::Text("x".into()))]),
                Statement::Aggregate(vec![("b", Statement::Text("x".into()))]),
            ),
            (
                Statement::Exact {
                    kind: "integer",
                    ty: key("one"),
                    text: "2".into(),
                },
                Statement::Exact {
                    kind: "integer",
                    ty: key("two"),
                    text: "2".into(),
                },
            ),
        ] {
            assert_ne!(left, right);
        }
    }

    struct Count(usize);
    impl fmt::Write for Count {
        fn write_str(&mut self, value: &str) -> fmt::Result {
            if value == "Aggregate" {
                self.0 += 1;
            }
            Ok(())
        }
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn statement_actual_aggregates_compare_format_and_release_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value = Statement::Text("leaf".into());
                for _ in 0..100_000 {
                    value = Statement::Aggregate(vec![
                        ("head", Statement::Text("payload".into())),
                        ("nested", value),
                    ]);
                }
                let mut copied = value.clone();
                assert_eq!(value, copied);
                let mut count = Count(0);
                fmt::write(&mut count, format_args!("{copied:?}"))
                    .expect("native statement debug writes");
                assert_eq!(count.0, 100_000);
                let mut leaf = &mut copied;
                while let Statement::Aggregate(bindings) = leaf {
                    leaf = &mut bindings[1].1;
                }
                *leaf = Statement::Text("changed".into());
                assert_ne!(value, copied);
            })
            .expect("small-stack worker starts")
            .join()
            .expect("native operations and existing owner drains finish");
    }
}
