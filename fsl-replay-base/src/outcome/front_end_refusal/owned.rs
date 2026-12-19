// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native formatting of the compile dependency owner chain.

use std::fmt;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::{display_path, CompileRefusal, LibraryName, NestedRefusal};

/// A dependency message whose nested library prefixes are streamed in order.
pub(super) struct DependencyMessage<'a> {
    path: &'a [LibraryName],
    refusal: &'a NestedRefusal,
}

#[implements("FR-356-AC-14")]
/// The existing dependency display, retaining each enclosing library path.
pub(super) fn dependency_message<'a>(
    path: &'a [LibraryName],
    refusal: &'a NestedRefusal,
) -> DependencyMessage<'a> {
    DependencyMessage { path, refusal }
}

impl fmt::Display for DependencyMessage<'_> {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the library {} refused: ", display_path(self.path))?;
        let mut leaf = self.refusal.as_ref();
        while let CompileRefusal::Dependency { path, refusal } = leaf {
            write!(f, "the library {} refused: ", display_path(path))?;
            leaf = refusal;
        }
        fmt::Display::fmt(leaf, f)
    }
}

enum Shown<'a> {
    Refusal(&'a CompileRefusal),
    Nested(&'a NestedRefusal),
}

#[implements("FR-356-AC-14")]
fn show(f: &mut fmt::Formatter<'_>, root: Shown<'_>) -> fmt::Result {
    debug_tree(f, root, |node| match node {
        Shown::Nested(nested) => DebugNode::tuple(
            "NestedRefusal",
            [DebugField::Node(Shown::Refusal(nested.as_ref()))],
        ),
        Shown::Refusal(refusal) => match refusal {
            CompileRefusal::UnitList(value) => {
                DebugNode::tuple("UnitList", [DebugField::Value(value)])
            }
            CompileRefusal::Source(value) => DebugNode::tuple("Source", [DebugField::Value(value)]),
            CompileRefusal::SourceDiagnostics { diagnostics } => DebugNode::record(
                "SourceDiagnostics",
                [("diagnostics", DebugField::Value(diagnostics))],
            ),
            CompileRefusal::Forms { failure, region } => DebugNode::record(
                "Forms",
                [
                    ("failure", DebugField::Value(failure)),
                    ("region", DebugField::Value(region)),
                ],
            ),
            CompileRefusal::Intake { refusal, region } => DebugNode::record(
                "Intake",
                [
                    ("refusal", DebugField::Value(refusal)),
                    ("region", DebugField::Value(region)),
                ],
            ),
            CompileRefusal::OperationClause {
                operation,
                member,
                failure,
            } => DebugNode::record(
                "OperationClause",
                [
                    ("operation", DebugField::Value(operation)),
                    ("member", DebugField::Value(member)),
                    ("failure", DebugField::Value(failure)),
                ],
            ),
            CompileRefusal::TypeInvariant {
                clause,
                member,
                failure,
            } => DebugNode::record(
                "TypeInvariant",
                [
                    ("clause", DebugField::Value(clause)),
                    ("member", DebugField::Value(member)),
                    ("failure", DebugField::Value(failure)),
                ],
            ),
            CompileRefusal::Profile { refusals, region } => DebugNode::record(
                "Profile",
                [
                    ("refusals", DebugField::Value(refusals)),
                    ("region", DebugField::Value(region)),
                ],
            ),
            CompileRefusal::Extension(value) => {
                DebugNode::tuple("Extension", [DebugField::Value(value)])
            }
            CompileRefusal::Assembly { refusal } => DebugNode::record(
                "Assembly",
                [
                    ("refusal", DebugField::Value(refusal)),
                    ("regions", DebugField::Value(refusal.regions())),
                ],
            ),
            CompileRefusal::Check { refusals } => {
                DebugNode::record("Check", [("refusals", DebugField::Value(refusals))])
            }
            CompileRefusal::CheckerRefusalCustody { graph } => DebugNode::record(
                "CheckerRefusalCustody",
                [("graph", DebugField::Value(graph))],
            ),
            CompileRefusal::DependencyInput(value) => {
                DebugNode::tuple("DependencyInput", [DebugField::Value(value)])
            }
            CompileRefusal::Import { refusal, region } => DebugNode::record(
                "Import",
                [
                    ("refusal", DebugField::Value(refusal)),
                    ("region", DebugField::Value(region)),
                ],
            ),
            CompileRefusal::Dependency { path, refusal } => DebugNode::record(
                "Dependency",
                [
                    ("path", DebugField::Value(path)),
                    ("refusal", DebugField::Node(Shown::Nested(refusal))),
                ],
            ),
            CompileRefusal::Link(value) => DebugNode::tuple("Link", [DebugField::Value(value)]),
            CompileRefusal::Emit(value, region) => DebugNode::tuple(
                "Emit",
                [DebugField::Value(value), DebugField::Value(region)],
            ),
            CompileRefusal::CanonicalIdentity(value) => {
                DebugNode::tuple("CanonicalIdentity", [DebugField::Value(value)])
            }
            CompileRefusal::Limit(value) => DebugNode::tuple("Limit", [DebugField::Value(value)]),
            CompileRefusal::Omitted(value) => {
                DebugNode::tuple("Omitted", [DebugField::Value(value)])
            }
        },
    })
}

impl fmt::Debug for CompileRefusal {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Refusal(self))
    }
}

impl fmt::Debug for NestedRefusal {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        show(f, Shown::Nested(self))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{ImportRefusal, LocatedAssemblyRefusal};
    use super::{CompileRefusal, LibraryName, NestedRefusal};
    use fsl_foundation::diagnostic::{LimitExceeded, RequestKind};
    use fsl_foundation::setting::Setting;
    use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
    use fsl_foundation::{NonEmptyVec, Span};
    use fsl_semantics::check::{AssemblyCause, AssemblyError, AssemblyRefusal};
    use ix_trace_rs::trace;
    use std::fmt::{self, Write};

    #[test]
    #[trace("FR-356-AC-14")]
    fn assembly_refusal_debug_keeps_prior_wire_shape() {
        let refusal = CompileRefusal::Assembly {
            refusal: LocatedAssemblyRefusal::new(
                AssemblyRefusal::new(NonEmptyVec::new(
                    AssemblyError {
                        cause: AssemblyCause::UnresolvedTypeName {
                            name: "Missing".to_owned(),
                        },
                        span: Span { start: 1, end: 2 },
                    },
                    [],
                )),
                |_| None,
            ),
        };
        assert_eq!(
            format!("{refusal:?}"),
            "Assembly { refusal: AssemblyRefusal { errors: [AssemblyError { cause: UnresolvedTypeName { name: \"Missing\" }, span: Span { start: 1, end: 2 } }] }, regions: [None] }"
        );
    }

    fn chain(depth: usize, leaf: CompileRefusal) -> CompileRefusal {
        let mut chain = leaf;
        for level in 0..depth {
            chain = CompileRefusal::Dependency {
                path: if level % 3 == 0 {
                    Vec::new()
                } else {
                    vec![
                        LibraryName::new(format!("library-{level}")).expect("library name"),
                        LibraryName::new("leaf/quoted\"\\").expect("second library name"),
                    ]
                },
                refusal: NestedRefusal::new(chain),
            };
        }
        chain
    }

    mod prior {
        #[derive(Debug)]
        #[allow(dead_code, reason = "derived Debug is the prior shallow oracle")]
        pub(super) enum CompileRefusal<'a> {
            Dependency {
                path: &'a Vec<super::LibraryName>,
                refusal: NestedRefusal<'a>,
            },
            Limit(&'a super::LimitExceeded),
            Omitted(&'a Vec<fsl_package_base::OmittedNode>),
            Import {
                refusal: &'a super::ImportRefusal,
                region: &'a Option<super::SourceRegion>,
            },
        }
        #[derive(Debug)]
        #[allow(dead_code, reason = "derived Debug is the prior shallow oracle")]
        pub(super) struct NestedRefusal<'a>(Box<CompileRefusal<'a>>);

        pub(super) fn view(refusal: &super::CompileRefusal) -> CompileRefusal<'_> {
            match refusal {
                super::CompileRefusal::Dependency { path, refusal } => CompileRefusal::Dependency {
                    path,
                    refusal: NestedRefusal(Box::new(view(refusal))),
                },
                super::CompileRefusal::Limit(limit) => CompileRefusal::Limit(limit),
                super::CompileRefusal::Omitted(nodes) => CompileRefusal::Omitted(nodes),
                super::CompileRefusal::Import { refusal, region } => {
                    CompileRefusal::Import { refusal, region }
                }
                other => panic!("oracle fixture does not contain {other:?}"),
            }
        }
        pub(super) fn nested(refusal: &super::CompileRefusal) -> NestedRefusal<'_> {
            NestedRefusal(Box::new(view(refusal)))
        }
        pub(super) fn display(
            refusal: &super::CompileRefusal,
            request: Option<super::RequestKind>,
        ) -> String {
            match refusal {
                super::CompileRefusal::Dependency { path, refusal } => format!(
                    "the library {} refused: {}",
                    super::super::display_path(path),
                    display(refusal, request),
                ),
                super::CompileRefusal::Limit(limit) => request.map_or_else(
                    || limit.to_string(),
                    |request| limit.render(request).to_string(),
                ),
                super::CompileRefusal::Omitted(nodes) => format!(
                    "the checked-package/v3 wire would omit {} node(s)",
                    nodes.len()
                ),
                super::CompileRefusal::Import { refusal, .. } => refusal.to_string(),
                other => panic!("oracle fixture does not contain {other:?}"),
            }
        }
    }

    #[test]
    #[trace("FR-356-AC-14", "FR-255-AC-2")]
    fn dependency_owned_operations_match_prior_shallow_bodies() {
        for depth in 0..12 {
            for leaf in [
                CompileRefusal::Limit(LimitExceeded::new(Setting::S1InputBytes, 13, 27)),
                CompileRefusal::Omitted(Vec::new()),
                CompileRefusal::Import {
                    refusal: ImportRefusal::MissingSelection {
                        identity: LibraryName::new("missing/library").expect("identity"),
                    },
                    region: Some(
                        SourceRegion::new(
                            RawSourceRef::new("test", "refusal.native").expect("source"),
                            3,
                            9,
                        )
                        .expect("region"),
                    ),
                },
            ] {
                let expected_code = leaf.code();
                let expected_cause = leaf.cause();
                let expected_stage = leaf.stage();
                let expected_selection = leaf.selection();
                let expected_fields = leaf.fields();
                let expected_region = leaf.region().cloned();
                let expected_limit = leaf.limit().map(|limit| limit.setting());
                let chain = chain(depth, leaf);
                let oracle = prior::view(&chain);
                assert_eq!(format!("{chain:?}"), format!("{oracle:?}"));
                assert_eq!(format!("{chain:#?}"), format!("{oracle:#?}"));
                assert_eq!(format!("{chain:x?}"), format!("{oracle:x?}"));
                assert_eq!(format!("{chain:X?}"), format!("{oracle:X?}"));
                assert_eq!(format!("{chain:#x?}"), format!("{oracle:#x?}"));
                assert_eq!(format!("{chain:#X?}"), format!("{oracle:#X?}"));
                assert_eq!(chain.to_string(), prior::display(&chain, None));
                assert_eq!(
                    chain.render_for(RequestKind::Replay),
                    prior::display(&chain, Some(RequestKind::Replay))
                );
                assert_eq!(chain.code(), expected_code);
                assert_eq!(chain.cause(), expected_cause);
                assert_eq!(chain.stage(), expected_stage);
                assert_eq!(chain.selection(), expected_selection);
                assert_eq!(chain.fields(), expected_fields);
                assert_eq!(chain.region(), expected_region.as_ref());
                assert_eq!(chain.limit().map(|limit| limit.setting()), expected_limit);
                let nested = NestedRefusal::new(chain);
                let oracle = prior::nested(nested.as_ref());
                assert_eq!(format!("{nested:?}"), format!("{oracle:?}"));
                assert_eq!(format!("{nested:#?}"), format!("{oracle:#?}"));
                assert_eq!(format!("{nested:x?}"), format!("{oracle:x?}"));
                assert_eq!(format!("{nested:X?}"), format!("{oracle:X?}"));
                assert_eq!(format!("{nested:#x?}"), format!("{oracle:#x?}"));
                assert_eq!(format!("{nested:#X?}"), format!("{oracle:#X?}"));
                assert_eq!(nested.to_string(), prior::display(nested.as_ref(), None));
            }
        }
    }

    struct RefusingWriter(usize);
    impl Write for RefusingWriter {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.0 = self.0.checked_sub(text.len()).ok_or(fmt::Error)?;
            Ok(())
        }
    }

    #[test]
    #[trace("FR-356-AC-14")]
    fn dependency_owned_formatting_propagates_writer_failure() {
        let chain = chain(2, CompileRefusal::Omitted(Vec::new()));
        for allowance in [0, 1, 20, chain.to_string().len() - 1] {
            assert!(write!(RefusingWriter(allowance), "{chain:?}").is_err());
            assert!(write!(RefusingWriter(allowance), "{chain:#?}").is_err());
            assert!(write!(RefusingWriter(allowance), "{chain:x?}").is_err());
            assert!(write!(RefusingWriter(allowance), "{chain:X?}").is_err());
            assert!(write!(RefusingWriter(allowance), "{chain:#x?}").is_err());
            assert!(write!(RefusingWriter(allowance), "{chain:#X?}").is_err());
            assert!(write!(RefusingWriter(allowance), "{chain}").is_err());
        }
    }

    #[test]
    #[trace("FR-356-AC-14", "FR-255-AC-2")]
    fn dependency_owned_operations_complete_and_drop_100k_on_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let leaf = CompileRefusal::Limit(LimitExceeded::new(Setting::S1InputBytes, 13, 27));
                let expected_fields = leaf.fields();
                let chain = chain(100_000, leaf);
                let debug = format!("{chain:?}");
                assert_eq!(debug.matches("NestedRefusal(").count(), 100_000);
                let display = chain.to_string();
                assert_eq!(display.matches(" refused: ").count(), 100_000);
                let rendered = chain.render_for(RequestKind::Replay);
                assert_eq!(rendered.matches(" refused: ").count(), 100_000);
                assert_eq!(
                    chain.limit().expect("leaf limit").setting(),
                    Setting::S1InputBytes
                );
                assert_eq!(chain.code(), fsl_foundation::Code::StageLimitExceeded);
                assert_eq!(
                    chain.stage(),
                    crate::outcome::spine_stage::SpineStage::Source
                );
                assert!(chain.cause().is_some());
                assert_eq!(chain.fields(), expected_fields);
                assert!(chain.selection().is_none());
                assert!(chain.region().is_none());
                let nested = NestedRefusal::new(chain);
                assert_eq!(
                    format!("{nested:?}").matches("NestedRefusal(").count(),
                    100_001
                );
                assert_eq!(nested.to_string(), display);
            })
            .expect("small-stack worker starts")
            .join()
            .expect("native operations and owner cleanup complete");
    }
}
