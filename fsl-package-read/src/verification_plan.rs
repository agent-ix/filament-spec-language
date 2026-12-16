// SPDX-License-Identifier: AGPL-3.0-or-later
//! Strict reader validation for FSL verification plans (FR-753).

use alloc::{collections::BTreeSet, string::String};
use fsl_package_base::CheckedPackage;
pub use fsl_package_base::{
    VerificationPlan, VerificationPlanClaim, VerificationPlanDeclarationKey, VerificationPlanEdge,
    VerificationPlanIdentity, VerificationPlanMethod, VerificationPlanNode,
    VerificationPlanNodeIdentity, VerificationPlanPathSegment, VerificationPlanSource,
    VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
};
use ix_trace_rs::implements;

pub(crate) mod native;

mod owner {
    pub trait Sealed {}
    impl Sealed for fsl_package_base::CheckedPackage {}
    impl Sealed for filament_contract_model::CheckedPackageV2 {}
}

/// An admitted source or wire package whose exact name binds a plan.
pub trait VerificationPlanPackage: owner::Sealed {
    /// The package's declared identity, without a derived identifier.
    fn verification_plan_package_name(&self) -> &str;
}

impl VerificationPlanPackage for CheckedPackage {
    fn verification_plan_package_name(&self) -> &str {
        self.checked().package_name()
    }
}

impl VerificationPlanPackage for filament_contract_model::CheckedPackageV2 {
    fn verification_plan_package_name(&self) -> &str {
        self.name()
    }
}

/// An S4 plan emission or strict-reader refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum VerificationPlanRefusal {
    /// The supplied document is malformed or violates the plan graph shape.
    #[error("invalid verification plan document: {reason}")]
    InvalidDocument {
        /// Parsing or validation failure.
        reason: String,
    },
    /// The document is bound to a different checked package.
    #[error("verification plan package identity mismatch: expected {expected:?}, got {actual:?}")]
    PackageIdentityMismatch {
        /// Identity of the package being executed.
        expected: String,
        /// Identity carried by the plan document.
        actual: String,
    },
}

/// Read and validate a plan document before any coordinator can execute it.
/// Unknown fields, an unsupported format, malformed graph edges and a package
/// identity mismatch are refused.
#[ix_trace_rs::string_edge]
#[implements("FR-753-AC-5")]
pub fn read_verification_plan(
    package: &(impl VerificationPlanPackage + ?Sized),
    document: &[u8],
) -> Result<VerificationPlan, VerificationPlanRefusal> {
    let plan = native::read(document)?;
    validate_verification_plan(package, &plan)?;
    Ok(plan)
}

/// Re-admit a typed verification plan before executing any step, using the
/// same format, package identity and graph checks as the document reader.
#[implements("FR-753-AC-5")]
pub fn validate_verification_plan(
    package: &(impl VerificationPlanPackage + ?Sized),
    plan: &VerificationPlan,
) -> Result<(), VerificationPlanRefusal> {
    if plan.format != VERIFICATION_PLAN_FORMAT {
        return Err(VerificationPlanRefusal::InvalidDocument {
            reason: alloc::format!("unsupported format {:?}", plan.format),
        });
    }
    let expected = package.verification_plan_package_name();
    if plan.package != expected {
        return Err(VerificationPlanRefusal::PackageIdentityMismatch {
            expected: expected.into(),
            actual: plan.package.clone(),
        });
    }
    validate_graph(plan)
}

#[ix_trace_rs::string_edge]
#[implements("FR-753-AC-5")]
fn validate_graph(plan: &VerificationPlan) -> Result<(), VerificationPlanRefusal> {
    let mut names = BTreeSet::new();
    for node in &plan.nodes {
        if node.name.is_empty() || !names.insert(node.name.as_str()) {
            return Err(VerificationPlanRefusal::InvalidDocument {
                reason: alloc::format!("empty or duplicate node name {:?}", node.name),
            });
        }
    }
    let mut edges = BTreeSet::new();
    for edge in &plan.edges {
        if edge.edge_type != "requires"
            || !names.contains(edge.from.as_str())
            || !names.contains(edge.to.as_str())
            || edge.from == edge.to
            || !edges.insert((edge.from.as_str(), edge.to.as_str()))
        {
            return Err(VerificationPlanRefusal::InvalidDocument {
                reason: alloc::format!("invalid requires edge {:?} -> {:?}", edge.from, edge.to),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::term_scan::deep::{on_small_stack, DEPTH};
    use alloc::format;
    use ix_trace_rs::trace;

    /// The derived-trait form the identity had before its walks became
    /// iterative; the names match so `Debug` prints the same text.
    mod derived {
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub(super) struct VerificationPlanNodeIdentity {
            pub package: String,
            pub path: Vec<VerificationPlanPathSegment>,
            pub ordinal: u64,
        }

        #[derive(Clone, Debug, Eq, PartialEq)]
        pub(super) enum VerificationPlanPathSegment {
            Name(String),
            Node(Box<VerificationPlanNodeIdentity>),
        }
    }

    fn mirror(identity: &VerificationPlanNodeIdentity) -> derived::VerificationPlanNodeIdentity {
        derived::VerificationPlanNodeIdentity {
            package: identity.package.clone(),
            path: identity
                .path
                .iter()
                .map(|segment| match segment {
                    VerificationPlanPathSegment::Name(name) => {
                        derived::VerificationPlanPathSegment::Name(name.clone())
                    }
                    VerificationPlanPathSegment::Node(nested) => {
                        derived::VerificationPlanPathSegment::Node(Box::new(mirror(nested)))
                    }
                })
                .collect(),
            ordinal: identity.ordinal,
        }
    }

    fn leaf(package: &str, ordinal: u64) -> VerificationPlanNodeIdentity {
        VerificationPlanNodeIdentity {
            package: package.to_owned(),
            path: vec![VerificationPlanPathSegment::Name("n\"x".to_owned())],
            ordinal,
        }
    }

    fn sample() -> VerificationPlanNodeIdentity {
        VerificationPlanNodeIdentity {
            package: "p".to_owned(),
            path: vec![
                VerificationPlanPathSegment::Name("a".to_owned()),
                VerificationPlanPathSegment::Node(Box::new(VerificationPlanNodeIdentity {
                    package: "q".to_owned(),
                    path: vec![
                        VerificationPlanPathSegment::Node(Box::new(leaf("r", 3))),
                        VerificationPlanPathSegment::Name("b".to_owned()),
                    ],
                    ordinal: 2,
                })),
                VerificationPlanPathSegment::Node(Box::new(leaf("s", 4))),
            ],
            ordinal: 1,
        }
    }

    /// An ordinary identity clones, compares and formats as the derives did.
    #[test]
    fn identity_traits_match_the_derived_forms() {
        let identity = sample();
        let copy = identity.clone();
        assert_eq!(copy, identity);
        assert_eq!(format!("{identity:?}"), format!("{:?}", mirror(&identity)));
        let mut changed = sample();
        if let VerificationPlanPathSegment::Node(nested) = &mut changed.path[2] {
            nested.ordinal = 5;
        }
        let empty = VerificationPlanNodeIdentity {
            package: String::new(),
            path: Vec::new(),
            ordinal: 0,
        };
        for other in [changed, empty, leaf("p", 1)] {
            assert_eq!(identity == other, mirror(&identity) == mirror(&other));
            assert_ne!(identity, other);
            assert_eq!(format!("{other:?}"), format!("{:?}", mirror(&other)));
        }
        assert_eq!(
            VerificationPlanPathSegment::Node(Box::new(leaf("r", 3))),
            VerificationPlanPathSegment::Node(Box::new(leaf("r", 3)))
        );
    }

    fn deep_identity(depth: usize) -> VerificationPlanNodeIdentity {
        (0..depth).fold(leaf("p", 0), |inner, level| VerificationPlanNodeIdentity {
            package: "p".to_owned(),
            path: vec![
                VerificationPlanPathSegment::Name("a".to_owned()),
                VerificationPlanPathSegment::Node(Box::new(inner)),
            ],
            ordinal: level as u64,
        })
    }

    /// FR-356-AC-8: a 1,000,000-deep identity drops on a 512 KiB stack.
    #[trace("FR-356-AC-8")]
    #[test]
    fn identity_drops_a_deep_nest_on_a_small_stack() {
        on_small_stack(|| drop(deep_identity(1_000_000)));
    }

    /// Clone, compare and format take a 100,000-deep identity on a 512 KiB
    /// stack.
    #[test]
    fn identity_clones_compares_and_formats_a_deep_nest_on_a_small_stack() {
        on_small_stack(|| {
            let identity = deep_identity(DEPTH);
            let copy = identity.clone();
            assert_eq!(copy, identity);
            assert_ne!(deep_identity(DEPTH + 1), identity);
            let text = format!("{identity:?}");
            assert!(text.starts_with(
                "VerificationPlanNodeIdentity { package: \"p\", path: [Name(\"a\"), Node("
            ));
            assert_eq!(
                text.matches("VerificationPlanNodeIdentity {").count(),
                DEPTH + 1
            );
        });
    }

    /// A document nested past serde_json's own recursion limit is refused
    /// with an error, not read recursively, on a 512 KiB stack.
    #[test]
    fn identity_deserialize_refuses_depth_past_the_parser_limit() {
        on_small_stack(|| {
            let open = r#"{"package":"p","path":["#;
            let close = r#"],"ordinal":0}"#;
            let text = format!("{}{}", open.repeat(DEPTH), close.repeat(DEPTH));
            assert!(serde_json::from_str::<VerificationPlanNodeIdentity>(&text).is_err());
        });
    }
}
