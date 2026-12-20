// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-516 (FR-121-AC-13): a client outside the crate builds a
//! `DeclaredDomain` through `fsl_replay`'s root re-exports alone. As an
//! integration test it reaches only the crate's public API, so a
//! re-export that is not `pub` fails to compile here.

use filament_exact::{SemanticStop, Stop};
use fsl_replay::{
    call_site, DeclaredDomain, DependencyInput, DomainKey, DomainKind, EmptyFiniteBound,
    FiniteBound, FiniteBoundKind, Integer, IntegerInterval, ProofBound, QualifiedName,
    SourceIdentity,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_spine::route::{route_exec, test_bounds};
use ix_trace_rs::trace;

/// A unit of one Boolean predicate `p` of one parameter `x`.
const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

/// FR-121-AC-13: a `DeclaredDomain` over `[0, 9]` on the parameter node
/// `call_site` names, built from `ProofBound`, `DomainKey`, `FiniteBound`
/// and `Integer`; its kind is `FiniteBoundKind::IntegerRange` and its
/// interval the `IntegerInterval` built directly. The inverted range
/// refuses `EmptyFiniteBound::InvertedIntegerRange` through
/// `FiniteBound::integer_range` and the kernel's empty-interval stop through
/// `IntegerInterval::construct`.
#[trace("TC-516", "FR-121-AC-13")]
#[test]
fn a_declared_domain_is_built_through_the_facade_alone() {
    let name = QualifiedName::unqualified("p", fixture_bounds(), fixture_storage()).unwrap();
    let route = test_bounds();
    let exec = route_exec(&route);
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        fsl_replay::CallSiteUnit::new("fixture".to_owned(), "unit.native", UNIT.as_bytes()),
        fsl_replay::CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &name,
        &exec,
    )
    .expect("the unit compiles and declares p");
    let [(_, parameter)] = &site.site.parameters[..] else {
        panic!("p declares one parameter: {site:?}");
    };

    let range = || {
        FiniteBound::integer_range(
            Integer::from(0_i64),
            Integer::from(9_i64),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("[0, 9] is not empty")
    };
    let bound = range();
    let declared = DeclaredDomain::new(
        ProofBound::new(
            DomainKey::Node {
                node: parameter.clone(),
                path: Vec::new(),
            },
            Some(DomainKind::Integer),
            range(),
        )
        .unwrap(),
    );
    assert_eq!(
        declared.domain(),
        &DomainKey::Node {
            node: parameter.clone(),
            path: Vec::new()
        }
    );
    assert_eq!(declared.bound(), &bound);
    assert_eq!(declared.bound().kind(), FiniteBoundKind::IntegerRange);
    let FiniteBound::IntegerRange(interval) = declared.bound() else {
        panic!("an integer range: {bound:?}");
    };
    assert_eq!(
        interval,
        &IntegerInterval::construct(
            Integer::from(0_i64),
            Integer::from(9_i64),
            fixture_bounds(),
            fixture_storage()
        )
        .expect("[0, 9] is not empty")
    );

    assert_eq!(
        FiniteBound::integer_range(
            Integer::from(9_i64),
            Integer::from(0_i64),
            fixture_bounds(),
            fixture_storage()
        ),
        Err(EmptyFiniteBound::InvertedIntegerRange)
    );
    assert_eq!(
        IntegerInterval::construct(
            Integer::from(9_i64),
            Integer::from(0_i64),
            fixture_bounds(),
            fixture_storage()
        )
        .err(),
        Some(Stop::Semantic(SemanticStop::EmptyIntegerInterval))
    );
}
