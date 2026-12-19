// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4601: an S3 refusal whose cause carries the span of the token it
//! concerns is located there, even when its `location` names no region
//! (a `verify` plan site, a `synthesis` site), in the unit that declares
//! the plan or synthesis. QSL-4609: every span a cause carries resolves
//! under the unit that owns its location, not the primary unit. QSL-4663:
//! a refinement, timed or task-set refusal raised for a whole declaration is
//! located under that declaration's owner, so its span resolves the same way.

use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

use crate::check::{AssemblyLimits, CheckCause, PackageDeclarations, SemanticCheckRefusal};

const LANGUAGE: &str = "language \"ix:native\" edition \"1-draft\" ;";

/// The one S3 refusal of `text` and the source text its region names.
fn sole_refusal(text: &str) -> (SemanticCheckRefusal, Option<(usize, usize)>) {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "refusal-region"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "refusal-region".to_owned(),
        fsl_forms::build_unit(&parsed).expect("S2 builds the unit"),
        Vec::new(),
        Vec::new(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the unit assembles: {refusal:?}"));
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the unit refuses");
    let [refusal] = <[SemanticCheckRefusal; 1]>::try_from(refusals)
        .unwrap_or_else(|refusals| panic!("{text}: one refusal, not {refusals:?}"));
    let region = regions.refusal_region(&refusal).map(|region| {
        assert_eq!(&region.source(), &parsed.source().reference());
        (
            usize::try_from(region.start()).unwrap(),
            usize::try_from(region.end()).unwrap(),
        )
    });
    (refusal, region)
}

/// The byte range of the `nth` (from 0) occurrence of `needle` in `text`.
fn nth(text: &str, needle: &str, n: usize) -> (usize, usize) {
    let start = text
        .match_indices(needle)
        .nth(n)
        .unwrap_or_else(|| panic!("`{needle}` occurs {} times", n + 1))
        .0;
    (start, start + needle.len())
}

/// FR-753-AC-2: a step `claim` naming nothing is refused at the claim's
/// name (the grammar-fuzz reproducer, claim at 89..95).
#[trace("FR-753-AC-2")]
#[test]
fn a_verify_step_missing_claim_is_located_at_the_claim_name() {
    let text = format!(
        "{LANGUAGE} verify sample using sample \
         {{ check sample claim sample method sample domain sample ; }}"
    );
    let (refusal, region) = sole_refusal(&text);
    let CheckCause::MissingQualifiedName(name) = refusal.cause.as_ref() else {
        panic!("a missing qualified name: {refusal:?}");
    };
    let claim = nth(&text, "sample", 3);
    assert_eq!(claim, (89, 95));
    assert_eq!((name.span.start, name.span.end), claim);
    assert_eq!(region, Some(claim), "{refusal:?}");
}

/// FR-753-AC-2: a repeated step name is refused at the repeat, not the
/// first step.
#[trace("FR-753-AC-2")]
#[test]
fn a_duplicate_verify_step_is_located_at_the_repeated_name() {
    let step = "check sample claim sample method sample domain sample ;";
    let text = format!("{LANGUAGE} verify sample using sample {{ {step} {step} }}");
    let (refusal, region) = sole_refusal(&text);
    let CheckCause::DuplicateVerificationStep { second, .. } = refusal.cause.as_ref() else {
        panic!("a duplicate step: {refusal:?}");
    };
    let repeat = nth(&text, "check sample", 1);
    let repeat = (repeat.0 + "check ".len(), repeat.1);
    assert_eq!((second.start, second.end), repeat);
    assert_eq!(region, Some(repeat), "{refusal:?}");
}

/// FR-753-AC-2: an explicit `bound 0` is refused at the zero literal.
#[trace("FR-753-AC-2")]
#[test]
fn a_zero_verify_bound_is_located_at_the_literal() {
    let text = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type D = Int[0, 2];\n\
         function c using v(): Boolean pure {{ true }}\n\
         verify P using v {{ check a claim c method model_check domain D bound 0 ; }}"
    );
    let (refusal, region) = sole_refusal(&text);
    assert!(
        matches!(
            refusal.cause.as_ref(),
            CheckCause::VerificationPlanBoundZero { .. }
        ),
        "a zero bound: {refusal:?}"
    );
    let zero = nth(&text, "bound 0", 0);
    assert_eq!(
        region,
        Some((zero.0 + "bound ".len(), zero.1)),
        "{refusal:?}"
    );
}

/// A `synthesis` whose `domain` names nothing is refused at the domain
/// name, though its `TypeDeclaration` site names no region.
#[test]
fn a_synthesis_missing_domain_is_located_at_the_domain_name() {
    let text = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type Digit = Int[0, 9];\n\
         synthesis Pick using v grammar Digit domain Nowhere satisfies {{ true }};"
    );
    let (refusal, region) = sole_refusal(&text);
    let CheckCause::MissingQualifiedName(name) = refusal.cause.as_ref() else {
        panic!("a missing qualified name: {refusal:?}");
    };
    let domain = nth(&text, "Nowhere", 0);
    assert_eq!((name.span.start, name.span.end), domain);
    assert_eq!(region, Some(domain), "{refusal:?}");
}

/// FR-753-AC-2: a method that does not apply to the claim's family is
/// refused at the method name.
#[trace("FR-753-AC-2")]
#[test]
fn an_inapplicable_verify_method_is_located_at_the_method_name() {
    let text = format!(
        "{LANGUAGE}\nprofile p = \"filament.temporal.infinite-trace/v1\";\n\
         type D = Int[0, 2];\n\
         temporal A using p over (b: Boolean) clock \"s\" on origin {{ holds(true) }}\n\
         verify P using p {{ check a claim A method schedulability domain D ; }}"
    );
    let (refusal, region) = sole_refusal(&text);
    assert!(
        matches!(
            refusal.cause.as_ref(),
            CheckCause::VerificationPlanInapplicableMethod { .. }
        ),
        "an inapplicable method: {refusal:?}"
    );
    assert_eq!(region, Some(nth(&text, "schedulability", 0)), "{refusal:?}");
}

/// The one S3 refusal of the package of units `owner` (named `b`) and
/// `other` (named `a`), assembled with `owner` first and then last, with
/// its region as `owner`'s bytes and that region's source, and `owner`'s
/// reference.
fn two_unit_refusals(owner: &str, other: &str) -> Vec<TwoUnitRefusal> {
    two_unit_refusals_over(owner, other, Vec::new, sole_check_refusal)
}

/// A refusal of [`two_unit_refusals_over`]: the refusal, its region as
/// bytes, that region's source, and the owning unit's reference.
type TwoUnitRefusal = (
    SemanticCheckRefusal,
    Option<(usize, usize)>,
    Option<RawSourceRef>,
    RawSourceRef,
);

/// [`two_unit_refusals`] over the selected models `models` gives, with
/// `refuse` giving the refusal of the assembled declarations.
fn two_unit_refusals_over(
    owner: &str,
    other: &str,
    models: impl Fn() -> Vec<crate::model::intake::SelectedModel>,
    refuse: impl Fn(PackageDeclarations) -> SemanticCheckRefusal,
) -> Vec<TwoUnitRefusal> {
    let parse = |identity: &str, text: &str| {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", identity),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
        (
            parsed.source().reference().clone(),
            fsl_forms::build_unit(&parsed).expect("S2 builds the unit"),
        )
    };
    let owned = parse("b", owner);
    let unowned = parse("a", other);
    [
        vec![owned.clone(), unowned.clone()],
        vec![unowned, owned.clone()],
    ]
    .into_iter()
    .map(|units| {
        let declarations = PackageDeclarations::assemble_units(
            "refusal-region".to_owned(),
            units,
            crate::model::intake::SelectedModels::from(models()),
            Vec::new(),
            AssemblyLimits::default(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .unwrap_or_else(|refusal| panic!("the units assemble: {refusal:?}"));
        assert_ne!(
            declarations.source, owned.0,
            "the owning unit is not the package's primary unit"
        );
        let regions = declarations.regions();
        let refusal = refuse(declarations);
        let region = regions.refusal_region(&refusal);
        let range = region.as_ref().map(|region| {
            (
                usize::try_from(region.start()).unwrap(),
                usize::try_from(region.end()).unwrap(),
            )
        });
        (
            refusal,
            range,
            region.map(|region| region.source().clone()),
            owned.0.clone(),
        )
    })
    .collect()
}

/// The one S3 refusal of `declarations`.
fn sole_check_refusal(declarations: PackageDeclarations) -> SemanticCheckRefusal {
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the package refuses");
    let [refusal] = <[SemanticCheckRefusal; 1]>::try_from(refusals)
        .unwrap_or_else(|refusals| panic!("one refusal, not {refusals:?}"));
    refusal
}

/// FR-753-AC-2: a `verify` plan declared in another unit than the
/// package's primary one is refused at the span in its own unit, whichever
/// unit the package lists first.
#[trace("FR-753-AC-2")]
#[test]
fn a_verify_plan_refusal_is_located_in_the_plan_s_own_unit() {
    let owner = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         verify P using v {{ check a claim c method model_check domain D bound 0 ; }}"
    );
    let other = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type D = Int[0, 2];\n\
         function c using v(): Boolean pure {{ true }}\n"
    );
    let zero = nth(&owner, "bound 0", 0);
    let zero = (zero.0 + "bound ".len(), zero.1);
    for (refusal, range, source, owned) in two_unit_refusals(&owner, &other) {
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::VerificationPlanBoundZero { .. }
            ),
            "a zero bound: {refusal:?}"
        );
        assert_eq!(range, Some(zero), "{refusal:?}");
        assert_eq!(source, Some(owned), "{refusal:?}");
    }
}

/// A `synthesis` declared in another unit than the package's primary one
/// is refused at its domain name in its own unit, whichever unit the
/// package lists first.
#[test]
fn a_synthesis_refusal_is_located_in_the_synthesis_s_own_unit() {
    let owner = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         synthesis Pick using v grammar Digit domain Nowhere satisfies {{ true }};"
    );
    let other = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type Digit = Int[0, 9];\n"
    );
    let domain = nth(&owner, "Nowhere", 0);
    for (refusal, range, source, owned) in two_unit_refusals(&owner, &other) {
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::MissingQualifiedName(name) if name.name == "Nowhere"
            ),
            "a missing domain: {refusal:?}"
        );
        assert_eq!(range, Some(domain), "{refusal:?}");
        assert_eq!(source, Some(owned), "{refusal:?}");
    }
}

/// A missing name whose location names no region, outside a `verify` plan
/// or `synthesis` site (a standalone expression, a declared-name key), stays unlocated: its span is not text of this package's units.
#[test]
fn a_missing_name_outside_a_plan_site_stays_unlocated() {
    let text = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         function c using v(): Boolean pure {{ true }}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "refusal-region"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "refusal-region".to_owned(),
        fsl_forms::build_unit(&parsed).expect("S2 builds the unit"),
        Vec::new(),
        Vec::new(),
        crate::check::test_exact::bounds(),
        crate::check::test_exact::storage(),
    )
    .expect("the unit assembles");
    let regions = declarations.regions();
    let (start, end) = nth(&text, "c using", 0);
    let name = fsl_forms::NameForm::new(
        "c",
        Span {
            start,
            end: end - " using".len(),
        },
    );
    for origin in [
        Origin::Expression,
        Origin::TypeDeclaration {
            name: "nowhere".into(),
        },
    ] {
        let refusal = SemanticCheckRefusal {
            location: Location::root(origin),
            cause: Box::new(CheckCause::MissingQualifiedName(name.clone())),
        };
        assert_eq!(regions.refusal_region(&refusal), None, "{refusal:?}");
    }
}

/// `range` and its source are `owner`'s bytes `expected` in the owning
/// unit, for each assembly order [`two_unit_refusals`] tries; `cause`
/// names the refusal expected.
fn assert_located_in_owner(
    owner: &str,
    other: &str,
    expected: (usize, usize),
    cause: impl Fn(&CheckCause) -> bool,
) {
    for (refusal, range, source, owned) in two_unit_refusals(owner, other) {
        assert!(cause(refusal.cause.as_ref()), "{refusal:?}");
        assert_eq!(range, Some(expected), "{refusal:?}");
        assert_eq!(source, Some(owned), "{refusal:?}");
    }
}

/// FR-754-AC-2 (QSL-4609): a `synthesis` declared in another unit than the
/// package's primary one whose domain has no finite bound is refused at
/// its domain name in its own unit.
#[trace("FR-754-AC-2")]
#[test]
fn an_unbounded_synthesis_domain_is_located_in_the_synthesis_s_own_unit() {
    let owner = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type Wide = Integer;\n\
         synthesis Pick using v grammar Wide domain Wide satisfies {{ Pick * Pick = 49 }};"
    );
    let other = format!("{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n");
    let domain = nth(&owner, "Wide", 2);
    assert_located_in_owner(&owner, &other, domain, |cause| {
        matches!(cause, CheckCause::SynthesisUnboundedDomain { .. })
    });
}

/// A hybrid plan `synthesis` declared in another unit than the package's
/// primary one whose goal compares neither the final mode nor a terminal
/// continuous variable is refused at its goal in its own unit.
#[test]
fn an_unsupported_hybrid_plan_goal_is_located_in_the_synthesis_s_own_unit() {
    let owner = format!(
        "{LANGUAGE}\nprofile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Tank using p {{\n\
           initial {{ mode Fill when {{ h = 0 }}; }}\n\
           mode Fill invariant {{ h <= 10 }} flow {{ h' = 1; }}\n\
             transition to Drain when {{ h >= 8 }} reset {{ h = h }};\n\
           mode Drain invariant {{ h >= 0 }} flow {{ h' = -2; }}\n\
         }}\n\
         type Lengths = Int[0, 1];\n\
         synthesis Reach using p grammar Tank domain Lengths satisfies {{ true }};\n"
    );
    let other = format!("{LANGUAGE}\nprofile p = \"filament.temporal.infinite-trace/v1\";\n");
    let goal = nth(&owner, "{ true }", 0);
    assert_located_in_owner(&owner, &other, goal, |cause| {
        matches!(cause, CheckCause::PlanUnsupported { .. })
    });
}

/// QSL-4609: the sibling arms of `refusal_region` that locate a cause's own
/// span, each with its declaration in another unit than the package's
/// primary one: (case, owner unit, other unit, expected needle and
/// occurrence, the cause expected).
#[allow(clippy::type_complexity)]
#[trace("FR-096-AC-1")]
#[test]
fn sibling_span_refusals_are_located_in_the_declaring_unit() {
    let value = format!("{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n");
    let queries = format!("{LANGUAGE}\nprofile v = \"filament.state.queries/v1\";\n");
    let cases: [(&str, String, &str, (&str, usize), fn(&CheckCause) -> bool); 2] = [
        (
            "LayerEquality",
            format!(
                "{queries}tuple Pair(Int[0, 9], Boolean);\n\
                 predicate f using v(a: Pair, b: Pair): Boolean {{ a != b }}\n"
            ),
            &queries,
            ("!=", 0),
            |cause| matches!(cause, CheckCause::LayerEquality { .. }),
        ),
        (
            "ReferenceLiteralTypeMismatch",
            format!(
                "{value}type Digit = Int[0, 9];\n\
                 function c using v(): Boolean pure {{ Digit#\"1\" = Digit#\"1\" }}\n"
            ),
            &value,
            ("Digit", 1),
            |cause| matches!(cause, CheckCause::ReferenceLiteralTypeMismatch { .. }),
        ),
    ];
    let mut wrong = Vec::new();
    for (case, owner, other, (needle, occurrence), cause) in &cases {
        let expected = nth(owner, needle, *occurrence);
        for (refusal, range, source, owned) in two_unit_refusals(owner, other) {
            assert!(cause(refusal.cause.as_ref()), "{case}: {refusal:?}");
            if range != Some(expected) || source.as_ref() != Some(&owned) {
                wrong.push(format!("{case}: {range:?} in {source:?}, not {expected:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[trace("FR-096-AC-1", "FR-246-AC-2")]
#[test]
fn task_policy_refusal_is_located_in_the_task_set_unit() {
    use crate::check::{TaskSetDefect, TemporalCause};

    let header = format!("{LANGUAGE}\nprofile t = \"filament.temporal.complete/v1\";\n");
    let owner = format!(
        "{header}dimension Time;\nunit ms : Time = rational(1, 1);\n\
         taskset Tasks {{ task unnamed_priority periodic 4 ms deadline 4 ms wcet 1 ms lo; }}\n"
    );
    let other = format!("{header}schedulable S on Tasks under fixed_priority;\n");

    for (refusal, range, source, owned) in
        two_unit_refusals_over(&owner, &other, Vec::new, sole_check_refusal)
    {
        assert!(
            temporal(refusal.cause.as_ref(), |cause| {
                matches!(
                    cause,
                    TemporalCause::InvalidTaskSet {
                        task_set,
                        tasks,
                        defect: TaskSetDefect::MissingPriority,
                        ..
                    } if task_set == "Tasks" && tasks == &["unnamed_priority"]
                )
            }),
            "{refusal:?}"
        );
        assert_eq!(range, Some(nth(&owner, "unnamed_priority", 0)));
        assert_eq!(source.as_ref(), Some(&owned));
    }
}

/// QSL-4609: a synthesis named `objective` or `satisfies` keeps its own root
/// key; the suffix is read only when the root key does not parse.
#[test]
fn a_synthesis_named_like_a_site_suffix_keeps_its_root_key() {
    use crate::check::lowering::synthesis_owner_declaration;
    assert_eq!(
        synthesis_owner_declaration("synthesis 0 objective"),
        Some("objective")
    );
    assert_eq!(
        synthesis_owner_declaration("synthesis 0 satisfies"),
        Some("satisfies")
    );
    assert_eq!(
        synthesis_owner_declaration("synthesis 0 Reach objective"),
        Some("Reach")
    );
    assert_eq!(
        synthesis_owner_declaration("synthesis 0 Reach satisfies"),
        Some("Reach")
    );
    assert_eq!(
        synthesis_owner_declaration("synthesis 0 objective objective"),
        Some("objective")
    );
    assert_eq!(synthesis_owner_declaration("verify Reach"), None);
}

#[allow(dead_code)]
mod fixture {
    use crate as semantics;
    include!("../../tests/fixtures/protocol_obligations.rs");
}

/// Fixture R as `M`, with the population `nodes` of its `Node`s.
fn refinement_model() -> Vec<crate::model::intake::SelectedModel> {
    use crate::model::domain_package::{DomainPackageRecord, Extent, PopulationRecord};
    use filament_checked::key::DeclarationKey;
    let key = |name: &str| DeclarationKey {
        package: "example/protocol-obligations".to_owned(),
        node: format!("ix://example/protocol-obligations/{name}"),
    };
    vec![fixture::obligation_model_with(vec![
        DomainPackageRecord::Population(PopulationRecord {
            key: key("nodes"),
            member_types: vec![key("Node")],
            extent: Extent::Closed,
            symmetric: false,
        }),
    ])]
}

/// One case of [`refinement_and_temporal_admission_refusals_are_located_in_the_declaring_unit`].
struct OwnedCase {
    case: &'static str,
    owner: String,
    other: String,
    models: fn() -> Vec<crate::model::intake::SelectedModel>,
    /// The refusal of the assembled package.
    refuse: fn(PackageDeclarations) -> SemanticCheckRefusal,
    /// The needle the refusal's region starts at in `owner`.
    at: &'static str,
    cause: fn(&CheckCause) -> bool,
}

/// Whether `cause` is the temporal cause `temporal` accepts.
fn temporal(cause: &CheckCause, temporal: fn(&crate::check::TemporalCause) -> bool) -> bool {
    matches!(cause, CheckCause::Temporal(cause) if temporal(cause))
}

/// QSL-4663: a refusal the checker raises for a whole declaration, located
/// at a span of that declaration, is located in the unit that declares it,
/// not the package's primary one, whichever unit the package lists first:
/// a `refinement` no S4 emission writes yet or whose rows refuse, the timed
/// admission refusals (a timed declaration with no temporal facet, a `time`
/// member naming no model, a task-set claim naming no task set) and a
/// `release` naming no task set.
#[trace("FR-096-AC-1")]
#[test]
fn refinement_and_temporal_admission_refusals_are_located_in_the_declaring_unit() {
    use crate::check::TemporalCause;
    let value = format!("{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n");
    let temporal_header = format!("{LANGUAGE}\nprofile t = \"filament.temporal.complete/v1\";\n");
    let refinement = "refinement R using t abstract M concrete M {\n\
         population M::nodes from M::nodes;\n\
         object M::Node from M::Node { total = self.total; tally = self.tally; n = self.n; }\n\
         step M::Node::step -> M::Node::step(self);\n\
         step M::Node::undo -> M::Node::undo(self);\n\
         }\n";
    let cases = [
        OwnedCase {
            case: "RefinementNotEmitted",
            owner: format!("{}{refinement}", fixture::HEADER),
            other: value.clone(),
            models: refinement_model,
            // The refusal the check raises for a refinement the V2 emission
            // does not write, of the package's one refinement: the fixture's
            // refinement is one it writes.
            refuse: |declarations| {
                let [refinement] = declarations.refinements.as_slice() else {
                    panic!("one refinement");
                };
                crate::check::refinement::not_emitted(
                    refinement.form.name.name.clone(),
                    refinement.form.span,
                )
            },
            at: "refinement R",
            cause: |cause| matches!(cause, CheckCause::RefinementNotEmitted { .. }),
        },
        OwnedCase {
            case: "Refinement",
            owner: format!(
                "{}{}",
                fixture::HEADER,
                refinement.replace("population M::nodes", "population M::nowhere")
            ),
            other: value.clone(),
            models: refinement_model,
            refuse: sole_check_refusal,
            at: "M::nowhere",
            cause: |cause| matches!(cause, CheckCause::Refinement(_)),
        },
        OwnedCase {
            case: "TimedFacetRequired",
            owner: format!("{value}urgent u when {{ true }};\n"),
            other: value.clone(),
            models: Vec::new,
            refuse: sole_check_refusal,
            at: "urgent u",
            cause: |cause| {
                temporal(cause, |cause| {
                    matches!(cause, TemporalCause::TimedFacetRequired { .. })
                })
            },
        },
        OwnedCase {
            case: "MissingTimedModel",
            owner: format!("{temporal_header}time Missing dense unit ms;\n"),
            other: format!("{temporal_header}dimension Time;\nunit ms : Time = rational(1, 1);\n"),
            models: Vec::new,
            refuse: sole_check_refusal,
            at: "Missing",
            cause: |cause| {
                temporal(cause, |cause| {
                    matches!(cause, TemporalCause::MissingTimedModel { .. })
                })
            },
        },
        OwnedCase {
            case: "MissingTaskSet",
            owner: format!("{temporal_header}schedulable S on Nowhere under edf;\n"),
            other: temporal_header.clone(),
            models: Vec::new,
            refuse: sole_check_refusal,
            at: "Nowhere",
            cause: |cause| {
                temporal(cause, |cause| {
                    matches!(cause, TemporalCause::MissingTaskSet { .. })
                })
            },
        },
        OwnedCase {
            case: "UnknownReleaseTaskSet",
            owner: format!(
                "{temporal_header}model M = \"example/protocol-obligations\";\n\
                 release Nowhere.a on M::Node::step;\n"
            ),
            other: temporal_header.clone(),
            models: refinement_model,
            refuse: sole_check_refusal,
            at: "Nowhere",
            cause: |cause| {
                temporal(cause, |cause| {
                    matches!(cause, TemporalCause::UnknownReleaseTaskSet { .. })
                })
            },
        },
    ];
    let mut wrong = Vec::new();
    for OwnedCase {
        case,
        owner,
        other,
        models,
        refuse,
        at,
        cause,
    } in &cases
    {
        let start = nth(owner, at, 0).0;
        for (refusal, range, source, owned) in two_unit_refusals_over(owner, other, models, refuse)
        {
            assert!(cause(refusal.cause.as_ref()), "{case}: {refusal:?}");
            if range.map(|range| range.0) != Some(start) || source.as_ref() != Some(&owned) {
                wrong.push(format!("{case}: {range:?} in {source:?}, not at {start}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}
