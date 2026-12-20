// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-147 (TC-552), FR-135-AC-5 and FR-135-AC-9: the S3 check of a
//! refinement whose abstract side is a protocol subject, and of the internal
//! list (`refinement_internals`) that names its internal abstract step
//! classes. The abstract model is ADR-020 §8's counter and the protocols are
//! clauses of the unit over it.
//!
//! Not covered here, for want of the checker they need: the engine's
//! decision of the steps and the liveness settlement (FR-148, FR-147-AC-3),
//! the requirement record (S4, FR-147-AC-1)
//! and the supplied-library value (FR-147-AC-10).

use crate::refinement_declarations::{refinements, Refinement};
use filament_checked::model::refinement::CheckedStepTarget;
use filament_exact::ValueType;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    AbstractSide, CheckCause, RefinementCatalogNode, RefinementCause, RefinementSupport,
    SemanticCheckRefusal,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::refinement_declarations::{
    assemble, counters, keyed_refinement_node, mutated, CAS, SPEC,
};

/// The protocol `Twice` over the abstract counter model `alias`: attempts
/// `a1` and `a2` of `inc`, a `parallel` `par` of two empty branches, a
/// channel `ch` whose delivery is `unknown` (so `duplicate` and `lose` are
/// both classes), a static role `w` and `finish`.
pub(crate) fn twice(alias: &str) -> String {
    format!(
        "protocol Twice using p over (c: {alias}::Counter) on origin {{\n\
         role w on {alias}::Counter;\n\
         channel ch from w to w carries Boolean ordering unordered delivery unknown \
         capacity 2 overflow block;\n\
         run sequence Main {{\n\
         attempt a1 by w on {alias}::Counter::inc contracts [] as (r1: Boolean) {{ true }};\n\
         attempt a2 by w on {alias}::Counter::inc contracts [] as (r2: Boolean) {{ true }};\n\
         parallel par {{ branch pl sequence PL {{ }} branch pr sequence PR {{ }} }} \
         join all [pl, pr];\n\
         }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n"
    )
}

/// ADR-020 §8's compare-and-set counter refining the protocol `protocol`
/// over the abstract model `alias`: `commitA` and `commitB` map to the
/// abstract increment, every other step to a stutter.
fn refinement(alias: &str, protocol: &str) -> String {
    format!(
        "refinement CasTwice using inf abstract {alias}::{protocol} concrete Impl {{\n\
         population {alias}::counters from Impl::counters;\n\
         object {alias}::Counter from Impl::Counter {{ value = self.value; }}\n\
         step Impl::Counter::commitA -> {alias}::Counter::inc(self);\n\
         step Impl::Counter::commitB -> {alias}::Counter::inc(self);\n\
         step Impl::Counter::beginA -> stutter;\n\
         step Impl::Counter::beginB -> stutter;\n\
         step Impl::Counter::retryA -> stutter;\n\
         step Impl::Counter::retryB -> stutter;\n\
         step Impl::Counter::peek -> stutter;\n\
         }}\n"
    )
}

fn cas_twice() -> String {
    format!("{}{}", twice("Spec"), refinement("Spec", "Twice"))
}

/// ADR-020 §8's `CasRefinesCounter`, whose abstract side is a model.
fn cas_refines_counter() -> String {
    refinement("Spec", "Twice")
        .replace("CasTwice", "CasRefinesCounter")
        .replace("abstract Spec::Twice", "abstract Spec")
}

/// One refusal of a check, and the text it is located at when it has a
/// source region (a defect of the internal list has none).
#[derive(Debug)]
struct Found {
    refusal: SemanticCheckRefusal,
    at: Option<String>,
}

impl Found {
    fn code_and_cause(&self) -> (Code, Option<&'static str>) {
        (self.refusal.cause.code(), self.refusal.cause.cause())
    }

    fn refinement(&self) -> &RefinementCause {
        let CheckCause::Refinement(refusal) = self.refusal.cause.as_ref() else {
            panic!("a refinement refusal: {:?}", self.refusal);
        };
        &refusal.cause
    }

    /// The pointer of an internal-list defect, and the earlier value it
    /// repeats.
    fn pointer(&self) -> (&str, Option<&str>) {
        let RefinementCause::InternalList(defect) = self.refinement() else {
            panic!("an internal-list defect: {:?}", self.refinement());
        };
        (&defect.pointer, defect.first.as_deref())
    }

    /// The feature an unsupported refusal names.
    fn feature(&self) -> &'static str {
        let RefinementCause::Unsupported { feature, .. } = self.refinement() else {
            panic!("a not-yet-implemented refusal: {:?}", self.refinement());
        };
        feature.name()
    }
}

/// The protocol profile `p` every protocol here uses, and the timed temporal
/// profile `tm` that `await` and `compensate` clocks select.
const PROFILES: &str = "profile p = \"filament.protocol.finite-global/v1\";\n\
                        profile tm = \"filament.temporal.timed/v1\";\n";

const UNBUILT: RefinementSupport = RefinementSupport {
    protocol_abstract_side: false,
    refinement_internal_list: false,
};

fn check_over(
    alias: &str,
    body: &str,
    internals: Option<Value>,
    support: RefinementSupport,
) -> Result<SourceCheckedGraph, Vec<Found>> {
    let (spec, cas) = counters();
    let models: [(&str, &str, &[u8]); 2] = [(alias, SPEC, &spec), ("Impl", CAS, &cas)];
    let (text, declarations) = assemble(PROFILES, &models, body);
    let mut declarations =
        declarations.unwrap_or_else(|refusal| panic!("{body}: the unit assembles: {refusal:?}"));
    if let Some(internals) = internals {
        declarations = declarations.with_refinement_internals(internals);
    }
    let declarations = declarations
        .with_refinement_support(support)
        .with_unwritten_refinements()
        .with_unwritten_protocols();
    let regions = declarations.regions();
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map_err(|refusals| {
            refusals
                .into_iter()
                .map(|refusal| Found {
                    at: regions.refusal_region(&refusal).map(|region| {
                        let (start, end) = (
                            usize::try_from(region.start()).expect("a start"),
                            usize::try_from(region.end()).expect("an end"),
                        );
                        text[start..end].to_owned()
                    }),
                    refusal,
                })
                .collect()
        })
}

fn check(
    body: &str,
    internals: Option<Value>,
    support: RefinementSupport,
) -> Result<SourceCheckedGraph, Vec<Found>> {
    check_over("Spec", body, internals, support)
}

fn checked(body: &str, internals: Option<Value>) -> SourceCheckedGraph {
    check(body, internals, RefinementSupport::BUILD).unwrap_or_else(|found| {
        panic!(
            "{body}: {:?}",
            found.iter().map(|f| &f.refusal).collect::<Vec<_>>()
        )
    })
}

fn refused(body: &str, internals: Option<Value>, support: RefinementSupport) -> Vec<Found> {
    match check(body, internals, support) {
        Ok(_) => panic!("{body}: expected a refusal"),
        Err(found) => found,
    }
}

fn only(found: &[Found]) -> &Found {
    let [only] = found else {
        panic!(
            "one refusal: {:?}",
            found.iter().map(|f| &f.refusal).collect::<Vec<_>>()
        );
    };
    only
}

/// The node types and literals of every object and step row expression.
fn row_nodes<'g>(refinement: &Refinement<'g>) -> Vec<(&'g ValueType, Option<String>)> {
    let mut rows: Vec<&'g filament_checked::model::refinement::CheckedRow> = Vec::new();
    for object in refinement.objects() {
        rows.extend(object.fields().iter().map(|field| field.expression()));
    }
    for step in refinement.steps() {
        match step.target() {
            CheckedStepTarget::Abstract {
                receiver,
                arguments,
                ..
            } => {
                rows.push(receiver);
                rows.extend(arguments.iter().flatten());
            }
            CheckedStepTarget::Node { arguments, .. } => rows.extend(arguments.iter().flatten()),
            CheckedStepTarget::Stutter | CheckedStepTarget::Any => {}
        }
    }
    let mut out = Vec::new();
    for row in rows {
        super::hyper_clauses::typed_nodes(row.body().root(), &mut out);
    }
    out
}

fn the_refinement(graph: &SourceCheckedGraph) -> Refinement<'_> {
    let all = refinements(graph);
    let [refinement] = all[..] else {
        panic!("one refinement: {:?}", graph.checked().refinements());
    };
    refinement
}

/// FR-218-AC-24 (TC-1065): `role ... on <model alias>` checks as a static
/// whole-model role and retains the selected model identity.
#[trace("TC-1065", "FR-218-AC-24")]
#[test]
fn a_static_role_can_bind_to_a_whole_model_alias() {
    let body = "protocol Whole using p over (x: Spec::Counter) on origin {\n\
         role w on Spec;\n\
         role u on Impl;\n\
         run sequence Main { }\n\
         finish Done as (d: Boolean) { true };\n\
         }";
    let graph = check_over("Spec", body, None, RefinementSupport::BUILD).unwrap_or_else(|found| {
        panic!(
            "{body}: {:?}",
            found.iter().map(|item| &item.refusal).collect::<Vec<_>>()
        )
    });
    let roles = graph
        .checked()
        .protocol("Whole")
        .expect("checked protocol")
        .roles();
    let [w, u] = roles else {
        panic!("the protocol has two roles: {roles:?}");
    };
    assert_eq!(w.name(), "w");
    assert_eq!(w.context(), None);
    assert_eq!(u.name(), "u");
    assert_eq!(u.context(), None);
    assert_eq!(w.model_selection(), Some(SPEC));
    assert_eq!(u.model_selection(), Some(CAS));
}

/// A replicated role cannot bind to the whole-model alias, and its
/// population name is not diagnosed as a second, cascading refusal.
#[trace("TC-1065", "FR-218-AC-24")]
#[test]
fn a_replicated_role_on_a_model_alias_refuses_at_the_alias_only() {
    let body = "protocol Whole using p over (x: Boolean) on origin {\n\
         role w each Spec from counters max 2 lifetime until (true);\n\
         run sequence Main { }\n\
         finish Done as (d: Boolean) { true };\n\
         }";
    let found = check_over("Spec", body, None, RefinementSupport::BUILD).unwrap_err();
    let refusal = only(&found);
    assert_eq!(
        refusal.code_and_cause(),
        (Code::InvalidModelBinding, Some("malformed-declaration"))
    );
    assert_eq!(refusal.at.as_deref(), Some("Spec"));
}

fn spellings(refinement: Refinement<'_>) -> Vec<&str> {
    refinement
        .abstract_internal()
        .iter()
        .map(|class| class.spelling())
        .collect()
}

fn internal(entries: &[&str]) -> Option<Value> {
    Some(json!([{"refinement": "CasTwice", "internal": entries}]))
}

/// A refusal's catalog code and cause.
type Catalog = (Code, Option<&'static str>);

/// The value, the refusal it gets, the pointer it is located at and the
/// earlier pointer a repetition repeats.
type Vector = (Value, Catalog, &'static str, Option<&'static str>);

const MISSING: Catalog = (Code::MissingDeclaration, Some("missing-name"));
const MALFORMED: Catalog = (Code::InvalidModelBinding, Some("malformed-declaration"));
const CONFLICTING: Catalog = (Code::InvalidModelBinding, Some("conflicting-binding"));
const UNSUPPORTED: Catalog = (Code::UnsupportedConstruct, Some("not-yet-implemented"));

/// FR-147-AC-1 (TC-552 step 1): the checked refinement selects the protocol
/// side and resolves its internal abstract step class.
#[trace("TC-552", "FR-147-AC-1")]
#[test]
fn a_refinement_over_a_protocol_checks_with_its_internal_list() {
    let graph = checked(&cas_twice(), internal(&["Spec::Twice::Done"]));
    let refinement = the_refinement(&graph);
    assert_eq!(
        refinement.abstract_side(),
        &AbstractSide::Protocol {
            clause: "Twice".to_owned(),
            dependency: None,
        }
    );
    assert_eq!(refinement.abstract_model(), "Spec");
    assert_eq!(spellings(refinement), ["Twice::Done"]);
    let row = mutated(
        &cas_twice(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> node Spec::Twice::a1(self);",
    );
    let graph = checked(&row, None);
    let nodes: Vec<_> = the_refinement(&graph)
        .steps()
        .iter()
        .filter_map(|step| match &step.target() {
            CheckedStepTarget::Node {
                protocol,
                node,
                arguments,
            } => Some((protocol.as_str(), node.as_str(), arguments.len())),
            _ => None,
        })
        .collect();
    assert_eq!(nodes, [("Twice", "a1", 1)]);
}

/// FR-147-AC-2 (TC-552 step 2): the refusal vectors of the protocol side.
#[trace("TC-552", "FR-147-AC-2")]
#[test]
fn each_refusal_of_the_protocol_side_is_located() {
    let base = cas_twice();

    // A protocol the abstract package declares none of.
    let found = refused(
        &mutated(&base, "abstract Spec::Twice", "abstract Spec::Thrice"),
        None,
        RefinementSupport::BUILD,
    );
    let thrice = only(&found);
    assert_eq!(thrice.code_and_cause(), MISSING);
    assert_eq!(thrice.at.as_deref(), Some("Thrice"));

    // A clause whose roles act on the other model.
    let found = refused(
        &mutated(&base, "abstract Spec::Twice", "abstract Impl::Twice"),
        None,
        RefinementSupport::BUILD,
    );
    let wrong_model = found
        .iter()
        .find(|f| f.at.as_deref() == Some("Twice") && f.code_and_cause() == MALFORMED);
    assert!(wrong_model.is_some(), "{:?}", found.len());

    // An entry no node resolves.
    let found = refused(
        &base,
        internal(&["Spec::Twice::zz"]),
        RefinementSupport::BUILD,
    );
    let zz = only(&found);
    assert_eq!(zz.code_and_cause(), MISSING);
    assert_eq!(zz.pointer(), ("/0/internal/0", None));

    // A node the list names and a row maps: neither wins.
    let row = mutated(
        &base,
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> node Spec::Twice::a1(self);",
    );
    let found = refused(
        &row,
        internal(&["Spec::Twice::a1"]),
        RefinementSupport::BUILD,
    );
    let conflict = only(&found);
    assert_eq!(conflict.code_and_cause(), CONFLICTING);
    assert_eq!(
        conflict.at.as_deref(),
        Some("step Impl::Counter::commitA -> node Spec::Twice::a1(self);")
    );
    assert!(matches!(conflict.refinement(),
        RefinementCause::ListEntryConflict { class, entry }
            if class == "Twice::a1" && entry == "/0/internal/0"));

    // A node row under a model subject, whatever the support set.
    let model_row = mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> node Spec::Twice::a1(self);",
    );
    for support in [RefinementSupport::BUILD, UNBUILT] {
        let found = refused(&format!("{}{model_row}", twice("Spec")), None, support);
        let row = only(&found);
        assert_eq!(row.code_and_cause(), MALFORMED);
        assert_eq!(row.at.as_deref(), Some("Spec::Twice::a1"), "at the node");
    }

    // Only an attempt, event, send, receive or finish node is a right side.
    let par = mutated(
        &base,
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> node Spec::Twice::par(self);",
    );
    let found = refused(&par, None, RefinementSupport::BUILD);
    let not_a_node = only(&found);
    assert_eq!(not_a_node.code_and_cause(), MISSING);
    assert_eq!(not_a_node.at.as_deref(), Some("Spec::Twice::par"));
}

/// FR-148-AC-13 (TC-553): a protocol cannot select an undeclared temporal
/// requirement by an unqualified or model-alias-qualified name.
#[trace("TC-553", "FR-148-AC-13")]
#[test]
fn an_invalid_protocol_temporal_requirement_refuses_during_s3() {
    let temporal = "temporal Left using inf over (k: Spec::Counter) clock \"model-steps\" on origin { eventually holds(k.value >= 0) }\n";
    let unit = cas_twice().replace("protocol Twice", &format!("{temporal}protocol Twice")).replace(
        "channel ch from w to w carries Boolean ordering unordered delivery unknown capacity 2 overflow block;\n",
        "",
    );
    for (requested, missing) in [("Missing", "Missing"), ("Spec::Left", "Spec")] {
        let source = unit.replace(
            "role w on Spec::Counter;",
            &format!("role w on Spec::Counter;\nrequires temporal {requested};"),
        );
        let found = refused(&source, None, RefinementSupport::BUILD);
        let refusal = found
            .iter()
            .find(|refusal| refusal.code_and_cause() == MISSING)
            .unwrap_or_else(|| panic!("the unresolved temporal name refuses: {found:?}"));
        assert_eq!(refusal.at.as_deref(), Some(missing));
        assert!(found
            .iter()
            .all(|refusal| { !matches!(&*refusal.refusal.cause, CheckCause::Refinement(_)) }));
    }
}

/// FR-147-AC-16 (TC-552): a local protocol whose role acts on the concrete
/// model cannot be selected as the abstract subject of a refinement over
/// the other model.
#[trace("TC-552", "FR-147-AC-16")]
#[test]
fn a_protocol_over_the_concrete_model_is_not_an_abstract_subject() {
    let protocol = twice("Spec")
        .replace("protocol Twice", "protocol OnImpl")
        .replace("over (c: Spec::Counter)", "over (c: Impl::Counter)")
        .replace("role w on Spec::Counter;", "role w on Impl::Counter;");
    let refinement = cas_twice().replace("abstract Spec::Twice", "abstract Spec::OnImpl");
    let found = refused(
        &format!("{protocol}{refinement}"),
        None,
        RefinementSupport::BUILD,
    );
    let refusal = found
        .iter()
        .find(|refusal| refusal.code_and_cause() == MALFORMED)
        .unwrap_or_else(|| panic!("the invalid protocol subject refuses: {found:?}"));
    assert_eq!(refusal.at.as_deref(), Some("OnImpl"));
}

/// FR-147-AC-4 (TC-552 step 4): with `Done` out of the list the refinement
/// checks with `Done` visible and `abstract_internal` empty; with the list
/// naming it, internal; with the list naming it and a row mapping to it,
/// refused.
#[trace("TC-552", "FR-147-AC-4")]
#[test]
fn a_node_the_list_does_not_name_is_visible() {
    let base = cas_twice();
    let graph = checked(&base, internal(&[]));
    assert!(the_refinement(&graph).abstract_internal().is_empty());
    let graph = checked(&base, None);
    assert!(the_refinement(&graph).abstract_internal().is_empty());

    let graph = checked(&base, internal(&["Spec::Twice::Done"]));
    assert_eq!(spellings(the_refinement(&graph)), ["Twice::Done"]);

    let row = mutated(
        &base,
        "step Impl::Counter::retryA -> stutter;",
        "step Impl::Counter::retryA -> node Spec::Twice::Done(true);",
    );
    let found = refused(
        &row,
        internal(&["Spec::Twice::Done"]),
        RefinementSupport::BUILD,
    );
    assert_eq!(only(&found).code_and_cause(), CONFLICTING);
    // The same row without the list entry checks: the class is visible.
    checked(&row, None);
}

/// FR-147-AC-5 (TC-552 step 5): the order of the objects and entries is
/// free, an object for another refinement or an empty array is the empty
/// list, and the resolved order is that of the alias-free spellings, which
/// the lower-case alias `spec` would reverse if the alias were part of it.
#[trace("TC-552", "FR-147-AC-5")]
#[test]
fn the_list_resolves_in_the_byte_order_of_its_alias_free_spellings() {
    let resolved = |value: Value| -> Vec<String> {
        let graph = checked(&cas_twice(), Some(value));
        spellings(the_refinement(&graph))
            .into_iter()
            .map(str::to_owned)
            .collect()
    };
    let both = json!(["Spec::Twice::Done", "lose Spec::Twice::ch"]);
    let swapped = json!(["lose Spec::Twice::ch", "Spec::Twice::Done"]);
    let expected = ["Twice::Done", "lose Twice::ch"];
    assert_eq!(
        resolved(json!([{"refinement": "CasTwice", "internal": both}])),
        expected
    );
    assert_eq!(
        resolved(json!([{"refinement": "CasTwice", "internal": swapped}])),
        expected
    );
    // The same two entries in two objects of two refinements, swapped.
    let other = cas_refines_counter();
    let two_refinements = format!("{}{}{other}", twice("Spec"), refinement("Spec", "Twice"));
    for value in [
        json!([
            {"refinement": "CasRefinesCounter", "internal": []},
            {"refinement": "CasTwice", "internal": both},
        ]),
        json!([
            {"refinement": "CasTwice", "internal": both},
            {"refinement": "CasRefinesCounter", "internal": []},
        ]),
    ] {
        let graph = checked(&two_refinements, Some(value));
        let found = refinements(&graph)
            .into_iter()
            .find(|r| r.name() == "CasTwice")
            .expect("CasTwice");
        assert_eq!(spellings(found), expected);
    }
    // Absent, `[]` and an object for another refinement are the empty list.
    for value in [
        None,
        Some(json!([])),
        Some(json!([{"refinement": "CasRefinesCounter", "internal": []}])),
    ] {
        let graph = checked(&two_refinements, value);
        for refinement in refinements(&graph) {
            assert!(refinement.abstract_internal().is_empty());
        }
    }

    // The alias `spec`: the alias-free order puts `Twice::Done` first, and
    // the alias-including spellings would put `lose spec::Twice::ch` first.
    let unit = format!("{}{}", twice("spec"), refinement("spec", "Twice"));
    for entries in [
        json!(["spec::Twice::Done", "lose spec::Twice::ch"]),
        json!(["lose spec::Twice::ch", "spec::Twice::Done"]),
    ] {
        let value = json!([{"refinement": "CasTwice", "internal": entries}]);
        let graph = check_over("spec", &unit, Some(value), RefinementSupport::BUILD)
            .unwrap_or_else(|_| panic!("the lower-case alias checks"));
        assert_eq!(spellings(the_refinement(&graph)), expected);
    }
}

/// FR-147-AC-6 (TC-552 step 6): each defect of the value is refused with the
/// pointer of the offending value, and no list.
#[trace("TC-552", "FR-147-AC-6")]
#[test]
fn each_defect_of_the_value_is_refused_at_its_pointer() {
    let value = |entries: Value| json!([{"refinement": "CasTwice", "internal": entries}]);
    let vectors: Vec<Vector> = vec![
        (json!([{"refinement": "CasTwice"}]), MALFORMED, "/0", None),
        (
            json!([{"refinement": "CasTwice", "internal": "Spec::Twice::Done"}]),
            MALFORMED,
            "/0/internal",
            None,
        ),
        (value(json!([7])), MALFORMED, "/0/internal/0", None),
        (
            json!([{"refinement": 7, "internal": []}]),
            MALFORMED,
            "/0/refinement",
            None,
        ),
        (
            json!([{"refinement": "CasTwice", "internal": [], "visible": []}]),
            MALFORMED,
            "/0",
            None,
        ),
        (json!({"refinement": "CasTwice"}), MALFORMED, "", None),
        (json!([7]), MALFORMED, "/0", None),
        (value(json!([""])), MALFORMED, "/0/internal/0", None),
        (value(json!(["frob x"])), MALFORMED, "/0/internal/0", None),
        (
            value(json!(["Spec::Twice"])),
            MALFORMED,
            "/0/internal/0",
            None,
        ),
        (
            value(json!([" Spec::Twice::Done"])),
            MALFORMED,
            "/0/internal/0",
            None,
        ),
        (
            json!([{"refinement": "Nope", "internal": []}]),
            MISSING,
            "/0/refinement",
            None,
        ),
        (
            value(json!(["Other::Twice::Done"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            value(json!(["Spec::Other::Done"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            value(json!(["Spec::Twice::zz"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            value(json!(["spawn Spec::Twice::r"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            value(json!(["lose Spec::Twice::nochan"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            value(json!(["Spec::Twice::par"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            value(json!(["fork Spec::Twice::a1"])),
            MISSING,
            "/0/internal/0",
            None,
        ),
        (
            json!([
                {"refinement": "CasTwice", "internal": []},
                {"refinement": "CasTwice", "internal": []},
            ]),
            CONFLICTING,
            "/1",
            Some("/0"),
        ),
        (
            value(json!(["Spec::Twice::Done", "Spec::Twice::Done"])),
            CONFLICTING,
            "/0/internal/1",
            Some("/0/internal/0"),
        ),
    ];
    for (given, expected, pointer, first) in vectors {
        let found = refused(&cas_twice(), Some(given.clone()), RefinementSupport::BUILD);
        let defect = only(&found);
        assert_eq!(defect.code_and_cause(), expected, "{given}");
        assert_eq!(defect.pointer(), (pointer, first), "{given}");
        assert_eq!(
            defect.at, None,
            "a defect of the value has no source region"
        );
    }
}

/// FR-147-AC-7 (TC-552 step 7): a build whose support set omits the features
/// refuses a non-empty resolved list once, at the model alias after
/// `abstract`, and a protocol side once more at the protocol; an empty list
/// is not refused.
#[trace("TC-552", "FR-147-AC-7")]
#[test]
fn a_build_without_the_features_refuses_a_non_empty_list_once() {
    let model_unit = format!("{}{}", twice("Spec"), cas_refines_counter());
    let list_for_model =
        Some(json!([{"refinement": "CasRefinesCounter", "internal": ["Spec::Twice::Done"]}]));
    let support = RefinementSupport {
        protocol_abstract_side: true,
        refinement_internal_list: false,
    };
    let found = refused(&model_unit, list_for_model, support);
    let list = only(&found);
    assert_eq!(list.code_and_cause(), UNSUPPORTED);
    assert_eq!(list.feature(), "refinement-internal-list");
    assert_eq!(list.at.as_deref(), Some("Spec"));

    // The protocol subject in a build omitting both: two refusals, each once.
    let found = refused(&cas_twice(), internal(&["Spec::Twice::Done"]), UNBUILT);
    assert_eq!(
        found.len(),
        2,
        "{:?}",
        found.iter().map(|f| &f.at).collect::<Vec<_>>()
    );
    let mut named: Vec<_> = found
        .iter()
        .map(|f| (f.feature(), f.at.as_deref().expect("a region")))
        .collect();
    named.sort_unstable();
    assert_eq!(
        named,
        [
            ("protocol-abstract-side", "Twice"),
            ("refinement-internal-list", "Spec")
        ]
    );
    for refusal in &found {
        assert_eq!(refusal.code_and_cause(), UNSUPPORTED);
    }

    // An empty list is not refused for the list.
    let found = refused(&cas_twice(), internal(&[]), UNBUILT);
    assert_eq!(only(&found).feature(), "protocol-abstract-side");
}

/// FR-135-AC-5: a protocol abstract side in a build that omits
/// `protocol-abstract-side` refuses `not-yet-implemented` at the protocol
/// name, with no other diagnostic about the side, and the model subject is
/// unaffected.
#[trace("TC-540", "FR-135-AC-5")]
#[test]
fn a_build_without_the_protocol_side_refuses_it_at_the_protocol_name() {
    let support = RefinementSupport {
        protocol_abstract_side: false,
        refinement_internal_list: true,
    };
    let found = refused(&cas_twice(), None, support);
    let side = only(&found);
    assert_eq!(side.code_and_cause(), UNSUPPORTED);
    assert_eq!(side.feature(), "protocol-abstract-side");
    assert_eq!(side.at.as_deref(), Some("Twice"));
    let RefinementCause::Unsupported { profile, .. } = side.refinement() else {
        panic!("unsupported");
    };
    assert_eq!(profile, "filament.temporal.infinite-trace/v1");
    // A name the unit does not declare is not reported either.
    let found = refused(
        &mutated(
            &cas_twice(),
            "abstract Spec::Twice",
            "abstract Spec::Thrice",
        ),
        None,
        support,
    );
    assert_eq!(only(&found).feature(), "protocol-abstract-side");

    // The rest of the declaration is still checked and reported beside it.
    let missing_row = mutated(&cas_twice(), "step Impl::Counter::peek -> stutter;", "");
    let found = refused(&missing_row, None, support);
    assert_eq!(found.len(), 2);
    assert_eq!(found[0].feature(), "protocol-abstract-side");
    assert!(matches!(
        found[1].refinement(),
        RefinementCause::MissingRow { .. }
    ));

    let unit = format!("{}{}", twice("Spec"), cas_refines_counter());
    check(&unit, None, UNBUILT).unwrap_or_else(|_| panic!("a model subject checks"));
}

/// FR-147-AC-9 (TC-552 step 9): `abstract_internal` is alias-free, and
/// renaming the abstract alias with the value's spellings to match changes
/// neither the node key nor what the node body writes: the keyed rows, class
/// catalog and internal list. The empty list keeps the key and has no list
/// to write.
#[trace("TC-552", "FR-147-AC-9")]
#[test]
fn the_internal_list_changes_the_node_body_and_not_its_key() {
    let node_of = |graph: &SourceCheckedGraph| {
        let refinement = the_refinement(graph);
        let identity = keyed_refinement_node(refinement, "CasTwice");
        let written: Vec<String> = spellings(refinement)
            .into_iter()
            .map(str::to_owned)
            .collect();
        let body = (
            refinement.row_keys().clone(),
            refinement.class_catalog_keys().cloned(),
            written.clone(),
        );
        (written, identity.clone(), body)
    };

    let listed = checked(&cas_twice(), internal(&["Spec::Twice::Done"]));
    assert_eq!(spellings(the_refinement(&listed)), ["Twice::Done"]);
    let renamed = check_over(
        "S",
        &format!("{}{}", twice("S"), refinement("S", "Twice")),
        internal(&["S::Twice::Done"]),
        RefinementSupport::BUILD,
    )
    .unwrap_or_else(|found| panic!("the renamed alias checks: {found:?}"));
    assert_eq!(spellings(the_refinement(&renamed)), ["Twice::Done"]);
    let empty = checked(&cas_twice(), internal(&[]));
    assert!(the_refinement(&empty).abstract_internal().is_empty());

    let (listed_written, listed_key, listed_body) = node_of(&listed);
    let (renamed_written, renamed_key, renamed_body) = node_of(&renamed);
    let (empty_written, empty_key, empty_body) = node_of(&empty);
    assert_eq!(listed_written, ["Twice::Done"]);
    assert_eq!(renamed_written, listed_written);
    assert_eq!(renamed_key, listed_key);
    assert_eq!(renamed_body, listed_body);
    assert!(empty_written.is_empty());
    assert_eq!(empty_key, listed_key);
    assert_ne!(empty_body, listed_body);
}

/// FR-147-AC-11 (TC-552 step 11): in a build omitting both features the
/// resolution defects are reported whatever the support set says and the
/// not-yet-built refusal is reported only for a resolved non-empty list.
#[trace("TC-552", "FR-147-AC-11")]
#[test]
fn resolution_defects_are_reported_before_the_unbuilt_feature() {
    // An unresolved entry on the protocol subject: `missing-name`, no
    // `refinement-internal-list` refusal, and the protocol side's own.
    let found = refused(&cas_twice(), internal(&["Spec::Twice::zz"]), UNBUILT);
    let mut pairs: Vec<_> = found
        .iter()
        .map(|f| match f.refinement() {
            RefinementCause::Unsupported { feature, .. } => (feature.name(), None),
            RefinementCause::InternalList(defect) => ("list", Some(defect.pointer.as_str())),
            other => panic!("{other:?}"),
        })
        .collect();
    pairs.sort_unstable();
    assert_eq!(
        pairs,
        [
            ("list", Some("/0/internal/0")),
            ("protocol-abstract-side", None)
        ]
    );

    // A value attributable to no refinement reports its defect alone.
    let model_unit = format!("{}{}", twice("Spec"), cas_refines_counter());
    for value in [json!([{}]), json!([{"refinement": 7, "internal": []}])] {
        let found = refused(&model_unit, Some(value), UNBUILT);
        assert!(
            found
                .iter()
                .all(|f| matches!(f.refinement(), RefinementCause::InternalList(_))),
            "{:?}",
            found.iter().map(|f| f.refinement()).collect::<Vec<_>>()
        );
    }

    // On a model subject only the shape, the spelling, the repetition and
    // the refinement name are checked: an entry that names a protocol is
    // not resolved, and the well-formed list is reported as not built.
    let model =
        |entries: Value| Some(json!([{"refinement": "CasRefinesCounter", "internal": entries}]));
    let found = refused(
        &model_unit,
        model(json!(["Other::Twice::Done", "Spec::Twice::zz"])),
        UNBUILT,
    );
    assert_eq!(only(&found).feature(), "refinement-internal-list");
    let found = refused(&model_unit, model(json!(["frob x"])), UNBUILT);
    assert_eq!(only(&found).code_and_cause(), MALFORMED);
    let found = refused(
        &model_unit,
        model(json!(["Spec::Twice::Done", "Spec::Twice::Done"])),
        UNBUILT,
    );
    assert_eq!(only(&found).code_and_cause(), CONFLICTING);
}

/// FR-147-AC-12 (TC-552 step 12): in a build that has the feature, a
/// non-empty list on a model subject is `malformed-declaration` at the
/// object, with no `not-yet-implemented`; an empty list does not refuse.
#[trace("TC-552", "FR-147-AC-12")]
#[test]
fn a_non_empty_list_on_a_model_subject_is_malformed_once_the_feature_is_built() {
    let unit = format!("{}{}", twice("Spec"), cas_refines_counter());
    let list =
        |entries: Value| Some(json!([{"refinement": "CasRefinesCounter", "internal": entries}]));
    let found = refused(
        &unit,
        list(json!(["Spec::Twice::Done"])),
        RefinementSupport::BUILD,
    );
    let object = only(&found);
    assert_eq!(object.code_and_cause(), MALFORMED);
    assert_eq!(object.pointer(), ("/0", None));
    assert_eq!(object.at, None);
    checked(&unit, list(json!([])));
}

/// FR-147-AC-13 (TC-552 step 13): the refinement checks to the same value
/// whether the protocol is declared before or after it, and a protocol
/// refused by its own checks reports its own refusals alone.
#[trace("TC-552", "FR-147-AC-13")]
#[test]
fn the_protocol_is_checked_before_the_refinement_whatever_the_source_order() {
    let before = checked(&cas_twice(), internal(&["Spec::Twice::Done"]));
    let after = checked(
        &format!("{}{}", refinement("Spec", "Twice"), twice("Spec")),
        internal(&["Spec::Twice::Done"]),
    );
    let (before, after) = (the_refinement(&before), the_refinement(&after));
    assert_eq!(before.abstract_side(), after.abstract_side());
    assert_eq!(before.abstract_internal(), after.abstract_internal());
    // A row's body is located at its own source site, which moves with
    // the source order; everything else checks to the same value.
    let unsited = |rows: &dyn std::fmt::Debug| {
        let text = format!("{rows:?}");
        let mut out = String::with_capacity(text.len());
        let mut rest = text.as_str();
        while let Some(at) = rest.find("refinement row ") {
            out.push_str(&rest[..at]);
            let end = rest[at..].find('"').map_or(rest.len(), |end| at + end);
            rest = &rest[end..];
        }
        out.push_str(rest);
        out
    };
    assert_eq!(unsited(&before.steps()), unsited(&after.steps()));
    assert_eq!(unsited(&before.objects()), unsited(&after.objects()));
    assert_eq!(
        format!("{:?}", before.populations()),
        format!("{:?}", after.populations())
    );
    assert!(before.populations() == after.populations());
    assert!(
        row_nodes(&before) == row_nodes(&after),
        "a row's node types or literals differ"
    );

    // `Twice` refused by its own checks: a role on a type that is no object
    // type of any model. The refusals are those of the clause checked alone.
    let broken = mutated(
        &twice("Spec"),
        "role w on Spec::Counter;",
        "role w on Spec::Nope;",
    );
    let alone = refused(&broken, None, RefinementSupport::BUILD);
    assert!(!alone.is_empty());
    let found = refused(
        &format!("{broken}{}", refinement("Spec", "Twice")),
        internal(&["Spec::Twice::Done"]),
        RefinementSupport::BUILD,
    );
    let debug = |found: &[Found]| -> Vec<String> {
        found.iter().map(|f| format!("{:?}", f.refusal)).collect()
    };
    assert_eq!(debug(&found), debug(&alone));
    assert!(found.iter().all(|f| f.refinement_or_none().is_none()));
}

/// FR-136-AC-11 (TC-541): when an earlier declaration stops S3 before the
/// protocol clauses, model-only refusals from an abstract-protocol
/// refinement still follow the unit refusal.
#[trace("TC-541", "FR-136-AC-11")]
#[test]
fn an_abstract_protocol_refinement_keeps_its_refusals_after_the_function_gate() {
    let refinement = with_refinement_rows(
        cas_twice(),
        "\npopulation Spec::counters from Impl::counters;\n",
    );
    let body = format!("function Broken using v(x: Integer): Boolean pure {{ x }}\n{refinement}");

    let found = refused(&body, None, RefinementSupport::BUILD);
    assert_eq!(found.len(), 2, "{found:?}");
    assert_eq!(
        found[0].code_and_cause(),
        (Code::IllTyped, Some("type-mismatch")),
        "the function refusal stays first: {found:?}"
    );
    assert_eq!(found[1].code_and_cause(), CONFLICTING, "{found:?}");
    assert!(matches!(
        found[1].refinement(),
        RefinementCause::Conflicting { .. }
    ));
}

/// FR-136-AC-11 (TC-541): a concrete-protocol refinement's model-only
/// refusals survive the same pre-clause gate.
#[trace("TC-541", "FR-136-AC-11")]
#[test]
fn a_concrete_protocol_refinement_keeps_its_refusals_after_the_function_gate() {
    let refinement = mutated(
        &cas_refines_counter(),
        "step Impl::Counter::beginA -> stutter;",
        "step Impl::Local::E -> stutter;",
    );
    let refinement = with_refinement_rows(
        refinement,
        "\npopulation Spec::counters from Impl::counters;\n",
    );
    let body = format!(
        "function Broken using v(x: Integer): Boolean pure {{ x }}\n{}{refinement}",
        impl_protocol(),
    );

    let found = refused(&body, None, RefinementSupport::BUILD);
    assert_eq!(found.len(), 2, "{found:?}");
    assert_eq!(
        found[0].code_and_cause(),
        (Code::IllTyped, Some("type-mismatch")),
        "the function refusal stays first: {found:?}"
    );
    assert_eq!(found[1].code_and_cause(), CONFLICTING, "{found:?}");
    assert!(matches!(
        found[1].refinement(),
        RefinementCause::Conflicting { .. }
    ));
}

fn with_refinement_rows(mut body: String, rows: &str) -> String {
    let closing = body
        .rfind('}')
        .expect("a refinement body ends with a brace");
    body.insert_str(closing, rows);
    body
}

impl Found {
    fn refinement_or_none(&self) -> Option<&RefinementCause> {
        match self.refusal.cause.as_ref() {
            CheckCause::Refinement(refusal) => Some(&refusal.cause),
            _ => None,
        }
    }
}

/// The protocol `Full`: one node or channel or role of the classes an
/// internal list can name over the counter model.
fn full() -> String {
    "protocol Full using p over (c: Spec::Counter) on origin {\n\
     role w on Spec::Counter;\n\
     role pool each Spec::Counter from counters max 2 lifetime until (true);\n\
     channel ch from w to w carries Boolean ordering unordered delivery unknown \
     capacity 2 overflow block;\n\
     run sequence Main {\n\
     attempt att by w on Spec::Counter::inc contracts [] as (r1: Boolean) { true };\n\
     event ev by w as (e1: Boolean) { true };\n\
     fence fe ordering seq_cst;\n\
     parallel par memory tso {\n\
     branch l sequence L { send tx via ch as (m1: Boolean) { true }; }\n\
     branch r receive rx via ch of l::L::tx as (m2: Boolean) { true };\n\
     } join all [l, r];\n\
     }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n"
    .to_owned()
}

fn impl_protocol() -> String {
    "protocol Local using p over (i: Impl::Counter) on origin {\n\
     role worker on Impl::Counter;\n\
     run sequence Main { event E by worker as (e: Boolean) { true }; }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n"
    .to_owned()
}

fn impl_parallel_protocol() -> String {
    "protocol ParallelLocal using p over (i: Impl::Counter) on origin {\n\
     role worker on Impl::Counter;\n\
     run sequence Main {\n\
     parallel par memory tso {\n\
     branch left sequence Left { } branch right sequence Right { }\n\
     } join all [left, right];\n\
     }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n"
    .to_owned()
}

/// FR-147-AC-8 (TC-552 step 8; the `timeout`, `cattempt`, `cend` and
/// `activate` classes are `the_timeout_cattempt_cend_and_activate_classes_resolve`,
/// and the `cfail`, `ctimeout` and `cexpire` classes
/// `the_cfail_ctimeout_and_cexpire_classes_resolve`): each class spells and
/// resolves over `Full` and makes exactly its own class internal, in the byte
/// order of the alias-free spellings.
#[trace("TC-552", "FR-147-AC-8")]
#[test]
fn each_class_spells_and_resolves_over_a_protocol_that_has_it() {
    let unit = format!("{}{}", full(), refinement("Spec", "Full"));
    let entries = [
        "Spec::Full::att",
        "Spec::Full::ev",
        "Spec::Full::tx",
        "Spec::Full::rx",
        "Spec::Full::Done",
        "Spec::Full::fe",
        "fork Spec::Full::par",
        "join Spec::Full::par",
        "duplicate Spec::Full::ch",
        "lose Spec::Full::ch",
        "spawn Spec::Full::pool",
        "retire Spec::Full::pool",
        "memory flush",
    ];
    let graph = checked(&unit, internal(&entries));
    let mut expected: Vec<String> = entries
        .iter()
        .map(|entry| entry.replace("Spec::", ""))
        .collect();
    expected.sort();
    let resolved: Vec<String> = spellings(the_refinement(&graph))
        .into_iter()
        .map(str::to_owned)
        .collect();
    assert_eq!(resolved, expected);

    // The bare path of a `parallel` node is no class, a static role is no
    // replicated one, and the memory kind is the model's.
    for entry in [
        "Spec::Full::par",
        "spawn Spec::Full::w",
        "retire Spec::Full::w",
        "memory nope",
        "activate Spec::Full",
    ] {
        let found = refused(&unit, internal(&[entry]), RefinementSupport::BUILD);
        assert_eq!(only(&found).code_and_cause(), MISSING, "{entry}");
    }
}

/// SR-1708001 FND-001 (FR-432-AC-8, FR-375 "Checked class catalog"): the
/// entry `memory drain` makes exactly the drain class internal, a class of
/// every source-default model: over `Full` (`parallel par memory tso`)
/// alone and beside `memory flush`, and over the same protocol under `sc`
/// and `ra`, where `memory flush` names no class.
#[trace("TC-552", "FR-147-AC-8")]
#[test]
fn a_memory_drain_entry_makes_the_drain_class_internal_under_every_model() {
    for model in ["tso", "sc", "ra"] {
        let protocol = full().replace("memory tso", &format!("memory {model}"));
        let unit = format!("{protocol}{}", refinement("Spec", "Full"));
        let graph = checked(&unit, internal(&["memory drain"]));
        assert_eq!(
            spellings(the_refinement(&graph)),
            ["memory drain"],
            "{model}"
        );
        if model == "tso" {
            let graph = checked(&unit, internal(&["memory drain", "memory flush"]));
            assert_eq!(
                spellings(the_refinement(&graph)),
                ["memory drain", "memory flush"]
            );
        } else {
            let found = refused(&unit, internal(&["memory flush"]), RefinementSupport::BUILD);
            assert_eq!(only(&found).code_and_cause(), MISSING, "{model}");
        }
    }
}

/// The protocol `Rich`: an `await` (the `timeout` class), an `on each`
/// trigger (the `activate` class) and a compensation template `Undo` (the
/// `cattempt` and `cend` classes) over the counter model, whose record
/// `Try` is the template's attempt type.
fn rich() -> String {
    "protocol Rich using p over (c: Spec::Counter) on each (trg0: Boolean) {\n\
     role w on Spec::Counter;\n\
     compensate Undo for Main::Applied as (failure: Boolean) by w \
     on Spec::Counter::inc using tm clock \"ticks\" {\n\
     activate first (trigger: Boolean) when { true } { }\n\
     within [0,10]; attempts 2 of Spec::Try;\n\
     retry (current_attempt: Spec::Try, prior: Spec::Try) { true };\n\
     commit Main::Committed; recover (recovery: Boolean) { true }; }\n\
     run sequence Main {\n\
     attempt Tried by w on Spec::Counter::inc contracts [] as (tried: Boolean) { true };\n\
     effect Applied of Tried as (applied: Boolean) { true };\n\
     commit Committed by w as (committed: Boolean) { true };\n\
     await Wait after Tried using tm clock \"wall\" within [0,1] \
     match event Seen by w as (seen: Boolean) { true }; \
     then sequence Then { } timeout sequence Late { }\n\
     }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n"
    .to_owned()
}

/// FR-147-AC-8 (TC-552 step 8): the `timeout` class of an `await` node, the
/// `cattempt` and `cend` classes of a compensation template and the
/// `activate` class of an `on each` trigger spell and resolve; an `on origin`
/// protocol has no trigger. With `Full`'s test, every class of the criterion.
#[trace("TC-552", "FR-147-AC-8")]
#[test]
fn the_timeout_cattempt_cend_and_activate_classes_resolve() {
    let unit = format!("{}{}", rich(), refinement("Spec", "Rich"));
    let entries = [
        "Spec::Rich::Wait",
        "activate Spec::Rich",
        "Spec::Rich::Undo",
        "cend Spec::Rich::Undo",
    ];
    let graph = checked(&unit, internal(&entries));
    let resolved: Vec<&str> = spellings(the_refinement(&graph));
    assert_eq!(
        resolved,
        [
            "Rich::Undo",
            "Rich::Wait",
            "activate Rich",
            "cend Rich::Undo"
        ]
    );
    // `cend` names a compensation template only.
    for entry in ["cend Spec::Rich::Wait", "cend Spec::Rich::Tried"] {
        let found = refused(&unit, internal(&[entry]), RefinementSupport::BUILD);
        assert_eq!(only(&found).code_and_cause(), MISSING, "{entry}");
    }
    // An `on origin` protocol has no trigger to activate.
    let found = refused(
        &format!("{}{}", twice("Spec"), refinement("Spec", "Twice")),
        internal(&["activate Spec::Twice"]),
        RefinementSupport::BUILD,
    );
    assert_eq!(only(&found).code_and_cause(), MISSING);
}

/// FR-147-AC-8 (TC-552 step 8) and FSpec FR-432-AC-8: the `cfail`, `ctimeout`
/// and `cexpire` entries of a compensation template spell and resolve, each to
/// its own class, and name a template only.
#[trace("TC-552", "FR-147-AC-8", "FSpec-TC-386", "FSpec-FR-432-AC-8")]
#[test]
fn the_cfail_ctimeout_and_cexpire_classes_resolve() {
    let unit = format!("{}{}", rich(), refinement("Spec", "Rich"));
    for keyword in ["cfail", "ctimeout", "cexpire"] {
        let graph = checked(&unit, internal(&[&format!("{keyword} Spec::Rich::Undo")]));
        assert_eq!(
            spellings(the_refinement(&graph)),
            [format!("{keyword} Rich::Undo")],
            "{keyword}"
        );
        for member in ["Wait", "Tried"] {
            let entry = format!("{keyword} Spec::Rich::{member}");
            let found = refused(&unit, internal(&[&entry]), RefinementSupport::BUILD);
            assert_eq!(only(&found).code_and_cause(), MISSING, "{entry}");
        }
    }
}

/// FSpec FR-375-AC-23: a compensation template's five classes are all
/// catalogued, on the template node, with no step row naming them; `cfail`,
/// `ctimeout` and `cexpire` have no binder types.
#[trace("FSpec-TC-310", "FSpec-FR-375-AC-23")]
#[test]
fn the_catalog_carries_every_class_of_a_compensation_template() {
    let graph = checked(&format!("{}{}", rich(), refinement("Spec", "Rich")), None);
    let catalog = the_refinement(&graph)
        .class_catalog()
        .expect("protocol subject contributes a class catalog");
    let template: Vec<_> = catalog
        .abstract_side()
        .iter()
        .filter(|class| class.class().ends_with("Rich::Undo"))
        .collect();
    assert_eq!(
        template
            .iter()
            .map(|class| class.class())
            .collect::<Vec<_>>(),
        [
            "Rich::Undo",
            "cend Rich::Undo",
            "cexpire Rich::Undo",
            "cfail Rich::Undo",
            "ctimeout Rich::Undo",
        ]
    );
    assert!(matches!(
        template[0].node(),
        Some(RefinementCatalogNode::ProtocolNode { protocol, .. }) if protocol == "Rich"
    ));
    for class in &template[2..] {
        assert_eq!(class.node(), template[0].node(), "{}", class.class());
        assert!(class.binder_types().is_empty(), "{}", class.class());
    }
}

/// The class catalog is derived from the checked subjects, includes classes
/// with no authored row, and retains their node, binder and source-memory
/// facts in canonical alias-free order.
#[trace("FSpec-FR-375-AC-23", "FSpec-TC-310")]
#[test]
fn class_catalog_is_complete_and_independent_of_refinement_rows() {
    let graph = checked(
        &format!(
            "{}{}{}{}",
            full(),
            impl_protocol(),
            impl_parallel_protocol(),
            refinement("Spec", "Full")
        ),
        None,
    );
    let catalog = the_refinement(&graph)
        .class_catalog()
        .expect("protocol subject contributes a class catalog");

    let concrete: Vec<&str> = catalog
        .concrete()
        .iter()
        .map(|class| class.class())
        .collect();
    let mut expected_concrete = vec![
        "Counter::beginA",
        "Counter::beginB",
        "Counter::commitA",
        "Counter::commitB",
        "Counter::peek",
        "Counter::retryA",
        "Counter::retryB",
        "Local::Done",
        "Local::E",
        "ParallelLocal::Done",
        "fork ParallelLocal::par",
        "join ParallelLocal::par",
        "memory drain",
        "memory flush",
    ];
    expected_concrete.sort_by(|left, right| left.as_bytes().cmp(right.as_bytes()));
    assert_eq!(concrete, expected_concrete);
    assert!(catalog
        .concrete()
        .iter()
        .take(7)
        .all(|class| matches!(class.node(), Some(RefinementCatalogNode::Operation(_)))));
    assert_eq!(the_refinement(&graph).steps().len(), 7);
    assert_eq!(
        catalog
            .concrete()
            .iter()
            .filter(|class| class.class() == "memory flush")
            .count(),
        1
    );
    assert!(catalog
        .concrete()
        .iter()
        .filter(|class| class.class().starts_with("Local::"))
        .all(|class| matches!(
            class.node(),
            Some(RefinementCatalogNode::ProtocolNode { protocol, .. }) if protocol == "Local"
        )));

    let abstract_classes: Vec<&str> = catalog
        .abstract_side()
        .iter()
        .map(|class| class.class())
        .collect();
    let mut expected = [
        "Full::att",
        "Full::ev",
        "Full::fe",
        "Full::Done",
        "Full::rx",
        "Full::tx",
        "fork Full::par",
        "join Full::par",
        "duplicate Full::ch",
        "lose Full::ch",
        "spawn Full::pool",
        "retire Full::pool",
        "memory drain",
        "memory flush",
    ];
    expected.sort_by(|left, right| left.as_bytes().cmp(right.as_bytes()));
    assert_eq!(abstract_classes, expected);

    let fork = catalog
        .abstract_side()
        .iter()
        .find(|class| class.class() == "fork Full::par")
        .expect("fork class");
    let join = catalog
        .abstract_side()
        .iter()
        .find(|class| class.class() == "join Full::par")
        .expect("join class");
    assert_eq!(fork.node(), join.node());

    let event = catalog
        .abstract_side()
        .iter()
        .find(|class| class.class() == "Full::ev")
        .expect("event class");
    assert!(matches!(
        event.node(),
        Some(RefinementCatalogNode::ProtocolNode { protocol, .. }) if protocol == "Full"
    ));
    assert_eq!(event.binder_types(), [ValueType::Boolean]);

    let memory = catalog
        .abstract_side()
        .iter()
        .find(|class| class.class() == "memory flush")
        .expect("memory class");
    assert_eq!(
        memory.memory_model(),
        Some(filament_semantic_value::memory::MemoryModelName::Tso)
    );
    assert_eq!(memory.node(), None);
    assert!(memory.binder_types().is_empty());

    let model_only = checked(
        &refinement("Spec", "Full").replace("abstract Spec::Full", "abstract Spec"),
        None,
    );
    assert!(the_refinement(&model_only).class_catalog().is_none());
}

/// FR-135-AC-9 (TC-540): a non-empty resolved list refuses
/// `unsupported_construct`/`not-yet-implemented` naming
/// `refinement-internal-list`, once for the refinement, at the first token of
/// the name after `abstract`, with no `subject` member and the profile
/// identity; the pair is the one FR-341-AC-5 classifies `unsupported`
/// (checked on the pair in fsl-replay). A list with a resolution defect
/// reports the defect and not this pair.
#[trace("TC-540", "FR-135-AC-9")]
#[test]
fn the_list_refusal_names_the_feature_the_refinement_and_no_subject() {
    let support = RefinementSupport {
        protocol_abstract_side: true,
        refinement_internal_list: false,
    };
    let found = refused(&cas_twice(), internal(&["Spec::Twice::Done"]), support);
    let list = only(&found);
    assert_eq!(list.code_and_cause(), UNSUPPORTED);
    assert_eq!(list.at.as_deref(), Some("Spec"));
    let CheckCause::Refinement(refusal) = list.refusal.cause.as_ref() else {
        panic!("a refinement refusal");
    };
    assert_eq!(refusal.refinement, "CasTwice");
    let RefinementCause::Unsupported {
        feature, profile, ..
    } = &refusal.cause
    else {
        panic!("not yet implemented: {:?}", refusal.cause);
    };
    assert_eq!(feature.name(), "refinement-internal-list");
    assert_eq!(profile, "filament.temporal.infinite-trace/v1");

    let found = refused(&cas_twice(), internal(&["Spec::Twice::zz"]), support);
    assert_eq!(only(&found).code_and_cause(), MISSING);
}

/// FR-147-AC-11 and FR-147 "Precedence": the defects of the value are
/// reported beside the refusals of the rest of the stage, which would
/// otherwise end it first.
#[trace("TC-552", "FR-147-AC-11")]
#[test]
fn the_defects_of_the_value_are_reported_beside_another_refinements_refusal() {
    let unit = format!(
        "{}{}",
        twice("Spec"),
        mutated(
            &cas_refines_counter(),
            "step Impl::Counter::peek -> stutter;",
            ""
        )
    );
    let value = Some(json!([{"refinement": "CasRefinesCounter", "internal": [7]}]));
    let found = refused(&unit, value, RefinementSupport::BUILD);
    let mut kinds: Vec<_> = found
        .iter()
        .map(|f| match f.refinement() {
            RefinementCause::MissingRow { .. } => "missing row",
            RefinementCause::InternalList(_) => "list defect",
            other => panic!("{other:?}"),
        })
        .collect();
    kinds.sort_unstable();
    assert_eq!(kinds, ["list defect", "missing row"]);
}

/// A shape defect of an object that names a refinement is that refinement's
/// alone: its entries are not resolved, so nothing else is reported for it.
#[trace("TC-552", "FR-147-AC-6")]
#[test]
fn a_shape_defect_of_a_named_object_is_reported_once() {
    let object = |name: &str, entries: Value| {
        Some(json!([{"refinement": name, "internal": entries, "visible": []}]))
    };
    let found = refused(
        &cas_twice(),
        object("CasTwice", json!(["Spec::Twice::zz"])),
        RefinementSupport::BUILD,
    );
    let defect = only(&found);
    assert_eq!(defect.code_and_cause(), MALFORMED);
    assert_eq!(defect.pointer(), ("/0", None));
    let unit = format!("{}{}", twice("Spec"), cas_refines_counter());
    let found = refused(
        &unit,
        object("CasRefinesCounter", json!(["Spec::Twice::Done"])),
        RefinementSupport::BUILD,
    );
    assert_eq!(only(&found).pointer(), ("/0", None));
}

/// A clause refused by its controls check reports its own refusals alone:
/// the refinement does not resolve a list entry against what the clause
/// failed to check.
#[trace("TC-552", "FR-147-AC-13")]
#[test]
fn a_clause_refused_by_its_controls_check_gives_no_name_error() {
    let broken = mutated(&twice("Spec"), "from w to w", "from w to nobody");
    let alone = refused(&broken, None, RefinementSupport::BUILD);
    assert!(!alone.is_empty());
    let found = refused(
        &format!("{broken}{}", refinement("Spec", "Twice")),
        internal(&["lose Spec::Twice::ch"]),
        RefinementSupport::BUILD,
    );
    assert_eq!(found.len(), alone.len());
    assert!(found.iter().all(|f| f.refinement_or_none().is_none()));
}

/// FR-147 "Abstract side": the protocol's state takes no row, so an object
/// row's field row naming a protocol binder is refused
/// `invalid_model_binding`/`malformed-declaration`.
#[trace("TC-552")]
#[test]
fn a_field_row_naming_a_protocol_binder_is_refused() {
    let row = mutated(
        &cas_twice(),
        "{ value = self.value; }",
        "{ value = self.value; r1 = self.value; }",
    );
    let found = refused(&row, None, RefinementSupport::BUILD);
    let field = only(&found);
    assert_eq!(
        field.code_and_cause(),
        MALFORMED,
        "{:?}",
        field.refinement()
    );
}

/// `CasTwice` with `commitA`'s row replaced by `target`.
fn node_row(target: &str) -> String {
    mutated(
        &cas_twice(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        &format!("step Impl::Counter::commitA -> {target};"),
    )
}

/// FR-147-AC-14 (TC-552 step 14), admitted rows: `a1` applies `inc`, which
/// has no parameter and no result, so its binder record is the receiver
/// alone. A list left out and `_` leave it open.
#[trace("TC-552", "FR-147-AC-14")]
#[test]
fn a_node_row_whose_arguments_fit_the_binder_record_checks() {
    for (target, open) in [
        ("node Spec::Twice::a1(self)", 0),
        ("node Spec::Twice::a1(_)", 1),
        ("node Spec::Twice::a1", 1),
    ] {
        let graph = checked(&node_row(target), None);
        let arguments: Vec<_> = the_refinement(&graph)
            .steps()
            .iter()
            .filter_map(|step| match &step.target() {
                CheckedStepTarget::Node {
                    node, arguments, ..
                } if node == "a1" => Some(arguments),
                _ => None,
            })
            .collect();
        let [arguments] = arguments.as_slice() else {
            panic!("{target}: one node row");
        };
        assert_eq!(arguments.len(), 1, "{target}: one field");
        assert_eq!(
            arguments
                .iter()
                .filter(|argument| argument.is_none())
                .count(),
            open,
            "{target}"
        );
    }
}

/// FR-147-AC-14 (TC-552 step 14), the count: a list whose length differs
/// from the field count refuses `ill_typed`/`operator-ineligible` at the
/// node, retaining both counts.
#[trace("TC-552", "FR-147-AC-14")]
#[test]
fn a_node_row_with_the_wrong_argument_count_is_refused_at_the_node() {
    for (target, actual) in [
        ("node Spec::Twice::a1(self, 1, 2)", 3),
        ("node Spec::Twice::a1(self, _)", 2),
    ] {
        let found = refused(&node_row(target), None, RefinementSupport::BUILD);
        let count = only(&found);
        assert_eq!(
            count.code_and_cause(),
            (Code::IllTyped, Some("operator-ineligible")),
            "{target}"
        );
        assert_eq!(count.at.as_deref(), Some("Spec::Twice::a1"), "{target}");
        assert!(
            matches!(count.refinement(),
            RefinementCause::NodeArgumentCount { node, expected: 1, actual: found }
                if node == "Spec::Twice::a1" && *found == actual),
            "{target}"
        );
    }
}

/// FR-147-AC-14 (TC-552 step 14), the type: an argument that is not its
/// field's type refuses `ill_typed`/`type-mismatch` at the argument,
/// retaining the field's type and the argument's.
#[trace("TC-552", "FR-147-AC-14")]
#[test]
fn a_node_row_argument_of_the_wrong_type_is_refused_at_the_argument() {
    let found = refused(
        &node_row("node Spec::Twice::a1(true)"),
        None,
        RefinementSupport::BUILD,
    );
    let mismatch = only(&found);
    assert_eq!(
        mismatch.code_and_cause(),
        (Code::IllTyped, Some("type-mismatch"))
    );
    assert_eq!(mismatch.at.as_deref(), Some("true"));
    let RefinementCause::NodeArgumentType {
        node,
        position,
        expected,
        actual,
    } = mismatch.refinement()
    else {
        panic!("a node argument type refusal: {:?}", mismatch.refinement());
    };
    assert_eq!((node.as_str(), *position), ("Spec::Twice::a1", 0));
    // The role `w` of `Twice` is `on Spec::Counter`.
    let base = checked(&cas_twice(), None);
    let counter = base
        .checked()
        .protocol("Twice")
        .and_then(|twice| twice.roles().first())
        .and_then(|role| role.context().cloned())
        .expect("the role w acts on Spec::Counter");
    assert_eq!(**expected, filament_exact::ValueType::Reference(counter));
    assert_eq!(**actual, filament_exact::ValueType::Boolean);
}

/// FR-432-AC-14's protocol over the abstract counter: `a1` applies `inc`
/// (the receiver alone), `a2` applies `quad` (a parameter and a result),
/// `ev` is an event of the two-field record `Spec::Evt`, `eb` of a Boolean,
/// `ch` carries a Boolean and `Done` finishes with one.
fn rec() -> String {
    "protocol Rec using p over (c: Spec::Counter) on origin {\n\
     role w on Spec::Counter;\n\
     channel ch from w to w carries Boolean ordering unordered delivery unknown \
     capacity 2 overflow block;\n\
     run sequence Main {\n\
     attempt a1 by w on Spec::Counter::inc contracts [] as (r1: Boolean) { true };\n\
     attempt a2 by w on Spec::Counter::quad contracts [] as (r2: Boolean) { true };\n\
     event ev by w as (e: Spec::Evt) { true };\n\
     event eb by w as (b: Boolean) { true };\n\
     send tx via ch as (m1: Boolean) { true };\n\
     receive rx via ch of Main::tx as (m2: Boolean) { true };\n\
     effect fx of a1 as (f: Boolean) { true };\n\
     commit cm by w as (k: Spec::Evt) { true };\n\
     }\n\
     finish Done as (d: Boolean) { true };\n\
     }\n"
    .to_owned()
}

fn rec_row(target: &str) -> String {
    let unit = format!("{}{}", rec(), refinement("Spec", "Rec"));
    mutated(
        &unit,
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        &format!("step Impl::Counter::commitA -> {target};"),
    )
}

/// FR-432-AC-14 (the FSL half, FR-147-AC-14): the parameter and the result
/// of an attempt, and the fields of an event's record, are fields of the
/// binder record; the rows that fit are admitted.
#[trace("TC-552", "FR-147-AC-14")]
#[test]
fn the_binder_record_has_a_field_per_parameter_result_and_record_field() {
    for (target, fields) in [
        ("node Spec::Rec::a2(self, 1, _)", 3),
        ("node Spec::Rec::a2", 3),
        ("node Spec::Rec::ev(true, 3)", 2),
        ("node Spec::Rec::eb(true)", 1),
        ("node Spec::Rec::tx(true)", 1),
        ("node Spec::Rec::rx(_)", 1),
        ("node Spec::Rec::Done(true)", 1),
        ("node Spec::Rec::fx(true)", 1),
        ("node Spec::Rec::cm(true, 3)", 2),
    ] {
        let graph = checked(&rec_row(target), None);
        let arguments: Vec<_> = the_refinement(&graph)
            .steps()
            .iter()
            .filter_map(|step| match &step.target() {
                CheckedStepTarget::Node { arguments, .. } => Some(arguments.len()),
                _ => None,
            })
            .collect();
        assert_eq!(arguments, [fields], "{target}");
    }
}

/// FR-432-AC-15 (the FSL half, FR-147-AC-14): the count refusals of the
/// attempt with a parameter and a result, the event over a record, a
/// scalar-bound event, a send and a finish.
#[trace("TC-552", "FR-147-AC-14")]
#[test]
fn the_argument_count_is_the_field_count_of_every_node_kind() {
    for (target, expected, actual) in [
        ("node Spec::Rec::a2(self, 1)", 3, 2),
        ("node Spec::Rec::ev(true)", 2, 1),
        ("node Spec::Rec::eb(true, false)", 1, 2),
        ("node Spec::Rec::tx(true, true)", 1, 2),
        ("node Spec::Rec::Done(true, true)", 1, 2),
        ("node Spec::Rec::rx(true, true)", 1, 2),
        ("node Spec::Rec::fx(true, true)", 1, 2),
        ("node Spec::Rec::cm(true)", 2, 1),
    ] {
        let found = refused(&rec_row(target), None, RefinementSupport::BUILD);
        let count = only(&found);
        assert_eq!(
            count.code_and_cause(),
            (Code::IllTyped, Some("operator-ineligible")),
            "{target}"
        );
        assert!(
            matches!(
                count.refinement(),
                RefinementCause::NodeArgumentCount { expected: e, actual: a, .. }
                    if (*e, *a) == (expected, actual)
            ),
            "{target}: {:?}",
            count.refinement()
        );
    }
}

/// FR-432-AC-15 (the FSL half): an argument of the wrong type refuses at
/// that argument, whichever field it fills.
#[trace("TC-552", "FR-147-AC-14")]
#[test]
fn an_argument_of_the_wrong_type_is_refused_at_its_field() {
    use filament_exact::ValueType;
    for (target, at, position, field) in [
        (
            "node Spec::Rec::ev(true, true)",
            "true",
            1,
            ValueType::Integer,
        ),
        (
            "node Spec::Rec::a2(self, true, _)",
            "true",
            1,
            ValueType::Integer,
        ),
        (
            "node Spec::Rec::cm(true, true)",
            "true",
            1,
            ValueType::Integer,
        ),
        ("node Spec::Rec::fx(3)", "3", 0, ValueType::Boolean),
    ] {
        let found = refused(&rec_row(target), None, RefinementSupport::BUILD);
        let mismatch = only(&found);
        assert_eq!(
            mismatch.code_and_cause(),
            (Code::IllTyped, Some("type-mismatch")),
            "{target}"
        );
        assert!(
            mismatch
                .at
                .as_deref()
                .is_some_and(|text| text.starts_with(at)),
            "{target}"
        );
        let RefinementCause::NodeArgumentType {
            position: p,
            expected,
            actual,
            ..
        } = mismatch.refinement()
        else {
            panic!("{target}: {:?}", mismatch.refinement());
        };
        assert_eq!(*p, position, "{target}");
        assert_eq!(**expected, field, "{target}");
        // The argument is `true` (Boolean) or the literal `3`.
        let boolean = at == "true";
        assert!(
            if boolean {
                **actual == ValueType::Boolean
            } else {
                matches!(**actual, ValueType::Int(_) | ValueType::Integer)
            },
            "{target}: {actual:?}"
        );
    }
}

/// A concrete protocol `Mem` whose `parallel` controls default to the given
/// models, one control per entry, over the implementation counter.
fn memory_protocol(models: &[&str]) -> String {
    let controls: String = models
        .iter()
        .enumerate()
        .map(|(index, model)| {
            format!(
                "parallel p{index} memory {model} {{\n\
                 branch left sequence L{index} {{ }} branch right sequence R{index} {{ }}\n\
                 }} join all [left, right];\n"
            )
        })
        .collect();
    format!(
        "protocol Mem using p over (i: Impl::Counter) on origin {{\n\
         role worker on Impl::Counter;\n\
         run sequence Main {{\n{controls}}}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n"
    )
}

/// The `(class, memory_model, drain)` memory entries of the concrete side.
fn memory_entries(graph: &SourceCheckedGraph) -> Vec<(String, String, Option<&'static str>)> {
    the_refinement(graph)
        .class_catalog()
        .expect("protocol subject contributes a class catalog")
        .concrete()
        .iter()
        .filter(|class| class.class().starts_with("memory "))
        .map(|class| {
            // A memory class carries its typed step kind, and its spelling
            // and drain operation follow from it (#1718, SR-1738001).
            let kind = class.memory_step().expect("a memory class has a step kind");
            assert_eq!(
                class.class(),
                format!(
                    "memory {}",
                    match kind {
                        filament_checked::model::refinement::CheckedMemoryStepKind::Drain =>
                            "drain",
                        filament_checked::model::refinement::CheckedMemoryStepKind::Flush =>
                            "flush",
                    }
                )
            );
            assert_eq!(
                class.drain().is_some(),
                kind == filament_checked::model::refinement::CheckedMemoryStepKind::Drain
            );
            (
                class.class().to_owned(),
                class
                    .memory_model()
                    .expect("memory class has a model")
                    .label()
                    .to_owned(),
                class.drain(),
            )
        })
        .collect()
}

fn entry(class: &str, model: &str, drain: bool) -> (String, String, Option<&'static str>) {
    (
        class.to_owned(),
        model.to_owned(),
        drain.then_some("store-buffer-flush"),
    )
}

fn memory_graph(models: &[&str]) -> SourceCheckedGraph {
    checked(
        &format!(
            "{}{}{}{}",
            full(),
            impl_protocol(),
            memory_protocol(models),
            refinement("Spec", "Full")
        ),
        None,
    )
}

/// STD-494 / FR-375-AC-23: each source-default model defines `memory drain`
/// (`store-buffer-flush`, a no-op under `sc`) and only `tso` defines
/// `memory flush`, which carries no drain. TC-310 CC-12.
#[trace("FSpec-TC-310", "FSpec-FR-375-AC-23")]
#[test]
fn each_source_default_model_defines_a_drain_class() {
    // The abstract `Full` already selects `tso`, so its catalog is the same
    // for every case; the concrete side is the one under test.
    for (model, flush) in [("sc", false), ("tso", true), ("ra", false)] {
        let graph = memory_graph(&[model]);
        let mut expected = vec![entry("memory drain", model, true)];
        if flush {
            expected.push(entry("memory flush", model, false));
        }
        assert_eq!(memory_entries(&graph), expected, "{model}");
    }
}

/// FR-375-AC-26 / TC-310 CC-12, CC-15: the three drains are ordered `ra`,
/// `sc`, `tso`, then `memory flush` for `tso`, in any source order, and two
/// controls selecting `tso` yield one drain and one flush.
#[trace("FSpec-TC-310", "FSpec-FR-375-AC-26")]
#[test]
fn drains_are_keyed_by_model_ordered_and_unique() {
    let canonical = vec![
        entry("memory drain", "ra", true),
        entry("memory drain", "sc", true),
        entry("memory drain", "tso", true),
        entry("memory flush", "tso", false),
    ];
    for models in [
        ["sc", "tso", "ra"],
        ["tso", "sc", "ra"],
        ["ra", "tso", "sc"],
    ] {
        assert_eq!(memory_entries(&memory_graph(&models)), canonical);
    }
    assert_eq!(
        memory_entries(&memory_graph(&["tso", "tso", "sc"])),
        vec![
            entry("memory drain", "sc", true),
            entry("memory drain", "tso", true),
            entry("memory flush", "tso", false),
        ]
    );
}
