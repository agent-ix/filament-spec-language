// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-516 (FR-121): `fsl_replay_spine::spine::call_site`'s operation and clause selections
//! over FR-108's ConfigVersion unit, with the `test/config-version` domain
//! package as its package input. `VersionUnchanged` is the unit's one
//! clause naming `attemptUpdate`; `ParentOrder` and `NoCycle` are
//! invariants. The two-operation unit adds `probe` to the domain package, a
//! precondition on `attemptUpdate` declared before `VersionUnchanged`, and a
//! postcondition on `probe`.
//!
//! The expected identities are read by scanning the compiled graph's nodes
//! by semantic form, and the occurrence keys are built from the facade's
//! own `OccurrenceKey`, `Origin` and `Role` -- not by re-running
//! `resolve_operation`/`operation_frame`/`state_clause`, the lookups
//! `call_site` itself uses.

use super::frame::identifier;
use super::*;
use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::QualifiedName;
use fsl_replay_base::target::FrameOperation;
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_engine::spine::call_site;
use fsl_replay_spine::spine::call_site::{
    CallSite, CallSiteRefusal, ClauseName, ClauseSite, OperationSite,
};
use fsl_replay_spine::spine::OperationName;

fn admit_packages<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let fixture = FixtureContext::new();
    fsl_model_intake::package_input(documents, fixture.bounds(), fixture.storage())
        .expect("fixture model packages admit")
}

fn wire(node: NodeKey) -> NodeKey {
    node.clone()
}

fn operation(model: &str, object: &str, operation: &str) -> OperationName {
    OperationName {
        model: identifier(model),
        object: identifier(object),
        operation: identifier(operation),
    }
}

/// The `{model::object, operation}` pair a frame packet carries.
fn frame_operation(model: &str, object: &str, operation: &str) -> FrameOperation {
    FrameOperation {
        object: QualifiedName::new(vec![identifier(model), identifier(object)])
            .expect("two segments"),
        operation: identifier(operation),
    }
}

/// `call_site` over the ConfigVersion unit, its domain package supplied,
/// selecting `operation`.
fn operation_site(
    operation: OperationName,
) -> Result<CallSite<OperationSite>, Box<CallSiteRefusal>> {
    let (unit, _) = config_version_unit_and_packages();
    let document = config_version_domain_document();
    let fixture = FixtureContext::new();
    call_site(
        &fsl_cst::ParserContext::new(),
        source(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new(
            "fixture".to_owned(),
            "clause-run-config-version.native",
            unit.as_bytes(),
        ),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &admit_packages([document.as_slice()]),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay_base::shared_wire::request_clocks::RequestClocks::default(),
        },
        &operation,
        &fixture.exec(),
    )
}

/// The ConfigVersion unit over the domain package with `probe` added:
/// `ParentOrder` and `NoCycle`, then `AttemptPre` on `attemptUpdate`,
/// `VersionUnchanged` on `attemptUpdate` and `ProbeUnchanged` on `probe`,
/// in that order, and the function `sameIdentity`. With `clauses` false it
/// declares only the invariants, `VersionUnchanged` and `sameIdentity`, so
/// no clause names `probe`.
fn two_operation_unit(clauses: bool) -> (String, Vec<u8>) {
    let document = config_version_step3_domain_document();
    let (pre, probe_post) = if clauses {
        (
            "pre AttemptPre using v on Config::ConfigVersion::attemptUpdate { \
             not reaches(self, self, parent) }\n",
            "post ProbeUnchanged using v on Config::ConfigVersion::probe { \
             self.versionNumber = pre(self.versionNumber) }\n",
        )
    } else {
        ("", "")
    };
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         invariant NoCycle using v on Config::ConfigVersion at current {{ \
         not reaches(self, self, parent) }}\n\
         {pre}\
         post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate {{ \
         self.versionNumber = pre(self.versionNumber) }}\n\
         {probe_post}\
         function sameIdentity using v(a: Config::ConfigVersion, b: Config::ConfigVersion): \
         Boolean pure {{ a = b }}\n"
    );
    (unit, document)
}

#[trace("FR-003-AC-9")]
#[test]
fn private_call_site_operation_variants_keep_format_identity() {
    for clauses in [false, true] {
        let (unit, document) = two_operation_unit(clauses);
        let packages = admit_packages([document.as_slice()]);
        compile_config_version_unit(&unit, &packages);
    }
    for (unit, packages) in [
        sub_field_unit_and_packages(),
        two_population_unit_and_packages(),
    ] {
        compile_config_version_unit(&unit, &packages);
    }
}

fn sub_field_unit_and_packages() -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let (unit, packages) = config_version_unit_and_packages_for(sub_with_fields_document());
    let unit = insert_clause_after(
        &unit,
        "VersionUnchanged",
        "invariant SubAlpha using v on Config::Sub at current { self.alpha <= self.zeta }",
    );
    (unit, packages)
}

fn two_population_unit_and_packages() -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let (unit, packages) = config_version_unit_and_packages_for(two_population_document());
    (unit, packages)
}

/// `call_site` over `unit` with `document` supplied, selecting `selection`.
fn locate<S: fsl_replay_spine::spine::call_site::CallSiteSelection>(
    unit: &str,
    document: &[u8],
    selection: &S,
) -> Result<CallSite<S::Site>, Box<CallSiteRefusal>> {
    let fixture = FixtureContext::new();
    let packages = admit_packages([document]);
    let dependencies = DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    call_site(
        &fsl_cst::ParserContext::new(),
        source(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new(
            "fixture".to_owned(),
            "call-site.native",
            unit.as_bytes(),
        ),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        selection,
        &fixture.exec(),
    )
}

/// The node keys of `graph`'s state clauses of `kind`, in graph order.
fn clause_nodes_of(graph: &fsl_semantics::check::SourceCheckedGraph, kind: &str) -> Vec<NodeKey> {
    state_clause_nodes(graph)
        .into_iter()
        .filter(|(_, found)| *found == kind)
        .map(|(node, _)| wire(node.key()))
        .collect()
}

fn claim(node: NodeKey) -> OccurrenceKey {
    OccurrenceKey::new(
        node,
        fsl_replay_base::test_support::fixture_origin("claim", 0),
    )
}

/// FR-121-AC-3: `attemptUpdate`'s selection returns the compiled package's
/// the one `operation_anchor` and `frame` node, the frame's
/// `generated` occurrence at ordinal 0 -- equal to the key a client builds
/// through the facade's own `OccurrenceKey::new` and `Origin::new` -- and
/// exactly the one postcondition naming the operation, at its `claim`
/// occurrence.
#[trace("TC-516", "FR-121-AC-3", "FR-121-AC-31")]
#[test]
fn call_site_locates_an_operations_anchor_frame_and_clauses() {
    let site = operation_site(operation("Config", "ConfigVersion", "attemptUpdate"))
        .expect("attemptUpdate is named by VersionUnchanged");
    let compiled = config_version_compiled();

    let graph = compiled.package.checker_record();
    let operation = &site.site;
    let frame = wire(single_state_node_key(graph, "frame"));
    assert_eq!(
        operation.anchor,
        wire(single_state_node_key(graph, "operation_anchor"))
    );
    assert_eq!(operation.frame, frame);
    assert_eq!(
        operation.frame_operation,
        frame_operation("Config", "ConfigVersion", "attemptUpdate")
    );
    assert_eq!(
        operation.frame_occurrence,
        OccurrenceKey::new(
            frame,
            fsl_replay_base::test_support::fixture_origin("generated", 0)
        )
    );
    assert_eq!(operation.obligation_identity().node(), &operation.frame);
    assert_eq!(operation.obligation_identity().ordinal(), 0);
    assert_eq!(
        operation
            .obligation_identity()
            .model()
            .map(fsl_package::ModelIdentity::as_str),
        Some(CONFIG_VERSION_PACKAGE_IDENTITY)
    );

    let posts: Vec<NodeKey> = state_clause_nodes(graph)
        .into_iter()
        .filter(|(_, kind)| *kind == "postcondition")
        .map(|(node, _)| wire(node.key()))
        .collect();
    let [ref post] = posts[..] else {
        panic!("the unit declares one postcondition: {posts:?}");
    };
    let [clause] = &operation.clauses[..] else {
        panic!(
            "only VersionUnchanged names attemptUpdate: {:?}",
            operation.clauses
        );
    };
    assert_eq!(clause.name.as_str(), "VersionUnchanged");
    assert_eq!(clause.node, post.clone());
    assert_eq!(
        clause.occurrence,
        OccurrenceKey::new(
            post.clone(),
            fsl_replay_base::test_support::fixture_origin("claim", 0)
        )
    );
}

/// FR-121-AC-5: an operation whose model alias, object type or operation
/// does not resolve, or that no clause or attempt names, refuses
/// `UnknownOperation`, paired with the package name.
#[trace("TC-516", "FR-121-AC-5")]
#[test]
fn call_site_refuses_an_unknown_operation_paired_with_its_package() {
    let package = fsl_semantics::library::LibraryName::new("fixture").unwrap();
    for selection in [
        operation("Nope", "ConfigVersion", "attemptUpdate"),
        operation("Config", "Nope", "attemptUpdate"),
        operation("Config", "ConfigVersion", "nope"),
    ] {
        let refusal =
            operation_site(selection.clone()).expect_err("the selection names no operation frame");
        match *refusal {
            CallSiteRefusal::UnknownOperation {
                selection: refused,
                package: refused_in,
            } => {
                assert_eq!(refused, selection);
                assert_eq!(refused_in, package);
            }
            other => panic!("expected UnknownOperation for {selection}, got {other:?}"),
        }
    }
}

/// FR-121-AC-6: with two operations, `attemptUpdate`'s clauses are exactly
/// its precondition and its postcondition, in declaration order;
/// `probe`'s postcondition and the invariants are absent, and `probe`'s
/// own selection returns only its postcondition.
#[trace("TC-516", "FR-121-AC-6", "FR-121-AC-31")]
#[test]
fn call_site_returns_only_the_selected_operations_clauses_in_declaration_order() {
    let (unit, document) = two_operation_unit(true);
    let attempt = locate(
        &unit,
        &document,
        &operation("Config", "ConfigVersion", "attemptUpdate"),
    )
    .expect("attemptUpdate is named by AttemptPre and VersionUnchanged");
    let names: Vec<&str> = attempt
        .site
        .clauses
        .iter()
        .map(|clause| clause.name.as_str())
        .collect();
    assert_eq!(names, ["AttemptPre", "VersionUnchanged"]);
    let probe = locate(
        &unit,
        &document,
        &operation("Config", "ConfigVersion", "probe"),
    )
    .expect("probe is named by ProbeUnchanged");
    let names: Vec<&str> = probe
        .site
        .clauses
        .iter()
        .map(|clause| clause.name.as_str())
        .collect();
    assert_eq!(names, ["ProbeUnchanged"]);
    assert_ne!(attempt.site.frame, probe.site.frame);
    assert_ne!(
        attempt.site.obligation_identity(),
        probe.site.obligation_identity()
    );
}

/// FR-121-AC-7: `probe` is declared in the supplied domain package, but no
/// clause or attempt of the unit names it, so the package holds no frame
/// for it: the selection refuses `UnknownOperation`, paired with the
/// package.
#[trace("TC-516", "FR-121-AC-7")]
#[test]
fn call_site_refuses_an_operation_no_clause_names() {
    let (unit, document) = two_operation_unit(false);
    let package = fsl_semantics::library::LibraryName::new("fixture").unwrap();
    let selection = operation("Config", "ConfigVersion", "probe");
    let refusal = locate(&unit, &document, &selection)
        .expect_err("no clause names probe, so it has no frame");
    match *refusal {
        CallSiteRefusal::UnknownOperation {
            selection: refused,
            package: refused_in,
        } => {
            assert_eq!(refused, selection);
            assert_eq!(refused_in, package);
        }
        other => panic!("expected UnknownOperation, got {other:?}"),
    }
}

/// FR-121-AC-8: a clause selection returns an invariant's, a
/// precondition's and a postcondition's own `state_clause` node, of the
/// clause's own kind, at its `claim` occurrence at ordinal 0, a postcondition's answer is the one the
/// operation selection lists. A name no state clause declares -- including
/// a function's -- refuses `UnknownClause`, paired with the package.
#[trace("TC-516", "FR-121-AC-8")]
#[test]
fn call_site_locates_a_state_clause_by_name() {
    let (unit, document) = two_operation_unit(true);
    let packages = admit_packages([document.as_slice()]);
    let compiled = compose(
        source(),
        "call-site.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the two-operation unit compiles");
    let graph = compiled.package.checker_record();
    let clause = |name: &str| -> CallSite<ClauseSite> {
        locate(&unit, &document, &ClauseName(identifier(name)))
            .unwrap_or_else(|refusal| panic!("{name} is declared: {refusal:?}"))
    };

    let parent_order = clause("ParentOrder");
    let no_cycle = clause("NoCycle");
    let mut invariants = vec![parent_order.site.node.clone(), no_cycle.site.node.clone()];
    invariants.sort_unstable();
    let mut expected = clause_nodes_of(graph, "invariant");
    expected.sort_unstable();
    assert_eq!(invariants, expected, "the two invariants' own nodes");
    assert_eq!(parent_order.site.name.as_str(), "ParentOrder");
    assert_eq!(
        parent_order.site.occurrence,
        claim(parent_order.site.node.clone())
    );

    let pre = clause("AttemptPre");
    assert_eq!(
        vec![pre.site.node.clone()],
        clause_nodes_of(graph, "precondition")
    );
    assert_eq!(pre.site.occurrence, claim(pre.site.node.clone()));

    let post = clause("VersionUnchanged");
    assert!(clause_nodes_of(graph, "postcondition").contains(&post.site.node));
    assert_eq!(post.site.occurrence, claim(post.site.node.clone()));
    let attempt = locate(
        &unit,
        &document,
        &operation("Config", "ConfigVersion", "attemptUpdate"),
    )
    .expect("attemptUpdate is named");
    assert_eq!(attempt.site.clauses[1], post.site);

    let function = fsl_foundation::QualifiedName::new(vec![identifier("sameIdentity")]).unwrap();
    locate(&unit, &document, &function).expect("sameIdentity is a declared function");
    for name in ["Absent", "sameIdentity"] {
        let selection = ClauseName(identifier(name));
        let refusal =
            locate(&unit, &document, &selection).expect_err("the name declares no state clause");
        match *refusal {
            CallSiteRefusal::UnknownClause {
                selection: refused,
                package,
            } => {
                assert_eq!(refused, selection);
                assert_eq!(
                    package,
                    fsl_semantics::library::LibraryName::new("fixture").unwrap()
                );
            }
            other => panic!("expected UnknownClause for {name}, got {other:?}"),
        }
    }
}

/// The node keys of `graph`'s `function` nodes whose `declaration` is
/// `name`, read by scanning the graph rather than through `callable`, the
/// lookup `call_site` itself uses.
fn function_nodes_declaring(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    name: &str,
) -> Vec<NodeKey> {
    graph
        .semantic_graph()
        .nodes()
        .filter(|node| {
            node.node_tag() == fsl_semantics::check::NodeTag::Function
                && node.declaration().is_some_and(|declaration| {
                    declaration.len() == 1 && declaration[0].as_str() == name
                })
        })
        .map(|node| wire(node.key()))
        .collect()
}

/// FR-121-AC-15 (TC-516 step 15): `p` and `q` share one parameter node and
/// differ in `function`; each `function` is the graph's `function` node
/// declaring it and `declaration` is the occurrence a client builds through
/// the facade; a comment and blank lines before `p` change neither; and
/// `sameIdentity`'s `function` is no clause node of the AC-6 unit.
#[trace("TC-516", "FR-121-AC-15", "FR-121-AC-30")]
#[test]
fn function_site_names_its_function_node_and_declaration_occurrence() {
    const PQ: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n\
        function q using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
    let site = |unit: &str, name: &str| {
        let fixture = FixtureContext::new();
        let packages = fsl_semantics::model::intake::ModelPackageInput::new();
        let dependencies = DependencyInput::default();
        let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
        call_site(
            &fsl_cst::ParserContext::new(),
            source(),
            fsl_replay_spine::spine::call_site::CallSiteUnit::new(
                "fixture".to_owned(),
                "pq.native",
                unit.as_bytes(),
            ),
            fsl_replay_spine::spine::call_site::CallSiteInputs {
                packages: &packages,
                dependencies: &dependencies,
                clocks: &clocks,
            },
            &fsl_foundation::QualifiedName::new(vec![identifier(name)]).unwrap(),
            &fixture.exec(),
        )
        .unwrap_or_else(|refusal| panic!("{name} is declared: {refusal:?}"))
        .site
    };
    let compiled = compose(
        source(),
        "pq.native",
        PQ.as_bytes(),
        &admit_packages([]),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the unit compiles");
    let graph = compiled.package.checker_record();

    let p = site(PQ, "p");
    let q = site(PQ, "q");
    assert_eq!(
        vec![p.function.clone()],
        function_nodes_declaring(graph, "p")
    );
    assert_eq!(
        vec![q.function.clone()],
        function_nodes_declaring(graph, "q")
    );
    assert_eq!(
        p.declaration,
        OccurrenceKey::new(
            p.function.clone(),
            fsl_replay_base::test_support::fixture_origin("declaration", 0)
        )
    );
    assert_eq!(p.obligation_identity().node(), &p.function);
    assert_eq!(p.obligation_identity().model(), None);
    assert_eq!(p.obligation_identity().ordinal(), 0);
    assert_eq!(
        q.declaration,
        OccurrenceKey::new(
            q.function.clone(),
            fsl_replay_base::test_support::fixture_origin("declaration", 0)
        )
    );
    assert_eq!(p.parameters, q.parameters, "one shared parameter node");
    assert_ne!(p.function, q.function);
    assert_ne!(p.obligation_identity(), q.obligation_identity());
    assert_ne!(p.declaration, q.declaration);

    let shifted = PQ.replacen("function p", "// a comment\n\n\nfunction p", 1);
    let moved = site(&shifted, "p");
    assert_eq!(moved.function, p.function);
    assert_eq!(moved.declaration, p.declaration);
    assert_eq!(moved.obligation_identity(), p.obligation_identity());

    let (unit, document) = two_operation_unit(true);
    let same_identity = locate(
        &unit,
        &document,
        &fsl_foundation::QualifiedName::new(vec![identifier("sameIdentity")]).unwrap(),
    )
    .expect("sameIdentity is declared")
    .site;
    let mut clause_nodes = Vec::new();
    for name in [
        "ParentOrder",
        "NoCycle",
        "AttemptPre",
        "VersionUnchanged",
        "ProbeUnchanged",
    ] {
        clause_nodes.push(
            locate(&unit, &document, &ClauseName(identifier(name)))
                .expect("the clause is declared")
                .site
                .node,
        );
    }
    for operation_name in ["attemptUpdate", "probe"] {
        let operation_site = locate(
            &unit,
            &document,
            &operation("Config", "ConfigVersion", operation_name),
        )
        .expect("the operation is named");
        clause_nodes.extend(
            operation_site
                .site
                .clauses
                .iter()
                .map(|clause| clause.node.clone()),
        );
    }
    assert!(!clause_nodes.contains(&same_identity.function));
}

/// FR-121-AC-9: a unit whose `model` declaration selects a domain package
/// the supplied documents do not hold refuses `ModelIntake`, naming the
/// declaration's alias.
#[trace("TC-516", "FR-121-AC-9")]
#[test]
fn call_site_refuses_an_unsupplied_domain_package_as_model_intake() {
    let (unit, _) = two_operation_unit(true);
    let fixture = FixtureContext::new();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let refusal = call_site(
        &fsl_cst::ParserContext::new(),
        source(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new(
            "fixture".to_owned(),
            "call-site.native",
            unit.as_bytes(),
        ),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &ClauseName(identifier("ParentOrder")),
        &fixture.exec(),
    )
    .expect_err("no domain package is supplied");
    let CallSiteRefusal::ModelIntake { alias, .. } = *refusal else {
        panic!("expected ModelIntake, got {refusal:?}");
    };
    assert_eq!(alias, "Config");
}

/// FR-121-AC-14 (TC-516 step 14): AC-5's `UnknownOperation` and AC-8's
/// `UnknownClause` give `missing_declaration`, and AC-9's `ModelIntake`
/// gives the code `replay` gives the same unit with no domain package.
#[trace("TC-516", "FR-121-AC-14")]
#[test]
fn call_site_refusal_codes_for_operations_clauses_and_intake() {
    let refusal = operation_site(operation("Config", "ConfigVersion", "nope"))
        .expect_err("the selection names no operation frame");
    assert!(
        matches!(*refusal, CallSiteRefusal::UnknownOperation { .. }),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), fsl_foundation::Code::MissingDeclaration);

    let (unit, document) = two_operation_unit(true);
    let refusal = locate(&unit, &document, &ClauseName(identifier("Absent")))
        .expect_err("Absent declares no state clause");
    assert!(
        matches!(*refusal, CallSiteRefusal::UnknownClause { .. }),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), fsl_foundation::Code::MissingDeclaration);

    let fixture = FixtureContext::new();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let refusal = call_site(
        &fsl_cst::ParserContext::new(),
        source(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new(
            "fixture".to_owned(),
            "call-site.native",
            unit.as_bytes(),
        ),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &ClauseName(identifier("ParentOrder")),
        &fixture.exec(),
    )
    .expect_err("no domain package is supplied");
    assert!(
        matches!(*refusal, CallSiteRefusal::ModelIntake { .. }),
        "{refusal:?}"
    );
    let mut wire = super::frame_replay::request(
        unit.as_bytes(),
        &document,
        &[],
        fsl_replay_base::target::ReplayTarget::function(
            fsl_foundation::QualifiedName::new(vec![identifier("attemptUpdate")]).unwrap(),
            Some(fsl_replay_base::target::test_key()),
        ),
    );
    wire.invocation = Some(fsl_replay_base::test_support::test_invocation_ref());
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "frame-replay-function-observation".to_owned(),
    };
    wire.observation = Some(observation.clone());
    wire.source_invocation = Some(fsl_replay_base::test_support::test_invocation_ref());
    wire.documents.clear();
    wire.documents
        .extend(fsl_replay_base::test_support::function_source_documents(
            wire.source_invocation
                .as_ref()
                .expect("the invocation is set"),
            &observation,
        ));
    let replayed = crate::replay_packages::replay_with_fixture_packages(
        wire,
        fsl_replay_base::bounds::ReplayLimits::default(),
    )
    .expect_err("no domain package is provided");
    assert!(
        matches!(
            replayed,
            fsl_replay_certificate_check::execute::refusal::ReplayRefusal::Recompile { .. }
        ),
        "{replayed:?}"
    );
    assert_eq!(refusal.code(), replayed.code());
}

/// [`config_version_domain_document_with_sub`] with `Sub` declaring two
/// fields of its own, `zeta` then `alpha` -- out of name order, as
/// `ConfigVersion`'s own `versionNumber` then `parent` are -- each of type
/// `VersionNumber`.
fn sub_with_fields_document() -> Vec<u8> {
    let sub = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub");
    let field = |name: &str| {
        let identity = format!("{sub}/{name}");
        json!({
            "identity": identity,
            "name": name,
            "typeRef": version_number_type(),
            "presence": "required",
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
        })
    };
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document_with_sub())
            .expect("the document is JSON");
    let types = envelope["types"].as_array_mut().expect("types is an array");
    let entry = types
        .iter_mut()
        .find(|entry| entry["identity"] == sub.as_str())
        .expect("the document declares Sub");
    entry["fields"] = json!([field("zeta"), field("alpha")]);
    envelope.to_string().into_bytes()
}

fn field(
    model: &str,
    object: &str,
    field: &str,
) -> fsl_replay_base::outcome::call_site_refusal::FieldName {
    fsl_replay_base::outcome::call_site_refusal::FieldName {
        model: identifier(model),
        object: identifier(object),
        field: identifier(field),
    }
}

/// FR-121-AC-18 (ADR-012 §15.4): a field selection keys each state field
/// under the `model`/`object_type` node of the type that declares it, at
/// its ordinal among that type's own fields in ascending name order, not
/// declaration order: `ConfigVersion` declares `versionNumber` then
/// `parent`, keyed `[1]` and `[0]`; `Sub` declares `zeta` then `alpha`,
/// keyed `[1]` and `[0]`. `versionNumber` named through `Sub` is keyed
/// under `ConfigVersion`, its declaring type. Each node is the one the
/// compiled graph's own lowering minted for that type -- `Sub`'s because
/// an invariant on `Config::Sub` takes it as its context. A field the type
/// does not have refuses `UnknownField`, paired with the package.
#[trace("TC-516", "FR-121-AC-18")]
#[test]
fn call_site_keys_a_state_field_under_its_declaring_type_by_name_ordinal() {
    let (unit, packages) = sub_field_unit_and_packages();
    let compiled = compile_config_version_unit(&unit, &packages);
    let graph = compiled.package.checker_record();
    let config_version = wire(config_version_node_key(graph));
    let sub_declaration = filament_checked::key::DeclarationKey {
        package: CONFIG_VERSION_PACKAGE_IDENTITY.to_owned(),
        node: format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub"),
    };
    let sub = graph
        .semantic_graph()
        .nodes()
        .find(|node| graph.checked().resolve_declaration(&node.key()) == Some(&sub_declaration))
        .map(|node| wire(node.key()))
        .expect("SubAlpha's context mints Sub's own object_type node");
    assert_ne!(sub, config_version);

    let [(_, document)] = packages.iter().collect::<Vec<_>>()[..] else {
        panic!("one supplied document");
    };
    let key = |object: &str, name: &str| {
        locate(
            &unit,
            &document.to_json_bytes(),
            &field("Config", object, name),
        )
        .unwrap_or_else(|refusal| panic!("{object}.{name} resolves: {refusal:?}"))
        .site
        .domain
    };
    assert_eq!(
        key("ConfigVersion", "parent"),
        filament_semantic_value::bound::DomainKey::Node {
            node: config_version.clone(),
            path: vec![0, 0]
        }
    );
    assert_eq!(
        key("ConfigVersion", "versionNumber"),
        filament_semantic_value::bound::DomainKey::Node {
            node: config_version.clone(),
            path: vec![0, 1]
        }
    );
    assert_eq!(
        key("Sub", "versionNumber"),
        filament_semantic_value::bound::DomainKey::Node {
            node: config_version,
            path: vec![0, 1]
        },
        "an inherited field is keyed under its declaring type"
    );
    assert_eq!(
        key("Sub", "alpha"),
        filament_semantic_value::bound::DomainKey::Node {
            node: sub.clone(),
            path: vec![0, 0]
        }
    );
    assert_eq!(
        key("Sub", "zeta"),
        filament_semantic_value::bound::DomainKey::Node {
            node: sub,
            path: vec![0, 1]
        }
    );

    let package = fsl_semantics::library::LibraryName::new("fixture").unwrap();
    for selection in [
        field("Config", "Sub", "nope"),
        field("Config", "ConfigVersion", "alpha"),
        field("Config", "Nope", "parent"),
        field("Nope", "Sub", "alpha"),
    ] {
        let refusal = locate(&unit, &document.to_json_bytes(), &selection)
            .expect_err("the selection names no field of the package");
        assert_eq!(refusal.code(), fsl_foundation::Code::MissingDeclaration);
        match *refusal {
            CallSiteRefusal::UnknownField {
                selection: refused,
                package: refused_in,
            } => {
                assert_eq!(refused, selection);
                assert_eq!(refused_in, package);
            }
            other => panic!("expected UnknownField for {selection}, got {other:?}"),
        }
    }
}

/// FR-121-AC-19: a field's domain key does not depend on whether a clause
/// names its declaring type. The selected model roots `Sub` even without a
/// clause on it; adding an invariant that names `Sub.alpha` keeps the same key.
#[trace("TC-516", "FR-121-AC-19")]
#[test]
fn call_site_keys_a_field_of_a_type_no_clause_names() {
    let (unit, packages) = config_version_unit_and_packages_for(sub_with_fields_document());
    let [(_, document)] = packages.iter().collect::<Vec<_>>()[..] else {
        panic!("one supplied document");
    };
    let with_clause = insert_clause_after(
        &unit,
        "VersionUnchanged",
        "invariant SubAlpha using v on Config::Sub at current { self.alpha <= self.zeta }",
    );
    let unminted = locate(
        &unit,
        &document.to_json_bytes(),
        &field("Config", "Sub", "alpha"),
    )
    .expect("Sub.alpha resolves")
    .site
    .domain;
    let minted = locate(
        &with_clause,
        &document.to_json_bytes(),
        &field("Config", "Sub", "alpha"),
    )
    .expect("Sub.alpha resolves")
    .site
    .domain;
    let filament_semantic_value::bound::DomainKey::Node { node: ref sub, .. } = unminted else {
        panic!("a field key is a node key: {unminted:?}");
    };
    let compiled = compile_config_version_unit(&unit, &packages);
    let sub_node = compiled
        .package
        .checker_record()
        .semantic_graph()
        .nodes()
        .find(|node| wire(node.key()) == *sub)
        .expect("the selected model roots Sub without a clause naming it");
    assert_eq!(sub_node.semantic_form(), "object_type");
    assert_eq!(unminted, minted);
}

/// FR-121-AC-20 (ADR-012 §15.4, §15.7): `parent` is `ConfigVersion`'s field
/// at name ordinal 0, and `config_history` is the package's population at
/// ordinal 0 whose member type is `ConfigVersion`: one node, one ordinal,
/// two distinct keys, because each names its subject.
#[trace("TC-516", "FR-121-AC-20")]
#[test]
fn a_field_key_and_a_population_key_with_one_ordinal_are_distinct() {
    let compiled = config_version_compiled();
    let graph = compiled.package.checker_record();
    let config_version = wire(config_version_node_key(graph));
    let population = filament_semantic_value::bound::DomainKey::Population {
        member_type: config_version.clone(),
        ordinal: 0,
    };
    let recorded: Vec<&filament_semantic_value::bound::DomainKey> = graph
        .requirements()
        .values()
        .filter_map(|record| match record.requirements().extent() {
            fsl_semantics::family::ClaimExtent::Unbounded(domains) => Some(domains),
            fsl_semantics::family::ClaimExtent::Bounded => None,
        })
        .flat_map(|domains| domains.iter().map(|(key, _)| key))
        .collect();
    assert!(
        !recorded.is_empty() && recorded.iter().all(|key| **key == population),
        "every recorded domain is config_history's population key: {recorded:?}"
    );

    let document = config_version_domain_document();
    let (unit, _) = config_version_unit_and_packages();
    let parent = locate(
        &unit,
        &document,
        &field("Config", "ConfigVersion", "parent"),
    )
    .expect("parent resolves")
    .site
    .domain;
    assert_eq!(
        parent,
        filament_semantic_value::bound::DomainKey::Node {
            node: config_version,
            path: vec![0, 0]
        }
    );
    assert_ne!(parent, population);
}

/// [`sub_with_fields_document`] with a second population, `aaa_subs` of
/// `Sub`, declared after `config_history` in source but ahead of it in
/// ascending `DeclarationKey` order: `aaa_subs` is ordinal 0 and
/// `config_history` ordinal 1.
fn two_population_document() -> Vec<u8> {
    let population = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/aaa_subs");
    let sub = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub");
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&sub_with_fields_document()).expect("the document is JSON");
    envelope["populations"]
        .as_array_mut()
        .expect("populations is an array")
        .push(json!({
            "identity": population,
            "displayName": population,
            "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "population"},
            "members": [sub],
            "extent": "closed",
            "origin": {
                "generated": {
                    "generatorIdentity": population,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [population],
                }
            },
        }));
    envelope.to_string().into_bytes()
}

fn population(model: &str, population: &str) -> fsl_foundation::PopulationRef {
    fsl_foundation::PopulationRef {
        model: identifier(model),
        population: identifier(population),
    }
}

/// FR-121-AC-21 (ADR-012 §15.7): over two populations whose declaration-key
/// order is not their source order, a population selection returns
/// `config_history`'s key at ordinal 1 on `ConfigVersion`'s node -- exactly
/// the key every requirement record of the unit's `ConfigVersion` clauses
/// carries -- and `aaa_subs`'s at ordinal 0 on `Sub`'s node, the node a
/// `Sub` field is keyed under.
#[trace("TC-516", "FR-121-AC-21")]
#[test]
fn call_site_keys_a_population_as_its_requirement_records_do() {
    let (unit, packages) = two_population_unit_and_packages();
    let [(_, document)] = packages.iter().collect::<Vec<_>>()[..] else {
        panic!("one supplied document");
    };
    let compiled = compile_config_version_unit(&unit, &packages);
    let graph = compiled.package.checker_record();
    let recorded: BTreeSet<&filament_semantic_value::bound::DomainKey> = graph
        .requirements()
        .values()
        .filter_map(|record| match record.requirements().extent() {
            fsl_semantics::family::ClaimExtent::Unbounded(domains) => Some(domains),
            fsl_semantics::family::ClaimExtent::Bounded => None,
        })
        .flat_map(|domains| domains.iter().map(|(key, _)| key))
        .collect();
    let history = locate(
        &unit,
        &document.to_json_bytes(),
        &population("Config", "config_history"),
    )
    .expect("config_history resolves")
    .site
    .domain;
    assert_eq!(recorded, BTreeSet::from([&history]));
    let config_version = wire(config_version_node_key(graph));
    assert_eq!(
        history,
        filament_semantic_value::bound::DomainKey::Population {
            member_type: config_version,
            ordinal: 1
        }
    );

    let subs = locate(
        &unit,
        &document.to_json_bytes(),
        &population("Config", "aaa_subs"),
    )
    .expect("aaa_subs resolves")
    .site
    .domain;
    let filament_semantic_value::bound::DomainKey::Node { node: sub, .. } = locate(
        &unit,
        &document.to_json_bytes(),
        &field("Config", "Sub", "alpha"),
    )
    .expect("Sub.alpha resolves")
    .site
    .domain
    else {
        panic!("a field key is a node key");
    };
    assert_eq!(
        subs,
        filament_semantic_value::bound::DomainKey::Population {
            member_type: sub,
            ordinal: 0
        }
    );
}

/// FR-121-AC-22: a population selection whose alias or population does not
/// resolve refuses `UnknownPopulation`, paired with the package name.
#[trace("TC-516", "FR-121-AC-22")]
#[test]
fn call_site_refuses_an_unknown_population_paired_with_its_package() {
    let (unit, packages) = config_version_unit_and_packages_for(two_population_document());
    let [(_, document)] = packages.iter().collect::<Vec<_>>()[..] else {
        panic!("one supplied document");
    };
    let package = fsl_semantics::library::LibraryName::new("fixture").unwrap();
    for selection in [
        population("Config", "nope"),
        population("Nope", "config_history"),
        population("Config", "ConfigVersion"),
    ] {
        let refusal = locate(&unit, &document.to_json_bytes(), &selection)
            .expect_err("the selection names no population of the package");
        assert_eq!(refusal.code(), fsl_foundation::Code::MissingDeclaration);
        match *refusal {
            CallSiteRefusal::UnknownPopulation {
                selection: refused,
                package: refused_in,
            } => {
                assert_eq!(refused, selection);
                assert_eq!(refused_in, package);
            }
            other => panic!("expected UnknownPopulation for {selection}, got {other:?}"),
        }
    }
}

/// FR-121-AC-23: `Sub` inherits `attemptUpdate` without declaring it, so the
/// `Config::Sub::attemptUpdate` selection's `frame_operation` names the
/// declaring `ConfigVersion`, not the selected `Sub`, and every other
/// identity equals the `ConfigVersion` selection's.
#[trace("TC-516", "FR-121-AC-23", "FR-121-AC-31")]
#[test]
fn call_site_names_the_declaring_object_of_an_inherited_operation() {
    let (unit, _) = sub_field_unit_and_packages();
    let document = sub_with_fields_document();
    let through = |object: &str| {
        locate(
            &unit,
            &document,
            &operation("Config", object, "attemptUpdate"),
        )
        .expect("attemptUpdate is named by VersionUnchanged")
    };
    let declared = through("ConfigVersion");
    let inherited = through("Sub");
    let expected = frame_operation("Config", "ConfigVersion", "attemptUpdate");
    assert_eq!(declared.site.frame_operation, expected);
    assert_eq!(inherited.site.frame_operation, expected);
    assert_eq!(inherited.site.anchor, declared.site.anchor);
    assert_eq!(inherited.site.frame, declared.site.frame);
    assert_eq!(
        inherited.site.frame_occurrence,
        declared.site.frame_occurrence
    );
    assert_eq!(
        inherited.site.obligation_identity(),
        declared.site.obligation_identity()
    );
}

/// `size`, an operation with no parameter and an empty frame, declared by
/// `ConfigVersion` and redefined by `Sub` (FR-103-AC-10's package).
fn size_operation(owner: &str, redefines: Option<&str>) -> serde_json::Value {
    let mut operation = config_version_probe_operation();
    let identity = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/{owner}/size");
    operation["identity"] = json!(identity);
    operation["name"] = json!("size");
    operation["params"] = json!([]);
    if let Some(parent) = redefines {
        operation["redefines"] = json!(format!(
            "ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/{parent}/size"
        ));
    }
    operation
}

fn redefining_size_document() -> Vec<u8> {
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document_with_operations(vec![
            size_operation("ConfigVersion", None),
        ]))
        .expect("the document is JSON");
    let sub = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub");
    envelope["types"]
        .as_array_mut()
        .expect("types is an array")
        .push(json!({
            "identity": sub,
            "displayName": sub,
            "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
            "roles": [],
            "origin": {"generated": {
                "generatorIdentity": sub,
                "generatorVersion": "1.0.0",
                "inputIdentities": [sub],
            }},
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": [config_version_type()],
            "fields": [],
            "operations": [size_operation("Sub", Some("ConfigVersion"))],
        }));
    envelope.to_string().into_bytes()
}

/// FR-121-AC-24: `Sub.size` redefines `ConfigVersion.size`, so the
/// `Config::Sub::size` selection's `frame_operation` is `Sub`'s own
/// declaration, at a different frame from the `ConfigVersion` selection's.
#[trace("TC-516", "FR-121-AC-24")]
#[test]
fn call_site_names_the_redefining_type_for_a_redefined_operation() {
    let document = redefining_size_document();
    let (unit, _) = config_version_unit_and_packages_for(document.clone());
    let unit = insert_clause_after(
        &unit,
        "VersionUnchanged",
        "post SizeBase using v on Config::ConfigVersion::size { true }\n\
         post SizeSub using v on Config::Sub::size { true }",
    );
    let through = |object: &str| {
        locate(&unit, &document, &operation("Config", object, "size"))
            .expect("size is named by a clause")
    };
    let base = through("ConfigVersion");
    let redefined = through("Sub");
    assert_eq!(
        base.site.frame_operation,
        frame_operation("Config", "ConfigVersion", "size")
    );
    assert_eq!(
        redefined.site.frame_operation,
        frame_operation("Config", "Sub", "size")
    );
    assert_ne!(redefined.site.frame, base.site.frame);
}

/// [`config_version_domain_document_with_sub`] plus `SubSub`, a subtype of
/// `Sub`, so `ConfigVersion` is two supertype steps above `SubSub`.
fn two_level_document() -> Vec<u8> {
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document_with_sub())
            .expect("the document is JSON");
    let identity = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/SubSub");
    envelope["types"]
        .as_array_mut()
        .expect("types is an array")
        .push(json!({
            "identity": identity,
            "displayName": identity,
            "kind": {"module": CONFIG_VERSION_PACKAGE_IDENTITY, "name": "object_type"},
            "roles": [],
            "origin": {"generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }},
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": [format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/Sub")],
            "fields": [],
            "operations": [],
        }));
    envelope.to_string().into_bytes()
}

/// FR-121-AC-23, two levels: `SubSub` extends `Sub` extends `ConfigVersion`,
/// and only `ConfigVersion` declares `attemptUpdate`, so the `SubSub`
/// selection's `frame_operation` names `ConfigVersion`, not `Sub`.
#[trace("TC-516", "FR-121-AC-23")]
#[test]
fn call_site_names_the_declaring_object_of_an_operation_inherited_two_levels() {
    let document = two_level_document();
    let (unit, _) = config_version_unit_and_packages_for(document.clone());
    let site = locate(
        &unit,
        &document,
        &operation("Config", "SubSub", "attemptUpdate"),
    )
    .expect("attemptUpdate is named by VersionUnchanged");
    assert_eq!(
        site.site.frame_operation,
        frame_operation("Config", "ConfigVersion", "attemptUpdate")
    );
}
