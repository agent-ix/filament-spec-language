// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1395: a registered process plugin changes no matrix outcome and only
//! the candidate sets it advertises (FR-566).

use fsl_analyze::analyze::{analyze_items, AnalyzeRefusal, Engine, Engines};
use fsl_analyze::provider::{
    provider_item, ExternalProvider, ProviderAnswer, ProviderRequest, ProviderVerdict,
};
use fsl_package::CheckedPackage;
use fsl_qualification::conformance_support::filament_exact::Cancel;
use fsl_qualification::conformance_support::filament_semantic_value::checking::CheckMode;
use fsl_qualification::conformance_support::filament_semantic_value::checking::CheckingLimits;
use fsl_qualification::conformance_support::fsl_foundation::budget::{
    OutputAdmission, OutputAdmissionLimits,
};
use fsl_qualification::conformance_support::fsl_foundation::{BackendId, RequestIndex};
use fsl_qualification::conformance_support::fsl_replay::value_check::ValueTarget;
use fsl_qualification::conformance_support::fsl_replay::{
    Certification, ProofBasis, TerminalValue,
};
use fsl_qualification::conformance_support::fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, CandidateOutcome, ManifestMembers,
    ProviderOrigin, Registry,
};
use fsl_qualification::{lifecycle_matrix, run_case_with, MatrixCell};
use fsl_semantics::check::{BodyTerm, Capability, PackageDeclarations};
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::value::{admit_integer_division, DefinitionRole};
use ix_trace_rs::trace;

const PLUGIN: &str = "fsl.test-plugin";
const LINKED: &str = "fsl.test-linked";

/// The in-process stand-in for the test plugin: it answers `proved`.
#[derive(Debug)]
struct Standin;

impl ExternalProvider for Standin {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &Cancel,
        _output_admission: &mut fsl_qualification::conformance_support::fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<ProviderAnswer>,
        fsl_qualification::conformance_support::fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            (0..request.items().len())
                .map(|index| {
                    ProviderAnswer::new(RequestIndex::new(index), ProviderVerdict::Proved)
                        .expect("a valid request index produces a provider answer")
                })
                .collect()
        })
    }
}

fn descriptor(id: &str, origin: ProviderOrigin, kind: Capability, mode: &str) -> BackendDescriptor {
    descriptor_from_manifest(
        Candidate::new(BackendId::new(id)),
        origin,
        [(Some(kind.to_wire()), Some(mode))],
        ManifestMembers {
            domains: Some(&["integer"]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("a well-formed manifest is admitted")
}

/// The linked descriptor the first slice stands for: not FSL's Kani manifest
/// (the driver links that one), only a registered linked backend.
fn linked() -> BackendDescriptor {
    descriptor(
        LINKED,
        ProviderOrigin::Linked,
        Capability::OperationContract,
        "bounded",
    )
}

/// The test plugin's descriptor: `Process` origin, advertising
/// (`value-validity`, `unbounded`) and nothing else.
fn plugin() -> BackendDescriptor {
    descriptor(
        PLUGIN,
        ProviderOrigin::Process,
        Capability::ValueValidity,
        "unbounded",
    )
}

fn engines_with_plugin() -> Engines {
    let mut engines = Engines::fsl().expect("the layer-A manifests register");
    engines
        .with(
            Engine::external(
                plugin(),
                fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
                Box::new(Standin),
            )
            .expect("an unbounded value arm"),
        )
        .expect("a new backend");
    engines
}

fn registry(descriptors: impl IntoIterator<Item = BackendDescriptor>) -> Registry {
    let mut registry = Registry::new();
    for descriptor in descriptors {
        registry.register(descriptor).expect("a new backend");
    }
    registry
}

/// FR-566 configurations 1, 2 and 3.
fn configurations() -> [(Registry, Engines); 3] {
    [
        (Registry::new(), Engines::fsl().expect("they register")),
        (registry([linked()]), Engines::fsl().expect("they register")),
        (registry([linked(), plugin()]), engines_with_plugin()),
    ]
}

/// FR-566-AC-1: every `Case` gives an equal outcome in the three
/// configurations. `run_case_with` ignores the registry (the cases route
/// their items by hand), so configurations 1 and 2 cannot differ by design,
/// which FR-566 permits; configuration 3 differs only in `Engines`. The
/// `package` case is FR-275-AC-1's package: the package operation takes
/// neither registry nor engines, so its output cannot change, and the typed
/// package document, which holds no bytes, is the surface compared. The
/// FR-566-AC-1 tag stays open because its package-byte equality control is
/// not asserted here.
#[trace("TC-1395")]
#[test]
fn every_case_is_unchanged_by_the_registered_descriptors_and_the_plugin_provider() {
    let configurations = configurations();
    for cell in lifecycle_matrix() {
        let MatrixCell::Case(case) = cell else {
            continue;
        };
        let outcomes: Vec<_> = configurations
            .iter()
            .map(|(registry, engines)| {
                run_case_with(case, registry, engines)
                    .unwrap_or_else(|error| panic!("{:?}/{:?}: {error}", case.verb, case.kind))
            })
            .collect();
        let label = format!("{:?}/{:?}", case.verb, case.kind);
        crate::support::assert_same_outcome(&outcomes[0], &outcomes[1], &label);
        crate::support::assert_same_outcome(&outcomes[1], &outcomes[2], &label);
    }
}

const GUARDED: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function q using v(a: Integer, b: Integer): Integer pure { if b != 0 then a div b else 0 }\n";

fn guarded_package() -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_qualification::conformance_support::fsl_foundation::SourceIdentity::new(
            "filament",
            "guarded.native",
        ),
        "guarded.native",
        GUARDED.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 reads the unit");
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
    .expect("the assembler builds the declarations");
    declarations.integer_division = Some(
        admit_integer_division(
            &[DefinitionRole::IntegerDivisionEuclidean.reference()],
            None,
        )
        .expect("Euclidean division is admitted"),
    );
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_qualification::conformance_support::fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

/// FR-566-AC-1's control: in configuration 3 FR-281-AC-14's item settled
/// `Supported(fsl.test-plugin)` runs on the plugin provider, and its record
/// names `fsl.test-plugin` with certification `trusted`.
#[trace("TC-1395")]
#[test]
fn configuration_3_runs_an_item_on_the_plugin_provider() {
    let package = guarded_package();
    let key = package
        .graph()
        .requirements()
        .iter()
        .filter(|(_, record)| {
            record.requirements().kind() == Capability::ValueValidity && record.owner() == Some("q")
        })
        .map(|(key, _)| key.clone())
        .find(|key| {
            package
                .graph()
                .semantic_graph()
                .node(key.node().clone())
                .is_some_and(|node| {
                    matches!(node.body(), BodyTerm::Application(application)
                    if application.operation.identity() == "filament.op.integer.div")
                })
        })
        .expect("the division's value-validity requirement");
    let target = ValueTarget::select(&package, "q", &key);
    let mut output_admission = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1_000_000,
        output_bytes: 4_194_304,
    });
    let records = analyze_items(
        &engines_with_plugin(),
        vec![provider_item(
            RequestIndex::new(0),
            &BackendId::new(PLUGIN),
            fsl_analyze::provider::ProviderItemInput {
                package: &package,
                packages: &fsl_semantics::model::intake::ModelPackageInput::default(),
                claim: &key,
                routed: fsl_analyze::provider::routed_item(
                    &package,
                    engines_with_plugin().registrations(),
                    RequestIndex::new(0),
                    &key,
                    Some(&BackendId::new(PLUGIN)),
                ),
                emit: fsl_package::EmitLimits::new(u64::MAX),
                read: fsl_package::V2ReadLimits::bounded(0),
                selection: target,
            },
        )],
        &Cancel::new(),
        fsl_qualification::conformance_support::fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|refusal: AnalyzeRefusal| panic!("plugin analysis was refused: {refusal:?}"));
    let terminal = records[0].terminal().expect("a terminal record");
    assert_eq!(terminal.backend().map(BackendId::as_str), Some(PLUGIN));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Inductive { depth: 0 },
            certification: Certification::Trusted,
        }
    ));
}

fn candidates(registry: &Registry, kind: Capability) -> Vec<String> {
    match registry.candidates(kind, None) {
        CandidateOutcome::Candidates(set) => set
            .candidates()
            .iter()
            .map(|candidate| candidate.id().as_str().to_owned())
            .collect(),
        CandidateOutcome::UnknownBackend(id) => panic!("no backend is named: {id:?}"),
    }
}

/// FR-566-AC-2: the plugin changes only the candidate sets of the kind it
/// advertises, and registration order changes nothing.
#[trace("TC-1395", "FR-566-AC-2")]
#[test]
fn the_plugin_adds_itself_only_to_the_kind_it_advertises() {
    let [_, (linked_only, _), (with_plugin, _)] = configurations();
    // FR-281-AC-1's item is a probabilistic satisfaction item.
    let unadvertised = Capability::ProbabilisticSatisfaction;
    assert_eq!(
        candidates(&with_plugin, unadvertised),
        candidates(&linked_only, unadvertised)
    );
    // The linked backend's own kind is unchanged too.
    assert_eq!(
        candidates(&with_plugin, Capability::OperationContract),
        candidates(&linked_only, Capability::OperationContract)
    );
    let advertised = Capability::ValueValidity;
    let mut expected = candidates(&linked_only, advertised);
    expected.push(PLUGIN.to_owned());
    expected.sort();
    assert_eq!(candidates(&with_plugin, advertised), expected);

    let plugin_first = registry([plugin(), linked()]);
    for kind in [unadvertised, advertised, Capability::OperationContract] {
        assert_eq!(
            candidates(&plugin_first, kind),
            candidates(&with_plugin, kind),
            "{kind:?}"
        );
    }
}
