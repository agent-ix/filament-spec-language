// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1395: a registered process plugin changes no matrix outcome and only
//! the candidate sets it advertises (FR-566).

use filament_checked::model::capability::Capability;
use filament_exact::{Bounds, Cancel};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_analyze::analyze::{analyze_items, AnalyzeRefusal, Engine, Engines};
use fsl_analyze::provider::{
    provider_item, ExternalProvider, ProviderAnswer, ProviderRequest, ProviderVerdict,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_qualification::{lifecycle_matrix, run_case_with, MatrixCell};
use fsl_replay::value_check::ValueTarget;
use fsl_replay::{Certification, ProofBasis, TerminalValue};
use fsl_route::{
    descriptor_from_manifest, BackendDescriptor, Candidate, CandidateOutcome, ManifestMembers,
    ProviderOrigin, Registry,
};
use fsl_semantics::check::{
    admit_integer_division, capability_wire, BodyTerm, PackageDeclarations,
};
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::value::DefinitionRole;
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
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        Ok({
            (0..request.items().len())
                .map(|index| {
                    ProviderAnswer::new(
                        RequestIndex::new(index),
                        request.items()[index].kind(),
                        ProviderVerdict::Proved,
                    )
                    .expect("a valid request index produces a provider answer")
                })
                .collect()
        })
    }
}

fn descriptor(
    id: &str,
    origin: ProviderOrigin,
    party: fsl_route::ProviderParty,
    kind: Capability,
    mode: &str,
) -> BackendDescriptor {
    descriptor_from_manifest(
        Candidate::new(BackendId::new(id)),
        origin,
        party,
        [(Some(capability_wire(kind)), Some(mode))],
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
        fsl_route::ProviderParty::FirstParty,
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
        fsl_route::ProviderParty::ThirdParty,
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
/// package document, which holds no bytes, is the surface compared.
#[trace("TC-1395", "FR-566-AC-1")]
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
        fsl_foundation::SourceIdentity::new("filament", "guarded.native"),
        "guarded.native",
        GUARDED.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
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
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

/// The provider that records the package bytes of every request it is sent
/// and answers `proved`.
#[derive(Debug)]
struct Recording(std::sync::Arc<std::sync::Mutex<Vec<Vec<u8>>>>);

impl ExternalProvider for Recording {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
        self.0
            .lock()
            .expect("the record lock")
            .push(request.package().bytes().to_vec());
        Standin.settle(request, cancel, output_admission)
    }
}

/// The division's value-validity requirement of [`guarded_package`].
fn division_requirement(
    package: &CheckedPackage,
) -> filament_semantic_value::provenance::OccurrenceKey {
    package
        .checker_record()
        .requirements()
        .iter()
        .filter(|(_, record)| {
            record.requirements().kind() == Capability::ValueValidity && record.owner() == Some("q")
        })
        .map(|(key, _)| key.clone())
        .find(|key| {
            package
                .checker_record()
                .semantic_graph()
                .node(key.node().clone())
                .is_some_and(|node| {
                    matches!(node.body(), BodyTerm::Application(application)
                    if application.operation.identity() == "filament.op.integer.div")
                })
        })
        .expect("the division's value-validity requirement")
}

/// The terminal backend of the one item, and whether its value is an inductive proof `trusted`, of the one item of `package` settled
/// `Supported(fsl.test-plugin)` over `engines`.
fn run_plugin_item(
    engines: &Engines,
    package: &CheckedPackage,
    key: &filament_semantic_value::provenance::OccurrenceKey,
) -> (Option<String>, bool) {
    let value = fsl_replay::CallerLimits::default().value;
    let bounds = Bounds::new(value, Cancel::new());
    let context = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            builder_bytes: 4_194_304,
            ..filament_eval::StorageLimits::default()
        },
    );
    let target = ValueTarget::select(package, "q", key, context.bounds(), context.builder());
    let mut output_admission = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    });
    let records = analyze_items(
        engines,
        vec![provider_item(
            RequestIndex::new(0),
            &BackendId::new(PLUGIN),
            fsl_analyze::provider::ProviderItemInput {
                package,
                packages: &fsl_semantics::model::intake::ModelPackageInput::default(),
                claim: key,
                routed: fsl_analyze::provider::routed_item(
                    package,
                    engines.registrations(),
                    RequestIndex::new(0),
                    key,
                    Some(&BackendId::new(PLUGIN)),
                    context.bounds(),
                    context.builder(),
                )
                .expect("the plugin fixture routes within its bounds"),
                emit: fsl_package::EmitLimits::new(u64::MAX),
                read: fsl_package::V2ReadLimits::bounded(0),
                selection: target,
                value,
            },
        )],
        bounds.cancel(),
        &context,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .unwrap_or_else(|refusal: AnalyzeRefusal| panic!("plugin analysis was refused: {refusal:?}"));
    let terminal = records[0].terminal().expect("a terminal record");
    (
        terminal
            .backend()
            .map(|backend| backend.as_str().to_owned()),
        matches!(
            terminal.value(),
            TerminalValue::Proved {
                basis: ProofBasis::Inductive { depth: 0 },
                certification: Certification::Trusted,
            }
        ),
    )
}

/// FR-566-AC-1's control: in configuration 3 FR-281-AC-14's item settled
/// `Supported(fsl.test-plugin)` runs on the plugin provider, and its record
/// names `fsl.test-plugin` with certification `trusted`.
#[trace("TC-1395", "FR-566-AC-1")]
#[test]
fn configuration_3_runs_an_item_on_the_plugin_provider() {
    let package = guarded_package();
    let key = division_requirement(&package);
    let (backend, trusted_inductive_proof) =
        run_plugin_item(&engines_with_plugin(), &package, &key);
    assert_eq!(backend.as_deref(), Some(PLUGIN));
    assert!(trusted_inductive_proof);
}

/// FR-566-AC-1: the package bytes a provider is sent are byte-equal whichever
/// descriptors are registered: with the plugin registered `Process` and
/// `ThirdParty`, as `Linked` and `FirstParty`, and after a second run.
#[trace("TC-1395", "FR-566-AC-1")]
#[test]
fn the_package_bytes_are_equal_in_every_configuration() {
    let package = guarded_package();
    let key = division_requirement(&package);
    let mut sent = Vec::new();
    for (origin, party) in [
        (
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
        ),
        (ProviderOrigin::Linked, fsl_route::ProviderParty::FirstParty),
        (
            ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
        ),
    ] {
        let record = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut engines = Engines::fsl().expect("the layer-A manifests register");
        engines
            .with(
                Engine::external(
                    descriptor(
                        PLUGIN,
                        origin,
                        party,
                        Capability::ValueValidity,
                        "unbounded",
                    ),
                    fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
                    Box::new(Recording(std::sync::Arc::clone(&record))),
                )
                .expect("an unbounded value arm"),
            )
            .expect("a new backend");
        let (backend, _) = run_plugin_item(&engines, &package, &key);
        assert_eq!(backend.as_deref(), Some(PLUGIN), "{origin:?}/{party:?}");
        let received = record.lock().expect("the record lock").clone();
        assert_eq!(received.len(), 1, "{origin:?}/{party:?}");
        sent.push(received.into_iter().next().expect("one request"));
    }
    assert!(!sent[0].is_empty());
    assert!(sent.iter().all(|bytes| *bytes == sent[0]));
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
