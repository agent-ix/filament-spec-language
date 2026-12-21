// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902): the analysis request's dependency closure
//! (`dependency_packages`, reached through the hybrid process exchange) is
//! built on a 512 KiB stack over a 1,000-link package chain.
//!
//! Public entry: `fsl_analyze::analyze::analyze` over the checked package of
//! a hybrid unit that imports a chain of libraries `chain0 <- chain1 <- ... <-
//! chain999` (each linked with `CheckedPackage::link_with` over the one
//! before it), with an `Engine::hybrid_process` engine whose exchange records
//! the request frame the closure feeds. The command adapter cannot carry this
//! chain: a `native-analyze/1` request selects at most 64 files, so its
//! `libraries` stop far short of the depth the walk needs; the library entry
//! takes the linked package directly. Building the chain costs quadratic work,
//! since each link checks its own source and emits a closure naming every
//! package below it, so the depth is 1,000 and not 100,000. Before this
//! change the route overflowed the stack in `fsl-package`'s emission, whose
//! recursive `collect_dependency_model_selections` takes one native frame per
//! link and runs once per link while the chain is built: with that body
//! restored this test aborts with a stack overflow at 1,500 and at 1,000 links
//! (the 1,500-link abort had about 760 frames on the stack).

use std::sync::{Arc, Mutex};

use filament_checked::model::capability::Capability;
use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeRequest, BackendTool, ClaimItem, DeadlineSupply, Engine,
    Engines, HybridExchangeError, HybridItem, HybridProcessExchange, ItemForm, ItemOptions,
    NegotiatedItem, SourceProvision, SubjectBinding,
};
use fsl_foundation::{BackendId, RequestIndex, SourceIdentity};
use fsl_package::{CheckedPackage, EmitLimits, Import};
use fsl_replay_base::test_support::FixtureContext;
use fsl_route::{request::ExtentClassification, routing::RouteDisposition, Candidate};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::trace;

use crate::stack_safe_support::on_small_stack;

const CHAIN: usize = 1_000;
const BACKEND: &str = "hybrid-process";
const LINK: u64 = 1 << 32;

/// An exchange that records its request frame and stops.
#[derive(Debug)]
struct Recording(Arc<Mutex<Vec<Vec<u8>>>>);

impl HybridProcessExchange for Recording {
    fn exchange(&self, request: &[u8], _: &Cancel) -> Result<Vec<u8>, HybridExchangeError> {
        self.0.lock().expect("lock").push(request.to_vec());
        Err(HybridExchangeError::TimedOut)
    }
}

fn descriptor() -> fsl_route::BackendDescriptor {
    fsl_route::descriptor_from_manifest_with_dynamics(
        fsl_route::Candidate::new(BackendId::new(BACKEND)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        [
            (Some("temporal-satisfaction"), Some("bounded")),
            (Some("temporal-satisfaction"), Some("unbounded")),
        ],
        fsl_route::ManifestMembers {
            domains: Some(&["integer"]),
            fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
            ..fsl_route::ManifestMembers::default()
        },
        Some(fsl_route::DynamicsMember::List(&["hybrid"])),
        Some(fsl_route::SolverBounds {
            max_solver_steps: Some(1000),
            max_solver_time: Some(1),
        }),
    )
    .expect("the process descriptor registers")
    .with_options([("step".to_owned(), String::new())])
}

/// The graph of `text`, checked.
fn checked(name: &str, text: &str) -> fsl_semantics::check::SourceCheckedGraph {
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        SourceIdentity::new("test", name),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let fixture = FixtureContext::new();
    let models = admit_unit(
        &unit.selections().models,
        &fsl_model_intake::package_input(
            Vec::<&[u8]>::new(),
            fixture.bounds(),
            fixture.storage(),
        ).expect("no model packages admit"),
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit selects no model");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        name.to_owned(),
        unit,
        models,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the unit checks")
}

fn link(name: &str, text: &str, below: Option<(&str, &Arc<CheckedPackage>)>) -> CheckedPackage {
    let imports = below
        .map(|(identity, package)| Import {
            identity: LibraryName::new(identity).expect("a library identity"),
            package: Arc::clone(package),
        })
        .into_iter()
        .collect();
    fsl_package::link_with(checked(name, text), imports, EmitLimits::new(LINK))
        .expect("the unit links")
}

const LIBRARY: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     function noop using v(): Boolean pure { true }\n";

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     hybrid Braking using p {\n\
       mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
         flow { v' = -a; a' = 0; }\n\
         transition to Stopped when { v = 0 } reset { v = 0 };\n\
       mode Stopped invariant { v = 0 }\n\
         flow { v' = 0; a' = 0; }\n\
     }\n\
     temporal SlowEnough using p over (h: Braking) clock \"model-time\" \
     on origin { always [0, 10] holds(h.v < 30) }\n";

/// FR-356-AC-9: the closure of a 1,000-link chain reaches the exchange frame
/// on a 512 KiB stack, every link named in it.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_analysis_request_deep() {
    let frames = Arc::new(Mutex::new(Vec::new()));
    let engine = Engine::hybrid_process(
        descriptor(),
        BackendTool::new("stack-safe", "1").expect("a tool"),
        Box::new(Recording(Arc::clone(&frames))),
    )
    .expect("the process engine is made");
    on_small_stack(move || {
        let mut provision = SourceProvision::default();
        let mut top: Option<(String, Arc<CheckedPackage>)> = None;
        for index in 0..CHAIN {
            let name = format!("test/c{index:x}");
            let package = link(
                &name,
                LIBRARY,
                top.as_ref().map(|(name, package)| (name.as_str(), package)),
            );
            provision.insert(
                package.checker_record().source(),
                LIBRARY.as_bytes().to_vec(),
            );
            top = Some((name, Arc::new(package)));
        }
        let (name, last) = top.expect("the chain has links");
        let package = link("test/root", UNIT, Some((&name, &last)));
        let site = &package.checker_record().hybrid_claim_sites()[0];
        let candidate = Candidate::new(BackendId::new(BACKEND));
        let item = NegotiatedItem {
            item: ClaimItem {
                request_index: RequestIndex::new(0),
                claim: OccurrenceKey::new(site.identity.clone(), site.claim.clone()),
                kind: Capability::TemporalSatisfaction,
                extent: ExtentClassification::Bounded,
                backend: None,
                candidates: vec![candidate.clone()],
                options: ItemOptions {
                    required: true,
                    ..ItemOptions::default()
                },
                form: Some(ItemForm::Hybrid(HybridItem::default())),
            },
            disposition: RouteDisposition::Supported(candidate),
            diagnostic: None,
        };
        let mut engines = Engines::fsl().expect("the layer-A manifests register");
        engines.with(engine).expect("the engine id is new");
        let fixture = FixtureContext::new();
        let packages = fsl_model_intake::package_input(
            Vec::<&[u8]>::new(),
            fixture.bounds(),
            fixture.storage(),
        ).expect("no model documents");
        let snapshots = DocumentProvision::new();
        provision.insert(package.checker_record().source(), UNIT.as_bytes().to_vec());
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.read.read_storage_bytes = 64 << 20;
        limits.subject.emit = limits.subject.emit.with_read(limits.read);
        let _ = analyze(
            &package,
            &AnalyzeRequest {
                binding: SubjectBinding {
                    universe_selectors: Vec::new(),
                    packages: &packages,
                    snapshots: &snapshots,
                    initial: Vec::new(),
                    universes: Vec::new(),
                },
                provision,
                items: vec![item],
                certification: Default::default(),
                invocation: None,
            },
            &engines,
            &limits,
            &Cancel::new(),
        )
        .expect("the binding is admitted");
    });
    let frames = frames.lock().expect("lock");
    assert_eq!(frames.len(), 1, "the exchange ran once");
    let frame = String::from_utf8_lossy(&frames[0]);
    for link in [0, 1, CHAIN / 2, CHAIN - 2, CHAIN - 1] {
        assert!(
            frame.contains(&format!("test/c{link:x}")),
            "chain{link} is in the frame"
        );
    }
}
