// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public proof and certificate entries over a checked, deeply nested clause.

use filament_checked::node::NodeKind;
use filament_exact::{Cancel, LimitKind};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    checked_model_subject, AnalyzeLimits, ClaimItem, DeadlineSupply, Engines, ItemForm,
    NegotiatedItem, SourceProvision, SubjectBinding, TemporalItem,
};
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::model_subject::{ModelLetters, ModelSubject};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{CheckedPackage, V2ReadLimits};
use fsl_replay::{
    check_closure, check_components, CertificateRequest, CheckItem, IncompleteCause,
    ModelCheckItem, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ProofCertificate,
    TemporalCertificateCheck,
};
use fsl_route::{request::ExtentClassification, routing::Disposition, Candidate};
use fsl_semantics::check::{
    Capability, CheckedTemporalClause, FormulaNode, FormulaNodeId, HybridFormula, HybridTerm,
    TemporalClauseNode,
};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::{self, Documents, UNLIMITED};
use crate::stack_safe_support::{deep_unit, on_small_stack};

const DEPTH: usize = 100_000;
const CHECKER_RESULTS: u64 = DEPTH as u64 - 1;
// Flat-ID sorting and source/use joins charge identifier bytes at O(N log N).
// This fixed-depth qualification profile grants finite producer work and
// metadata storage; each test still requires a complete proof and independent
// acceptance. The default 16 MiB storage refused at a use-location record.
const USE_LOCATION_WORK: u64 = 2 * 1024 * 1024 * 1024;
const USE_LOCATION_STORAGE: u64 = 128 * 1024 * 1024;

// The emitted 100,000-node fixture is 194,368,489 bytes. Its explicit finite
// read profile admits that artifact and its generated graph/metadata rows;
// the bounded defaults allow only 10,000 nodes and 16 MiB of input.
fn deep_read_limits() -> V2ReadLimits {
    V2ReadLimits {
        artifact_bytes: 256 * 1024 * 1024,
        nodes: 2_000_000,
        edges: 8_000_000,
        occurrences: 8_000_000,
        work: 2 * 1024 * 1024 * 1024,
        ..V2ReadLimits::bounded(0)
    }
}

/// A right-nested Boolean expression retained inside one `holds` atom.
/// Temporal occurrence keys store every full operand path, so putting this
/// chain outside the atom would require quadratic path storage.
fn not_chain(inner: &str) -> String {
    format!("{}{}{}", "not (".repeat(DEPTH), inner, ")".repeat(DEPTH))
}

fn assert_deep_atom(site: &TemporalClauseNode) {
    let atom = site
        .clause()
        .formula()
        .nodes()
        .iter()
        .position(|node| matches!(node, FormulaNode::Holds { .. }))
        .expect("a holds atom");
    let (mut condition, _) = site
        .condition(FormulaNodeId::from_arena_index(atom))
        .expect("the checked atom condition");
    let mut depth = 0;
    while let NodeKind::Not(_) = condition.kind() {
        depth += 1;
        condition = condition
            .children_iter()
            .next()
            .expect("not has an operand");
    }
    assert_eq!(depth, DEPTH, "every authored Boolean node is retained");
    let mut pending = vec![condition];
    let mut reads_state = false;
    while let Some(node) = pending.pop() {
        reads_state |= matches!(node.kind(), NodeKind::Attribute { .. });
        pending.extend(node.children_iter());
    }
    assert!(reads_state, "the retained leaf reads a model field");
}

struct Counter {
    package: CheckedPackage,
    documents: Documents,
    initial: DocumentRef,
    source: String,
    clause: CheckedTemporalClause,
    claim: OccurrenceKey,
}

impl Counter {
    fn new(live: bool) -> Self {
        let formula = if live {
            format!("always eventually holds({})", not_chain("c.value = 3"))
        } else {
            format!("always holds({})", not_chain("c.value <= 3"))
        };
        let body = format!(
            "{}{}",
            counter::CONTRACT,
            counter::clause_text("Deep", "", &formula)
        );
        let source = counter::unit_text(&body)
            .replace("filament.value.complete/v1", "filament.model.complete/v1");
        let mut documents = Documents::new(counter::document(false));
        let initial = documents.start("deep-start", &[("c", 0)]);
        let package = deep_unit(&documents.document, source.clone(), DEPTH + 16);
        let site = &package.graph().temporal_clauses()[0];
        assert_deep_atom(site);
        let clause = site.clause().clone();
        let claim = fsl_replay::node_occurrence(site);
        Self {
            package,
            documents,
            initial,
            source,
            clause,
            claim,
        }
    }

    fn subject(&self) -> ModelSubject<'_> {
        let mut subject = counter::subject(
            &self.package,
            &self.documents,
            vec![self.initial.clone()],
            &["c"],
            UNLIMITED,
        );
        subject.simulation.emit.use_location_work_units = USE_LOCATION_WORK;
        subject.simulation.emit.use_location_storage = USE_LOCATION_STORAGE;
        subject.simulation.emit = subject.simulation.emit.with_read(deep_read_limits());
        subject
    }

    fn system(&self) -> ModelSystem<'_> {
        ModelSystem::new(self.subject().simulation).expect("the source model admits")
    }

    fn proof(&self, letters: &dyn ModelLetters) -> ProofCertificate {
        let outcome = check_model(
            ModelCheckRequest {
                workers: 1,
                temporal_clock_selections: &[],
                subject: self.subject(),
                item: ModelCheckItem::Clause {
                    clause: &self.clause,
                    letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &Cancel::new(),
        )
        .expect("the deep source's proof request admits");
        match outcome {
            ModelCheckOutcome::Holds { certificate, .. } => certificate,
            other => panic!("a full proof, never a limit or refusal: {other:?}"),
        }
    }

    fn request(&self) -> CertificateRequest<'_> {
        CertificateRequest {
            temporal_clock_selections: &[],
            subject: checked_model_subject(&self.subject()).expect("the subject names its package"),
            item: CheckItem::Clause { claim: &self.claim },
            smt_encoding: Default::default(),
        }
    }

    fn result_limited_request(&self) -> CertificateRequest<'_> {
        let mut request = self.request();
        request.subject.limits.meter.result_units = CHECKER_RESULTS;
        request
    }
}

fn assert_deep_evaluation_stopped(result: TemporalCertificateCheck) {
    assert_eq!(
        result,
        TemporalCertificateCheck::Stopped(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::ResultUnits,
            },
            value: CHECKER_RESULTS,
            required: None,
        }),
        "the independent checker evaluates the retained atom: its 100,000 negations each retain a Boolean result"
    );
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_closure_certificate_deep() {
    on_small_stack(|| {
        let started = std::time::Instant::now();
        eprintln!("closure deep: source admission started");
        let world = Counter::new(false);
        eprintln!(
            "closure deep: source admitted at {:?}; preparing source letters",
            started.elapsed()
        );
        let system = world.system();
        let site = &world.package.graph().temporal_clauses()[0];
        let letters = system.clause_letters(site).expect("source atom letters");
        eprintln!(
            "closure deep: proof production started at {:?}",
            started.elapsed()
        );
        let ProofCertificate::Closure(certificate) = world.proof(&letters) else {
            panic!("the safety clause produces a closure certificate")
        };
        eprintln!(
            "closure deep: proof produced at {:?}; preparing checker letters",
            started.elapsed()
        );
        assert!(
            letters.observations() > 0,
            "the producer evaluates the atom"
        );
        assert!(!certificate.states.is_empty());
        assert_deep_evaluation_stopped(
            check_closure(
                &world.result_limited_request(),
                &certificate,
                &ModelCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the result-limited closure checker returns its typed stop"),
        );
        eprintln!(
            "closure deep: independent check started at {:?}",
            started.elapsed()
        );
        assert_eq!(
            check_closure(
                &world.request(),
                &certificate,
                &ModelCheckLimits::default(),
                &Cancel::new()
            )
            .expect("the closure checker completes"),
            TemporalCertificateCheck::Accepted,
        );
        eprintln!(
            "closure deep: independent check accepted at {:?}",
            started.elapsed()
        );
    });
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_component_certificate_deep() {
    on_small_stack(|| {
        let world = Counter::new(true);
        let system = world.system();
        let site = &world.package.graph().temporal_clauses()[0];
        let letters = system.clause_letters(site).expect("source atom letters");
        let ProofCertificate::Component(certificate) = world.proof(&letters) else {
            panic!("the liveness clause produces a component certificate")
        };
        assert!(
            letters.observations() > 0,
            "the producer evaluates the atom"
        );
        assert!(!certificate.components.is_empty());
        assert_deep_evaluation_stopped(
            check_components(
                &world.result_limited_request(),
                &certificate,
                &ModelCheckLimits::default(),
                &Cancel::new(),
            )
            .expect("the result-limited component checker returns its typed stop"),
        );
        assert_eq!(
            check_components(
                &world.request(),
                &certificate,
                &ModelCheckLimits::default(),
                &Cancel::new()
            )
            .expect("the component checker completes"),
            TemporalCertificateCheck::Accepted,
        );
    });
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_prove_provider_deep() {
    on_small_stack(|| {
        let world = Counter::new(false);
        let site = &world.package.graph().temporal_clauses()[0];
        let backend = BackendId::new("en-1");
        let candidate = Candidate::new(backend.clone());
        let mut item = ClaimItem::new(
            &world.package,
            RequestIndex::new(0),
            fsl_replay::node_occurrence(site),
            Capability::TemporalSatisfaction,
            ExtentClassification::Bounded,
        )
        .expect("the source claim selects");
        item.backend = Some(backend);
        item.form = Some(ItemForm::Temporal(TemporalItem::default()));
        item.candidates = vec![candidate.clone()];
        item.options.required = true;
        let subject = world.subject();
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.emit.use_location_work_units = USE_LOCATION_WORK;
        limits.emit.use_location_storage = USE_LOCATION_STORAGE;
        limits.read = deep_read_limits();
        let results = fsl_analyze::provider::run(
            &world.package,
            &SubjectBinding {
                packages: &world.documents.packages,
                snapshots: &world.documents.snapshots,
                initial: subject.simulation.initial,
                universes: subject.simulation.universes,
            },
            &SourceProvision::single(world.package.graph().source(), world.source.as_bytes()),
            &[NegotiatedItem {
                item,
                disposition: Disposition::Supported(candidate),
                diagnostic: None,
            }],
            &Engines::fsl().expect("the standard engines register"),
            &limits,
            &Cancel::new(),
            Default::default(),
        );
        assert_eq!(results.records.len(), 1);
        let document = serde_json::to_value(results.document().expect("the proof document writes"))
            .expect("JSON");
        assert_eq!(
            document["items"][0]["record"]["result"],
            json!("proved"),
            "{document}"
        );
    });
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_zone_certificate_deep() {
    on_small_stack(|| {
        let document = crate::timed_world::document(&["x"], &[]);
        let claim = format!(
            "temporal Deep using inf over (c: M::Call) clock \"model-steps\" on origin {{ always holds({}) }}\n",
            not_chain("c.phase = 0"),
        );
        let body = format!("{}{claim}", crate::timed_world::DENSE);
        let mut world = crate::timed_world::world(
            &document,
            crate::zone_search::INFINITE,
            &format!("{}temporal Deep using inf over (c: M::Call) clock \"model-steps\" on origin {{ always holds(c.phase = 0) }}\n", crate::timed_world::DENSE),
        );
        world.package = deep_unit(
            &document,
            crate::timed_world::unit_text(
                crate::timed_world::PACKAGE,
                crate::zone_search::INFINITE,
                &body,
            ),
            DEPTH + 16,
        );
        assert_deep_atom(&world.package.graph().temporal_clauses()[0]);
        let certificate = crate::zone_search::proved(crate::zone_search::claim(
            &world,
            fsl_analyze::zone_check::ZoneCheckLimits::default(),
            &Cancel::new(),
        ));
        assert!(!certificate.nodes.is_empty());
        assert_eq!(
            crate::zone_search::check(
                &world,
                &certificate,
                fsl_replay::CertificateCheckLimits::default()
            ),
            Ok(fsl_replay::ZoneCertificateVerdict::Accepted),
        );
    });
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_hybrid_certificate_deep() {
    on_small_stack(|| {
        let started = std::time::Instant::now();
        eprintln!("hybrid deep: source admission started");
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.temporal.infinite-trace/v1\";\n\
             hybrid Frozen using p {{\n\
               mode Idle invariant {{ x >= 0 and x <= 1 }} flow {{ x' = 0; }}\n\
             }}\n\
             temporal Deep using p over (h: Frozen) clock \"model-time\" on origin {{ always holds({}) }}\n",
            not_chain("h.x <= 1"),
        );
        let package = deep_unit(&counter::document(false), source, DEPTH + 16);
        eprintln!("hybrid deep: source admitted at {:?}", started.elapsed());
        let graph = package.graph();
        let claim = &graph.hybrid_claims()[0];
        let HybridFormula::Always(_, body) = &claim.formula else {
            panic!("the temporal skeleton is always holds")
        };
        let HybridFormula::Holds(condition) = &**body else {
            panic!("the claim has a holds atom")
        };
        let mut condition = condition;
        let mut depth = 0;
        while let HybridTerm::Not(operand) = condition {
            depth += 1;
            condition = operand;
        }
        assert_eq!(depth, DEPTH, "every authored Boolean node is retained");
        assert!(
            matches!(condition, HybridTerm::Compare(_, left, _) if matches!(&**left, HybridTerm::Variable(_))),
            "the retained leaf reads the hybrid state"
        );
        eprintln!(
            "hybrid deep: retained term checked at {:?}",
            started.elapsed()
        );
        let model = &graph.hybrid_models()[claim.model.get()];
        let certificate = json!({
            "type": "inductive-enclosure",
            "boxes": {"Idle": {"x": {
                "lower": {"numerator": "0", "denominator": "1"},
                "upper": {"numerator": "1", "denominator": "1"}
            }}}
        });
        let certificate = fsl_replay::read_hybrid_certificate(
            model,
            fsl_replay::HybridCertificateExpect::Inductive,
            &certificate,
        )
        .expect("the enclosure has the declared mode and variable");
        eprintln!(
            "hybrid deep: independent check started at {:?}",
            started.elapsed()
        );
        let result = fsl_replay::check_hybrid_certificate(
            graph,
            claim,
            &certificate,
            None,
            None,
            &mut fsl_replay::HybridReplayMeter::new(u64::MAX),
        )
        .expect("the checked model has no fault");
        assert!(
            matches!(result, fsl_replay::HybridCertificateOutcome::Accepted(_)),
            "{result:?}"
        );
        eprintln!(
            "hybrid deep: independent check accepted at {:?}",
            started.elapsed()
        );
    });
}
