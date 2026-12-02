// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public proof and certificate entries over a checked, deeply nested clause.

use filament_exact::Cancel;
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, Engines, ItemForm, NegotiatedItem, SourceProvision,
    SubjectBinding, TemporalItem,
};
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay::{
    check_closure, check_components, CertificateRequest, ModelCheckItem, ModelCheckLimits,
    ModelCheckOutcome, ProofCertificate, TemporalCertificateCheck,
};
use fsl_route::{request::ExtentClassification, routing::Disposition, Candidate};
use fsl_semantics::check::{Capability, CheckedTemporalClause};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::{self, Documents, Letters, UNLIMITED};
use crate::stack_safe_support::{deep_unit, on_small_stack};

const DEPTH: usize = 100_000;

/// A right-nested chain retained in the checked formula's arena.
fn not_chain(inner: &str) -> String {
    format!("{}{}{}", "not (".repeat(DEPTH), inner, ")".repeat(DEPTH))
}

struct Counter {
    package: CheckedPackage,
    documents: Documents,
    initial: DocumentRef,
    source: String,
    clause: CheckedTemporalClause,
}

impl Counter {
    fn new(live: bool) -> Self {
        let formula = not_chain(if live {
            "always eventually holds(c.value = 3)"
        } else {
            "always holds(c.value <= 3)"
        });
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
        let clause = package.graph().temporal_clauses()[0].clause().clone();
        assert!(clause.formula().nodes().len() > DEPTH);
        Self {
            package,
            documents,
            initial,
            source,
            clause,
        }
    }

    fn subject(&self) -> ModelSubject<'_> {
        counter::subject(
            &self.package,
            &self.documents,
            vec![self.initial.clone()],
            &["c"],
            UNLIMITED,
        )
    }

    fn proof(&self, letters: &Letters) -> ProofCertificate {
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

    fn request<'a>(&'a self, letters: &'a Letters) -> CertificateRequest<'a> {
        CertificateRequest {
            temporal_clock_selections: &[],
            subject: self.subject(),
            item: ModelCheckItem::Clause {
                clause: &self.clause,
                letters,
            },
            smt_encoding: Default::default(),
        }
    }
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_closure_certificate_deep() {
    on_small_stack(|| {
        let world = Counter::new(false);
        let letters = Letters {
            atom: |value| Some(value <= 3),
        };
        let ProofCertificate::Closure(certificate) = world.proof(&letters) else {
            panic!("the safety clause produces a closure certificate")
        };
        assert!(!certificate.states.is_empty());
        assert_eq!(
            check_closure(
                &world.request(&letters),
                &certificate,
                &ModelCheckLimits::default(),
                &Cancel::new()
            )
            .expect("the closure checker completes"),
            TemporalCertificateCheck::Accepted,
        );
    });
}

#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn stack_safe_component_certificate_deep() {
    on_small_stack(|| {
        let world = Counter::new(true);
        let letters = Letters {
            atom: |value| Some(value == 3),
        };
        let ProofCertificate::Component(certificate) = world.proof(&letters) else {
            panic!("the liveness clause produces a component certificate")
        };
        assert!(!certificate.components.is_empty());
        assert_eq!(
            check_components(
                &world.request(&letters),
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
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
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
        let graph = package.graph();
        let claim = &graph.hybrid_claims()[0];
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
    });
}
