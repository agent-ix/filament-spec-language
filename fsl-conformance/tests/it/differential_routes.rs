// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated comparisons for routes that build the same timed probability.

use filament_exact::Cancel;
use fsl_analyze::exact_probabilistic::ProductRefusal;
use fsl_analyze::exact_probabilistic::{
    build_product, build_product_with_region_route, decide_reachability, ExactProbLimits,
    ExtRational, ProbBuild, ProductRequest, UnboundedObjective, UnboundedResult,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_qualification::{
    run_differential, DifferentialLimits, DifferentialReport, GeneratedModel, NamedRoute,
    RouteResult,
};
use fsl_replay::{NativeGeneralLongRunControl, NativeRegionKey};
use ix_trace_rs::implements;
use ix_trace_rs::trace;
use serde_json::json;

/// Native fixture operations borrowing the producer's original accounting scope.
#[derive(Clone, Copy)]
struct NativeProbabilityOperations;

impl fsl_analyze::exact_probabilistic::route::ProbabilityOperations
    for NativeProbabilityOperations
{
    type Admission<'a> = NativeProbabilityAdmission<'a>;

    #[implements("FR-204-AC-45")]
    fn admission<'a>(
        &self,
        meter: &'a mut filament_exact::Meter,
        storage: &'a mut u64,
        storage_bound: u64,
        cancel: &'a filament_exact::Cancel,
    ) -> Self::Admission<'a> {
        NativeProbabilityAdmission::new(fsl_replay::ProbabilityKeyAdmission::new(
            meter,
            storage,
            storage_bound,
            cancel,
        ))
    }
}

/// Native operations on an existing probability admission. This adapter owns
/// neither a replacement meter nor a replacement cumulative storage count.
struct NativeProbabilityAdmission<'a>(fsl_replay::ProbabilityKeyAdmission<'a>);

impl<'a> NativeProbabilityAdmission<'a> {
    #[implements("FR-204-AC-45")]
    fn new(admission: fsl_replay::ProbabilityKeyAdmission<'a>) -> Self {
        Self(admission)
    }
}

impl filament_exact::Reservation for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_canonical::Reservation for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        filament_canonical::Reservation::reserve(&mut self.0, bytes)
    }
}

impl filament_exact::IntegerDecimalBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::IntegerDecimalBudget::work(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelKeyBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn permit_key_allocation(
        &mut self,
        requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::permit_key_allocation(&mut self.0, requested)
    }

    #[implements("FR-204-AC-45")]
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::initialize_key_storage(
            &mut self.0,
            initialized_bytes,
        )
    }

    #[implements("FR-204-AC-45")]
    fn preserve_key_failure(
        &mut self,
        original: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_eval::simulation::model::ModelKeyError {
        fsl_eval::simulation::model::ModelKeyBudget::preserve_key_failure(&mut self.0, original)
    }

    #[implements("FR-204-AC-45")]
    fn integer(
        &mut self,
        value: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        fsl_eval::simulation::model::ModelKeyBudget::integer(&mut self.0, value)
    }

    #[implements("FR-204-AC-45")]
    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        fsl_eval::simulation::model::ModelKeyBudget::owned_storage(&mut self.0, units)
    }
}

impl fsl_eval::simulation::model::ModelRestoreBudget for NativeProbabilityAdmission<'_> {
    #[implements("FR-204-AC-45")]
    fn meter(&mut self) -> &mut filament_exact::Meter {
        fsl_eval::simulation::model::ModelRestoreBudget::meter(&mut self.0)
    }
}

impl<'a> fsl_analyze::exact_probabilistic::route::ProbabilityFunding<'a>
    for NativeProbabilityAdmission<'a>
{
    #[implements("FR-204-AC-45")]
    fn cancel(&self) -> &'a filament_exact::Cancel {
        self.0.cancel()
    }

    #[implements("FR-204-AC-45")]
    fn check_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.check_storage(bytes)
    }

    #[implements("FR-204-AC-45")]
    fn reserve_storage(&mut self, bytes: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0.reserve_storage(bytes)
    }

    #[implements("FR-204-AC-45")]
    fn read_identity(
        &mut self,
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<filament_canonical::Document, fsl_eval::simulation::model::ModelKeyError> {
        self.0.read_identity(bytes, identity)
    }

    #[implements("FR-196-AC-6", "FR-204-AC-45")]
    fn ordinary_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        key.encode_from_canonical_with_budget(
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-196-AC-25", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn pending_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        pending: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        fsl_replay::pending_product_key_with_budget(key, pending, identity, &mut self.0, cancel)
    }

    #[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
    fn activated_product_key(
        &mut self,
        key: &fsl_replay::ProbabilityProductKey,
        instance: &filament_exact::ObjectReference,
        phase: fsl_replay::ActivationPhase,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &filament_exact::Cancel,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        fsl_replay::activated_product_key_with_budget(
            key,
            instance,
            phase,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-204-AC-45")]
    fn refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyError,
    ) -> fsl_replay::ProbabilityDocumentError {
        self.0.refusal(error)
    }

    #[implements("FR-204-AC-45")]
    fn expansion_refusal(
        &mut self,
        error: fsl_eval::simulation::model::ModelKeyExpansionError,
    ) -> fsl_replay::ProbabilityDocumentError {
        self.0.expansion_refusal(error)
    }
}

impl<'a> fsl_analyze::exact_probabilistic::route::FundedProbability<'a>
    for NativeProbabilityAdmission<'a>
{
    #[implements("FR-204-AC-45")]
    fn encode_identity(
        &mut self,
        value: &impl filament_canonical::Encode,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Vec<u8>, fsl_eval::simulation::model::ModelKeyError> {
        self.0.encode_identity(value, identity)
    }

    #[implements("FR-204-AC-45")]
    fn digital_key_with_delay(
        &mut self,
        input: fsl_replay::DigitalProductKeyInput,
        unit: &filament_exact::NodeKey,
        true_sum: &filament_exact::Rational,
        total_sum: &filament_exact::Rational,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        fsl_replay::digital_probability_product_key_with_delay(
            input,
            unit,
            true_sum,
            total_sum,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-204-AC-45")]
    fn general_region_key(
        &mut self,
        key: &fsl_replay::RegionKey,
        control: &fsl_replay::GeneralLongRunControl,
        pending: Option<&[u8]>,
        model: &[u8],
        clocks: &[Vec<u8>],
        binding: Option<&filament_exact::ObjectReference>,
        unit: &filament_exact::NodeKey,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::ProbabilityProductKey, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        key.encode_general_from_canonical_with_budget(
            control,
            pending,
            model,
            clocks,
            binding,
            unit,
            identity,
            &mut self.0,
            cancel,
        )
    }

    #[implements("FR-204-AC-45")]
    fn clone_general_control(
        &mut self,
        control: &fsl_replay::GeneralLongRunControl,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<fsl_replay::GeneralLongRunControl, fsl_eval::simulation::model::ModelKeyError> {
        let cancel = self.0.cancel();
        control.clone_with_budget(identity, &mut self.0, cancel)
    }
}

fn retx_document() -> Vec<u8> {
    let mut document: serde_json::Value = serde_json::from_slice(&crate::timed_world::document(
        &["x"],
        &[("send", &["late", "x"])],
    ))
    .expect("the timed fixture is JSON");
    document["types"][1]["operations"][0]["params"] = json!([{
        "identity": crate::timed_world::ident("Call/send/lost"),
        "name": "lost",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    serde_json::to_vec(&document).expect("serializes")
}

fn timed_models() -> impl Iterator<Item = GeneratedModel> {
    const SEED: u64 = 0x5145_4C2D_3334_3534;
    (0..6_u64).map(|index| {
        let lost = ((SEED ^ index.wrapping_mul(0x9E37_79B9)) % 3) + 1;
        let unit = format!(
            "{}\
             pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
             post Sent using v on M::Call::send {{ self.late = not lost and self.x = 0 ms }}\n\
             random M::Call::send(lost) ~ {{ true: {lost}, false: {} }};\n\
             time invariant Deadline when {{ not self.late }} {{ self.x <= 2 ms }}\n\
             probabilistic Generated using inf on M over (c: M::Call) under every scheduler on origin {{ \
             probability >= rational(1, 2) [ eventually holds(c.late) ] }}\n",
            crate::timed_world::DENSE,
            10 - lost,
        );
        GeneratedModel {
            seed: SEED,
            index,
            source: unit.into_bytes(),
        }
    })
}

#[derive(Clone, Debug)]
struct ObjectiveResult {
    result: UnboundedResult,
    initial_state: usize,
}

#[derive(Clone, Debug)]
struct TimedObservation {
    minimum: ObjectiveResult,
    maximum: ObjectiveResult,
}

impl ObjectiveResult {
    fn initial_value(&self) -> Option<&ExtRational> {
        self.result.values.get(self.initial_state)
    }
}

fn timed_outcomes_agree(left: &TimedObservation, right: &TimedObservation) -> bool {
    left.minimum.initial_value() == right.minimum.initial_value()
        && left.maximum.initial_value() == right.maximum.initial_value()
}

fn route(model: &GeneratedModel, region: bool) -> RouteResult<TimedObservation, String> {
    let Ok(source) = std::str::from_utf8(&model.source) else {
        return RouteResult::NonDecision("generated-source-is-utf8".to_owned());
    };
    let world = crate::timed_world::world(
        &retx_document(),
        "profile ev = \"filament.temporal.timed/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        source,
    );
    let Some(claim) = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(
            world
                .package
                .checker_record()
                .probabilistic_facts()
                .claims(),
        )
        .find(|(claim, _)| claim.name() == "Generated")
        .map(|(claim, facts)| fsl_replay::ClaimRef::new(claim, facts))
    else {
        return RouteResult::NonDecision("generated-claim-checks".to_owned());
    };
    let request = ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim,
        limits: ExactProbLimits::default(),
    };
    let build = if region {
        build_product_with_region_route(request, &Cancel::new(), NativeProbabilityOperations)
    } else {
        build_product(request, &Cancel::new(), NativeProbabilityOperations)
    };
    let product = match build {
        Ok(ProbBuild::Built(product)) => product,
        Ok(other) => return RouteResult::NonDecision(format!("non-built:{other:?}")),
        Err(reason) => return nondecision(reason),
    };
    let target: Vec<bool> = product.labels.iter().map(|labels| labels[0]).collect();
    let start = product.initial[0].2.index();
    let limits = ExactProbLimits::default();
    let mut objectives = Vec::with_capacity(2);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        match decide_reachability(&product, &target, objective, &limits, &Cancel::new()) {
            Ok(result) => match result.values.get(start) {
                Some(ExtRational::Finite(_)) => objectives.push(ObjectiveResult {
                    result,
                    initial_state: start,
                }),
                other => return RouteResult::NonDecision(format!("non-finite:{other:?}")),
            },
            Err(error) => return RouteResult::NonDecision(format!("decision-refused:{error:?}")),
        }
    }
    let [minimum, maximum] = match objectives.try_into() {
        Ok(objectives) => objectives,
        Err(_) => unreachable!("both scheduler objectives were computed"),
    };
    RouteResult::Decided(TimedObservation { minimum, maximum })
}

fn nondecision<T>(reason: ProductRefusal) -> RouteResult<T, String> {
    RouteResult::NonDecision(format!("{reason:?}"))
}

/// TC-2172: an unchanged generated retry model retains both exact solve
/// records and agrees on the initial minimum and maximum through each route.
#[trace("TC-2172")]
#[test]
fn generated_digital_and_region_routes_agree() {
    let report: DifferentialReport<TimedObservation, String> = run_differential(
        timed_models(),
        NamedRoute::new("digital", |model: &GeneratedModel| route(model, false)),
        NamedRoute::new("region", |model: &GeneratedModel| route(model, true)),
        timed_outcomes_agree,
        DifferentialLimits {
            max_models: 6,
            max_retained: 6,
        },
    );
    assert_eq!(report.generated, 6);
    let exclusions: Vec<_> = report
        .exclusions
        .iter()
        .map(|exclusion| {
            (
                exclusion.model.seed,
                exclusion.model.index,
                exclusion.left.as_deref(),
                exclusion.right.as_deref(),
            )
        })
        .collect();
    assert!(
        report.comparable > 0,
        "at least one pair must decide; exclusions: {exclusions:?}"
    );
    let findings: Vec<_> = report
        .findings
        .iter()
        .map(|finding| {
            (
                finding.model.seed,
                finding.model.index,
                String::from_utf8_lossy(&finding.model.source),
                &finding.left,
                &finding.right,
            )
        })
        .collect();
    assert_eq!(report.disagreements, 0, "generated findings: {findings:?}");
}
