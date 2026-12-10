// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same native Option variant can originate in a source literal or a
//! fresh indexed choice; only the actual clone branch supplies that authority.

use std::cell::{Cell, RefCell};
use std::sync::Arc;

use filament_eval::SessionLimits;
use filament_exact::{
    Cancel, Integer, IntegerDecimalBudget, Reservation, ReservationDenied, ScalarLimits, Value,
    ValueArc, ValueType,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;

use super::super::walk::{stop, DiagnosticValueAdmission, DiagnosticValueConstructor};
use super::super::{ModelKeyError, ModelKeyExpansionError, BROKEN, EXHAUSTED};
use super::{Domain, ReferenceOriginProjectionError};

const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
    work_units: 100_000,
    result_units: 100_000,
    projection_bytes: 0,
};
const SESSION: SessionLimits = SessionLimits {
    live_occurrences: 100_000,
    held: 0,
};

fn with_source_absent(use_value: impl FnOnce(&Value)) {
    let parser = fsl_cst::ParserContext::new();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function seed using v(): Option<Boolean> pure { absent }\n";
    let parsed = fsl_cst::parse(
        &parser,
        fsl_foundation::SourceIdentity::new("test", "chooser-absent"),
        "chooser-absent.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the native source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("native source forms");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "chooser-absent".to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
    .expect("native declarations")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .expect("the native absent function checks");
    let identity = graph
        .function_identity("seed")
        .expect("actual function identity");
    let function = graph
        .checked()
        .functions()
        .function_by_identity(&identity)
        .expect("actual checked function");
    let filament_checked::node::NodeKind::Literal(filament_checked::node::CheckedLiteral(value)) =
        function.body().kind()
    else {
        panic!("the authored absent is an original checked literal");
    };
    assert!(matches!(value, Value::Option(option) if option.payload().is_none()));
    use_value(&value);
}

struct Admission<'a> {
    owner: &'a DiagnosticBudget,
    source: &'a Value,
    borrowed: &'a Cell<bool>,
    denied: &'a RefCell<Option<BudgetStop>>,
}
impl Admission<'_> {
    fn finish(&self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        result.map_err(|cause| {
            if self.denied.borrow().is_none() {
                *self.denied.borrow_mut() = Some(cause);
            }
            ReservationDenied
        })
    }
}
impl Reservation for Admission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner
                .retain(u64::try_from(bytes).expect("fixture size")),
        )
    }
}
impl IntegerDecimalBudget for Admission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.finish(
            self.owner.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(Integer::from(units)),
            ),
        )
    }
}
impl fsl_semantics::model::footprint::FootprintBudget for Admission<'_> {
    fn admit_node_comparisons(
        &mut self,
        _: &filament_exact::NodeKey,
        _: &filament_exact::NodeKey,
        _: usize,
    ) -> Result<(), ReservationDenied> {
        panic!("the Boolean Option fixtures compare no metadata node")
    }
}
impl fsl_foundation::budget::DiagnosticPreparationBudget for Admission<'_> {
    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ReservationDenied> {
        unreachable!("the Boolean Option component owns no native enum-member index")
    }
    fn retain_value_input(&mut self, _: &Value) -> Result<(), ReservationDenied> {
        unreachable!("this component uses its explicit original shared-seed decision")
    }
    fn retain_reference_input(
        &mut self,
        _: &filament_exact::ObjectReference,
    ) -> Result<(), ReservationDenied> {
        unreachable!("the Boolean Option component copies no reference")
    }
    fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
        unreachable!("the Boolean Option component copies no descriptor")
    }
    fn retain_node_input(&mut self, _: &filament_exact::NodeKey) -> Result<(), ReservationDenied> {
        unreachable!("the Boolean Option component copies no node")
    }
    fn retain_effective_input(
        &mut self,
        _: &filament_exact::EffectiveId,
    ) -> Result<(), ReservationDenied> {
        unreachable!("the Boolean Option component copies no effective identity")
    }
    fn retain_unit_input(&mut self, _: &filament_exact::UnitId) -> Result<(), ReservationDenied> {
        unreachable!("the Boolean Option component copies no unit")
    }
    fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
        // Physical permission is the SAME original owner check, not a second
        // retained debit or a grant created by this component adapter.
        self.work(0)
    }
    fn construct_type_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<ValueType, ReservationDenied>,
    ) -> Result<ValueType, ReservationDenied> {
        unreachable!("the Boolean Option component invokes no fresh descriptor factory")
    }
    fn construct_node_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        ) -> Result<
            filament_exact::NodeKey,
            filament_exact::NodeKeyConstructionError<ReservationDenied>,
        >,
    ) -> Result<filament_exact::NodeKey, filament_exact::NodeKeyConstructionError<ReservationDenied>>
    {
        unreachable!("the Boolean Option component invokes no node factory")
    }
}
impl DiagnosticValueAdmission for Admission<'_> {
    fn preserve_environment_failure(
        &mut self,
        _: filament_semantic_value::declaration::EnvironmentFailure,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        panic!("this scalar fixture invokes no environment query")
    }

    fn retain_state_inputs(
        &mut self,
        original: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn retain_state_population_input(
        &mut self,
        original: &std::sync::Arc<fsl_semantics::model::state::StateObjects>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn retain_state_object_input(
        &mut self,
        original: &std::sync::Arc<fsl_semantics::model::state::StateObject>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn retain_state_object_key_input(
        &mut self,
        original: &std::sync::Arc<str>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn adopt_constructed_state(
        &mut self,
        original: &fsl_semantics::model::state::ModelState,
        constructed: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state/type constructor")
    }
    fn construct_type_arc(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<
            std::sync::Arc<filament_exact::ValueType>,
            crate::simulation::model::ModelKeyExpansionError,
        >,
    ) -> Result<
        std::sync::Arc<filament_exact::ValueType>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        panic!("this scalar fixture invokes no state/type constructor")
    }

    fn retain_state_origin_inputs(
        &mut self,
        indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        writes: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        panic!("this scalar fixture invokes no state-origin construction")
    }
    fn validate_origin_environment(
        &mut self,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    ) -> Result<(), filament_exact::ReservationDenied> {
        panic!("this scalar fixture invokes no state-origin construction")
    }
    fn construct_origin_delta(
        &mut self,
        original: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        rows: Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            fsl_semantics::model::object_environment::ReferenceOrigins,
        )>,
    ) -> Result<
        fsl_semantics::model::object_environment::ReferenceOriginIndices,
        filament_exact::ReservationDenied,
    > {
        panic!("this scalar fixture invokes no state-origin construction")
    }
    fn construct_state_origin_writes(
        &mut self,
        original: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
        build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<
            std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
            crate::simulation::model::ModelKeyExpansionError,
        >,
    ) -> Result<
        std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        panic!("this scalar fixture invokes no state-origin construction")
    }

    fn preserve_observation_failure(
        &mut self,
        _: fsl_semantics::model::observation::ObservationPreparationError,
    ) -> ModelKeyExpansionError {
        panic!("this copy fixture performs no observation preparation")
    }
    fn preserve_clock_identity_failure(
        &mut self,
        _: fsl_semantics::model::clock_reference::identity::IdentityError<
            core::convert::Infallible,
        >,
    ) -> ModelKeyExpansionError {
        panic!("Boolean Option fixture performs no Clock codec")
    }
    fn preserve_identity_copy_failure(
        &mut self,
        _: filament_exact::IdentityCopyError<core::convert::Infallible>,
    ) -> ModelKeyExpansionError {
        panic!("Boolean Option fixture performs no Clock native copy")
    }
    fn preserve_noncanonical_integer(
        &mut self,
        _: filament_exact::NonCanonicalInteger,
    ) -> ModelKeyExpansionError {
        panic!("Boolean fixture performs no native integer parse")
    }
    fn preserve_integer_decimal_failure(
        &mut self,
        _: filament_exact::IntegerDecimalError,
    ) -> ModelKeyExpansionError {
        panic!("Boolean fixture performs no native integer decimal rendering")
    }
    fn preserve_universe_identity_failure(
        &mut self,
        _: fsl_semantics::model::normalize::UniverseIdentityError,
    ) -> ModelKeyExpansionError {
        panic!("Boolean fixture performs no universe normalization")
    }
    fn preserve_empty_object_identity(
        &mut self,
        _: filament_exact::EmptyObjectIdentity,
    ) -> ModelKeyExpansionError {
        panic!("Boolean fixture constructs no object identity")
    }
    fn nodes_equal(
        &mut self,
        _: &filament_exact::NodeKey,
        _: &filament_exact::NodeKey,
    ) -> Result<bool, ModelKeyExpansionError> {
        panic!("Boolean Option fixture compares no identity nodes")
    }
    fn construct_node(
        &mut self,
        _: &mut super::super::walk::DiagnosticNodeBuild<'_>,
    ) -> Result<filament_exact::NodeKey, ModelKeyExpansionError> {
        panic!("the Boolean Option fixture constructs no identity node")
    }
    fn borrowed_value(&mut self, value: &Value) -> Result<(), ModelKeyExpansionError> {
        let (Value::Option(actual), Value::Option(source)) = (value, self.source) else {
            panic!("this fixture's shared seed is its original Option");
        };
        assert!(
            ValueArc::ptr_eq(actual, source),
            "the chooser passes original backing before copying it"
        );
        self.borrowed.set(true);
        // This external admission decision is made on the original backing,
        // before the native clone. Full backing-graph retention is tested by
        // the production retainer's own controls.
        self.reserve(256).map_err(|_| ModelKeyError::Denied.into())
    }
    fn borrowed_type(&mut self, _: &ValueType) -> Result<(), ModelKeyExpansionError> {
        panic!("Boolean has no borrowed type backing")
    }
    fn borrowed_node(&mut self, _: &filament_exact::NodeKey) -> Result<(), ModelKeyExpansionError> {
        panic!("this fixture contains no identity handle")
    }
}

fn choose(
    source: &Value,
    domain: &Domain,
    retained: u64,
    use_result: impl FnOnce(
        Result<Option<Value>, crate::simulation::ExpansionStop>,
        bool,
        Option<BudgetStop>,
    ),
) {
    let cancel = Cancel::new();
    let owner = DiagnosticBudget::new(retained, LIMITS, &cancel);
    let borrowed = Cell::new(false);
    let denied = RefCell::new(None);
    let failure = RefCell::new(None);
    let construct: &DiagnosticValueConstructor<'_> = &|build| {
        let mut admission = Admission {
            owner: &owner,
            source,
            borrowed: &borrowed,
            denied: &denied,
        };
        match owner.with_invocation_meter(|meter| build(meter, SESSION, &mut admission)) {
            Ok(value) => Ok(value),
            Err(error) => {
                *failure.borrow_mut() = Some(error);
                Err(stop(EXHAUSTED))
            }
        }
    };
    let fund = |bytes, units| {
        let mut admission = Admission {
            owner: &owner,
            source,
            borrowed: &borrowed,
            denied: &denied,
        };
        admission
            .work(units)
            .and_then(|()| admission.reserve(bytes))
            .map_err(|_| ReferenceOriginProjectionError::Denied)
    };
    let result = domain
        .nth_with_origins(
            0,
            &fund,
            construct,
            &|_| panic!("no scalar evaluator is invoked"),
            &|_| stop(BROKEN),
        )
        .map(|value| {
            value.map(|(value, origins)| {
                assert!(origins.is_empty());
                value
            })
        });
    if result.is_err() {
        assert!(matches!(
            *failure.borrow(),
            Some(ModelKeyExpansionError::Key(ModelKeyError::Denied))
        ));
    }
    use_result(result, borrowed.get(), denied.into_inner());
}

#[trace("FR-226-AC-13")]
#[test]
fn source_absent_support_retains_its_original_shared_backing() {
    with_source_absent(|source| {
        let domain = Domain::Listed(vec![source.clone()]);
        choose(source, &domain, 100_000, |result, borrowed, denied| {
            let Value::Option(chosen) = result
                .expect("native source choice completes")
                .expect("one support value")
            else {
                panic!("Option choice");
            };
            let Value::Option(original) = source else {
                panic!("source Option");
            };
            assert!(
                ValueArc::ptr_eq(&chosen, original),
                "native Listed preserves its original source literal backing"
            );
            assert!(borrowed, "the actual borrowed clone edge was admitted");
            assert!(chosen.payload().is_none());
            assert!(denied.is_none());
        });
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn fresh_absent_choice_is_not_misclassified_as_a_borrowed_source_seed() {
    with_source_absent(|source| {
        let domain = Domain::Option {
            payload_type: Arc::new(ValueType::Boolean),
            inner: Box::new(Domain::Boolean),
        };
        choose(source, &domain, 100_000, |result, borrowed, denied| {
            let Value::Option(chosen) = result
                .expect("fresh native choice completes")
                .expect("absent value")
            else {
                panic!("Option choice");
            };
            let Value::Option(original) = source else {
                panic!("source Option");
            };
            assert!(
                !ValueArc::ptr_eq(&chosen, original),
                "same Value variant has genuinely new native backing"
            );
            assert!(
                !borrowed,
                "a fresh constructor has no borrowed seed clone edge"
            );
            assert!(chosen.payload().is_none());
            assert!(denied.is_none());
        });
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn denied_source_backing_admission_stops_before_the_native_clone_is_returned() {
    with_source_absent(|source| {
        let domain = Domain::Listed(vec![source.clone()]);
        choose(source, &domain, 0, |result, borrowed, denied| {
            assert!(
                result.is_err(),
                "an unfunded borrowed seed produces no chosen value"
            );
            assert!(
                borrowed,
                "the original seed was submitted before the denied copy"
            );
            assert!(
                matches!(denied, Some(BudgetStop::Limit(limit)) if limit.setting() == fsl_foundation::setting::Setting::AnalysisRetainedBytes && limit.configured_bound() == 0)
            );
        });
    });
}
