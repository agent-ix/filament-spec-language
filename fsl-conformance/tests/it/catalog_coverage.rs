// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source producers of published checked-operation identities and node forms.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use filament_contract_model::{
    read_checked_package, CheckedPackageDispatchResult, CheckedPackageReadLimits, CheckedPackageV2,
    ClockConfiguration, ClockExactNumber,
};
use filament_exact::{Integer, Rational, Stop};
use filament_verification_contracts::operation_catalog::CHECKED_OPERATION_CATALOG_V1;
use fsl_analyze::monitor_root::{emit_plan_root, PlanRootRefusal, PlanRootRequest};
use fsl_foundation::diagnostic::{StageFailure, Stopped};
use fsl_foundation::{Setting, SourceIdentity};
use fsl_package::{EmitLimits, EmitRefusal, ImportViewRefusal, SourceWitnessSupplier, V2ReadLimits};
use fsl_replay::spine::{
    self, CompileRefusal, DependencyInput, FrontEndFailure, ParseRequest, ProfileCatalogInput,
    RequestClocks, SpineLimits, SuppliedLibrary,
};
use fsl_replay::{MonitorTarget, ReplayRefusal, TimingObligationSettings};
use fsl_replay_base::test_support::FixtureContext;
use fsl_semantics::library::bundle::{
    Definition, DefinitionCatalog, DefinitionRole, ReaderAuthority, ResolvedPackageLimits,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::DomainPackageRecord;
use fsl_semantics::model::intake::{
    admit, read_records, ModelPackageInput, ReadFailure, UnitIntakeCause,
};
use ix_trace_rs::{implements, trace};
use serde_json::Value;

use fsl_qualification::test_support::fspec_standard::is_ticket_key;

mod model;
mod projection;

struct Case {
    name: &'static str,
    source: &'static str,
    /// The domain packages the source selects, each supplied under the identity
    /// it declares in place of any pooled document.
    documents: &'static [&'static [u8]],
    supplies: Supplies,
    operations: &'static [&'static str],
    forms: &'static [(&'static str, &'static str)],
}

/// A clock configuration a request supplies.
#[derive(Clone, Copy)]
enum Clock {
    /// An event-position clock, by its sequence authority.
    EventPosition(&'static str),
    /// A timestamped-event clock, by its timestamp unit.
    TimestampedEvent(&'static str),
    /// A fixed-sample clock: its integer epoch and period, in `unit`.
    FixedSample {
        epoch: &'static str,
        period: &'static str,
        unit: &'static str,
    },
}

/// The authored clause and target premise of a public plan-root request.
#[derive(Clone, Copy)]
struct MonitorPlanSupply {
    clause: &'static str,
    target: fn() -> MonitorTarget,
}

/// What a case's or probe's request supplies beyond its source and domain
/// packages.
#[derive(Clone, Copy)]
struct Supplies {
    /// The clock configurations, each under its clock name.
    clocks: &'static [(&'static str, Clock)],
    /// Dependency libraries: the identity the source imports and its source.
    libraries: &'static [(&'static str, &'static str)],
    /// Extension definitions: the identity the source selects and its document.
    extensions: &'static [(&'static str, &'static [u8])],
    /// A public monitor-plan handoff: the authored clause and target premise.
    monitor_plan: Option<MonitorPlanSupply>,
}

impl Supplies {
    const NOTHING: Self = Self {
        clocks: &[],
        libraries: &[],
        extensions: &[],
        monitor_plan: None,
    };
}

macro_rules! operators {
    ($name:literal, $family:literal, [$($operation:literal),+ $(,)?]) => {
        Case {
            name: $name,
            source: include_str!(concat!("../../cases/type-operators/", $name, "-accepted.native")),
            documents: &[],
            supplies: Supplies::NOTHING,
            operations: &[$(concat!("filament.op.", $family, ".", $operation)),+],
            forms: &[],
        }
    };
}

macro_rules! sourced {
    ($name:literal, $operations:expr, $forms:expr) => {
        Case {
            name: $name,
            source: include_str!(concat!("../../cases/catalog-source/", $name, ".native")),
            documents: &[],
            supplies: Supplies::NOTHING,
            operations: $operations,
            forms: $forms,
        }
    };
}

/// A catalog source that names the domain package it selects, one the pool does
/// not supply: it sits outside the pooled directories, or another checked-in
/// document declares its identity too.
macro_rules! selecting {
    ($name:literal, $document:literal, $operations:expr, $forms:expr) => {
        Case {
            name: $name,
            source: include_str!(concat!("../../cases/catalog-source/", $name, ".native")),
            documents: &[include_bytes!(concat!("../../../", $document))],
            supplies: Supplies::NOTHING,
            operations: $operations,
            forms: $forms,
        }
    };
}

/// A catalog source whose request supplies clocks, libraries or extension
/// definitions.
macro_rules! supplied {
    ($name:literal, $supplies:expr, $operations:expr, $forms:expr) => {
        Case {
            name: $name,
            source: include_str!(concat!("../../cases/catalog-source/", $name, ".native")),
            documents: &[],
            supplies: $supplies,
            operations: $operations,
            forms: $forms,
        }
    };
}

macro_rules! original {
    ($name:literal, $path:literal, $operations:expr, $forms:expr) => {
        Case {
            name: $name,
            source: include_str!(concat!("../../../", $path)),
            documents: &[],
            supplies: Supplies::NOTHING,
            operations: $operations,
            forms: $forms,
        }
    };
}

macro_rules! source_cases {
    ($($(#[$attribute:meta])* $test:ident $( [$criterion:literal] )? => $case:expr),+ $(,)?) => {
        const CASES: &[Case] = &[$($case),+];
        $(
            #[test]
            $(#[$attribute])*
            #[trace("FR-350", "FSpec-FR-322" $(, $criterion)?)]
            fn $test() {
                let case = $case;
                let package = compile_and_read(&case);
                assert_producers(&case, &catalog_identities(), &package);
            }
        )+
    };
}

source_cases! {
    boolean_connectives => operators!("boolean-connectives", "boolean", ["not", "and", "or", "implies"]),
    boolean_equality => operators!("boolean-equality", "boolean", ["eq", "ne"]),
    integer_arithmetic => operators!("integer-arithmetic", "integer", ["add", "sub", "mul"]),
    integer_negation => operators!("integer-negation", "integer", ["negate"]),
    integer_equality => operators!("integer-equality", "integer", ["eq", "ne"]),
    integer_ordering => operators!("integer-ordering", "integer", ["lt", "ge"]),
    integer_division => operators!("integer-division", "integer", ["div", "rem"]),
    integer_modulo => operators!("integer-modulo", "integer", ["mod"]),
    rational_arithmetic => operators!("rational-arithmetic", "rational", ["add", "sub", "mul"]),
    rational_negation => operators!("rational-negation", "rational", ["negate"]),
    rational_equality => operators!("rational-equality", "rational", ["eq", "ne"]),
    rational_ordering => operators!("rational-ordering", "rational", ["lt", "ge"]),
    rational_division => operators!("rational-division", "rational", ["div"]),
    decimal_arithmetic => operators!("decimal-arithmetic", "decimal", ["add", "sub", "mul"]),
    decimal_negation => operators!("decimal-negation", "decimal", ["negate"]),
    decimal_equality => operators!("decimal-equality", "decimal", ["eq"]),
    decimal_ordering => operators!("decimal-ordering", "decimal", ["lt", "ge"]),
    decimal_division => operators!("decimal-division", "decimal", ["div"]),
    text_equality => operators!("text-equality", "text", ["eq"]),
    text_ordering => operators!("text-ordering", "text", ["lt"]),
    text_size => operators!("text-size", "text", ["size"]),
    collection_size => operators!("collection-size", "collection", ["size"]),
    collection_contains => operators!("collection-contains", "collection", ["contains"]),
    index_accepted["FR-680-AC-1"] => original!("index-accepted", "fsl-conformance/cases/index-accepted.native", &["filament.op.collection.index"], &[]),
    quantity_arithmetic => operators!("quantity-arithmetic", "quantity", ["add", "sub", "mul"]),
    quantity_negation => operators!("quantity-negation", "quantity", ["negate"]),
    quantity_division => operators!("quantity-division", "quantity", ["div"]),
    quantity_scaling => operators!("quantity-scaling", "quantity", ["scale"]),
    quantity_power => operators!("quantity-power", "quantity", ["pow"]),
    quantity_equality => operators!("quantity-equality", "quantity", ["eq"]),
    quantity_ordering => operators!("quantity-ordering", "quantity", ["lt"]),
    enum_equality => operators!("enum-equality", "enum", ["eq"]),
    enum_ordering => operators!("enum-ordering", "enum", ["lt"]),
    integer_record_equality => sourced!("integer-record-equality", &["filament.op.structural.eq"], &[]),
    integer_tuple_equality => sourced!("integer-tuple-equality", &["filament.op.structural.eq"], &[]),
    integer_union_equality => sourced!("integer-union-equality", &["filament.op.structural.eq"], &[]),
    option_presence => Case {
        name: "option-presence",
        source: include_str!("../../cases/type-operators/option-presence-accepted.native"),
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &[
            "filament.op.option.present",
            "filament.op.option.value",
            "filament.op.control.if",
        ],
        forms: &[("composite_type", "option"), ("expression", "conditional"), ("expression", "presence_read"), ("expression", "value_read")],
    },
    tuple_position => Case {
        name: "tuple-position",
        source: include_str!("../../cases/tuple-position-accepted.native"),
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &["filament.op.tuple.project"],
        forms: &[("composite_type", "tuple"), ("expression", "query")],
    },
    float_arithmetic => Case {
        name: "float-arithmetic",
        source: include_str!("../../cases/type-operators/float-arithmetic-accepted.native"),
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &["filament.op.ieee.float32.add", "filament.op.ieee.float32.sub", "filament.op.ieee.float32.mul", "filament.op.ieee.float64.add", "filament.op.ieee.float64.sub", "filament.op.ieee.float64.mul"],
        forms: &[],
    },
    float_negation => Case {
        name: "float-negation",
        source: include_str!("../../cases/type-operators/float-negation-accepted.native"),
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &["filament.op.ieee.float32.negate", "filament.op.ieee.float64.negate"],
        forms: &[],
    },
    float_division => Case {
        name: "float-division",
        source: include_str!("../../cases/type-operators/float-division-accepted.native"),
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &["filament.op.ieee.float32.div", "filament.op.ieee.float64.div"],
        forms: &[],
    },
    structural_calls => Case {
        name: "structural-calls",
        source: include_str!("../../cases/catalog-source-structural.native"),
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &["filament.op.record.project", "filament.op.function.call", "filament.op.control.let", "filament.op.integer.add"],
        forms: &[("composite_type", "record"), ("expression", "call"), ("expression", "let")],
    },
    text_comparison => sourced!("text-comparison", &["filament.op.text.ne", "filament.op.text.le", "filament.op.text.gt", "filament.op.text.ge"], &[]),
    decimal_comparison => sourced!("decimal-comparison", &["filament.op.decimal.ne", "filament.op.decimal.le", "filament.op.decimal.gt"], &[]),
    enum_comparison => sourced!("enum-comparison", &["filament.op.enum.ne", "filament.op.enum.le", "filament.op.enum.gt", "filament.op.enum.ge"], &[]),
    quantity_comparison => sourced!("quantity-comparison", &["filament.op.quantity.ne", "filament.op.quantity.le", "filament.op.quantity.gt", "filament.op.quantity.ge"], &[]),
    native_inequality => sourced!("native-inequality", &["filament.op.uuid.ne", "filament.op.timestamp.ne"], &[]),
    string_inequality => sourced!("string-inequality", &["filament.op.string.ne"], &[]),
    bytes_inequality => sourced!("bytes-inequality", &["filament.op.bytes.ne"], &[]),
    bytes_length_concat => sourced!("bytes-length-concat", &["filament.op.bytes.length", "filament.op.bytes.concat"], &[]),
    json_object_inequality => sourced!("json-object-inequality", &["filament.op.json_object.ne"], &[]),
    float_sqrt => sourced!("float-sqrt", &["filament.op.ieee.float64.sqrt", "filament.op.ieee.float32.sqrt"], &[]),
    float_fma => sourced!("float-fma", &["filament.op.ieee.float64.fma", "filament.op.ieee.float32.fma"], &[]),
    float_bit_identical => sourced!("float-bit-identical", &["filament.op.ieee.bit_identical"], &[]),
    float_conversion => sourced!("float-conversion", &["filament.op.ieee.to_float32", "filament.op.ieee.to_float64", "filament.op.ieee.from_exact"], &[]),
    ordered_set_drop_first => sourced!("ordered-set-drop-first", &["filament.op.collection.ordered_set.drop_first"], &[]),
    collection_map_flatten => sourced!("collection-map-flatten", &["filament.op.collection.map", "filament.op.collection.flatten"], &[]),
    float_sum => sourced!("float-sum", &["filament.op.collection.sum.float64", "filament.op.collection.sum.float32"], &[]),
    quantity_sum => sourced!("quantity-sum", &["filament.op.collection.sum.quantity"], &[]),
    union_case => sourced!("union-case", &["filament.op.control.case"], &[("composite_type", "union"), ("expression", "case")]),
    decimal_scale_reduction => sourced!("decimal-scale-reduction", &["filament.op.numeric.convert_rounding"], &[]),
    text_conversion => sourced!("text-conversion", &["filament.op.text.to_integer", "filament.op.text.to_decimal", "filament.op.text.to_rational", "filament.op.text.to_float64", "filament.op.text.to_float32"], &[]),
    string_conversion => sourced!("string-conversion", &["filament.op.string.to_integer", "filament.op.string.to_decimal", "filament.op.string.to_rational", "filament.op.string.to_float64", "filament.op.string.to_float32"], &[]),
    quantity_conversion => sourced!("quantity-conversion", &["filament.op.quantity.convert", "filament.op.text.to_quantity", "filament.op.string.to_quantity"], &[]),
    quantity_scale_division => sourced!("quantity-scale-division", &["filament.op.quantity.scale_div"], &[]),
    copied_braking => original!("braking", "examples/hybrid-braking/braking.native", &["filament.op.rational.gt", "filament.op.rational.le", "filament.op.temporal.always", "filament.op.temporal.clause", "filament.op.temporal.holds"], &[("hybrid", "hybrid_mode"), ("hybrid", "hybrid_model"), ("hybrid", "hybrid_transition"), ("temporal", "formula"), ("temporal", "temporal_clause")]),
    copied_attempt_result => original!("attempt-result", "tests/corpus/protocol/original/attempt-result.native", &["filament.op.protocol.control"], &[("protocol", "control"), ("protocol", "obligation"), ("protocol", "protocol_clause"), ("protocol", "role"), ("state", "frame"), ("state", "operation_anchor")]),
    copied_r_exists_empty => original!("r-exists-empty", "tests/corpus/collections/r-exists-empty.native", &["filament.op.collection.exists", "filament.op.collection.sequence", "filament.op.integer.gt"], &[("expression", "quantify")]),
    copied_native_equality => original!("native-equality", "fsl-conformance/cases/type-operators/native-equality-accepted.native", &["filament.op.bytes.eq", "filament.op.json_object.eq", "filament.op.timestamp.eq", "filament.op.uuid.eq"], &[]),
    copied_source_object_workload => original!("source-object-workload", "tests/corpus/probability/staged/source-object-workload.native", &[], &[("probabilistic", "random_parameter"), ("probabilistic", "reward"), ("probabilistic", "workload")]),
    copied_operators => original!("operators", "tests/corpus/temporal/operators.native", &["filament.op.temporal.eventually", "filament.op.temporal.not", "filament.op.temporal.until"], &[]),
    copied_quant_range_fact => original!("quant-range-fact", "tests/corpus/collections/quant-range-fact.native", &["filament.op.collection.forall", "filament.op.integer.le"], &[]),
    copied_r_bag_eq => original!("r-bag-eq", "tests/corpus/collections/r-bag-eq.native", &["filament.op.collection.bag", "filament.op.structural.ne"], &[]),
    copied_float_ordering => original!("float-ordering", "fsl-conformance/cases/type-operators/float-ordering-accepted.native", &["filament.op.ieee.numeric_equal", "filament.op.ieee.total_order"], &[]),
    copied_exchange => original!("exchange", "tests/corpus/protocol/exchange.native", &[], &[("protocol", "channel"), ("protocol", "queue")]),
    copied_some => original!("some", "fsl-conformance/cases/some-accepted.native", &[], &[("value", "option_value")]),
    copied_coll_set_ok => original!("coll-set-ok", "tests/corpus/collections/coll-set-ok.native", &["filament.op.collection.set"], &[]),
    copied_coll_oset_ok => original!("coll-oset-ok", "tests/corpus/collections/coll-oset-ok.native", &["filament.op.collection.ordered_set"], &[]),
    copied_coll_removeone => original!("coll-removeone", "tests/corpus/collections/coll-removeone.native", &["filament.op.collection.remove_one"], &[]),
    copied_fn_recursion_ok => original!("fn-recursion-ok", "tests/corpus/collections/fn-recursion-ok.native", &[], &[("function", "recursive_function")]),
    copied_coll_dropfirst => original!("coll-dropfirst", "tests/corpus/collections/coll-dropfirst.native", &["filament.op.collection.sequence.drop_first"], &[]),
    copied_tup_ok => original!("tup-ok", "tests/corpus/values/tup-ok.native", &[], &[("value", "tuple_value")]),
    copied_coll_filter_ok => original!("coll-filter-ok", "tests/corpus/collections/coll-filter-ok.native", &["filament.op.collection.filter"], &[]),
    copied_rec_ok => original!("rec-ok", "tests/corpus/values/rec-ok.native", &[], &[("value", "record_value")]),
    copied_conv_coll_ok => original!("conv-coll-ok", "tests/corpus/collections/conv-coll-ok.native", &["filament.op.collection.convert"], &[]),
    copied_fn_predicate_ok => original!("fn-predicate-ok", "tests/corpus/collections/fn-predicate-ok.native", &[], &[("function", "predicate")]),
    copied_agg_sum_named => original!("agg-sum-named", "tests/corpus/collections/agg-sum-named.native", &["filament.op.collection.sum.integer"], &[]),
    copied_union_recursive_seq => original!("union-recursive-seq", "tests/corpus/collections/union-recursive-seq.native", &[], &[("value", "union_value")]),
    copied_agg_count_ok => original!("agg-count-ok", "tests/corpus/collections/agg-count-ok.native", &["filament.op.collection.count"], &[]),
    copied_coll_reduce_named => original!("coll-reduce-named", "tests/corpus/collections/coll-reduce-named.native", &["filament.op.collection.reduce"], &[]),
    copied_coll_fold_ok => original!("coll-fold-ok", "tests/corpus/collections/coll-fold-ok.native", &["filament.op.collection.fold"], &[]),
    copied_to_rational => original!("to_rational", "fsl-replay/tests/fixtures/ieee_float/to_rational.native", &["filament.op.ieee.to_rational"], &[]),
    copied_coll_flatmap_typed => original!("coll-flatmap-typed", "tests/corpus/collections/coll-flatmap-typed.native", &["filament.op.collection.flat_map"], &[]),
    object_contract => sourced!("object-contract", &["filament.op.state.clause", "filament.op.state.pre", "filament.op.model.deref"], &[("state", "state_clause"), ("expression", "pre_read"), ("expression", "deref")]),
    temporal_operators => sourced!("temporal-operators", &["filament.op.temporal.and", "filament.op.temporal.or", "filament.op.temporal.historically", "filament.op.temporal.implies", "filament.op.temporal.once", "filament.op.temporal.release", "filament.op.temporal.since", "filament.op.temporal.triggered", "filament.op.temporal.true", "filament.op.temporal.false"], &[]),
    population_only => sourced!("population-only", &["filament.op.collection.only"], &[]),
    population_clause_forms["FR-391-AC-10"] => sourced!("population-clause-forms", &["filament.op.model.all_instances", "filament.op.collection.count", "filament.op.collection.exists", "filament.op.collection.forall", "filament.op.collection.sum.integer", "filament.op.collection.only", "filament.op.collection.seq"], &[("relation", "population")]),
    domain_population_function => original!("population-function-explicit", "tests/corpus/collections/contexts/population-function-explicit.native", &["filament.op.model.all_instances"], &[("bounded_domain", "model_population"), ("correspondence", "model_correspondence")]),
    domain_population_relation => original!("population-count-clause-false", "tests/corpus/collections/contexts/population-count-clause-false.native", &[], &[("relation", "population")]),
    domain_hyperproperty => original!("hyper-single-impossible", "tests/corpus/refinement/hyper-single-impossible.native", &[], &[("claim", "hyperproperty")]),
    domain_probabilistic_claim => original!("link-unit", "fsl-conformance/cases/link-unit.native", &[], &[("claim", "probabilistic_claim"), ("temporal", "terminal")]),
    domain_schedulability => original!("counter-step-ctl", "fsl-conformance/cases/counter-step-ctl.native", &[], &[("claim", "schedulability")]),
    domain_step_relation => original!("relation-pre-and-post", "tests/corpus/refinement/remaining/relation-pre-and-post.native", &[], &[("claim", "step_relation")]),
    domain_reachability => original!("reaches-clause-self", "tests/corpus/collections/contexts/reaches-clause-self.native", &["filament.op.model.reaches_field"], &[("expression", "reachability")]),
    domain_reference_equality => original!("fs-distinct", "tests/corpus/operations/fs-distinct.native", &["filament.op.reference.eq"], &[]),
    domain_state_transition => original!("switch-adjust", "examples/switch-transition/adjust.native", &["filament.op.state.transition"], &[("state", "transition")]),
    domain_fairness => original!("counter-monitor", "fsl-conformance/cases/counter-monitor.native", &["filament.op.temporal.fair"], &[("temporal", "fairness")]),
    domain_model_root => Case {
        name: "catalog-domain-model-root",
        source: include_str!("../../cases/catalog-source/domain-model-root.native"),
        documents: &[include_bytes!("../fixtures/domain-model-root.semantic-ir.json")],
        supplies: Supplies::NOTHING,
        operations: &[],
        forms: &[("model", "model_root"), ("model", "record_value_type")],
    },
    domain_induction ["FSpec-FR-322-AC-667"] => sourced!("induction", &[], &[("relation", "induction")]),
    domain_refinement => original!("refinement-constant-map", "tests/corpus/refinement/refinement-constant-map.native", &[], &[("relation", "refinement")]),
    source_object => sourced!("source-object", &[], &[("model", "object_type"), ("composite_type", "reference")]),
    state_graph_claims => sourced!("state-graph-claims", &[], &[("claim", "state_graph")]),
    domain_relationship => selecting!("domain-relationship", "tests/fixtures/spine-model-relationship.semantic-ir.json", &[], &[("relation", "relationship")]),
    domain_protocol_reference => selecting!("protocol-reference", "tests/fixtures/spine-model.semantic-ir.json", &[], &[("protocol", "protocol_reference")]),
    domain_systems_interface => sourced!("domain-systems-interface", &[], &[("model", "systems_interface")]),
    #[trace("FR-350-AC-24", "FSpec-FR-465-AC-1")]
    persistence_role => selecting!("persistence-role", "fsl-conformance/cases/catalog-source/persistence-domain.native", &[], &[("model", "persistence_interface"), ("protocol", "role")]),
    domain_lifecycle => sourced!("domain-lifecycle", &[], &[("model", "process"), ("model", "state_machine"), ("model", "variant_type")]),
    timed_urgency => sourced!("timed-urgency", &["filament.op.model.lookup"], &[("timed_model", "timed_model"), ("timed_model", "time_source"), ("timed_model", "clock_place"), ("timed_model", "urgency")]),
    timed_clauses => sourced!("timed-clauses", &[], &[("timed_model", "clock_constraint"), ("timed_model", "clock_guard"), ("timed_model", "clock_reset"), ("timed_model", "time_invariant"), ("expression", "reference")]),
    clock_predicate ["FR-350-AC-24"] => selecting!("clock-predicate", "fsl-conformance/cases/catalog-source/timed.semantic-ir.json", &[], &[("expression", "clock_predicate")]),
    clock_reference => sourced!("clock-reference", &["filament.op.clock_reference.ref", "filament.op.clock_reference.eq", "filament.op.clock_reference.ne"], &[("scalar_type", "clock_reference"), ("expression", "place_reference")]),
    reference_literal_inequality => selecting!("reference-literal-inequality", "tests/corpus/models/shop.semantic-ir.json", &["filament.op.reference.ne"], &[]),
    #[trace("FR-350-AC-24", "FR-093-AC-79")]
    reference_upcast => selecting!("reference-upcast", "fsl-conformance/cases/catalog-source/reference-upcast-domain.native", &["filament.op.reference.upcast"], &[]),
    delay_distribution => sourced!("delay-distribution", &[], &[("probabilistic", "delay_distribution")]),
    refinement_rows => sourced!("refinement-rows", &["filament.op.collection.seq", "filament.op.refinement.history"], &[]),
    relationship_navigation => sourced!("relationship-navigation", &["filament.op.model.navigate", "filament.op.model.reaches"], &[]),
    presence_slots => sourced!("presence-slots", &["filament.op.option.slots"], &[]),
    sum_families => sourced!("sum-families", &["filament.op.collection.sum.decimal", "filament.op.collection.sum.rational"], &[]),
    carried_quantity_sum => sourced!("carried-quantity-sum", &["filament.op.collection.sum.carried_quantity"], &[("scalar_type", "carried_quantity")]),
    rational_narrow => sourced!("rational-narrow", &["filament.op.rational.narrow"], &[]),
    source_dispatch => sourced!("source-dispatch", &["filament.op.model.dispatch_call"], &[]),
    #[trace("FR-350-AC-24", "FSpec-FR-322-AC-659")]
    map_value => sourced!(
        "map-value",
        &[],
        &[("composite_type", "map"), ("value", "map_value")]
    ),
    string_keyed_map => sourced!("string-keyed-map", &[], &[("composite_type", "map")]),
    synthesis_request => sourced!("synthesis-request", &[], &[("claim", "synthesis_request")]),
    dimension_equivalence => sourced!("dimension-equivalence", &[], &[("scalar_type", "dimension_equivalence")]),
    #[trace("FR-350-AC-24", "FR-092-AC-30")]
    bounded_quantity => sourced!("bounded-quantity", &[], &[("scalar_type", "bounded_quantity")]),
    tuple_value_type => sourced!("tuple-value-type", &[], &[("model", "tuple_value_type")]),
    event_type => sourced!("event-type", &[], &[("model", "event_type")]),
    implementation_guarantee => sourced!("implementation-guarantee", &[], &[("correspondence", "abstraction_relation"), ("correspondence", "implementation_guarantee")]),
    component_composition => supplied!(
        "component-composition",
        Supplies {
            libraries: &[
                ("catalog/producer", include_str!("../../cases/catalog-source/composition-producer.native")),
                ("catalog/consumer", include_str!("../../cases/catalog-source/composition-consumer.native")),
            ],
            ..Supplies::NOTHING
        },
        &[],
        &[("correspondence", "component_composition")]
    ),
    extension_form => supplied!(
        "extension-form",
        Supplies {
            extensions: &[("retention", include_bytes!("../../cases/catalog-source/retention.extension.json"))],
            ..Supplies::NOTHING
        },
        &[],
        &[("extension", "extension_form")]
    ),
    finite_hyper => supplied!(
        "finite-hyper",
        Supplies {
            clocks: &[("t", Clock::EventPosition("test-hyper-events"))],
            ..Supplies::NOTHING
        },
        &[],
        &[("bounded_domain", "finite_trace_population")]
    ),
    step_read ["FSpec-FR-322-AC-480"] => supplied!(
        "step-read",
        Supplies::NOTHING,
        &[],
        &[("protocol", "step_read"), ("protocol", "step_identity_type")]
    ),
    #[trace("FSpec-FR-322-AC-481", "FSpec-FR-322-AC-482")]
    step_identity => supplied!(
        "step-identity",
        Supplies::NOTHING,
        &[
            "filament.op.step_identity.eq",
            "filament.op.step_identity.ne",
            "filament.op.step_identity.project",
        ],
        &[]
    ),
    compensation => supplied!(
        "compensation",
        Supplies {
            clocks: &[("c", Clock::EventPosition("compensation-events"))],
            ..Supplies::NOTHING
        },
        &[],
        &[("protocol", "compensation")]
    ),
    temporal_aggregate => supplied!(
        "temporal-aggregate",
        Supplies {
            clocks: &[("events", Clock::EventPosition("events"))],
            ..Supplies::NOTHING
        },
        &["filament.op.temporal.aggregate"],
        &[]
    ),
    #[trace("FR-350-AC-24", "FR-251-AC-9")]
    monitor_plan => Case {
        name: "monitor-plan",
        source: include_str!("../../cases/catalog-source/monitor-plan.native"),
        documents: &[include_bytes!("../../cases/catalog-source/monitor-plan-domain.native")],
        supplies: Supplies {
            monitor_plan: Some(MonitorPlanSupply {
                clause: "C",
                target: monitor_plan_target,
            }),
            ..Supplies::NOTHING
        },
        operations: &[],
        forms: &[("temporal", "monitor_plan")],
    },
}

fn monitor_plan_target() -> MonitorTarget {
    let fixture = FixtureContext::new();
    let rational = |numerator: u64, denominator: u64| {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the monitor target rational fits fixture bounds")
    };
    MonitorTarget {
        counter: "counter".to_owned(),
        unit: "us".to_owned(),
        width_bits: 12,
        uncertainty: rational(0, 1),
        max_event_rate: Some(rational(1, 500)),
        max_reading_gap: 3600,
        max_activations: 8,
    }
}

fn catalog_identities() -> BTreeSet<String> {
    catalog_operations().into_keys().collect()
}

fn catalog_operations() -> BTreeMap<String, filament_contract_model::ApplicationOperator> {
    let catalog: Value = serde_json::from_str(CHECKED_OPERATION_CATALOG_V1)
        .expect("the dependency publishes a JSON operation catalog");
    let rows = catalog["operations"]
        .as_array()
        .expect("catalog operation rows");
    assert!(!rows.is_empty(), "the published catalog is nonempty");
    rows.iter()
        .map(|row| {
            let identity = row["identity"]
                .as_str()
                .expect("operation identity")
                .to_owned();
            let operator = filament_contract_model::ApplicationOperator::from_wire(
                row["operator"].as_str().expect("application operator"),
            )
            .expect("reader supports the catalog operator class");
            (identity, operator)
        })
        .collect()
}

/// A compilation or admission failure and the stage that produced it.
#[derive(Debug)]
struct Refusal {
    stage: &'static str,
    detail: String,
    stop: Option<BoundedFailure>,
}

#[derive(Debug)]
enum BoundedFailure {
    Kernel(Stop),
    Reader(Stopped),
}

impl std::fmt::Display for BoundedFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Kernel(stop) => write!(formatter, "{stop:?}"),
            Self::Reader(stop) => write!(formatter, "{stop:?}"),
        }
    }
}

impl Refusal {
    fn new(stage: &'static str, detail: impl std::fmt::Debug) -> Self {
        Self {
            stage,
            detail: format!("{detail:?}"),
            stop: None,
        }
    }

    fn with_stop(mut self, stop: Option<BoundedFailure>) -> Self {
        self.stop = stop;
        self
    }

    fn front_end(stage: &'static str, failure: FrontEndFailure) -> Self {
        let stop = match &failure {
            StageFailure::Cancelled(cause) => Some(Stop::Cancelled { cause: *cause }),
            StageFailure::Refused(refusal) => compile_stop(refusal),
            StageFailure::RefusedWithPayload(refusal, _) => compile_stop(refusal),
            _ => None,
        };
        Self::new(stage, failure).with_stop(stop.map(BoundedFailure::Kernel))
    }

    fn emit(failure: EmitRefusal) -> Self {
        let stop = emit_stop(&failure).map(BoundedFailure::Kernel);
        Self::new("admit", failure).with_stop(stop)
    }

    fn import(failure: ImportViewRefusal) -> Self {
        let stop = match &failure {
            ImportViewRefusal::RootEmission { refusal }
            | ImportViewRefusal::Emission {
                refusal: Some(refusal),
                ..
            } => emit_stop(refusal).map(BoundedFailure::Kernel),
            ImportViewRefusal::Read { refusal, .. } => match refusal.as_ref() {
                StageFailure::Cancelled(cause) => {
                    Some(BoundedFailure::Kernel(Stop::Cancelled { cause: *cause }))
                }
                StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _)
                    if limit.setting() == Setting::I2ReadStorageBytes =>
                {
                    Some(BoundedFailure::Reader(Stopped::Limit(limit.clone())))
                }
                StageFailure::Fault(fault)
                    if fault.invariant() == "the-bounded-strict-read-stopped" =>
                {
                    Some(BoundedFailure::Reader(Stopped::Fault(fault.clone())))
                }
                _ => None,
            },
            _ => None,
        };
        Self::new("admit", failure).with_stop(stop)
    }
}

fn compile_stop(mut refusal: &CompileRefusal) -> Option<Stop> {
    while let CompileRefusal::Dependency {
        refusal: nested, ..
    } = refusal
    {
        refusal = nested.as_ref();
    }
    match refusal {
        CompileRefusal::Intake { refusal, .. } => match &refusal.cause {
            UnitIntakeCause::Stopped(stop) => Some(stop.clone()),
            _ => None,
        },
        CompileRefusal::Emit(failure, _) => emit_stop(failure),
        _ => None,
    }
}

fn emit_stop(failure: &EmitRefusal) -> Option<Stop> {
    match failure {
        EmitRefusal::Stopped(stop) => Some(stop.as_ref().clone()),
        EmitRefusal::Cancelled { cause } => Some(Stop::Cancelled { cause: *cause }),
        _ => None,
    }
}

/// Every distinct domain package among `documents`, by the identity it
/// declares. A document that is no domain package is skipped.
fn declared_packages<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> BTreeMap<String, BTreeSet<Vec<u8>>> {
    let mut declared = BTreeMap::<String, BTreeSet<Vec<u8>>>::new();
    let fixture = FixtureContext::new();
    for bytes in documents {
        let one = match fsl_model_intake::package_input([bytes], fixture.bounds(), fixture.storage()) {
            Ok(one) => one,
            Err(ReadFailure::Refused(_)) => continue,
            Err(ReadFailure::Stopped(stop)) => panic!("the domain package scan stopped: {stop:?}"),
        };
        for (identity, document) in &one {
            declared
                .entry(identity.clone())
                .or_default()
                .insert(document.to_json_bytes());
        }
    }
    declared
}

/// Keys each domain package among `documents` by the identity it declares. An
/// identity that two different documents declare is supplied by neither, so a
/// source selecting it is refused whatever order the documents are read in.
fn pool_of<'a>(documents: impl IntoIterator<Item = &'a [u8]>) -> ModelPackageInput {
    let unique = declared_packages(documents)
        .into_iter()
        .filter_map(|(identity, mut documents)| {
            let document = documents.pop_first()?;
            documents.is_empty().then_some((identity, document))
        })
        .map(|(_, document)| document)
        .collect::<Vec<_>>();
    let fixture = FixtureContext::new();
    fsl_model_intake::package_input(
        unique.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unique declared packages parse")
}

/// The pooled packages, with each of `documents` supplied under the identity
/// it declares.
fn pool_with(documents: &[&[u8]]) -> ModelPackageInput {
    let mut pool = model_pool().clone();
    let fixture = FixtureContext::new();
    for bytes in documents {
        let replacement = fsl_model_intake::package_input(
            [*bytes],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("a case's domain package reads");
        let identity = replacement
            .iter()
            .next()
            .expect("a domain package input has its declared identity")
            .0
            .clone();
        pool = replace_package(&pool, &identity, replacement);
    }
    pool
}

fn replace_package(
    input: &ModelPackageInput,
    identity: &str,
    replacement: ModelPackageInput,
) -> ModelPackageInput {
    let mut without_identity = ModelPackageInput::new();
    for (existing, package) in input.iter() {
        if existing != identity {
            without_identity
                .insert_shared(
                    existing.clone(),
                    std::sync::Arc::clone(package),
                    input.source_bytes(existing).unwrap_or_default(),
                )
                .expect("existing package identities are unique");
        }
    }
    without_identity
        .append(replacement)
        .expect("the replacement contains one new package identity");
    without_identity
}

/// The inputs a swept `source` is compiled against: the pooled packages with
/// each identity the source names supplied by one of its `declared` documents,
/// one input for every such combination.
fn inputs_for(
    source: &str,
    declared: &BTreeMap<String, BTreeSet<Vec<u8>>>,
) -> Vec<ModelPackageInput> {
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    declared
        .iter()
        .filter(|(identity, _)| source.contains(&format!("\"{identity}\"")))
        .fold(
            vec![model_pool().clone()],
            |inputs, (identity, documents)| {
                inputs
                    .iter()
                    .flat_map(|input| {
                        documents.iter().map(|document| {
                            let replacement =
                                fsl_model_intake::package_input([document.as_slice()], bounds, storage)
                                    .expect("the selected package parses");
                            replace_package(input, identity, replacement)
                        })
                    })
                    .collect()
            },
        )
}

/// The domain packages a case or probe may select by identity alone: the
/// conformance packages, the example packages and the test fixtures. A source
/// that selects none of them is unaffected.
fn model_pool() -> &'static ModelPackageInput {
    static POOL: std::sync::OnceLock<ModelPackageInput> = std::sync::OnceLock::new();
    POOL.get_or_init(|| {
        let documents: Vec<Vec<u8>> = checked_in_files(
            &["fsl-conformance/cases", "examples", "tests/fixtures"],
            "json",
        )
        .iter()
        .map(|path| std::fs::read(path).expect("a checked-in document reads"))
        .collect();
        pool_of(documents.iter().map(Vec::as_slice))
    })
}

/// The repository root.
fn repository_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// Every file with `extension` under `directories` of the repository, sorted.
/// Build output (`target`) and hidden directories are skipped.
fn checked_in_files(directories: &[&str], extension: &str) -> Vec<PathBuf> {
    let mut stack: Vec<PathBuf> = directories
        .iter()
        .map(|directory| repository_root().join(directory))
        .collect();
    let mut files = Vec::new();
    while let Some(directory) = stack.pop() {
        for entry in std::fs::read_dir(&directory).expect("a checked-in directory reads") {
            let entry = entry.expect("a checked-in directory entry reads");
            let path = entry.path();
            if path.is_dir() {
                let name = entry.file_name();
                if name != "target" && !name.to_string_lossy().starts_with('.') {
                    stack.push(path);
                }
            } else if path.extension().is_some_and(|found| found == extension) {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

/// The definition catalog holding each extension definition under its
/// identity.
fn extension_catalog(extensions: &[(&str, &[u8])]) -> DefinitionCatalog {
    let definitions = extensions
        .iter()
        .map(|(identity, document)| {
            Definition::from_exact_bytes(
                &ReaderAuthority::fixture(),
                "agent-ix",
                *identity,
                DefinitionRole::Extension,
                BTreeSet::new(),
                BTreeSet::new(),
                document,
            )
            .expect("a case's extension definition reads")
        })
        .collect();
    DefinitionCatalog::new(definitions).expect("a case's extension definitions are distinct")
}

/// The request clock configurations `clocks` names.
fn request_clocks(clocks: &[(&str, Clock)]) -> RequestClocks {
    let members = clocks
        .iter()
        .map(|(name, clock)| {
            let integer = |decimal: &str| ClockExactNumber::Integer {
                decimal: decimal.into(),
            };
            let configuration = match *clock {
                Clock::EventPosition(authority) => ClockConfiguration::EventPosition {
                    sequence_authority: authority.into(),
                },
                Clock::TimestampedEvent(unit) => ClockConfiguration::TimestampedEvent {
                    timestamp_unit: unit.into(),
                },
                Clock::FixedSample {
                    epoch,
                    period,
                    unit,
                } => ClockConfiguration::FixedSample {
                    epoch: integer(epoch),
                    period: integer(period),
                    unit: unit.into(),
                },
            };
            ((*name).to_owned(), configuration)
        })
        .collect();
    RequestClocks::new(members).expect("a request's clock configurations read")
}

/// Compiles and reads a source over the domain packages `inputs` through the
/// public front end and the strict reader; every refusal is returned, never
/// raised.
fn try_compile_and_read(
    name: &str,
    source: &str,
    inputs: &ModelPackageInput,
) -> Result<Value, Refusal> {
    try_compile_supplied(name, source, inputs, Supplies::NOTHING)
}

/// [`try_compile_and_read`] for a request that also supplies clocks,
/// dependency libraries or extension definitions.
fn try_compile_supplied(
    name: &str,
    source: &str,
    inputs: &ModelPackageInput,
    supplies: Supplies,
) -> Result<Value, Refusal> {
    try_compile_supplied_inspecting(name, source, inputs, supplies, |_, bytes| {
        serde_json::from_slice(bytes).map_err(|error| Refusal::new("admit", error))
    })
}

/// Inspect the owner-admitted graph and its exact wire bytes after the same
/// source compilation and strict read used by catalog cases.
fn try_compile_supplied_inspecting(
    name: &str,
    source: &str,
    inputs: &ModelPackageInput,
    supplies: Supplies,
    inspect: impl FnOnce(&CheckedPackageV2, &[u8]) -> Result<Value, Refusal>,
) -> Result<Value, Refusal> {
    if let Some(plan) = supplies.monitor_plan {
        if !supplies.clocks.is_empty()
            || !supplies.libraries.is_empty()
            || !supplies.extensions.is_empty()
        {
            return Err(Refusal::new(
                "plan-root",
                "the public plan-root request takes model packages and a target",
            ));
        }
        return try_compile_plan_root(name, source, inputs, plan.clause, &(plan.target)(), inspect);
    }
    with_checked_emission(name, source, inputs, supplies, |_, emission, admitted| {
        inspect(admitted, emission.package().bytes())
    })
}

fn with_checked_emission<T>(
    name: &str,
    source: &str,
    inputs: &ModelPackageInput,
    supplies: Supplies,
    inspect: impl FnOnce(
        &fsl_package::CheckedPackage,
        &fsl_package::Emission,
        &CheckedPackageV2,
    ) -> Result<T, Refusal>,
) -> Result<T, Refusal> {
    let limits = SpineLimits::default();
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    let identity = SourceIdentity::new("catalog-source", name);
    let request = ParseRequest {
        source: &identity,
        path: name,
        bytes: source.as_bytes(),
    };
    let parsed = if supplies.extensions.is_empty() {
        spine::parse(&request, limits.source, bounds.cancel())
    } else {
        spine::parse_selecting_extensions(
            &request,
            ProfileCatalogInput {
                catalog: &extension_catalog(supplies.extensions),
                limits: ResolvedPackageLimits::default(),
            },
            limits.source,
            bounds.cancel(),
        )
    }
    .map_err(|error| Refusal::front_end("parse", error))?
    .into_value();
    let models = spine::select(&parsed, inputs, limits.model, bounds, storage)
        .map_err(|error| Refusal::front_end("select", error))?
        .into_value();
    let libraries = supplies
        .libraries
        .iter()
        .map(|(library, text)| SuppliedLibrary {
            identity: (*library).to_owned(),
            source: SourceIdentity::new("catalog-library", *library),
            path: (*library).to_owned(),
            bytes: text.as_bytes().to_vec(),
        });
    let dependencies = DependencyInput::new(libraries).expect("a case's libraries are distinct");
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "catalog-source".to_owned(),
            &models,
            &dependencies,
            limits,
            bounds,
            storage,
        ),
    )
    .map_err(|error| Refusal::front_end("check", error))?
    .into_value();
    let emit_limits = || EmitLimits::new(16_777_216);
    let mut source_operation = fsl_package::original_source_operation(checked.package())
        .map_err(Refusal::emit)?;
    let emission = if supplies.clocks.is_empty() {
        source_operation.emit(&fsl_package::EmitRequest::new(emit_limits()))
    } else {
        let selections = fsl_replay::spine::request_package_selections(
            &request_clocks(supplies.clocks),
            &checked,
            &[&parsed],
        )
        .map_err(|error| Refusal::new("admit", error))?;
        source_operation.emit(&fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(emit_limits())
        })
    }
    .map_err(Refusal::emit)?;
    let read = fsl_package::read_evaluation_emission(
        checked.package(),
        &emission,
        LibraryName::new("catalog-source").expect("package name"),
        inputs,
        V2ReadLimits::bounded(16_777_216),
        emit_limits(),
        SourceWitnessSupplier::new(&emission),
    )
    .map_err(Refusal::import)?;
    if !read.emission().omitted().is_empty() {
        return Err(Refusal::new("admit", "omitted source rows"));
    }
    inspect(checked.package(), read.emission(), read.admitted())
}

/// The public source-to-plan handoff has its own emitter and is read through
/// the same Contract IR admission boundary used by its consumers.
fn try_compile_plan_root(
    name: &str,
    source: &str,
    inputs: &ModelPackageInput,
    clause: &str,
    target: &MonitorTarget,
    inspect: impl FnOnce(&CheckedPackageV2, &[u8]) -> Result<Value, Refusal>,
) -> Result<Value, Refusal> {
    let fixture = FixtureContext::new();
    let identity = SourceIdentity::new("catalog-source", name);
    let package_name = LibraryName::new("catalog-source").expect("package name");
    let mut limits = SpineLimits::default();
    // This generated plan graph exceeds the default while the strict reader
    // exhaustively walks each root to prove no use-location application is
    // uncovered. Give this handoff a bounded allowance; other cases keep the
    // default.
    limits.imports.work = 10_000_000;
    let root = emit_plan_root(
        &PlanRootRequest {
            source: &identity,
            path: name,
            bytes: source.as_bytes(),
            packages: inputs,
            package_name: &package_name,
            limits,
            clause,
            target,
            settings: &TimingObligationSettings::default(),
            bounds: fixture.bounds(),
            storage: fixture.storage(),
        },
        fixture.bounds().cancel(),
    )
    .map_err(|error| {
        let stop = match &error {
            PlanRootRefusal::Stopped(stop) => Some(stop.clone()),
            PlanRootRefusal::Write(failure) => emit_stop(failure),
            PlanRootRefusal::FrontEnd(failure) => match failure.as_ref() {
                ReplayRefusal::Recompile { refusal, .. } => compile_stop(refusal),
                _ => None,
            },
            _ => None,
        };
        Refusal::new("plan-root", error).with_stop(stop.map(BoundedFailure::Kernel))
    })?;
    let emission = root.emission();
    if !emission.omitted().is_empty() {
        return Err(Refusal::new("admit", "omitted plan-root rows"));
    }
    let mut evidence = emission.evidence().clone();
    for (identity, document) in inputs {
        evidence
            .insert_domain_package_document(
                identity.as_str(),
                document.to_json_bytes().into_boxed_slice(),
            )
            .map_err(|error| Refusal::new("select", error))?;
    }
    let limits = CheckedPackageReadLimits {
        bytes: 16_777_216,
        nodes: 1_000_000,
        edges: 10_000_000,
        occurrences: 10_000_000,
        diagnostics: 10_000,
        work: 1_000_000_000,
    };
    match read_checked_package(emission.package().bytes(), limits, &evidence) {
        CheckedPackageDispatchResult::AdmittedV2(admitted) => {
            inspect(&admitted, emission.package().bytes())
        }
        other => Err(Refusal::new("admit", other)),
    }
}

/// Compiles and reads a case's source over the domain packages it selects,
/// with what its request supplies.
fn try_compile_case(case: &Case) -> Result<Value, Refusal> {
    let inputs = if case.supplies.monitor_plan.is_some() {
        pool_of(case.documents.iter().copied())
    } else {
        pool_with(case.documents)
    };
    try_compile_supplied(case.name, case.source, &inputs, case.supplies)
}

fn compile_and_read(case: &Case) -> Value {
    try_compile_case(case).unwrap_or_else(|refusal| panic!("{} is refused: {refusal:?}", case.name))
}

fn resolved_package_graph(admitted: &CheckedPackageV2, _: &[u8]) -> Result<Value, Refusal> {
    serde_json::to_value(admitted.resolved_graph())
        .map(|graph| serde_json::json!({"semantic_graph": graph}))
        .map_err(|error| Refusal::new("admit", error))
}

#[test]
#[trace("FR-350-AC-24", "FSpec-FR-322-AC-659")]
fn source_map_entries_keep_their_shape_and_order_through_admission() {
    for (body, count) in [
        ("map[]", 0),
        ("map[1 -> 2, 3 -> 4]", 2),
        ("map[a -> x, b -> x]", 2),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function build using v(a: Integer, b: Integer, x: Integer): \
             Map<Integer, Integer> pure {{ {body} }}"
        );
        let package = try_compile_supplied_inspecting(
            "map-entry-shapes",
            &source,
            &pool_with(&[]),
            Supplies::NOTHING,
            resolved_package_graph,
        )
        .unwrap_or_else(|refusal| panic!("{body} must admit: {refusal:?}"));
        let nodes = graph_nodes(&package);
        let maps: Vec<_> = nodes
            .iter()
            .filter(|node| node["node_tag"] == "value" && node["semantic_form"] == "map_value")
            .collect();
        assert_eq!(maps.len(), 1, "one map constructor in {body}");
        let map = maps[0];
        let entries = map["body"]["members"].as_array().expect("map aggregate");
        assert_eq!(entries.len(), count, "{body}");
        let mut targets = vec![&map["semantic_type"]];
        for entry in entries {
            assert_eq!(entry["term"], "aggregate", "{body}");
            let pair = entry["members"].as_array().expect("entry aggregate");
            assert_eq!(pair.len(), 2, "key then value in {body}");
            for operand in pair {
                assert_eq!(operand["term"], "reference", "source operands in {body}");
                targets.push(&operand["target"]);
            }
        }
        let expected: Vec<_> = targets
            .into_iter()
            .map(|target| {
                let position = nodes
                    .iter()
                    .position(|node| &node["node_id"] == target)
                    .expect("the target belongs to the admitted graph");
                serde_json::json!({"node": position})
            })
            .collect();
        let path = map["node_id"]["path"].as_array().expect("map path");
        assert_eq!(
            &path[2..],
            expected,
            "type first, then every operand in {body}"
        );
        if body == "map[1 -> 2, 3 -> 4]" {
            let values: Vec<_> = entries
                .iter()
                .flat_map(|entry| entry["members"].as_array().expect("entry pair"))
                .map(|operand| {
                    let target = nodes
                        .iter()
                        .find(|node| node["node_id"] == operand["target"])
                        .expect("literal operand node");
                    target["body"]["value"].as_str().expect("integer text")
                })
                .collect();
            assert_eq!(values, ["1", "2", "3", "4"], "authored entry order");
        }
        if body == "map[a -> x, b -> x]" {
            assert_eq!(
                entries[0]["members"][1]["target"], entries[1]["members"][1]["target"],
                "the repeated value target remains in both path positions"
            );
        }
    }
}

#[test]
#[trace("FR-350-AC-24", "FR-092-AC-30")]
fn source_quantity_bounds_survive_the_strict_reader_exactly() {
    let case = CASES
        .iter()
        .find(|case| case.name == "bounded-quantity")
        .unwrap();
    let inputs = pool_with(case.documents);
    let package = try_compile_supplied_inspecting(
        case.name,
        case.source,
        &inputs,
        case.supplies,
        resolved_package_graph,
    )
    .expect("the existing bounded quantity source passes the strict reader");
    let bounded: Vec<_> = graph_nodes(&package)
        .iter()
        .filter(|node| {
            node["node_tag"] == "scalar_type" && node["semantic_form"] == "bounded_quantity"
        })
        .collect();
    assert_eq!(
        bounded.len(),
        1,
        "parameter and result share the bounded type"
    );
    let node = bounded[0];
    assert_eq!(node["semantic_type"], node["node_id"]);
    let members = node["body"]["members"].as_array().unwrap();
    assert_eq!(
        members
            .iter()
            .map(|member| member["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["unit", "min", "max"]
    );
    assert_eq!(members[1]["value"]["value"], "0");
    assert_eq!(members[2]["value"]["value"], "10");
    assert_eq!(members[1]["value"]["type"], members[2]["value"]["type"]);
    let dependencies = node["dependencies"].as_array().unwrap();
    assert_eq!(dependencies.len(), 2);
    assert!(dependencies.contains(&members[0]["value"]["target"]));
    assert!(dependencies.contains(&members[1]["value"]["type"]));
}

#[test]
#[trace("FR-350-AC-24", "FSpec-FR-465-AC-1")]
fn a_source_static_role_names_the_emitted_persistence_interface() {
    let case = CASES
        .iter()
        .find(|case| case.name == "persistence-role")
        .unwrap();
    let inputs = pool_with(case.documents);
    let package = try_compile_supplied_inspecting(
        case.name,
        case.source,
        &inputs,
        case.supplies,
        resolved_package_graph,
    )
    .expect("the source persistence role passes the strict reader");
    let stores: Vec<_> = graph_nodes(&package)
        .iter()
        .filter(|node| {
            node["node_tag"] == "model" && node["semantic_form"] == "persistence_interface"
        })
        .collect();
    assert_eq!(stores.len(), 1);
    let roles: Vec<_> = graph_nodes(&package)
        .iter()
        .filter(|node| node["node_tag"] == "protocol" && node["semantic_form"] == "role")
        .collect();
    assert_eq!(roles.len(), 1);
    let model = roles[0]["body"]["arguments"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "model")
        .expect("the role has its model binding");
    assert_eq!(model["value"]["target"], stores[0]["node_id"]);
}

#[test]
#[trace("FR-350-AC-24", "FR-350-AC-25", "FR-251-AC-9")]
fn monitor_plan_source_handoff_has_one_root_and_four_entry_functions() {
    let case = CASES
        .iter()
        .find(|case| case.name == "monitor-plan")
        .unwrap();
    let inputs = pool_of(case.documents.iter().copied());
    let package = try_compile_supplied_inspecting(
        case.name,
        case.source,
        &inputs,
        case.supplies,
        resolved_package_graph,
    )
    .expect("the authored plan-root source passes the strict reader");
    let roots: Vec<_> = graph_nodes(&package)
        .iter()
        .filter(|node| node["node_tag"] == "temporal" && node["semantic_form"] == "monitor_plan")
        .collect();
    assert_eq!(roots.len(), 1);
    let members = roots[0]["body"]["members"].as_array().unwrap();
    let mut entries = BTreeSet::new();
    for name in ["init", "on_event", "on_watermark", "on_gap"] {
        let binding = members
            .iter()
            .find(|member| member["name"] == name)
            .unwrap_or_else(|| panic!("the root has its {name} entry"));
        let target = &binding["value"]["target"];
        let function = graph_nodes(&package)
            .iter()
            .find(|node| node["node_id"] == *target)
            .unwrap_or_else(|| panic!("the root's {name} entry is in the package"));
        assert_eq!(
            function["node_tag"], "function",
            "{name} is a source-checked entry"
        );
        assert!(
            function["declaration"].is_null(),
            "{name} has no authored declaration after handoff"
        );
        entries.insert(serde_json::to_string(target).unwrap());
    }
    assert_eq!(
        entries.len(),
        4,
        "the root has four distinct entry functions"
    );
    assert!(UNPRODUCED
        .iter()
        .all(|entry| entry.id != "temporal/monitor_plan"));
}

#[test]
#[trace("FR-093-AC-79", "FR-350-AC-24", "FSpec-FR-322-AC-94")]
fn implicit_reference_upcast_keeps_its_target_and_argument_through_the_strict_reader() {
    let case = CASES
        .iter()
        .find(|case| case.name == "reference-upcast")
        .unwrap();
    let inputs = pool_with(case.documents);
    // Operand slots belong to each wire node; the reader resolves them before
    // identities from different nodes can be compared.
    let package = try_compile_supplied_inspecting(
        case.name,
        case.source,
        &inputs,
        case.supplies,
        resolved_package_graph,
    )
    .expect("the source is admitted and its operand slots are resolved by the reader");
    let upcasts: Vec<_> = graph_nodes(&package)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.reference.upcast")
        .collect();
    assert_eq!(
        upcasts.len(),
        1,
        "one implicitly admitted reference argument"
    );
    let body = &upcasts[0]["body"];
    assert_eq!(body["operator"], "convert");
    assert_eq!(body["operation"]["member"]["kind"], "type_argument");
    assert_eq!(
        body["operation"]["member"]["declaration"],
        body["result_type"]
    );
    assert_eq!(body["arguments"].as_array().unwrap().len(), 1);
    let parameter = |name: &str| {
        graph_nodes(&package)
            .iter()
            .find(|node| {
                node["node_tag"] == "value"
                    && node["semantic_form"] == "parameter"
                    && node["body"]["members"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|member| member["name"] == "name" && member["value"]["value"] == name)
            })
            .unwrap_or_else(|| panic!("the emitted {name} parameter"))
    };
    let argument = parameter("a");
    let receiver = parameter("self");
    assert_eq!(body["arguments"][0]["target"], argument["node_id"]);
    assert_ne!(argument["semantic_type"], body["result_type"]);
    assert_eq!(body["result_type"], receiver["semantic_type"]);
    let dispatch = graph_nodes(&package)
        .iter()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.model.dispatch_call")
        .expect("the source dispatch is emitted");
    assert_eq!(
        dispatch["body"]["arguments"][0]["target"],
        receiver["node_id"]
    );
    assert_eq!(
        dispatch["body"]["arguments"][1]["target"],
        upcasts[0]["node_id"]
    );

    let identity_source = case.source.replace("self.child", "self.same");
    let identity = try_compile_and_read("identity-upcast", &identity_source, &inputs).unwrap();
    assert!(!emitted_operations(&identity).contains("filament.op.reference.upcast"));

    for (name, source) in [
        (
            "downcast",
            identity_source.replace("self.accept(a)", "self.acceptChild(a)"),
        ),
        ("unrelated", case.source.replace("self.child", "self.other")),
    ] {
        let refusal = try_compile_and_read(name, &source, &inputs).unwrap_err();
        assert_eq!(refusal.stage, "check", "{name}: {refusal:?}");
        assert!(
            refusal.detail.contains("IllTyped(TypeMismatch)"),
            "{name}: {refusal:?}"
        );
    }
}

fn operation_identities(value: &Value, found: &mut BTreeSet<String>) {
    match value {
        Value::Object(fields) => {
            if let Some(identity) = fields.get("identity").and_then(Value::as_str) {
                if identity.starts_with("filament.op.") {
                    found.insert(identity.to_owned());
                }
            }
            for value in fields.values() {
                operation_identities(value, found);
            }
        }
        Value::Array(values) => {
            for value in values {
                operation_identities(value, found);
            }
        }
        _ => {}
    }
}

fn graph_nodes(package: &Value) -> &Vec<Value> {
    package["semantic_graph"]["nodes"]
        .as_array()
        .expect("emitted graph nodes")
}

/// Every operation identity an emitted package applies, in any node body.
fn emitted_operations(package: &Value) -> BTreeSet<String> {
    let mut operations = BTreeSet::new();
    for node in graph_nodes(package) {
        operation_identities(&node["body"], &mut operations);
    }
    operations
}

/// Every `tag/form` pair an emitted package holds as a node.
fn emitted_forms(package: &Value) -> BTreeSet<String> {
    graph_nodes(package)
        .iter()
        .map(|node| {
            format!(
                "{}/{}",
                node["node_tag"].as_str().expect("node tag"),
                node["semantic_form"].as_str().expect("node form")
            )
        })
        .collect()
}

#[derive(Debug, PartialEq, Eq)]
enum ProducerMismatch {
    UnpublishedOperation {
        case: &'static str,
        identity: String,
    },
    MissingOperation {
        case: &'static str,
        identity: String,
    },
    MissingForm {
        case: &'static str,
        form: String,
    },
}

fn check_producers(
    case: &Case,
    catalog: &BTreeSet<String>,
    package: &Value,
) -> Result<(), ProducerMismatch> {
    let operations = emitted_operations(package);
    for identity in &operations {
        if !catalog.contains(identity) {
            return Err(ProducerMismatch::UnpublishedOperation {
                case: case.name,
                identity: identity.clone(),
            });
        }
    }
    for expected in case.operations {
        if !operations.contains(*expected) {
            return Err(ProducerMismatch::MissingOperation {
                case: case.name,
                identity: (*expected).to_owned(),
            });
        }
    }
    let forms = emitted_forms(package);
    for (tag, form) in case.forms {
        let wanted = format!("{tag}/{form}");
        if !forms.contains(&wanted) {
            return Err(ProducerMismatch::MissingForm {
                case: case.name,
                form: wanted,
            });
        }
    }
    Ok(())
}

fn assert_producers(case: &Case, catalog: &BTreeSet<String>, package: &Value) {
    check_producers(case, catalog, package)
        .unwrap_or_else(|mismatch| panic!("source producer mismatch: {mismatch:?}"));
}

/// How a listed entry's probe is judged.
#[derive(Clone, Copy)]
enum Detect {
    /// The emitted package applies this catalog operation.
    Operation(&'static str),
    /// The emitted package holds a node of this `tag/form`.
    Form(&'static str),
    /// The source is admitted by the strict reader at all.
    Admitted,
}

/// What the probe source of an entry must do today.
#[derive(Clone, Copy)]
enum Expect {
    /// With what its request supplies, the source is admitted and does not
    /// emit the item.
    Admitted(Supplies),
    /// The source is refused at this stage with this cause. The refusal is
    /// pinned: the test fails when the stage or cause changes, and when the
    /// source is admitted and emits the item.
    Refused {
        /// `parse`, `select`, `check` or `admit`.
        stage: &'static str,
        /// A fragment of the refusal's debug text.
        cause: &'static str,
    },
    /// No probe is written. No admitted checked-in source emits the item, and
    /// this file makes no claim about whether the language has syntax for it.
    /// Only `no_source_emits_a_listed_id` guards the entry: it fails when any
    /// checked-in `.native` source emits the item.
    Unprobed,
}

/// A checked-in source that must not yet produce what its entry names.
#[derive(Clone, Copy)]
struct Probe {
    source: &'static str,
    detect: Detect,
    expect: Expect,
}

/// One item no checked-in case covers yet, with the tickets that own it. Keys
/// are ticket keys only; no hashes.
#[derive(Clone, Copy)]
struct Unproduced {
    /// A catalog operation identity, a node form `tag/form`, or one of
    /// `FEATURES`.
    id: &'static str,
    keys: &'static [&'static str],
    probe: Probe,
}

/// The ids that name neither a catalog operation nor a node form. The
/// unproduced list must account for each.
const FEATURES: &[&str] = &[
    "source-declared-object-navigation",
    "source-declared-object-reference-equality",
    "source-declared-object-reaches-field",
    "float-record-equality",
    "float-tuple-equality",
    "float-union-equality",
    "float-option-equality",
    "float-sequence-equality",
];

const INTENTIONALLY_NO_PRODUCER_OPERATIONS: &[&str] = &["filament.op.claim.clause"];
const INTENTIONALLY_NO_PRODUCER_FORMS: &[&str] = &[
    "correspondence/binding_role",
    "correspondence/profile_correspondence",
    "correspondence/source_locus",
    "value/collection_value",
];
const STATE_SNAPSHOT_FORM: &str = "state/snapshot";

macro_rules! probe_source {
    ($name:literal) => {
        include_str!(concat!("../../cases/catalog-source/", $name, ".native"))
    };
}

macro_rules! float_composite_equality {
    ($id:literal, $declarations:literal, $ty:literal) => {
        Unproduced {
            id: $id,
            keys: &["IR-1320", "STD-654"],
            probe: Probe {
                source: concat!(
                    "language \"ix:native\" edition \"1-draft\";\n",
                    "profile v = \"filament.value.complete/v1\";\n",
                    $declarations,
                    "\n",
                    "function equal using v(a: ",
                    $ty,
                    ",b: ",
                    $ty,
                    "): Boolean pure { a=b }\n",
                ),
                detect: Detect::Operation("filament.op.structural.eq"),
                expect: Expect::Refused {
                    stage: "admit",
                    cause: "OperatorIneligible",
                },
            },
        }
    };
}

/// The unproduced list. A catalog operation or node form listed here needs no
/// source case. Entries with `Expect::Refused` have a probe whose refusal is
/// pinned; entries with `Expect::Admitted` have a probe that is admitted
/// without the item; entries with `Expect::Unprobed` have none and are guarded
/// by the corpus sweep only.
const UNPRODUCED: &[Unproduced] = &[
    Unproduced {
        id: "source-declared-object-navigation",
        keys: &["QSL-3047"],
        probe: Probe {
            source: probe_source!("probe-object-navigation"),
            detect: Detect::Admitted,
            expect: Expect::Refused {
                stage: "admit",
                cause: "InvalidSemanticGraph",
            },
        },
    },
    // `reference.eq` and `model.reaches_field` have cases over domain package
    // declarations; the same operations over a source-declared object do not
    // reach an admitted package.
    Unproduced {
        id: "source-declared-object-reference-equality",
        keys: &["QSL-3047"],
        probe: Probe {
            source: include_str!("../../cases/type-operators/reference-equality-accepted.native"),
            detect: Detect::Operation("filament.op.reference.eq"),
            expect: Expect::Refused {
                stage: "admit",
                cause: "OperatorIneligible",
            },
        },
    },
    Unproduced {
        id: "source-declared-object-reaches-field",
        keys: &["QSL-3047"],
        probe: Probe {
            source: probe_source!("probe-reaches-field"),
            detect: Detect::Operation("filament.op.model.reaches_field"),
            expect: Expect::Refused {
                stage: "admit",
                cause: "OperatorIneligible",
            },
        },
    },
    float_composite_equality!(
        "float-record-equality",
        "type F = Float64[nearest-even]; record R { n: F; }",
        "R"
    ),
    float_composite_equality!(
        "float-tuple-equality",
        "type F = Float64[nearest-even]; tuple T(F,F);",
        "T"
    ),
    float_composite_equality!(
        "float-union-equality",
        "type F = Float64[nearest-even]; union U { A(F),B }",
        "U"
    ),
    float_composite_equality!(
        "float-option-equality",
        "type F = Float64[nearest-even];",
        "Option<F>"
    ),
    float_composite_equality!(
        "float-sequence-equality",
        "type F = Float64[nearest-even];",
        "Sequence<F>[0,3]"
    ),
    Unproduced {
        id: "relation/causal_relation",
        keys: &["QSL-3047"],
        probe: Probe {
            source: "",
            detect: Detect::Form("relation/causal_relation"),
            expect: Expect::Unprobed,
        },
    },
    Unproduced {
        id: "relation/membership",
        keys: &["QSL-3047"],
        probe: Probe {
            source: "",
            detect: Detect::Form("relation/membership"),
            expect: Expect::Unprobed,
        },
    },
    Unproduced {
        id: "temporal/activation",
        keys: &["QSL-3049"],
        probe: Probe {
            source: "",
            detect: Detect::Form("temporal/activation"),
            expect: Expect::Unprobed,
        },
    },
    // No writer emits a `clock`, `deadline` or `window` node: the window and
    // await sources of the corpus are admitted without one under their clock
    // configurations.
    Unproduced {
        id: "temporal/clock",
        keys: &["QSL-3049"],
        probe: Probe {
            source: include_str!("../../../tests/corpus/temporal/event-window.native"),
            detect: Detect::Form("temporal/clock"),
            expect: Expect::Admitted(Supplies {
                clocks: &[("events", Clock::EventPosition("events"))],
                ..Supplies::NOTHING
            }),
        },
    },
    Unproduced {
        id: "temporal/deadline",
        keys: &["QSL-3049"],
        probe: Probe {
            source: include_str!("../../../tests/corpus/protocol/await.native"),
            detect: Detect::Form("temporal/deadline"),
            expect: Expect::Admitted(Supplies {
                clocks: &[("timer", Clock::TimestampedEvent("s"))],
                ..Supplies::NOTHING
            }),
        },
    },
    Unproduced {
        id: "temporal/window",
        keys: &["QSL-3049"],
        probe: Probe {
            source: include_str!("../../../tests/corpus/temporal/fixed-window.native"),
            detect: Detect::Form("temporal/window"),
            expect: Expect::Admitted(Supplies {
                clocks: &[(
                    "sensor",
                    Clock::FixedSample {
                        epoch: "10",
                        period: "2",
                        unit: "ms",
                    },
                )],
                ..Supplies::NOTHING
            }),
        },
    },
    Unproduced {
        id: "claim/analysis_claim",
        keys: &["QSL-3051"],
        probe: Probe {
            source: "",
            detect: Detect::Form("claim/analysis_claim"),
            expect: Expect::Unprobed,
        },
    },
    Unproduced {
        id: "claim/verification_claim",
        keys: &["QSL-3051"],
        probe: Probe {
            source: "",
            detect: Detect::Form("claim/verification_claim"),
            expect: Expect::Unprobed,
        },
    },
    Unproduced {
        id: "model/model_import",
        keys: &["QSL-3053"],
        probe: Probe {
            source: "",
            detect: Detect::Form("model/model_import"),
            expect: Expect::Unprobed,
        },
    },
    Unproduced {
        id: "composite_type/alias",
        keys: &["QSL-3054"],
        probe: Probe {
            source: "",
            detect: Detect::Form("composite_type/alias"),
            expect: Expect::Unprobed,
        },
    },
];

/// Whether an emitted package holds what a probe's detector looks for.
fn detected(detect: &Detect, package: &Value) -> bool {
    match detect {
        Detect::Operation(identity) => emitted_operations(package).contains(*identity),
        Detect::Form(form) => emitted_forms(package).contains(*form),
        Detect::Admitted => true,
    }
}

/// `Ok` while the probe still behaves as its entry says; the error names how
/// it changed.
fn probe_verdict(entry: &Unproduced) -> Result<(), String> {
    let probe = &entry.probe;
    let supplies = match probe.expect {
        Expect::Unprobed => return Ok(()),
        Expect::Admitted(supplies) => supplies,
        Expect::Refused { .. } => Supplies::NOTHING,
    };
    let outcome = try_compile_supplied(entry.id, probe.source, model_pool(), supplies);
    if let Err(failure) = &outcome {
        if let Some(stop) = &failure.stop {
            return Err(format!("the probe stopped at {}: {stop}", failure.stage));
        }
    }
    match (&probe.expect, outcome) {
        (Expect::Unprobed, _) => Ok(()),
        (Expect::Admitted(_), Ok(package)) if !detected(&probe.detect, &package) => Ok(()),
        (Expect::Admitted(_), Ok(_)) => Err("the probe now emits the item".to_owned()),
        (Expect::Admitted(_), Err(refusal)) => {
            Err(format!("the probe is now refused: {refusal:?}"))
        }
        (Expect::Refused { .. }, Ok(package)) if detected(&probe.detect, &package) => {
            Err("the probe is now admitted and emits the item".to_owned())
        }
        (Expect::Refused { .. }, Ok(_)) => {
            Err("the pinned refusal is gone: the probe is now admitted".to_owned())
        }
        (Expect::Refused { stage, cause }, Err(refusal)) => {
            if refusal.stage == *stage && refusal.detail.contains(cause) {
                Ok(())
            } else {
                Err(format!(
                    "the refusal changed from {stage}/{cause} to {}/{}",
                    refusal.stage, refusal.detail
                ))
            }
        }
    }
}

/// Every checked-in case compiled once and shared by the coverage tests.
fn compiled_cases() -> &'static [(&'static Case, Value)] {
    static COMPILED: std::sync::OnceLock<Vec<(&'static Case, Value)>> = std::sync::OnceLock::new();
    COMPILED.get_or_init(|| {
        CASES
            .iter()
            .map(|case| (case, compile_and_read(case)))
            .collect()
    })
}

/// The operation identities and node forms an emitted package holds.
fn emitted_items(package: &Value) -> BTreeSet<String> {
    let mut items = emitted_operations(package);
    items.extend(emitted_forms(package));
    items
}

/// Every operation identity and node form the checked-in cases emit.
fn produced() -> BTreeSet<String> {
    compiled_cases()
        .iter()
        .flat_map(|(_, package)| emitted_items(package))
        .chain(model_unit_produced_forms().iter().cloned())
        .collect()
}

/// Forms emitted by the FR-710 public model-unit source route and admitted by
/// the strict domain-package reader.
fn model_unit_produced_forms() -> &'static BTreeSet<String> {
    static FORMS: std::sync::OnceLock<BTreeSet<String>> = std::sync::OnceLock::new();
    FORMS.get_or_init(|| {
        let source = include_str!("../../cases/catalog-source/model-forms-domain.native");
        let fixture = FixtureContext::new();
        let bounds = fixture.bounds();
        let storage = fixture.storage();
        let packages = fsl_model_intake::package_input([source.as_bytes()], bounds, storage)
            .expect("the model unit compiles");
        let (_, document) = admit(
            "catalog/model-forms",
            &packages,
            ModelNormalizationLimits::default().intake,
        )
        .expect("FR-154 admits the compiled model unit");
        let records = read_records("catalog/model-forms", &document, bounds, storage)
            .expect("the strict reader completes within fixture bounds")
            .expect("the strict reader admits each compiled model form");
        let mut forms = BTreeSet::new();
        for record in records {
            match record {
                DomainPackageRecord::Namespace(_) => {
                    forms.insert("model/namespace".to_owned());
                }
                DomainPackageRecord::Component(_) => {
                    forms.insert("model/systems_part".to_owned());
                }
                DomainPackageRecord::Endpoint(_) => {
                    forms.insert("model/systems_port".to_owned());
                }
                DomainPackageRecord::Relationship(record) if record.declared_at.is_none() => {
                    forms.insert("model/systems_connection".to_owned());
                }
                DomainPackageRecord::Allocation(_) => {
                    forms.insert("model/systems_allocation".to_owned());
                }
                DomainPackageRecord::ScalarType(_) => {
                    forms.insert("model/value_type".to_owned());
                }
                _ => {}
            }
        }
        assert_eq!(
            forms,
            BTreeSet::from([
                "model/namespace".to_owned(),
                "model/systems_allocation".to_owned(),
                "model/systems_connection".to_owned(),
                "model/systems_part".to_owned(),
                "model/systems_port".to_owned(),
                "model/value_type".to_owned(),
            ]),
            "the FR-710 model-unit source produces all six mapped forms",
        );
        forms
    })
}

#[test]
#[trace("FR-350-AC-24", "FR-710-AC-3")]
fn model_unit_forms_are_emitted_from_source_and_strictly_admitted() {
    assert_eq!(model_unit_produced_forms().len(), 6);
}

/// Operations and node forms required from complete-V1 source, plus `FEATURES`.
#[implements("FR-350-AC-24")]
fn published() -> BTreeSet<String> {
    let mut published = source_coverage_operations();
    published.extend(source_coverage_node_forms());
    published.extend(FEATURES.iter().map(|feature| (*feature).to_owned()));
    published
}

/// Operation identities without a complete-V1 source mapping are outside the
/// source-coverage set. Remove a classification here when FSpec adds a mapping.
#[implements("FR-350-AC-24")]
fn source_coverage_operations() -> BTreeSet<String> {
    catalog_identities()
        .into_iter()
        .filter(|identity| !INTENTIONALLY_NO_PRODUCER_OPERATIONS.contains(&identity.as_str()))
        .collect()
}

/// Node forms without a complete-V1 source mapping are outside the
/// source-coverage set. The full reader vocabulary remains in `node_forms`.
#[implements("FR-350-AC-24")]
fn source_coverage_node_forms() -> BTreeSet<String> {
    node_forms()
        .into_iter()
        .filter(|form| {
            !INTENTIONALLY_NO_PRODUCER_FORMS.contains(&form.as_str()) && form != STATE_SNAPSHOT_FORM
        })
        .collect()
}

/// Every FR-322 node form as `tag/form`: the strict reader's closed
/// vocabulary.
fn node_forms() -> BTreeSet<String> {
    filament_contract_model::CheckedNodeKind::all()
        .into_iter()
        .map(|kind| format!("{}/{}", kind.tag().as_wire(), kind.form_wire()))
        .collect()
}

/// Why a run over the unproduced list fails.
#[derive(Debug, PartialEq, Eq)]
enum ListFailure {
    /// A published item that no case produces and no entry lists.
    Unlisted(String),
    /// A listed operation or node form that a case produces.
    Stale(&'static str),
    /// A listed entry with no key (`None`), or with a key that is empty or no
    /// ticket key.
    BadKey {
        id: &'static str,
        key: Option<&'static str>,
    },
    /// A listed id that names no published item.
    Unknown(&'static str),
    /// An id listed more than once.
    Duplicate(&'static str),
    /// Full qualification was requested while these ids remain listed.
    Unqualified(Vec<&'static str>),
}

/// The decision over one run of the unproduced list.
struct ListRun {
    /// One line for each listed entry, printed by every run.
    summary: Vec<String>,
    /// Everything that fails the run.
    failures: Vec<ListFailure>,
}

/// Checks `list` as a whole against what is `published` and what the cases
/// `produced`. A listed entry is summarised and passes; under
/// `full_qualification` any remaining entry fails the run.
fn run_list(
    list: &[Unproduced],
    published: &BTreeSet<String>,
    produced: &BTreeSet<String>,
    full_qualification: bool,
) -> ListRun {
    let mut listed = BTreeSet::new();
    let mut summary = Vec::new();
    let mut failures = Vec::new();
    for entry in list {
        let id = entry.id;
        summary.push(format!(
            "pending ({}): catalog-source: {id}",
            entry.keys.join(", ")
        ));
        if !listed.insert(id) {
            failures.push(ListFailure::Duplicate(id));
        }
        if !published.contains(id) {
            failures.push(ListFailure::Unknown(id));
        }
        if produced.contains(id) {
            failures.push(ListFailure::Stale(id));
        }
        if entry.keys.is_empty() {
            failures.push(ListFailure::BadKey { id, key: None });
        }
        failures.extend(
            entry
                .keys
                .iter()
                .filter(|key| !is_ticket_key(key))
                .map(|key| ListFailure::BadKey { id, key: Some(key) }),
        );
    }
    failures.extend(
        published
            .iter()
            .filter(|item| !produced.contains(*item) && !listed.contains(item.as_str()))
            .map(|item| ListFailure::Unlisted(item.clone())),
    );
    if full_qualification && !list.is_empty() {
        failures.push(ListFailure::Unqualified(
            list.iter().map(|entry| entry.id).collect(),
        ));
    }
    ListRun { summary, failures }
}

/// The members of `universe` that no case emits and no list entry owns.
fn without_source(universe: &BTreeSet<String>) -> BTreeSet<String> {
    run_list(UNPRODUCED, universe, &produced(), false)
        .failures
        .into_iter()
        .filter_map(|failure| match failure {
            ListFailure::Unlisted(item) => Some(item),
            ListFailure::Stale(_)
            | ListFailure::BadKey { .. }
            | ListFailure::Unknown(_)
            | ListFailure::Duplicate(_)
            | ListFailure::Unqualified(_) => None,
        })
        .collect()
}

/// Every checked-in `.native` source, wherever it sits in the repository, that
/// the strict reader admits, with its emitted package: one for each
/// combination of checked-in documents of the identities it names.
///
/// Not seen: source text written inline in Rust, a source whose domain package
/// or library dependency exists only as Rust values, a source admitted only
/// when its request supplies clocks, libraries or extension definitions, and a
/// source the front end or the reader refuses.
fn corpus_packages() -> &'static [(String, Value)] {
    static CORPUS: std::sync::OnceLock<Vec<(String, Value)>> = std::sync::OnceLock::new();
    CORPUS.get_or_init(|| {
        let root = repository_root();
        let documents: Vec<Vec<u8>> = checked_in_files(&[""], "json")
            .iter()
            .map(|path| std::fs::read(path).expect("a checked-in document reads"))
            .collect();
        let declared = declared_packages(documents.iter().map(Vec::as_slice));
        let mut admitted = Vec::new();
        for file in checked_in_files(&[""], "native") {
            let source = std::fs::read_to_string(&file).expect("a checked-in source reads");
            let name = file
                .strip_prefix(&root)
                .expect("a swept source is under the root")
                .display()
                .to_string();
            for inputs in inputs_for(&source, &declared) {
                let outcome =
                    std::panic::catch_unwind(|| try_compile_and_read(&name, &source, &inputs));
                match outcome {
                    Ok(Ok(package)) => admitted.push((name.clone(), package)),
                    Ok(Err(failure)) => {
                        if let Some(stop) = failure.stop {
                            panic!("{name} stopped at {}: {stop}", failure.stage);
                        }
                    }
                    Err(_) => {}
                }
            }
        }
        admitted
    })
}

/// A wrong expected operation is rejected after compiling real source.
#[test]
#[trace("FSpec-FR-322")]
fn a_wrong_expected_operation_names_the_source_case_and_identity() {
    let case = Case {
        name: "altered-boolean-expectation",
        source: CASES[0].source,
        documents: &[],
        supplies: Supplies::NOTHING,
        operations: &["filament.op.integer.add"],
        forms: &[],
    };
    let package = compile_and_read(&case);
    assert_eq!(
        check_producers(&case, &catalog_identities(), &package),
        Err(ProducerMismatch::MissingOperation {
            case: case.name,
            identity: "filament.op.integer.add".to_owned(),
        })
    );
}

/// The assertion of `every_catalog_operation_has_a_source`, over any catalog.
fn assert_catalog_has_sources(catalog: &BTreeSet<String>) {
    let gaps = without_source(catalog);
    assert!(
        gaps.is_empty(),
        "catalog operations with neither a source case nor an unproduced entry: {gaps:?}"
    );
}

/// Every catalog operation is emitted by a checked-in source case or is owned
/// by an unproduced entry with a ticket key.
#[test]
#[trace("FR-350-AC-24", "FSpec-FR-322-AC-567")]
fn every_source_mapped_operation_has_a_case_or_registry_entry() {
    assert_catalog_has_sources(&source_coverage_operations());
}

/// Every source-mapped catalog operation has a producer or a keyed entry, and
/// every checked-in case remains admitted by the strict package reader.
#[test]
#[trace("FR-350-AC-24", "FSpec-FR-322-AC-567")]
fn source_mapped_operations_have_cases_and_all_cases_are_admitted() {
    let catalog = catalog_identities();
    for (case, package) in compiled_cases() {
        assert_producers(case, &catalog, package);
    }
    assert_catalog_has_sources(&source_coverage_operations());
}

#[test]
#[trace(
    "FR-350-AC-24",
    "FSpec-FR-322-AC-567",
    "FSpec-FR-322-AC-659",
    "FSpec-TC-2091"
)]
fn every_source_mapped_node_form_has_a_case_or_registry_entry() {
    let gaps = without_source(&source_coverage_node_forms());
    assert!(
        gaps.is_empty(),
        "source-mapped FR-322 node forms with neither a source case nor an unproduced entry: {gaps:?}"
    );
}

/// The reader retains excluded forms even though native-source qualification
/// omits them from its producer registry.
#[test]
#[trace("FR-350-AC-24", "FSpec-FR-322-AC-567")]
fn excluded_forms_remain_in_the_reader_vocabulary_but_outside_coverage() {
    let no_producer_operations = source_coverage_operations();
    let no_producer_forms = source_coverage_node_forms();
    for identity in INTENTIONALLY_NO_PRODUCER_OPERATIONS {
        assert!(catalog_identities().contains(*identity));
        assert!(!no_producer_operations.contains(*identity));
        assert!(!published().contains(*identity));
    }
    for form in INTENTIONALLY_NO_PRODUCER_FORMS
        .iter()
        .copied()
        .chain(std::iter::once(STATE_SNAPSHOT_FORM))
    {
        assert!(
            node_forms().contains(form),
            "reader vocabulary contains {form}"
        );
        assert!(!no_producer_forms.contains(form));
        assert!(!published().contains(form));
        assert!(UNPRODUCED.iter().all(|entry| entry.id != form));
    }
}

#[test]
#[trace("FSpec-FR-322")]
fn emitted_packages_are_admitted() {
    for case in CASES {
        try_compile_case(case).unwrap_or_else(|refusal| {
            panic!("the strict reader refuses {}: {refusal:?}", case.name)
        });
    }
}

/// A fake catalog entry in a test copy of the catalog fails the real check,
/// and the failure names the entry.
#[test]
#[trace("FSpec-FR-322")]
fn a_fake_catalog_entry_makes_the_catalog_check_fail_naming_it() {
    let mut catalog = catalog_identities();
    let fake = "filament.op.conformance.nonexistent".to_owned();
    assert!(catalog.insert(fake.clone()), "the fake entry is new");
    let panic = std::panic::catch_unwind(|| assert_catalog_has_sources(&catalog))
        .expect_err("the check of every_catalog_operation_has_a_source fails");
    let message = panic.downcast_ref::<String>().cloned().unwrap_or_default();
    assert!(
        message.contains(&fake),
        "the failure names the entry: {message}"
    );
}

/// Operation bodies are emitted from source, so QSL-1899 is not an unproduced
/// entry.
#[test]
#[trace("FSpec-FR-322")]
fn operation_bodies_are_emitted_from_source() {
    let (_, package) = compiled_cases()
        .iter()
        .find(|(case, _)| case.name == "object-contract")
        .expect("the object-contract case exists");
    assert!(
        package["operation_bodies"]
            .as_array()
            .is_some_and(|rows| !rows.is_empty()),
        "the object-contract case emits an operation body row"
    );
    assert!(
        UNPRODUCED
            .iter()
            .all(|entry| entry.id != "operation-bodies"),
        "operation bodies are produced and not listed"
    );
}

/// Each probe still behaves as its entry says: its pinned refusal or its
/// admission is unchanged, and it does not emit the item. A change fails the
/// entry by id.
#[test]
#[trace("FSpec-FR-322")]
fn listed_entries_are_still_unproduced() {
    let changed: Vec<_> = UNPRODUCED
        .iter()
        .filter_map(|entry| probe_verdict(entry).err().map(|why| (entry.id, why)))
        .collect();
    assert!(
        changed.is_empty(),
        "listed entries whose probe changed; re-key, remove or add a case: {changed:#?}"
    );
}

/// An unprobed entry carries no source, and every other entry has the source
/// its expectation is judged on.
#[test]
fn a_probe_has_a_source_exactly_when_it_is_judged() {
    for entry in UNPRODUCED {
        match &entry.probe.expect {
            Expect::Unprobed => assert!(
                entry.probe.source.is_empty(),
                "{} is unprobed and carries no source",
                entry.id
            ),
            _ => assert!(
                !entry.probe.source.is_empty(),
                "{} is judged by a probe without a source",
                entry.id
            ),
        }
    }
}

/// The repository-wide guard: no checked-in `.native` source that
/// `corpus_packages` admits emits a listed operation or form, whether or not it
/// is one of the cases.
#[test]
#[trace("FSpec-FR-322")]
fn no_source_emits_a_listed_id() {
    let hits: Vec<_> = corpus_packages()
        .iter()
        .flat_map(|(name, package)| {
            let operations = emitted_operations(package);
            let forms = emitted_forms(package);
            UNPRODUCED
                .iter()
                .filter(move |entry| operations.contains(entry.id) || forms.contains(entry.id))
                .map(move |entry| (entry.id, name.clone()))
        })
        .collect();
    assert!(
        hits.is_empty(),
        "listed ids that checked-in sources now emit; remove them and add cases: {hits:#?}"
    );
    assert!(
        corpus_packages().len() > 100,
        "the corpus sweep admitted too few sources to guard anything"
    );
    assert!(
        corpus_packages()
            .iter()
            .any(|(name, _)| name == "fsl-replay/tests/fixtures/ieee_float/to_rational.native"),
        "the corpus sweep reaches sources outside the case, corpus and example directories"
    );
}

/// FR-350-AC-24, FR-350-AC-25: every published catalog operation and node form
/// is emitted by a checked-in native case or is listed with a ticket key. The
/// listed entries are printed; `FSPEC_FULL_QUALIFICATION` fails the run while
/// any of them remains.
#[test]
#[trace(
    "TC-3218",
    "FR-350-AC-24",
    "FR-350-AC-25",
    "FSpec-FR-322-AC-659",
    "FSpec-TC-2091"
)]
fn conformance_catalog_source_coverage() {
    let catalog = catalog_identities();
    for (case, package) in compiled_cases() {
        assert_producers(case, &catalog, package);
    }
    let run = run_list(
        UNPRODUCED,
        &published(),
        &produced(),
        std::env::var_os("FSPEC_FULL_QUALIFICATION").is_some(),
    );
    for line in &run.summary {
        println!("{line}");
    }
    assert!(
        run.failures.is_empty(),
        "the unproduced list fails the run: {:#?}",
        run.failures
    );
}

/// The entry of the checked-in list for `id`.
fn listed(id: &str) -> Unproduced {
    *UNPRODUCED
        .iter()
        .find(|entry| entry.id == id)
        .unwrap_or_else(|| panic!("{id} is listed"))
}

/// An entry with no probe, for altering a copy of the list.
fn unprobed(id: &'static str) -> Unproduced {
    Unproduced {
        id,
        keys: &["QSL-2051"],
        probe: Probe {
            source: "",
            detect: Detect::Admitted,
            expect: Expect::Unprobed,
        },
    }
}

/// A copy of the checked-in list with `entry` added.
fn list_with(entry: Unproduced) -> Vec<Unproduced> {
    let mut list = UNPRODUCED.to_vec();
    list.push(entry);
    list
}

/// A copy of the checked-in list without `id`.
fn list_without(id: &str) -> Vec<Unproduced> {
    assert_eq!(listed(id).id, id);
    UNPRODUCED
        .iter()
        .filter(|entry| entry.id != id)
        .copied()
        .collect()
}

/// A copy of the checked-in list with the keys of `id` replaced.
fn list_rekeyed(id: &str, keys: &'static [&'static str]) -> Vec<Unproduced> {
    assert_eq!(listed(id).id, id);
    UNPRODUCED
        .iter()
        .map(|entry| {
            if entry.id == id {
                Unproduced { keys, ..*entry }
            } else {
                *entry
            }
        })
        .collect()
}

/// FR-350-AC-24: an item leaves the list only when a case covers it. The
/// `ordered-set-drop-first` case is taken away and its operation listed in its
/// place; dropping the entry without the case then fails, and so does keeping
/// the entry once the case is back.
#[test]
#[trace("TC-3218", "FR-350-AC-24")]
fn the_unproduced_list_shrinks_only_by_a_covering_case() {
    const ITEM: &str = "filament.op.collection.ordered_set.drop_first";
    let without_case: BTreeSet<String> = compiled_cases()
        .iter()
        .filter(|(case, _)| case.name != "ordered-set-drop-first")
        .flat_map(|(_, package)| emitted_items(package))
        .chain(model_unit_produced_forms().iter().cloned())
        .collect();
    let with_case = produced();
    let listing_it = list_with(unprobed(ITEM));
    let failures = |list: &[Unproduced], produced: &BTreeSet<String>| {
        run_list(list, &published(), produced, false).failures
    };

    assert_eq!(failures(&listing_it, &without_case), []);
    assert_eq!(
        failures(UNPRODUCED, &without_case),
        [ListFailure::Unlisted(ITEM.to_owned())]
    );
    assert_eq!(
        failures(&listing_it, &with_case),
        [ListFailure::Stale(ITEM)]
    );
    assert_eq!(failures(UNPRODUCED, &with_case), []);
}

/// FR-350-AC-25: removing the entry of an unproduced item or feature, listing a
/// produced one, and blanking or garbling a key each fail the run, naming it.
#[test]
#[trace("TC-3218", "FR-350-AC-25")]
fn each_alteration_of_the_unproduced_list_fails_naming_the_entry() {
    const FEATURE: &str = "source-declared-object-navigation";
    let published = published();
    let produced = produced();
    let failures = |list: &[Unproduced]| run_list(list, &published, &produced, false).failures;

    assert_eq!(failures(UNPRODUCED), []);
    for removed in [FEATURE].iter().chain(FEATURES) {
        assert_eq!(
            failures(&list_without(removed)),
            [ListFailure::Unlisted((*removed).to_owned())]
        );
    }
    for stale in [
        "filament.op.boolean.not",
        "composite_type/option",
        "value/map_value",
    ] {
        assert_eq!(
            failures(&list_with(unprobed(stale))),
            [ListFailure::Stale(stale)]
        );
    }
    assert_eq!(
        failures(&list_rekeyed(FEATURE, &[])),
        [ListFailure::BadKey {
            id: FEATURE,
            key: None
        }]
    );
    let malformed: [&'static [&'static str]; 4] =
        [&[""], &["IR-"], &["ir-1491"], &["cd0c8ef67e5d"]];
    for keys in malformed {
        assert_eq!(
            failures(&list_rekeyed(FEATURE, keys)),
            [ListFailure::BadKey {
                id: FEATURE,
                key: Some(keys[0])
            }]
        );
    }
    assert_eq!(
        failures(&list_with(unprobed("filament.op.conformance.nonexistent"))),
        [ListFailure::Unknown("filament.op.conformance.nonexistent")]
    );
    assert_eq!(
        failures(&list_with(listed(FEATURE))),
        [ListFailure::Duplicate(FEATURE)]
    );
}

/// FR-350-AC-25: a listed entry passes the default run and is in its summary;
/// full qualification fails while any entry remains, and passes an empty list.
#[test]
#[trace("TC-3218", "FR-350-AC-25")]
fn a_listed_entry_is_summarised_and_fails_only_full_qualification() {
    let list = [listed("float-record-equality")];
    let published = BTreeSet::from(["float-record-equality".to_owned()]);
    let produced = BTreeSet::new();
    let summary = ["pending (IR-1320, STD-654): catalog-source: float-record-equality"];

    let default_run = run_list(&list, &published, &produced, false);
    assert_eq!(default_run.summary, summary);
    assert_eq!(default_run.failures, []);

    let full_run = run_list(&list, &published, &produced, true);
    assert_eq!(full_run.summary, summary);
    assert_eq!(
        full_run.failures,
        [ListFailure::Unqualified(vec![
            "filament.op.collection.index",
            "float-record-equality",
        ])]
    );

    let empty = run_list(&[], &BTreeSet::new(), &BTreeSet::new(), true);
    assert_eq!(empty.failures, []);
}

/// Two different documents declaring one identity leave it unsupplied, in
/// either order; a repeated document supplies it once.
#[test]
fn an_identity_two_documents_declare_is_not_pooled() {
    let plain: &[u8] = include_bytes!("../../../tests/fixtures/spine-model.semantic-ir.json");
    let related: &[u8] =
        include_bytes!("../../../tests/fixtures/spine-model-relationship.semantic-ir.json");
    assert_ne!(plain, related);

    for alone in [plain, related] {
        let pool = pool_of([alone, alone]);
        assert_eq!(pool.keys().collect::<Vec<_>>(), ["acme/orders"]);
        let supplied = pool
            .get("acme/orders")
            .expect("the repeated package is supplied")
            .tree();
        let original: Value = serde_json::from_slice(alone).expect("the source is JSON");
        assert_eq!(supplied, &original);
    }
    assert!(pool_of([plain, related]).keys().next().is_none());
    assert!(pool_of([related, plain, plain]).keys().next().is_none());
    assert!(model_pool().get("acme/orders").is_none());
}

/// The named unproduced owners are all listed with their keys.
#[test]
fn the_named_unproduced_owners_are_listed_with_their_keys() {
    let keyed = |id: &str| {
        UNPRODUCED
            .iter()
            .find(|entry| entry.id == id)
            .unwrap_or_else(|| panic!("{id} is listed"))
            .keys
    };
    assert_eq!(keyed("source-declared-object-navigation"), ["QSL-3047"]);
}

/// Only the filed tickets own an unproduced entry.
#[test]
#[trace("FR-350-AC-25")]
fn listed_keys_are_among_the_filed_set() {
    const FILED: &[&str] = &[
        "IR-1320", "QSL-2806", "QSL-3047", "QSL-3049", "QSL-3051", "QSL-3053", "QSL-3054",
        "QSL-4235", "STD-654",
    ];
    let outside: Vec<_> = UNPRODUCED
        .iter()
        .flat_map(|entry| entry.keys.iter().map(move |key| (entry.id, *key)))
        .filter(|(_, key)| !FILED.contains(key))
        .collect();
    assert!(
        outside.is_empty(),
        "keys outside the filed set: {outside:?}"
    );
}

/// FSpec FR-828-AC-7 and FR-322-AC-480: the package holds one `step_read`
/// node per (field, node) however often the source reads it, and one
/// `step_identity_type` node per kind; it is admitted by the contract-model
/// validator, which joins each carrier to its target and identity type.
#[test]
#[trace("FSpec-FR-828-AC-7", "FSpec-FR-322-AC-480")]
fn a_step_read_is_one_node_per_field_and_node_and_one_type_per_kind() {
    let case = supplied!(
        "step-read",
        Supplies::NOTHING,
        &[],
        &[
            ("protocol", "step_read"),
            ("protocol", "step_identity_type")
        ]
    );
    let package = compile_and_read(&case);
    let count = |form: &str| {
        graph_nodes(&package)
            .iter()
            .filter(|node| {
                node["node_tag"] == "protocol" && node["semantic_form"].as_str() == Some(form)
            })
            .count()
    };
    // `delivery(Rcv)` is read twice in the source: four distinct reads.
    assert_eq!(count("step_read"), 4);
    assert_eq!(count("step_identity_type"), 3);

    let nodes = graph_nodes(&package);
    for read in nodes
        .iter()
        .filter(|node| node["semantic_form"] == "step_read")
    {
        // The carrier's id path is `protocol/step_read/<field>/<target>`, the
        // read depends on exactly its target, its type is the option type
        // node, and it holds one expression occurrence per source read.
        let field = read["body"]["field"].as_str().expect("field");
        let target = &read["body"]["target"];
        assert_eq!(read["body"]["term"], "step-read");
        let head = |id: &Value, n: usize| id["path"].as_array().expect("path")[..n].to_vec();
        assert_eq!(
            head(&read["node_id"], 3),
            vec![
                serde_json::json!("protocol"),
                serde_json::json!("step_read"),
                serde_json::json!(field)
            ]
        );
        assert_eq!(read["dependencies"], serde_json::json!([target]));
        assert_eq!(
            head(&read["semantic_type"], 2),
            vec![
                serde_json::json!("composite_type"),
                serde_json::json!("option")
            ]
        );
        let expected = match field {
            "delivery" => "Rcv",
            "effect" => "Paid",
            _ => read["body"]["target"]["path"][3].as_str().expect("name"),
        };
        assert_eq!(target["path"][3], expected);
        assert!(read["occurrences"]
            .as_array()
            .expect("occurrences")
            .iter()
            .all(|occurrence| occurrence["role"] == "expression"));
    }

    // The twice-read `delivery(Rcv)` is one node with both occurrences.
    let delivery: Vec<&Value> = nodes
        .iter()
        .filter(|node| node["semantic_form"] == "step_read" && node["body"]["field"] == "delivery")
        .collect();
    assert_eq!(delivery.len(), 1);
    assert_eq!(delivery[0]["occurrences"].as_array().map(Vec::len), Some(2));

    // Compiling again gives the same node ids.
    let again = compile_and_read(&case);
    let ids = |package: &Value| -> BTreeSet<String> {
        graph_nodes(package)
            .iter()
            .filter(|node| node["node_tag"] == "protocol")
            .map(|node| node["node_id"].to_string())
            .collect()
    };
    assert_eq!(ids(&package), ids(&again));
}
