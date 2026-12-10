// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2776: raw transported `Reference<Clock>` data over a population the
//! unit's own source declares (FR-106-AC-90). The unit declares
//! `object Order` with a clock `c`, a stored `r: Reference<Clock>` and
//! `population orders`; no domain package is selected, so the clock places
//! carry a `SourceOwner` scope rather than a model scope.

use std::collections::BTreeMap;

use filament_exact::{Meter, Outcome, ScalarLimits, Value};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::clock_reference::identity::{
    DeclarationScope, PlaceIdentity, PlaceTemplate,
};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::support::{UnitSource, World};

const LIMITS: ScalarLimits = ScalarLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 20,
    value_occurrences: 1 << 20,
    work_units: 1 << 30,
    result_units: 1 << 30,
    projection_bytes: 1 << 30,
};

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile P = \"filament.model.complete/v1\";\n\
    profile T = \"filament.temporal.complete/v1\";\n\
    dimension Time; unit ms : Time = rational(1, 1);\n\
    time Order dense unit ms;\n\
    object Order { c: Clock; r: Reference<Clock>; population orders; }\n\
    function stored using P(o: Reference<Order>): Reference<Clock> pure { deref(o).r }\n";

fn identity() -> DocumentRef {
    DocumentRef {
        authority: "test".to_owned(),
        identity: "source-clock".to_owned(),
    }
}

fn checked() -> (CheckedPackage, ModelPackageInput) {
    let packages = ModelPackageInput::new();
    let graph = World::check_unit(
        UNIT,
        &UnitSource {
            authority: "test",
            identity: "source-clock",
            path: "source-clock.native",
        },
        &packages,
        filament_semantic_value::checking::CheckMode::Linked,
        true,
    )
    .unwrap_or_else(|refusals| panic!("the source-owned clock unit checks: {refusals:?}"));
    (CheckedPackage::link(graph), packages)
}

/// The canonical `place/v2` identity of the declared clock `c` of `owner`,
/// named by the source-owned population `orders`.
fn place_of_c(package: &CheckedPackage, owner: &str) -> String {
    place_naming(package, owner, "orders", None)
}

/// [`place_of_c`] with the identity's population declaration `population`
/// and, when given, its template scope declaration `scope`.
fn place_naming(
    package: &CheckedPackage,
    owner: &str,
    population: &str,
    scope: Option<&str>,
) -> String {
    let table = package.graph().clock_declaration_table();
    let (template, _) = table
        .entries()
        .next()
        .expect("the declared clock place of Order.c");
    let DeclarationScope::Source {
        authority,
        identity,
        declaration,
    } = template.scope.clone()
    else {
        panic!("a source-declared clock keeps its SourceOwner scope: {template:?}");
    };
    let (prefix, _) = declaration
        .rsplit_once('/')
        .expect("a qualified declaration");
    PlaceIdentity {
        population: DeclarationScope::Source {
            authority,
            identity,
            declaration: format!("{prefix}/{population}"),
        },
        owner: owner.to_owned(),
        template: PlaceTemplate {
            scope: match (scope, template.scope.clone()) {
                (
                    Some(name),
                    DeclarationScope::Source {
                        authority,
                        identity,
                        ..
                    },
                ) => DeclarationScope::Source {
                    authority,
                    identity,
                    declaration: format!("{prefix}/{name}"),
                },
                (_, original) => original,
            },
            path: template.path.clone(),
        },
        indices: Vec::new(),
    }
    .encode(filament_canonical::Limits::new(1 << 16))
    .expect("canonical identity")
}

fn snapshot(target: &str) -> BTreeMap<DocumentRef, Vec<u8>> {
    let document: Json = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "source-clock"},
        "observation": "current",
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "orders", "complete": true, "objects": [
            {"key": "o1", "type": "Order", "fields": {
                "r": {"reference": {"population": "orders", "key": target}}}},
        ]}],
    });
    BTreeMap::from([(identity(), serde_json::to_vec(&document).expect("snapshot"))])
}

fn completed(evaluation: filament_eval::Evaluation) -> Value {
    match evaluation.outcome {
        filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
        other => panic!("the stored-data call completes: {other:?}"),
    }
}

/// FR-106-AC-90: the Source route admits a raw `place/v2` identity of a
/// source-declared clock stored in a source-declared population, and reads it
/// back as the same data value.
#[trace("FR-106-AC-90")]
#[test]
fn source_route_admits_transported_clock_data_of_a_source_declared_population() {
    let (package, packages) = checked();
    let place = place_of_c(&package, "o1");
    let snapshots = snapshot(&place);
    let model = StateModel::new(
        package.graph().model_inputs(),
        package.graph().scope().types(),
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("model");
    let (state, _) = model
        .admit_initial(&snapshots, &identity(), ObservationLimits::default())
        .unwrap_or_else(|failure| panic!("the source-owned raw clock data admits: {failure:?}"));
    let observation = model
        .observation(&state, identity())
        .expect("the admitted state observes");
    let owner = observation
        .environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(
            "ix://source/fixture/orders".to_owned(),
        ))
        .expect("orders")
        .iter()
        .find(|owner| owner.object().as_str() == "o1")
        .expect("o1")
        .clone();
    let value = completed(
        package
            .call(
                &QualifiedName::unqualified("stored").expect("function"),
                vec![Value::Reference(owner)],
                &observation.environment,
                &mut Meter::new(LIMITS),
            )
            .expect("the stored-data call evaluates"),
    );
    let Value::ClockReference(reference) = value else {
        panic!("the stored r is a clock-place reference: {value:?}");
    };
    assert_eq!(reference.text(), place);
}

/// FR-106-AC-90: a Source-scope identity naming another population, or
/// another template scope, refuses `invalid_runtime_input`/`invalid-value` at
/// field `r`; the correct identity admits.
#[trace("FR-106-AC-90")]
#[test]
fn a_source_scope_identity_naming_another_population_or_scope_is_an_invalid_value() {
    let (package, packages) = checked();
    let model = StateModel::new(
        package.graph().model_inputs(),
        package.graph().scope().types(),
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("model");
    model
        .admit_initial(
            &snapshot(&place_of_c(&package, "o1")),
            &identity(),
            ObservationLimits::default(),
        )
        .expect("the correct identity admits");
    for (what, forged) in [
        (
            "another population",
            place_naming(&package, "o1", "others", None),
        ),
        (
            "another template scope",
            place_naming(&package, "o1", "orders", Some("Other")),
        ),
    ] {
        let failure = model
            .admit_initial(
                &snapshot(&forged),
                &identity(),
                ObservationLimits::default(),
            )
            .expect_err(what);
        let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = failure else {
            panic!("{what}: a typed refusal");
        };
        assert_eq!(record.catalog.code(), "invalid_runtime_input", "{what}");
        assert_eq!(record.catalog.cause(), "invalid-value", "{what}");
        assert_eq!(record.fields.get("field").map(String::as_str), Some("r"));
    }
}
