// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-740 "Source objects": the package route's probabilistic model over a
//! package whose random parameters and workloads are declared on source
//! object types, read from the emitted bytes alone (QSL-2716). The route is
//! given no source package: it rebuilds them from the package's source-object
//! rows. Model input retains projected declarations and receiver effects
//! alongside random parameters and workloads. Population names remain in
//! their admitted source-object identity rows.

use crate::support::route;
use filament_checked::model::probabilistic::CheckedProbabilisticModel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
use fsl_package::{
    BarePackage, BareSupply, CheckedPackage, EmitLimits, SourceModelFault, V2ReadLimits,
};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_units, ModelPackageInput};
use ix_trace_rs::trace;
use std::collections::BTreeMap;

mod input_preparation;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.model.complete/v1\";\n\
    profile t = \"filament.temporal.complete/v1\";\n\
    dimension Time; unit ms : Time = rational(1, 1);\n";

/// The units of one package named `package`, through S3: each is the source
/// identity and the text after [`HEADER`]'s declarations, which the first
/// unit alone makes.
fn checked_units(package: &str, units: &[(&str, &str)]) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let units: Vec<_> = units
        .iter()
        .enumerate()
        .map(|(at, (identity, text))| {
            let header: String = HEADER
                .lines()
                .take(if at == 0 { usize::MAX } else { 3 })
                .map(|line| format!("{line}\n"))
                .collect();
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                fsl_foundation::SourceIdentity::new("agent-ix", *identity),
                "program.native",
                format!("{header}{text}").as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("the source parses");
            assert_eq!(parsed.diagnostics(), []);
            let unit = fsl_forms::build_unit(&parsed).expect("the forms build");
            (parsed.source().reference().clone(), unit)
        })
        .collect();
    let selections: Vec<_> = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect();
    let selected = admit_units(
        &selections,
        &packages(),
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("empty selected models admit");
    let mut declarations = PackageDeclarations::assemble_units(
        package.to_owned(),
        units,
        selected,
        Vec::new(),
        fsl_semantics::check::AssemblyLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the package assembles");
    let _pending = declarations
        .link_dispatch(
            Default::default(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .map(CheckedPackage::link)
        .unwrap_or_else(|refusals| panic!("S3 admits the units: {refusals:?}"))
}

/// `body` as the one unit of the package `source-object-probabilistic`.
fn checked(body: &str) -> CheckedPackage {
    checked_units("source-object-probabilistic", &[("test:source", body)])
}

fn packages() -> ModelPackageInput {
    fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("an empty package input")
}

/// Runs `check` over `package`'s bytes read back with no source package given.
fn through_the_route<T>(
    name: &str,
    package: &CheckedPackage,
    check: impl FnOnce(&BarePackage<'_>) -> T,
) -> T {
    through_doctored_rows(name, package, |rows| rows, check)
}

/// [`through_the_route`] over identity rows whose file text `doctor` changed.
fn through_doctored_rows<T>(
    name: &str,
    package: &CheckedPackage,
    doctor: impl FnOnce(String) -> String,
    check: impl FnOnce(&BarePackage<'_>) -> T,
) -> T {
    let inputs = packages();
    let read = fsl_package::read_evaluation_package(
        package,
        fsl_semantics::library::LibraryName::new(name).expect("a library name"),
        &inputs,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("the package emits and its bytes are admitted");
    let admitted = read.admitted();
    let (witness_bounds, witness_storage) = V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let rows = fsl_package::identity_rows(read.emission(), admitted, &witness_bounds, &witness_storage)
        .expect("the identity rows join the package");
    let text = String::from_utf8(
        rows.to_bytes(
            admitted,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the rows write"),
    )
    .expect("the rows are text");
    let rows =
        fsl_package::ReadIdentityRows::read(doctor(text).as_bytes(), admitted, &witness_bounds, &witness_storage)
            .expect("the doctored rows still join the package");
    let bare = BarePackage::new(admitted)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("the bytes view admits its supply");
    check(&bare)
}

/// The probabilistic model the package route rebuilds over `package`.
fn rebuilt(
    name: &str,
    package: &CheckedPackage,
) -> Result<CheckedProbabilisticModel, PendingPackageForm> {
    through_the_route(name, package, |bare| {
        PackageModelInput::source_object_probabilistic_model(
            bare,
            &packages(),
            ModelNormalizationLimits::default(),
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
    })
}

/// Asserts `rebuilt` holds the random parameters and workloads `source`
/// checked: the same operations (by key, declaring type and name), positions,
/// types, support and weights.
fn assert_equal_to_s3(rebuilt: &CheckedProbabilisticModel, source: &CheckedProbabilisticModel) {
    assert_eq!(
        rebuilt.random_parameters().len(),
        source.random_parameters().len()
    );
    for expected in source.random_parameters() {
        let found = rebuilt
            .random_parameter(expected.operation().key(), expected.parameter())
            .expect("the random parameter is rebuilt");
        assert_eq!(found.operation().key(), expected.operation().key());
        assert_eq!(
            found.operation().declaring(),
            expected.operation().declaring()
        );
        assert_eq!(found.operation().name(), expected.operation().name());
        assert_eq!(found.position(), expected.position());
        assert_eq!(found.value_type(), expected.value_type());
        assert_eq!(
            format!("{:?}", found.support()),
            format!("{:?}", expected.support())
        );
    }
    for expected in source.workloads() {
        let found = rebuilt
            .workload(expected.name())
            .expect("the workload is rebuilt");
        assert_eq!(found.operations().len(), expected.operations().len());
        for (expected, expected_weight) in expected.operations() {
            let (operation, weight) = found
                .operations()
                .iter()
                .find(|(operation, _)| operation.key() == expected.key())
                .expect("the operation is weighted");
            assert_eq!(operation.declaring(), expected.declaring());
            assert_eq!(operation.name(), expected.name());
            assert_eq!(weight, expected_weight);
        }
    }
}

/// FR-740-AC-6: the package route rebuilds the random parameter and the
/// workload declared on a source object from the emitted bytes alone, with
/// the AC's literal `k: Int[1, 3]`: probabilities `1/4` and `3/4`, equal to
/// the records S3 checked.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_package_route_rebuilds_a_source_random_parameter_and_workload() {
    let package = checked(
        "object O { n: Integer; operation step(k: Int[1, 3]) modifies self.n; }\n\
         random O::step(k) ~ { 1: 1, 3: 3 };\n\
         workload W on O { weight O::step = 1; }\n",
    );
    let model = rebuilt("source-object-probabilistic", &package)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, package.checked().probabilistic_model());
    let [random] = model.random_parameters() else {
        panic!("one random parameter rebuilt");
    };
    let probabilities: Vec<_> = random
        .support()
        .iter()
        .map(|support| crate::kernel::rational_text(support.probability()))
        .collect();
    assert_eq!(probabilities, ["1/4", "3/4"]);
}

/// FR-740-AC-6: a Boolean parameter and a workload on a source subtype that
/// weighs an inherited operation rebuild equal to S3's.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_package_route_rebuilds_a_boolean_parameter_and_an_inheriting_workload() {
    let package = checked(
        "object Base { n: Integer; operation clear() modifies self.n; }\n\
         object Switch extends Base { operation choose(bit: Boolean) modifies self.n; }\n\
         random Switch::choose(bit) ~ { true: 1, false: 3 };\n\
         workload Input on Switch { weight Switch::choose = 1; weight Base::clear = 0; }\n",
    );
    let model = rebuilt("source-object-probabilistic", &package)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, package.checked().probabilistic_model());
    assert_eq!(
        model.workload("Input").expect("rebuilt").operations().len(),
        2
    );
}

/// FR-740-AC-6: a package of two units, each declaring objects, rebuilds each
/// unit's random parameter and workload under the source identity S3 gives
/// that unit (`source/<package>` and `source/<package>/1`), for a package
/// name that holds path separators.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_package_route_rebuilds_each_unit_of_a_package_under_its_own_source_identity() {
    let name = "acme/v/2";
    let package = checked_units(
        name,
        &[
            (
                "test:first",
                "object A { n: Integer; operation t(k: Int[1, 3]) modifies self.n; }\n\
                 random A::t(k) ~ { 1: 1, 3: 3 };\n\
                 workload WA on A { weight A::t = 1; }\n",
            ),
            (
                "test:second",
                "object B { n: Integer; operation u(k: Int[1, 3]) modifies self.n; }\n\
                 random B::u(k) ~ { 1: 3, 3: 1 };\n\
                 workload WB on B { weight B::u = 1; }\n",
            ),
        ],
    );
    let source = package.checked().probabilistic_model();
    let model = rebuilt(name, &package)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, source);
    let identities: Vec<_> = source
        .random_parameters()
        .iter()
        .map(|random| random.operation().key().package.clone())
        .collect();
    assert_eq!(
        identities,
        ["source/acme/v/2".to_owned(), "source/acme/v/2/1".to_owned()]
    );
}

/// FR-740-AC-6: a Text and a Decimal parameter of an operation a workload
/// weighs read back from their type nodes, equal to S3's.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_package_route_rebuilds_a_workload_over_text_and_decimal_parameters() {
    let package = checked(
        "object O { n: Integer; operation step(t: Text[0, 8; nfc], d: Decimal[0, 100; 2, 2; exact]) \
         modifies self.n; }\n\
         workload W on O { weight O::step = 1; }\n",
    );
    let model = rebuilt("source-object-probabilistic", &package)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, package.checked().probabilistic_model());
}

/// A workload that names an operation with an unread parameter type is
/// refused at that row, even when the object also has a supported operation.
#[test]
fn a_probabilistic_node_over_an_unread_parameter_type_is_refused_at_the_row() {
    let unread =
        "object O { n: Integer; operation odd(r: Option<Float64[nearest-even]>) modifies self.n; \
                  operation plain(k: Int[1, 3]) modifies self.n; }\n";
    let kept = checked(&format!("{unread}random O::plain(k) ~ {{ 1: 1, 3: 3 }};\n"));
    let model = rebuilt("source-object-probabilistic", &kept)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, kept.checked().probabilistic_model());

    let named = checked(&format!(
        "{unread}workload W on O {{ weight O::odd = 1; weight O::plain = 1; }}\n"
    ));
    let Err(PendingPackageForm::SourceModel(fault)) =
        rebuilt("source-object-probabilistic", &named)
    else {
        panic!("the route refuses the unread parameter");
    };
    assert!(matches!(
        fault.as_ref(),
        SourceModelFault::UnreadParameter { operation, parameter, .. }
            if operation == "O::odd" && parameter == "r"
    ));
    through_the_route("source-object-probabilistic", &named, |bare| {
        let node = bare
            .first_unread_model_form()
            .map(|(_, node)| node.clone())
            .expect("the package holds a source object row");
        assert_eq!(fault.node(), Some(&node));
    });
}

/// FR-740-AC-6: the model-check input retains source-object declarations with
/// their population, receiver effects and probabilistic descriptors. The
/// admitted identity row separately preserves the population's wire identity.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_model_check_input_retains_source_object_declarations_and_effects() {
    let package = checked(
        "object O { n: Int[0, 3]; population os; operation step(k: Int[1, 3]) modifies self.n; }\n\
         random O::step(k) ~ { 1: 1, 3: 3 };\n\
         workload W on O { weight O::step = 1; }\n",
    );
    through_the_route("source-object-probabilistic", &package, |bare| {
        let input = PackageModelInput::of_bounded(
            bare,
            &packages(),
            ModelNormalizationLimits::default(),
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("the carried source-object declarations admit");
        let owners = input
            .refinement_model()
            .normalized_models()
            .expect("the original normalized owners are retained");
        let [owner] = owners else {
            panic!("one retained source model, found {}", owners.len())
        };
        assert!(owner.source, "the retained owner is source-owned");
        let table = fsl_semantics::model::state::ModelDeclarationTable::from_view(owner.view());
        let [source] = package.source_packages() else {
            panic!("one original source model")
        };
        assert_eq!(table.selection, source.model_selection);
        let expected: BTreeMap<_, _> = source
            .records
            .iter()
            .filter(|record| {
                matches!(
                    record,
                    fsl_semantics::model::domain_package::DomainPackageRecord::ObjectType(_)
                        | fsl_semantics::model::domain_package::DomainPackageRecord::FieldMember(_)
                        | fsl_semantics::model::domain_package::DomainPackageRecord::Population(_)
                        | fsl_semantics::model::domain_package::DomainPackageRecord::OperationMember(_)
                )
            })
            .map(|record| (record.key().clone(), record.clone()))
            .collect();
        assert_eq!(
            expected.len(),
            4,
            "the exact object, field, population and operation"
        );
        assert_eq!(table.records, expected);
        let objects: Vec<_> = table.object_types().collect();
        let [(object, identity)] = objects.as_slice() else {
            panic!("one retained object type")
        };
        assert_eq!(object.node, "ix://source/source-object-probabilistic/O");
        let [row] = bare
            .supply()
            .expect("the admitted supply")
            .identities
            .source_objects()
        else {
            panic!("one authenticated source-object identity row");
        };
        assert_eq!(row.source_identity.as_ref(), "O");
        let [population] = row.populations.as_slice() else {
            panic!("the authored population remains in its identity row");
        };
        assert_eq!(population.name.as_ref(), "os");
        assert!(!population.symmetric);
        let consumer = input.input();
        assert_eq!(
            consumer.model_selections,
            std::slice::from_ref(&table.selection)
        );
        let steps = consumer.operations.declared_by(identity.clone());
        assert_eq!(
            steps.len(),
            1,
            "the simulation table retains exactly the declared step"
        );
        let step = &steps[0];
        assert_eq!(step.name(), "step");
        let step_key = filament_checked::key::DeclarationKey {
            package: object.package.clone(),
            node: format!("{}/step", object.node),
        };
        let Some(fsl_semantics::model::domain_package::DomainPackageRecord::OperationMember(
            declared,
        )) = table.records.get(&step_key)
        else {
            panic!("the exact original step declaration is retained");
        };
        assert_eq!(&declared.owner, *object);
        assert_eq!(step.effect(), &declared.effect);
        assert_eq!(
            step.effect().receiver_modifies,
            vec![filament_checked::key::DeclarationKey {
                package: object.package.clone(),
                node: format!("{}/n", object.node),
            }]
        );
        assert!(step.effect().modifies.is_empty());
        assert!(step.effect().creates.is_empty());
        assert!(step.effect().deletes.is_empty());
        assert_equal_to_s3(
            consumer.probabilistic,
            package.checked().probabilistic_model(),
        );
    });
    let model = rebuilt("source-object-probabilistic", &package)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, package.checked().probabilistic_model());
}

/// FR-740-AC-6: an operation identity that is not `<type>::<operation>` is
/// refused at the row's node.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn a_malformed_source_operation_identity_is_refused_at_the_row() {
    let package = checked(
        "object O { n: Integer; operation step(k: Int[1, 3]) modifies self.n; }\n\
         random O::step(k) ~ { 1: 1, 3: 3 };\n",
    );
    let name = "source-object-probabilistic";
    let Err(PendingPackageForm::SourceModel(fault)) = through_doctored_rows(
        name,
        &package,
        |text| {
            // The object lists a second, malformed operation identity beside
            // the valid one: `operation_bodies` still holds exactly one row
            // for each valid operation, so the supply joins, and the refusal
            // lands at the malformed row.
            let mut file: serde_json::Value =
                serde_json::from_str(&text).expect("the rows are JSON");
            for object in file["source_objects"].as_array_mut().expect("object rows") {
                let operations = object["operations"].as_array_mut().expect("operations");
                let mut malformed = operations[0].clone();
                malformed["identity"] = "Ostep".into();
                operations.push(malformed);
            }
            file.to_string()
        },
        |bare| {
            PackageModelInput::source_object_probabilistic_model(
                bare,
                &packages(),
                ModelNormalizationLimits::default(),
                &crate::support::route::bounds(),
                &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
            )
        },
    ) else {
        panic!("the route refuses the malformed operation identity");
    };
    assert!(matches!(
        fault.as_ref(),
        SourceModelFault::MalformedOperation { identity, .. } if identity == "Ostep"
    ));
}

/// FR-740-AC-6: a collection-valued scalar parameter rebuilds with the
/// multiplicity, presence and key S3's record gives it, which the element
/// type alone does not carry: the row names the whole collection type's
/// node.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_package_route_rebuilds_the_multiplicity_of_a_collection_parameter() {
    use fsl_semantics::model::domain_package::DomainPackageRecord;
    let package = checked(
        "object O { n: Integer; operation step(ks: Set<Int[1, 3]>[0, 2], k: Int[1, 3]) \
         modifies self.n; }\n\
         workload W on O { weight O::step = 1; }\n",
    );
    let parameters = |packages: &[fsl_semantics::model::domain_package::DomainPackage]| {
        packages
            .iter()
            .flat_map(|package| &package.records)
            .filter_map(|record| match record {
                DomainPackageRecord::OperationMember(operation) => Some(
                    operation
                        .parameters
                        .iter()
                        .map(|parameter| {
                            (
                                parameter.key.clone(),
                                parameter.multiplicity,
                                parameter.presence,
                            )
                        })
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let expected = parameters(package.source_packages());
    assert_eq!(expected.len(), 1);
    assert_eq!(expected[0].len(), 2);
    assert_ne!(expected[0][0].1, expected[0][1].1);
    through_the_route("source-object-probabilistic", &package, |bare| {
        let model = bare
            .source_model(&route::bounds(), &route::builder(route::STORAGE_BYTES))
            .expect("the rows describe the source model");
        assert_eq!(parameters(&model.packages), expected);
    });
}

/// FR-740-AC-6: each collection kind and element type a source operation
/// parameter spells rebuilds, from the emitted bytes, with the key,
/// multiplicity, presence and value type S3's record gives it.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn the_package_route_rebuilds_every_collection_kind_of_a_parameter() {
    use fsl_semantics::model::domain_package::DomainPackageRecord;
    let parameters = |packages: &[fsl_semantics::model::domain_package::DomainPackage]| {
        packages
            .iter()
            .flat_map(|package| &package.records)
            .filter_map(|record| match record {
                DomainPackageRecord::OperationMember(operation) => Some(
                    operation
                        .parameters
                        .iter()
                        .map(|parameter| {
                            (
                                parameter.key.clone(),
                                parameter.multiplicity,
                                parameter.presence,
                                parameter
                                    .value_type
                                    .identity(
                                        &route::bounds(),
                                        &route::builder(route::STORAGE_BYTES),
                                    )
                                    .expect("the route bounds admit the type identity"),
                            )
                        })
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    for (spelling, unbounded) in [
        ("Bag<Int[1, 3]>[0, 2]", false),
        ("Sequence<Int[1, 3]>[1, 4]", false),
        ("OrderedSet<Int[1, 3]>[0, 3]", false),
        ("Sequence<Text[0, 8; nfc]>[0, 2]", false),
        ("Set<Decimal[0, 100; 2, 2; exact]>[0, 2]", false),
        ("Sequence<Integer>", true),
    ] {
        let package = checked(&format!(
            "object O {{ n: Integer; operation step(ks: {spelling}) modifies self.n; }}\n\
             workload W on O {{ weight O::step = 1; }}\n"
        ));
        let expected = parameters(package.source_packages());
        assert_eq!(expected.len(), 1, "{spelling}");
        assert_eq!(expected[0].len(), 1, "{spelling}");
        assert_eq!(expected[0][0].1.upper.is_none(), unbounded, "{spelling}");
        through_the_route("source-object-probabilistic", &package, |bare| {
            let model = bare
                .source_model(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .expect("the rows describe the source model");
            assert_eq!(parameters(&model.packages), expected, "{spelling}");
        });
    }
}

/// Every operation parameter record the source packages hold.
fn parameter_records(
    packages: &[fsl_semantics::model::domain_package::DomainPackage],
) -> Vec<fsl_semantics::model::domain_package::OperationParameterRecord> {
    use fsl_semantics::model::domain_package::DomainPackageRecord;
    packages
        .iter()
        .flat_map(|package| &package.records)
        .filter_map(|record| match record {
            DomainPackageRecord::OperationMember(operation) => Some(&operation.parameters),
            _ => None,
        })
        .flatten()
        .cloned()
        .collect()
}

/// A unit whose one operation takes a parameter of the type `spelling`, which
/// a workload weighs; `support`, when given, declares the parameter random.
fn with_parameter_type(spelling: &str, support: Option<&str>) -> CheckedPackage {
    let random = support.map_or_else(String::new, |support| {
        format!("random O::step(p) ~ {{ {support} }};\n")
    });
    checked(&format!(
        "enum Tier {{ Gold, Standard }}\n\
         record Point {{ x: Integer; }}\n\
         type Small = Int[1, 3];\n\
         object O {{ n: Integer; operation step(p: {spelling}) modifies self.n; }}\n\
         {random}\
         workload W on O {{ weight O::step = 1; }}\n"
    ))
}

/// FR-740-AC-6: a parameter type the route rebuilds is the one S3's record
/// holds, with its bounds, its layers and the object type it references, and
/// the probabilistic model builds over it. The Boolean, integer, enum and
/// `Quantity<ms>` rows also declare the parameter random. Of the others, S3
/// refuses a string literal as a `Text` support and a reference as any
/// support, the writer emits no `Decimal` distribution, and a record,
/// `Option`, collection or map has no literal to write.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn a_rebuilt_parameter_type_equals_s3s_with_its_bounds() {
    const BITS: Option<&str> = Some("true: 1, false: 3");
    const NUMBERS: Option<&str> = Some("1: 1, 3: 3");
    for (spelling, support) in [
        ("Boolean", BITS),
        ("Integer", NUMBERS),
        ("Int[1, 3]", NUMBERS),
        ("Small", NUMBERS),
        ("Text[0, 8; nfc]", None),
        ("Decimal[0, 100; 2, 2; exact]", None),
        ("Tier", Some("Tier::Gold: 1, Tier::Standard: 3")),
        ("Point", None),
        ("Reference<O>", None),
        ("Option<Int[1, 3]>", None),
        ("Option<Reference<O>>", None),
        ("Option<Set<Text[0, 8; nfc]>[0, 2]>", None),
        ("Sequence<Reference<O>>[0, 2]", None),
        ("Sequence<Set<Int[1, 3]>[0, 2]>[1, 2]", None),
        ("Set<Option<Small>>[0, 2]", None),
        ("Map<String, Integer>[0, 4]", None),
        ("Option<Map<String, Int[1, 3]>[0, 2]>", None),
        ("Sequence<Map<String, Integer>[0, 2]>[0, 3]", None),
        ("Quantity<ms>", Some("1 ms: 1, 3 ms: 3")),
        ("Option<Quantity<ms>>", None),
        ("Sequence<Quantity<ms>>[0, 2]", None),
        ("Quantity<ms^2>", None),
        ("Set<Quantity<ms^2>>[0, 2]", None),
    ] {
        let package = with_parameter_type(spelling, support);
        let source = package.checked().probabilistic_model();
        assert_eq!(
            source.random_parameters().len(),
            usize::from(support.is_some()),
            "{spelling}"
        );
        assert_eq!(source.workloads().len(), 1, "{spelling}");
        let expected = parameter_records(package.source_packages());
        assert_eq!(expected.len(), 1, "{spelling}");
        through_the_route("source-object-probabilistic", &package, |bare| {
            let model = bare
                .source_model(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .expect("the rows describe the source model");
            assert!(model.unread.is_empty(), "{spelling}: {:?}", model.unread);
            assert_eq!(parameter_records(&model.packages), expected, "{spelling}");
        });
        let model = rebuilt("source-object-probabilistic", &package)
            .unwrap_or_else(|pending| panic!("{spelling}: {pending}"));
        assert_equal_to_s3(&model, source);
    }
}

/// An unread nested float parameter type is not widened to an unbounded base;
/// its operation stays out of the source model.
#[test]
fn a_parameter_type_the_route_does_not_rebuild_is_never_widened() {
    for spelling in [
        "Option<Float64[nearest-even]>",
        "Sequence<Float32[toward-zero]>[0, 2]",
    ] {
        let package = with_parameter_type(spelling, None);
        through_the_route("source-object-probabilistic", &package, |bare| {
            let model = bare
                .source_model(&route::bounds(), &route::builder(route::STORAGE_BYTES))
                .expect("the rows describe the source model");
            assert_eq!(model.unread.len(), 1, "{spelling}");
            assert_eq!(parameter_records(&model.packages), Vec::new(), "{spelling}");
        });
    }
}

/// The unit of the field tests: `O` declares a clock field first, then an
/// integer, a bounded sequence and an optional Boolean, and `step` writes
/// the clock (FR-996-AC-1's `d: Clock; operation step() modifies self.d;`).
const FIELDS: &str = "object O { d: Clock; n: Integer; s: Sequence<Integer>[1, 3]; b: Boolean?; \
     operation step(k: Int[1, 3]) modifies self.d; }\n\
     time O dense unit ms;\n\
     random O::step(k) ~ { 1: 1, 3: 3 };\n\
     workload W on O { weight O::step = 1; }\n";

/// The source package rebuilt from the rows declares each field `O` declares
/// itself, in source order, as S3's source model records it: the clock with
/// the clock type, the integer and Boolean resolved single-valued, the
/// sequence as its element with its bounds, ordered and not unique, and the
/// optional Boolean's presence. Positions count every field, the clock
/// included.
#[test]
fn the_rebuilt_source_package_declares_each_direct_field_in_source_order() {
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Presence, ValueType};
    use fsl_semantics::model::domain_package::{
        DomainPackageRecord, FieldMemberRecord, Multiplicity, ValueTypeRef,
    };
    let package = checked(FIELDS);
    let model = through_the_route("source-object-probabilistic", &package, |bare| {
        bare.source_model(&route::bounds(), &route::builder(route::STORAGE_BYTES))
    })
    .unwrap_or_else(|fault| panic!("the rows rebuild: {fault}"));
    let [source] = model.packages.as_slice() else {
        panic!("one declaring unit");
    };
    let fields: Vec<&FieldMemberRecord> = source
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(field) => Some(field),
            _ => None,
        })
        .collect();
    let identity = "source/source-object-probabilistic";
    let key = |node: &str| DeclarationKey {
        package: identity.to_owned(),
        node: format!("ix://{identity}/{node}"),
    };
    let one = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };
    let field = |name: &str, value_type, multiplicity, presence, position| FieldMemberRecord {
        key: key(&format!("O/{name}")),
        owner: key("O"),
        value_type,
        multiplicity,
        presence,
        subsets: Vec::new(),
        redefines: None,
        position,
    };
    let expected = [
        field("d", ValueTypeRef::Clock, one, Presence::Required, 0),
        field(
            "n",
            ValueTypeRef::Resolved(crate::boxed(ValueType::Integer)),
            one,
            Presence::Required,
            1,
        ),
        field(
            "s",
            ValueTypeRef::Resolved(crate::boxed(ValueType::Integer)),
            Multiplicity {
                lower: 1,
                upper: Some(3),
                ordered: true,
                unique: false,
            },
            Presence::Required,
            2,
        ),
        field(
            "b",
            ValueTypeRef::Resolved(crate::boxed(ValueType::Boolean)),
            one,
            Presence::Optional,
            3,
        ),
    ];
    assert_eq!(fields, expected.iter().collect::<Vec<_>>());
}

/// FR-740-AC-6: an operation that writes a clock field rebuilds its random
/// parameter and workload equal to S3's: the rebuilt package declares the
/// clock field its effect names.
#[trace("TC-3012", "FR-740-AC-6")]
#[test]
fn a_source_operation_that_writes_a_clock_field_rebuilds() {
    let package = checked(FIELDS);
    let model = rebuilt("source-object-probabilistic", &package)
        .unwrap_or_else(|pending| panic!("the route rebuilds the model: {pending}"));
    assert_equal_to_s3(&model, package.checked().probabilistic_model());
}
