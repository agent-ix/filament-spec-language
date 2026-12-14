// SPDX-License-Identifier: AGPL-3.0-or-later
//! Time declarations resolve a model alias in their own source unit.

use crate::shared_world::{parse_unit, UnitSource};
use crate::timed_world;
use filament_checked::key::DeclarationKey;
use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::{AssemblyLimits, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_units_with_cancel;
use fsl_semantics::model::key::object_type_node_key;
use ix_trace_rs::trace;

pub(super) fn declarations(sources: [&str; 2], documents: &[&[u8]]) -> PackageDeclarations {
    let context = fsl_cst::ParserContext::new();
    let cancel = Cancel::new();
    let units = [
        ("primary", "primary.native"),
        ("secondary", "secondary.native"),
    ]
    .into_iter()
    .zip(sources)
    .map(|((identity, path), text)| {
        parse_unit(
            &context,
            text,
            &UnitSource {
                authority: "test",
                identity,
                path,
            },
        )
        .unwrap()
    })
    .collect::<Vec<_>>();
    let selections = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect::<Vec<_>>();
    let packages = fsl_model_intake::package_input(documents.iter().copied()).unwrap();
    let models = admit_units_with_cancel(
        &selections,
        &packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .unwrap()
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(&context, text, fsl_cst::SyntaxLimits::default(), &cancel)
    })
    .unwrap();
    PackageDeclarations::assemble_units(
        "package".to_owned(),
        units
            .into_iter()
            .map(|(parsed, unit)| (parsed.source().reference().clone(), unit))
            .collect(),
        models,
        Vec::new(),
        AssemblyLimits::default(),
        &cancel,
    )
    .unwrap()
    .with_unwritten_timed_members()
}

#[trace("FR-230-AC-74", "FSpec-FR-415-AC-30")]
#[test]
fn time_owner_uses_the_declaring_units_package_for_a_repeated_alias() {
    let other = "test/secondary";
    let first = timed_world::scoped_document(&[], &[]);
    let second = timed_world::renamed_package(&first, other);
    let primary = timed_world::unit_text(
        timed_world::PACKAGE,
        "",
        "dimension Time; unit ms : Time = rational(1,1);\ntime M::Call dense unit ms;\n",
    );
    let secondary = timed_world::unit_text(other, "", "time M::Call dense unit ms;\n");
    let units = [primary.as_str(), secondary.as_str()];
    let graph = declarations(units, &[&first, &second])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    assert_eq!(graph.time_sources().len(), 2);
    for (unit, package) in [("primary", timed_world::PACKAGE), ("secondary", other)] {
        let declaration = graph
            .time_sources()
            .iter()
            .find(|time| time.declared_in.as_ref().unwrap().identity() == unit)
            .expect("each unit retains its own time declaration");
        assert_eq!(declaration.model, "M");
        let key = DeclarationKey {
            package: package.to_owned(),
            node: format!("ix://{package}/Call"),
        };
        assert_eq!(declaration.model_node, object_type_node_key(&key).unwrap());
    }

    // Only the primary package still has Call. Its node cannot satisfy the secondary reference.
    let without_call = String::from_utf8(second).unwrap().replace("Call", "Other");
    let declarations = declarations(units, &[&first, without_call.as_bytes()]);
    let regions = declarations.regions();
    let errors = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("the secondary owner is missing");
    let [error] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(error.cause.code(), Code::MissingDeclaration);
    assert_eq!(error.cause.cause(), Some("missing-name"));
    let region = regions
        .refusal_region(error)
        .expect("the member has a public source region");
    assert_eq!(region.source().authority(), "test");
    assert_eq!(region.source().identity(), "secondary");
    let start = secondary.find("time M::Call").unwrap() + "time M::".len();
    assert_eq!(region.start(), u64::try_from(start).unwrap());
    assert_eq!(region.end(), u64::try_from(start + "Call".len()).unwrap());
}
