// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-66: the imported graphs a point table holds, and the work and
//! retention preparing it charges, as recorded before the graph moved.

use std::sync::Arc;

use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::DiagnosticBudget;
use fsl_semantics::check::SCALAR_LIMITS_UNLIMITED;
use fsl_semantics::check::{AdmittedImport, PackageDeclarations, SourceCheckedGraph};
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics_library::library::{ImportView, LibraryName, LibraryPackage};
use ix_trace_rs::trace;

use super::{Owner, PreparedDiagnosticPoints};

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";

const F: &str = "function f using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";

fn compile(package: &str, body: &str, imports: Vec<AdmittedImport>) -> SourceCheckedGraph {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", package),
        "imported.native",
        format!("{HEADER}{body}").as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        package.to_owned(),
        unit,
        SelectedModels::default(),
        imports,
    )
    .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"))
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"))
}

/// `graph` admitted as the library `identity`, exporting its function `f`.
fn admitted(identity: &str, graph: &Arc<SourceCheckedGraph>) -> AdmittedImport {
    let library = LibraryName::new(identity).expect("a non-empty identity");
    let package = LibraryPackage {
        library: library.clone(),
        imports: Vec::new(),
        exports: vec![(
            "f".to_owned(),
            graph
                .function_identity("f")
                .expect("the library declares f"),
        )]
        .into_iter()
        .collect(),
        model_correspondence: Vec::new(),
    };
    AdmittedImport {
        identity: library,
        view: ImportView::of(&package).expect("a valid import view"),
        graph: Arc::clone(graph),
    }
}

/// `test/geometry` under two qualifiers, with `test/other`, which imports it
/// too, first in qualifier order.
fn importer() -> SourceCheckedGraph {
    let geometry = Arc::new(compile("geometry", F, Vec::new()));
    let other = Arc::new(compile(
        "other",
        &format!("import \"test/geometry\" as g;\n{F}"),
        vec![admitted("test/geometry", &geometry)],
    ));
    compile(
        "importer",
        "import \"test/geometry\" as c;\n\
         import \"test/other\" as b;\n\
         import \"test/geometry\" as d;\n\
         function caller using v(y: Int[0, 9]): Boolean pure \
         { c::f(y) and b::f(y) and d::f(y) }\n",
        vec![
            admitted("test/geometry", &geometry),
            admitted("test/other", &other),
        ],
    )
}

#[trace("FR-400-AC-66")]
#[test]
fn preparing_points_over_imports_charges_the_recorded_work() {
    let record = importer();
    let graph = record.checked();
    let imported: Vec<_> = graph
        .scope()
        .imported_graphs()
        .map(|imported| imported.package_name())
        .collect();
    assert_eq!(imported, ["other", "geometry"]);

    let cancel = Cancel::new();
    let budget = DiagnosticBudget::new(1_000_000, SCALAR_LIMITS_UNLIMITED, &cancel);
    let points = PreparedDiagnosticPoints::prepare(Owner::Source(graph), &budget)
        .unwrap_or_else(|_| panic!("the points prepare"));
    let sources: Vec<_> = (0..)
        .map_while(|index| points.source_graph(index))
        .map(|source| source.package_name())
        .collect();
    assert_eq!(sources, ["importer", "other", "geometry"]);
    let usage = budget.usage();
    assert_eq!((usage.work_units, usage.retained_bytes), (19, 808));
}
