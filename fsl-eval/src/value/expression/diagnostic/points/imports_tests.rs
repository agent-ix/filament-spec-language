// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-66: the imported graphs a point table holds, and the retention
//! preparing it charges, as recorded before the graph moved.

use std::sync::Arc;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::DiagnosticFrameError;
use fsl_semantics::check::{AdmittedImport, PackageDeclarations, SourceCheckedGraph};
use fsl_semantics::library::{ImportView, LibraryName, LibraryPackage};
use fsl_semantics::model::intake::SelectedModels;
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
    let (bounds, storage) = crate::test_support::context();
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        package.to_owned(),
        unit,
        SelectedModels::default(),
        imports,
        &bounds,
        &storage,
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
        view: {
            let (bounds, storage) = crate::test_support::context();
            ImportView::of(&package, &bounds, &storage).expect("a valid import view")
        },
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
fn preparing_points_over_imports_retains_the_recorded_bytes() {
    let record = importer();
    let graph = record.checked();
    let imported: Vec<_> = graph
        .scope()
        .imported_graphs()
        .map(|imported| imported.package_name())
        .collect();
    assert_eq!(imported, ["other", "geometry"]);

    let cancel = Cancel::new();
    let budget = DiagnosticBudget::new(1_000_000, crate::test_support::value_limits(), &cancel);
    let points = PreparedDiagnosticPoints::prepare(Owner::Source(graph), &budget)
        .unwrap_or_else(|_| panic!("the points prepare"));
    let sources: Vec<_> = (0..)
        .map_while(|index| points.source_graph(index))
        .map(|source| source.package_name())
        .collect();
    assert_eq!(sources, ["importer", "other", "geometry"]);
    let usage = budget.usage();
    assert_eq!(usage.retained_bytes, 808);
}

/// The owner's own cancellation stops the preparation walk, whichever row or
/// graph it reaches first, with the cause the owner observed.
#[trace("FR-400-AC-66")]
#[test]
fn preparing_points_stops_on_the_owners_cancellation() {
    let record = importer();
    let budget = DiagnosticBudget::new(
        1_000_000,
        crate::test_support::value_limits(),
        &Cancel::new(),
    );
    budget.cancel(CancelCause::Deadline);
    let stop = PreparedDiagnosticPoints::prepare(Owner::Source(record.checked()), &budget)
        .err()
        .expect("a cancelled owner prepares nothing");
    assert!(matches!(
        stop,
        DiagnosticFrameError::Budget(BudgetStop::Cancelled(CancelCause::Deadline))
    ));
}
