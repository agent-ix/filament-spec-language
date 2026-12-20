// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared helpers for `fsl-eval`'s `tests/it/*`, reached as
//! `crate::support::<name>`.

pub mod automata;
pub mod ids;
pub mod model;
pub mod route;
pub mod type_form;

#[path = "../../../../fsl-semantics/tests/support/kernel.rs"]
pub(crate) mod kernel_core;
#[path = "../../../../fsl-semantics/tests/support/kernel_model.rs"]
pub(crate) mod kernel_model;
/// The shared kernel wrappers: the core ones and the model ones.
pub(crate) mod kernel {
    pub(crate) use super::kernel_core::*;
    pub(crate) use super::kernel_model::*;
}

/// Whether every byte charged to `storage` is released. The kernel drains
/// node drops on one process-wide queue, so a drop made here may finish on
/// another test's thread.
#[allow(dead_code)]
pub(crate) fn released(storage: &filament_exact::StorageBudget) -> bool {
    let started = std::time::Instant::now();
    while storage.live() != 0 {
        if started.elapsed() > std::time::Duration::from_secs(10) {
            return false;
        }
        std::thread::yield_now();
    }
    true
}

/// `family` with an evaluated outcome rendered by
/// [`kernel::outcome_text`]; the other arms hold no kernel value.
#[allow(dead_code)]
pub(crate) fn family_text(family: &filament_eval::FamilyOutcome<filament_exact::Value>) -> String {
    match family {
        filament_eval::FamilyOutcome::Evaluated(evaluated) => {
            format!("Evaluated({})", kernel::outcome_text(evaluated))
        }
        other => format!("{other:?}"),
    }
}

#[path = "../../../../tests/support/cargo_artifacts.rs"]
pub(crate) mod cargo_artifacts;

/// A checked package, the admitted domain it selects, the provisioned
/// snapshot documents and the reference of the initial snapshot: the one
/// `World` of `fsl-eval`'s integration tests. A test with more to hold keeps
/// the extras in its own struct next to a `World`.
pub(crate) struct World {
    pub(crate) package: fsl_package::CheckedPackage,
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) snapshots: fsl_semantics::model::observation::DocumentProvision,
    pub(crate) initial: fsl_semantics::model::observation::DocumentRef,
}

/// The source identity a unit is parsed under.
pub(crate) struct UnitSource<'a> {
    pub(crate) authority: &'a str,
    pub(crate) identity: &'a str,
    pub(crate) path: &'a str,
}

impl World {
    /// S1 to S3 of `unit` over the admitted domain `packages`: parse, build,
    /// admit the model selection, assemble and check in `mode`. The one place
    /// the compile entry point is followed for this binary's worlds.
    /// `unwritten_timed_members` adds the timed members a unit does not write.
    pub(crate) fn check_unit(
        unit: &str,
        source: &UnitSource<'_>,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        mode: filament_semantic_value::checking::CheckMode,
        unwritten_timed_members: bool,
    ) -> Result<
        fsl_semantics::check::SourceCheckedGraph,
        Vec<fsl_semantics::check::SemanticCheckRefusal>,
    > {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new(source.authority, source.identity),
            source.path,
            unit.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 parses the unit");
        assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
        let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
        let models = kernel::admit_unit(
            &built.selections().models,
            packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .expect("the model selection admits")
        .with_parsed_operation_clauses(|text| {
            fsl_forms::parse_clause_form(
                &fsl_cst::ParserContext::new(),
                text,
                fsl_cst::SyntaxLimits::default(),
                &filament_exact::Cancel::new(),
            )
        })
        .expect("the operation clauses parse");
        let assembled = kernel::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            built,
            models,
            Vec::new(),
        )
        .expect("the unit assembles");
        let assembled = if unwritten_timed_members {
            assembled.with_unwritten_timed_members()
        } else {
            assembled
        };
        assembled.check(
            mode,
            filament_semantic_value::checking::CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
    }

    /// The world of a checked `graph` over `packages`, with one initial
    /// snapshot `s0` holding `objects` in the population `population`.
    pub(crate) fn of_graph(
        graph: fsl_semantics::check::SourceCheckedGraph,
        packages: fsl_semantics::model::intake::ModelPackageInput,
        package_identity: &str,
        population: &str,
        objects: serde_json::Value,
    ) -> World {
        let snapshot = serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "s0"},
            "observation": "current", "model": {"identity": package_identity},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": population, "complete": true,
                "objects": objects}],
        });
        let bytes = snapshot.to_string().into_bytes();
        World {
            package: fsl_package::CheckedPackage::link(graph),
            packages,
            snapshots: std::collections::BTreeMap::from([(
                fsl_semantics::model::observation::document_reference(&bytes)
                    .expect("a document names itself"),
                bytes,
            )]),
            initial: fsl_semantics::model::observation::DocumentRef {
                authority: "test".to_owned(),
                identity: "s0".to_owned(),
            },
        }
    }

    /// [`Self::check_unit`] then [`Self::of_graph`].
    pub(crate) fn compile(
        unit: &str,
        source: &UnitSource<'_>,
        (packages, package_identity): (fsl_semantics::model::intake::ModelPackageInput, &str),
        mode: filament_semantic_value::checking::CheckMode,
        unwritten_timed_members: bool,
        (population, objects): (&str, serde_json::Value),
    ) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
        let graph = Self::check_unit(unit, source, &packages, mode, unwritten_timed_members)?;
        Ok(Self::of_graph(
            graph,
            packages,
            package_identity,
            population,
            objects,
        ))
    }
}
