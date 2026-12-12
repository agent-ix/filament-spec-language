// SPDX-License-Identifier: AGPL-3.0-or-later
//! Keep the timed fixture's prepared graph and its emission budget together.
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_package::UseEmissionBudget;
use fsl_package_base::{CheckedPackage, EmitLimits, EmitRefusal};
use fsl_semantics::check::{PackageDeclarations, SourceCheckedGraph, SourcePreparedCheckRefusal};

/// A source graph paired with the budget that captured it.
pub struct Prepared {
    graph: SourceCheckedGraph,
    owner: UseEmissionBudget,
}

impl Prepared {
    /// Check the declarations under the fixture's source-use budget.
    pub fn check(
        mut declarations: PackageDeclarations,
        mode: CheckMode,
    ) -> Result<Self, SourcePreparedCheckRefusal<EmitRefusal>> {
        // The test-only S3 switches suppress real emission refusals. Restore the
        // production settings even when a caller supplied overridden declarations.
        declarations.emit_unwritten_timed_members = false;
        declarations.emit_unwritten_protocols = false;
        declarations.emit_unwritten_refinements = false;
        let mut owner =
            UseEmissionBudget::new(EmitLimits::fixture(), &filament_exact::Cancel::new());
        let graph = owner.check_source(
            declarations,
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            false,
        )?;
        Ok(Self { graph, owner })
    }

    /// Link with the original budget after preparing the initial snapshot.
    pub fn link(self) -> Result<CheckedPackage, EmitRefusal> {
        fsl_package::link_prepared(self.graph, self.owner)
    }
}
