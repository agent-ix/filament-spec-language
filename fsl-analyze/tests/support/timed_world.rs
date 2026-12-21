// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed inputs and the source package provision used by producer tests.
#![allow(dead_code, reason = "each test binary uses its own fixture subset")]

use fsl_package::{CheckedPackage, EmitLimits, V2ReadLimits};

// Producer tests exercise source-only time semantics, including collection
// writes and quantified guards without a package representation. The
// certificate checker imports inputs.rs with its own strict Prepared instead.
mod timed_fixture {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_package::{CheckedPackage, EmitLimits, EmitRefusal, UseEmissionBudget};
    use fsl_semantics::check::{
        ContextSourcePreparedCheckRefusal, PackageDeclarations, SourceCheckedGraph,
    };

    pub(super) struct Prepared {
        graph: SourceCheckedGraph,
        owner: UseEmissionBudget,
    }

    impl Prepared {
        pub(super) fn check(
            declarations: PackageDeclarations,
            mode: CheckMode,
            context: &fsl_eval::context::EvalContext<'_>,
        ) -> Result<Self, ContextSourcePreparedCheckRefusal<EmitRefusal>> {
            let mut owner = UseEmissionBudget::for_execution(
                EmitLimits::fixture(),
                context.bounds(),
                context.builder(),
            );
            let graph = owner.check_source_with_execution(
                declarations.with_unwritten_timed_members(),
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
                context.bounds(),
                context.builder(),
                false,
            )?;
            Ok(Self { graph, owner })
        }

        pub(super) fn link(self) -> Result<CheckedPackage, EmitRefusal> {
            fsl_package::link_prepared(self.graph, self.owner)
        }
    }
}
#[path = "timed_world/inputs.rs"]
mod inputs;
pub(crate) use inputs::*;

/// The source package's byte evidence for a replay checker in timed fixtures.
pub(crate) fn package_provision(
    package: &CheckedPackage,
    limits: fsl_package::EmitLimits,
) -> fsl_package::PackageProvision {
    let emission = fsl_package::emit(package, &fsl_package::EmitRequest::new(limits).analysis());
    fsl_package::PackageProvision::new(emission, fsl_package::ClosureProvision::default())
}
