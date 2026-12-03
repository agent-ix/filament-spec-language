// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original checked empty-package fixture for direct term controls.

use filament_exact::{Meter, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::source::{Source, SourceIdentity};
use fsl_semantics::check::{PackageDeclarations, Reward, RewardEvaluationFailure, RewardEvaluator};
use fsl_semantics::CheckedGraph;

struct NoRewards;

impl RewardEvaluator for NoRewards {
    fn evaluate(
        &self,
        _: &CheckedGraph,
        _: &Reward,
        _: Vec<Value>,
        _: &mut Meter,
    ) -> Result<Value, RewardEvaluationFailure> {
        panic!("the empty source fixture declares no reward");
    }
}

pub(super) fn graph() -> CheckedGraph {
    let source = Source::read_typed(
        SourceIdentity::new("test", "direct-hybrid-source"),
        "direct.native",
        b"",
        1,
    )
    .unwrap_or_else(|_| panic!("original source bytes"));
    PackageDeclarations::new(
        source.reference().clone(),
        "direct-hybrid-source",
        IdentityLimits::default(),
    )
    .check(CheckMode::Linked, CheckingLimits::default(), &NoRewards)
    .expect("empty original package checks")
}
