// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]
//! ADR-039 rank 1: source compilation, request admission and unit lifecycle.

#[cfg(test)]
extern crate self as fsl_replay_spine;

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* struct $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub struct $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback struct $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
}

pub mod admitted;
pub mod application;
pub mod backends;
pub mod build_inventory;
pub mod object_environment;
pub mod object_reference_witness;
pub mod replay_model_input;
pub mod source_inventory;
pub mod spine;
pub mod spine_eval_api;

pub mod execute {
    pub mod scalar_site {
        pub mod walk;
    }
}

pub mod scalar {
    pub mod operator;
}

use bounds::ReplayLimits;
use filament_checked::integer_division::AdmittedIntegerDivision;
use fsl_foundation::QualifiedName;
use fsl_replay_base::target::RequestTargetWire;
use fsl_replay_base::{
    bounds, fault, id_text, identity, limits, model_check, outcome, proof_result, reference_budget,
    reference_codec, refinement, request, result, shared_wire, witness,
};
use fsl_semantics::check::admit_integer_division;
use limits::spine_limits::StageLimits;
use model_check::counterexample::{ClauseRunCounterexample, ModelClauseCounterexample, ModelStep};
use outcome::label::undefined_reason;
use proof_result::axes::{ActivationAxis, ExecutionAxis, OutcomeAxes, TruthAxis};
use reference_budget::NormalizationReferenceBudget;
use reference_codec::ReferenceHelper;
use replay_model_input::PackageWindowEvaluation;
use request::package::ReplayPackage;
use result::{runtime_value_path_json, CauseCodecError};
use shared_wire::request_clocks::RequestClocks;
use spine::call_site::{call_site, CallSiteUnit};
use spine::compile::{CompileRequest, CompileUnit};
use spine::{ClauseRunStage, RunRequest};
use witness::FrameOperation;
#[cfg(any(test, feature = "test-support"))]
use fsl_replay_base::test_support;

#[cfg(feature = "filament-extraction")]
use outcome::{OutcomeDiagnostic, OutcomeLocus};
#[cfg(test)]
#[path = "../../examples/config-version/spine_unit.rs"]
mod reference_fixture;
#[cfg(test)]
use fsl_semantics::value::DefinitionRole;
#[cfg(test)]
use limits::CallerLimits;
#[cfg(test)]
use reference_codec::{ReferenceCodec, ReferenceCodecError, ReferenceFailure};
#[cfg(test)]
use test_support::{fixture_effective, fixture_node, fixture_universe};
