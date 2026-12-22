// SPDX-License-Identifier: AGPL-3.0-or-later
//! One original native value chooser shared by every ranged protocol producer.

use ix_trace_rs::implements;
use std::cell::RefCell;

use filament_exact::{Value, ValueType};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;

use super::native::{Native, Stop};
use super::producer::Producers;
use super::values::ValueConstructionStop;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::model::{CandidateCount, DiagnosticValueBuild};

/// Visit native choices immediately; neither a second domain evaluator nor an
/// accumulated value product precedes this request's own retention admission.
/// The value visitor borrows the chooser's candidate counter for native extensions.
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(super) fn visit<'owner>(
    native: &Native<'_, '_, '_>,
    value_type: &ValueType,
    producers: &mut Producers<'owner>,
    candidates: &mut CandidateCount,
    visit: impl FnMut(
        Value,
        ReferenceOrigins,
        &mut Producers<'owner>,
        &mut CandidateCount,
    ) -> Result<(), Stop>,
) -> Result<(), Stop> {
    let producers = RefCell::new(producers);
    let visitor = RefCell::new(visit);
    let failed = RefCell::new(None);
    let construct = |raw| match producers.borrow_mut().construct_origins(raw) {
        Ok(origins) => Ok(origins),
        Err(original) => {
            remember(&failed, Stop::Projection(original));
            Err(unwind())
        }
    };
    let construct_value = |build: &mut DiagnosticValueBuild<'_>| match producers
        .borrow_mut()
        .construct_value(build, native.session())
    {
        Ok(value) => Ok(value),
        Err(ValueConstructionStop::Projection(original)) => {
            remember(&failed, Stop::Projection(original));
            Err(unwind())
        }
        Err(ValueConstructionStop::Expansion(original)) => Err(original),
    };
    let on_value = |value, origins, counter: &mut CandidateCount| match visitor.borrow_mut()(
        value,
        origins,
        &mut producers.borrow_mut(),
        counter,
    ) {
        Ok(()) => Ok(()),
        Err(original) => {
            remember(&failed, original);
            Err(unwind())
        }
    };
    let result = native.model.visit_diagnostic_values(
        crate::simulation::model::DiagnosticValueInputs {
            observed: native.observed,
            observation: native.observation,
            identity: native.identity,
            value_type,
            candidates,
            construct_origins: &construct,
            construct_value: &construct_value,
        },
        &on_value,
        &mut super::admission::diagnostic_context(native.owner),
    );
    if let Some(original) = failed.into_inner() {
        return Err(original);
    }
    if let Some(original) = native.model.take_diagnostic_stop() {
        return Err(Stop::evaluation(DiagnosticEvaluation::Stopped {
            cause: original,
            location: None,
            locus: None,
        }));
    }
    result.map_err(Stop::Expansion)
}

fn remember(slot: &RefCell<Option<Stop>>, original: Stop) {
    let mut first = slot.borrow_mut();
    if first.is_none() {
        *first = Some(original);
    }
}
fn unwind() -> ExpansionFailure {
    ExpansionFailure {
        cause: crate::simulation::model::EXHAUSTED,
        limit: None,
        allocation_requested: None,
        kernel: None,
    }
}
