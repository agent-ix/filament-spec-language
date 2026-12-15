// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed refinement rules shared by production, certification and replay.

use filament_exact::Value;
use fsl_eval::simulation::model::{
    ModelCheckInput, ModelSystem, RowReading, StateObservation, TimedSubjectRefusal,
};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;

pub(crate) use fsl_replay_base::refinement::read::vocabulary;
use vocabulary::{
    MappingExpression, MappingExpressionView, RefinementRead, RefinementWorld, RefinementWorldView,
};

/// Assemble the original native evaluator input at the caller's existing call point.
#[implements("FR-940-AC-61")]
pub(crate) fn refinement_input(world: &dyn RefinementWorld) -> ModelCheckInput<'_> {
    match world.member_view() {
        RefinementWorldView::Source(package) => ModelCheckInput::source(package),
        RefinementWorldView::Package(input) => input.input(),
    }
}

/// Evaluate the original source or admitted expression under the existing meter.
#[implements("FR-630-AC-13")]
pub(crate) fn read_expression(
    expression: &dyn MappingExpression,
    system: &ModelSystem<'_>,
    observed: &StateObservation,
    bindings: Vec<Value>,
) -> Result<RowReading, ExpansionStop> {
    match expression.member_view() {
        MappingExpressionView::Source(row) => system.read_row(row, observed, bindings),
        MappingExpressionView::Package(row) => {
            system.read_package_refinement_row(row.world, &row.projection, observed, bindings)
        }
    }
}

/// Select the abstract timed model using its retained alias and package identity.
#[implements("FR-480-AC-22")]
pub(crate) fn abstract_timed_model<'a>(
    refinement: &dyn RefinementRead,
    input: &ModelCheckInput<'a>,
) -> Option<&'a filament_checked::model::timed::CheckedTimedModel> {
    let (_, package) = refinement.selected_model_packages()?;
    refinement_timed_model(input, refinement.abstract_model(), package)
}

/// Select the concrete timed model using its retained alias and package identity.
#[implements("FR-480-AC-22")]
pub(crate) fn concrete_timed_model<'a>(
    refinement: &dyn RefinementRead,
    input: &ModelCheckInput<'a>,
) -> Option<&'a filament_checked::model::timed::CheckedTimedModel> {
    let (package, _) = refinement.selected_model_packages()?;
    refinement_timed_model(input, refinement.concrete_model(), package)
}

/// Require the concrete timed model, preserving the existing typed refusal.
#[implements("FR-480-AC-22")]
pub(crate) fn required_concrete_timed_model<'a>(
    refinement: &dyn RefinementRead,
    input: &ModelCheckInput<'a>,
) -> Result<&'a filament_checked::model::timed::CheckedTimedModel, TimedSubjectRefusal> {
    let Some((package, _)) = refinement.selected_model_packages() else {
        return Err(TimedSubjectRefusal::NoTimedModel {
            model: refinement.concrete_model().to_owned(),
        });
    };
    required_refinement_timed_model(input, refinement.concrete_model(), package)
}
/// Resolve a timed model when a refinement retains an alias, or when the
/// package route's identity selects exactly one root.
#[implements("FR-480-AC-22")]
fn refinement_timed_model<'a>(
    input: &ModelCheckInput<'a>,
    alias: &str,
    package: &str,
) -> Option<&'a filament_checked::model::timed::CheckedTimedModel> {
    if let Some(model) = input.timed_model_in(alias, package) {
        return Some(model);
    }
    if alias != package {
        return None;
    }
    let mut models = input
        .timed_models
        .iter()
        .filter(|model| model.model_node().package() == package);
    let model = models.next()?;
    models.next().is_none().then_some(model)
}

/// Resolve the timed model for the refinement's selected package, preserving
/// the reader's ordinary `NoTimedModel` refusal when that package has none.
pub(crate) fn required_refinement_timed_model<'a>(
    input: &ModelCheckInput<'a>,
    alias: &str,
    package: &str,
) -> Result<&'a filament_checked::model::timed::CheckedTimedModel, TimedSubjectRefusal> {
    refinement_timed_model(input, alias, package).ok_or_else(|| TimedSubjectRefusal::NoTimedModel {
        model: alias.to_owned(),
    })
}

#[cfg(test)]
use crate::refinement_cas as refinement_fixture;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model_check::refinement_replay::replay_timed_refinement_trace;
    use crate::model_check::replay::ModelTraceRefusal;
    use crate::{
        compile_fixture, CompileUnit, DependencyInput, ReplayLimits, SourceIdentity, StageLimits,
    };
    use fsl_eval::simulation::model::ModelCheckInput;
    use fsl_eval::simulation::ExplorationLimits;
    use fsl_replay_base::model_check::counterexample::{
        CounterexampleKind, TemporalCounterexample,
    };
    use ix_trace_rs::trace;

    use super::refinement_fixture::{cas_refines_counter, documents, Variant, World, CAS};

    /// FR-480-AC-22: a timed root under another package's same alias cannot
    /// satisfy replay's concrete model selection.
    #[trace("FR-480-AC-22")]
    #[test]
    fn timed_replay_refuses_when_only_another_package_has_the_shared_alias_root() {
        const OTHER: &str = "example/other-counter-cas";
        let world = World::new(&cas_refines_counter());
        let mut other = documents(Variant::CAS).remove(1);
        other = String::from_utf8(other)
            .expect("the fixture document is UTF-8")
            .replace(CAS, OTHER)
            .into_bytes();
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.complete/v1\";\n\
             model Impl = {OTHER:?};\n\
             dimension Time;\n\
             unit ms : Time = rational(1, 1);\n\
             time Impl dense unit ms;\n"
        );
        let compiled = compile_fixture(crate::spine::compile::CompileRequest::new(
            CompileUnit {
                source: SourceIdentity::new("agent-ix", "timed-other-package"),
                package_name: "timed-other-package".to_owned(),
                path: "timed-other.native",
                bytes: source.as_bytes(),
            },
            &fsl_model_intake::package_input([other.as_slice()]).unwrap(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
        ))
        .expect("the other package has a timed model");
        let other_input = ModelCheckInput::source(compiled.checked.package());
        let mut input = ModelCheckInput::source(world.package());
        input.timed_models = other_input.timed_models;

        assert!(input.timed_model_in("Impl", OTHER).is_some());
        assert!(input.timed_model_in("Impl", CAS).is_none());
        let mut concrete_request = world.concrete_request(refinement_fixture::UNLIMITED);
        concrete_request.input = input;
        let payload = TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::TimeLock,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let replay = replay_timed_refinement_trace(
            &crate::RefinementReplayRequest {
                cancel: &filament_exact::Cancel::new(),
                subject: crate::SimulationCertificateRequest {
                    concrete: crate::certificate::subject::checked_subject(
                        &concrete_request,
                        Vec::new(),
                    )
                    .expect("the original checked owner is retained"),
                    refinement: world.refinement().name().to_owned(),
                    abstract_initial: crate::AbstractInitial::Snapshots(vec![
                        world.abstract_initial()
                    ]),
                    concrete_protocol_binding: None,
                    abstract_protocol_binding: None,
                },
                limits: crate::ModelCheckLimits {
                    limits: ExplorationLimits::default(),
                    ..crate::ModelCheckLimits::default()
                },
                retained: None,
            },
            &payload,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        );
        assert!(matches!(
            replay,
            Err(crate::execute::ReplayRefusal::ModelTrace(refusal))
                if matches!(
                    refusal.as_ref(),
                    ModelTraceRefusal::TimedSubject(
                        TimedSubjectRefusal::NoTimedModel { model }
                    ) if model == "Impl"
                )
        ));
    }
}
