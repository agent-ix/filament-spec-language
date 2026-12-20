// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of whether a probabilistic subject's model
//! graph is acyclic (FR-1051 P-5): its own breadth-first model graph, built
//! under the item's execution context and the certificate's storage, state,
//! edge and scalar ceilings, and its own topological order. The checker
//! reads the same question with its own code; neither calls the other.
//!
//! A cyclic graph, an initial state that is not unique and a draw with
//! several post-states read as "not acyclic", the answer that keeps the
//! native path-set search off the subject (FR-202). Every other stop is a
//! typed refusal: the exhausted ceiling, the key owner's refusal, the
//! expansion stop or the cancellation cause.

use filament_exact::{Cancel, ObjectReference, Rational};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, ModelSimState, ModelSystem};
use fsl_replay::{
    ExactProbLimits, ExactProbabilityGraphError, ProbabilityDocumentError,
    ProbabilityDocumentLimit,
};

use super::model_graph::{self, charge, Built, Question, Reading, Scope};

test_support_public!(pub(super),
/// Whether `system`'s model graph from its one initial state is acyclic.
///
/// # Errors
/// The exhausted state, edge, storage or scalar ceiling; the key owner's or
/// stop refusal; an expansion or undecided-successor stop; or the
/// cancellation cause.
fn acyclic_model_graph(
    system: &ModelSystem<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    exec: &mut EvalContext<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    acyclic_model_graph_with_identity(system, limits, cancel, exec, IdentityLimits::default())
}
);

test_support_public!(pub(super),
/// [`acyclic_model_graph`] under an explicit owner identity ceiling.
///
/// # Errors
/// As [`acyclic_model_graph`].
fn acyclic_model_graph_with_identity(
    system: &ModelSystem<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    exec: &mut EvalContext<'_>,
    identity: IdentityLimits,
) -> Result<bool, ProbabilityDocumentError> {
    let storage_bytes = limits.document.storage_bytes;
    let question = Question {
        target: None,
        binding: None,
        additional_bindings: &[],
        workload: None,
        stop_at_target: false,
        visit_after_target: false,
        states: limits.model.limits.max_states,
        edges: limits.model.limits.max_transitions,
        storage_bytes,
        identity,
        expand: None,
    };
    let mut storage = 0_u64;
    let mut scope = Scope {
        exec,
        storage: &mut storage,
    };
    let mut reading = RawKeys {
        system,
        identity,
        storage_bytes,
        cancel,
    };
    let graph = match model_graph::build(system, question, &mut reading, &mut scope, cancel) {
        Ok(graph) => graph,
        Err(Built::Refused(ProbabilityDocumentError::Unsupported)) => return Ok(false),
        Err(Built::Refused(error)) => return Err(error),
        Err(Built::Graph(error)) => return shape(error, &question),
    };
    for (key, node) in &graph.states {
        model_graph::poll(cancel)?;
        charge(
            scope.storage,
            storage_bytes,
            (key.len() as u64).saturating_mul(3).saturating_add(
                (std::mem::size_of::<fsl_replay::ProbabilityProductKey>() as u64) * 3,
            ),
        )?;
        for edge in node.choices.iter().flatten() {
            model_graph::poll(cancel)?;
            scalar(&edge.probability, limits.max_rational_bits)?;
        }
    }
    match model_graph::topological_order(&graph, cancel) {
        Ok(_) => Ok(true),
        Err(ProbabilityDocumentError::Unsupported) => Ok(false),
        Err(error) => Err(error),
    }
}
);

/// A graph stop of the acyclicity reading: a ceiling reached, or a shape
/// outside the native profile.
fn shape(
    error: ExactProbabilityGraphError,
    question: &Question<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    let limit = |limit, bound: usize| {
        let bound = u64::try_from(bound).unwrap_or(u64::MAX);
        Err(ProbabilityDocumentError::Limit {
            limit,
            bound,
            actual: bound.saturating_add(1),
        })
    };
    match error {
        ExactProbabilityGraphError::LimitReached => {
            limit(ProbabilityDocumentLimit::States, question.states)
        }
        ExactProbabilityGraphError::EdgeLimitReached | ExactProbabilityGraphError::TooManyEdges => {
            limit(ProbabilityDocumentLimit::Edges, question.edges)
        }
        other => match ProbabilityDocumentError::from(other) {
            ProbabilityDocumentError::Unsupported => Ok(false),
            error => Err(error),
        },
    }
}

fn scalar(value: &Rational, bits: u64) -> Result<(), ProbabilityDocumentError> {
    let widest = value
        .numerator()
        .magnitude_bits()
        .max(value.denominator().magnitude_bits());
    if widest > bits {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound: bits,
            actual: widest,
        });
    }
    Ok(())
}

/// Raw model-state keys as private equality labels, never certificate
/// evidence; storage is admitted by the key owner's budget.
struct RawKeys<'a, 'm> {
    system: &'a ModelSystem<'m>,
    identity: IdentityLimits,
    storage_bytes: u64,
    cancel: &'a Cancel,
}

impl Reading for RawKeys<'_, '_> {
    fn key(
        &mut self,
        scope: &mut Scope<'_, '_>,
        state: &ModelSimState,
        _: Option<&ObjectReference>,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        let key = self
            .system
            .state_key_bytes_with_budget(state, self.identity, scope.exec)
            .map_err(|error: ModelKeyError| super::candidate::key_refusal(scope.exec, error))?;
        // The label is retained in the graph: it counts against the reading's
        // working storage.
        self.reserve(scope, key.len())?;
        Ok(key)
    }

    fn reserve(
        &mut self,
        scope: &mut Scope<'_, '_>,
        bytes: usize,
    ) -> Result<(), ProbabilityDocumentError> {
        let mut admission = super::candidate::NativeProbabilityAdmission::new(
            scope.exec,
            scope.storage,
            self.storage_bytes,
        );
        admission.reserve(bytes).map_err(|_| admission.denied())
    }

    fn visit(
        &mut self,
        _: &mut Scope<'_, '_>,
        _: &[u8],
        _: &ModelSimState,
        _: Option<bool>,
        _: Option<&ObjectReference>,
    ) -> Result<(), ProbabilityDocumentError> {
        model_graph::poll(self.cancel)
    }
}
