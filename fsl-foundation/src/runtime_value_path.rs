// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded exact comparisons for shared FR-207 runtime value paths.

use core::cmp::Ordering;
use filament_exact::{compare_keys_bounded, Bounds, Stop, StorageBudget};
use filament_semantic_value::catalog::projection::{
    incomplete_fields, ProjectedFields, ProjectionError,
};
use filament_semantic_value::incomplete::IncompleteCoded;
use filament_semantic_value::value_path::{RuntimeValuePath, ValuePathStep};
use ix_trace_rs::implements;

use crate::budget::{OutputAdmission, OutputAdmissionFailure};
use crate::semantic_incomplete::{IncompleteFields, SemanticIncomplete};

/// Why an exact runtime path comparison could not complete.
#[derive(Debug)]
pub enum RuntimeValuePathCompareFailure {
    /// The request's projected-node ceiling was reached.
    Admission(OutputAdmissionFailure),
    /// Typed map-key comparison stopped under the shared bounds.
    Stopped(Stop),
    /// A typed map key has no canonical comparison order.
    IncomparableMapKey,
    /// The private rank table assigned equal ranks to different step variants.
    InvalidStepRank,
}

/// Why a semantic-incomplete comparison could not complete under its owner.
#[derive(Debug)]
pub enum SemanticIncompleteCompareFailure {
    /// The original cause is pending but was not retained for projection.
    Pending,
    /// A semantic-incomplete cause has no owner projection capability.
    Unavailable,
    /// The request's projected-node ceiling was reached.
    Admission(OutputAdmissionFailure),
    /// The owner hook refused or the kernel stopped while projecting catalog fields.
    Projection(ProjectionError<OutputAdmissionFailure>),
    /// Exact typed path comparison was refused.
    Path(RuntimeValuePathCompareFailure),
}

/// Compare semantic-incomplete causes with their actual owner-controlled fields and typed paths.
///
/// Each unprojected source cause is borrowed and projected through its own
/// `IncompleteCoded` hook. Native field storage and typed MapKey comparisons
/// are charged to the same request owner. No diagnostic surrogate is built.
#[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
pub fn semantic_incomplete_equal(
    left: &SemanticIncomplete,
    right: &SemanticIncomplete,
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<bool, SemanticIncompleteCompareFailure> {
    let left_path = left.source_value_path();
    let right_path = right.source_value_path();
    let paths_equal = match (left_path, right_path) {
        (Some(left), Some(right)) => runtime_value_path_equal(left, right, bounds, storage, owner)
            .map_err(SemanticIncompleteCompareFailure::Path)?,
        (None, None) => true,
        _ => false,
    };
    if left.code != right.code
        || left.cause != right.cause
        || left.occurrence_index != right.occurrence_index
        || !paths_equal
    {
        return Ok(false);
    }

    let left_fields = project_view(left, bounds, storage, owner)?;
    let right_fields = project_view(right, bounds, storage, owner)?;
    match (left_fields, right_fields) {
        (ProjectionView::Unavailable, ProjectionView::Unavailable) => Ok(true),
        (ProjectionView::Unavailable, _) | (_, ProjectionView::Unavailable) => Ok(false),
        (ProjectionView::Fields(left), ProjectionView::Fields(right)) => {
            projected_fields_equal(left, right, bounds, owner)
        }
    }
}

enum ProjectionView<'a> {
    Unavailable,
    Fields(Option<FieldsView<'a>>),
}

enum FieldsView<'a> {
    Borrowed(&'a ProjectedFields),
    Owned(ProjectedFields),
}

impl FieldsView<'_> {
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn iter(&self) -> impl Iterator<Item = (&'static str, &str)> + '_ {
        match self {
            Self::Borrowed(fields) => fields.iter(),
            Self::Owned(fields) => fields.iter(),
        }
    }
}

#[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
fn projected_fields_equal(
    left: Option<FieldsView<'_>>,
    right: Option<FieldsView<'_>>,
    bounds: &Bounds,
    owner: &mut OutputAdmission,
) -> Result<bool, SemanticIncompleteCompareFailure> {
    let (left, right) = match (left, right) {
        (Some(left), Some(right)) => (left, right),
        (None, None) => return Ok(true),
        _ => return Ok(false),
    };
    let mut left = left.iter();
    let mut right = right.iter();
    loop {
        bounds.poll().map_err(|stop| {
            SemanticIncompleteCompareFailure::Projection(ProjectionError::Stopped(stop))
        })?;
        match (left.next(), right.next()) {
            (Some(left), Some(right)) => {
                owner
                    .admit_projected_nodes(2)
                    .map_err(SemanticIncompleteCompareFailure::Admission)?;
                if left != right {
                    return Ok(false);
                }
            }
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}

fn project_view<'a>(
    incomplete: &'a SemanticIncomplete,
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<ProjectionView<'a>, SemanticIncompleteCompareFailure> {
    match &incomplete.fields {
        IncompleteFields::Projected(Some(fields)) => {
            return Ok(ProjectionView::Fields(Some(FieldsView::Borrowed(fields))));
        }
        IncompleteFields::Projected(None) => return Ok(ProjectionView::Fields(None)),
        IncompleteFields::Unavailable => return Ok(ProjectionView::Unavailable),
        IncompleteFields::Unprojected => {}
    }
    let source = incomplete
        .source
        .as_deref()
        .ok_or(SemanticIncompleteCompareFailure::Pending)?;
    owner
        .admit_projected_nodes(1)
        .map_err(SemanticIncompleteCompareFailure::Admission)?;
    match incomplete_fields(source as &dyn IncompleteCoded, bounds, storage, &mut |_| {
        Ok(())
    })
    .map_err(SemanticIncompleteCompareFailure::Projection)?
    {
        Ok(Some(fields)) => Ok(ProjectionView::Fields(Some(FieldsView::Owned(fields)))),
        Ok(None) => Ok(ProjectionView::Fields(None)),
        Err(_) => Ok(ProjectionView::Unavailable),
    }
}

/// Compare two paths by every typed root and traversal component.
///
/// Map keys use the exact `filament-exact` key equality relation that backs
/// canonical path wire values. The output owner admits the path nodes
/// inspected by the comparison. Key comparison uses the caller's bounds and
/// storage.
#[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
pub fn runtime_value_path_equal(
    left: &RuntimeValuePath,
    right: &RuntimeValuePath,
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<bool, RuntimeValuePathCompareFailure> {
    admit_path_pair(bounds, owner)?;

    if left.observation != right.observation
        || left.subject != right.subject
        || left.steps.len() != right.steps.len()
    {
        return Ok(false);
    }

    for (left, right) in left.steps.iter().zip(&right.steps) {
        admit_path_pair(bounds, owner)?;
        let equal = match (left, right) {
            (ValuePathStep::Field(left), ValuePathStep::Field(right))
            | (ValuePathStep::Member(left), ValuePathStep::Member(right)) => left == right,
            (ValuePathStep::OptionValue, ValuePathStep::OptionValue) => true,
            (ValuePathStep::Index(left), ValuePathStep::Index(right)) => left == right,
            (ValuePathStep::Reference(left), ValuePathStep::Reference(right)) => left == right,
            (ValuePathStep::MapKey(left), ValuePathStep::MapKey(right)) => {
                compare_keys_bounded(left, right, bounds)
                    .map_err(RuntimeValuePathCompareFailure::Stopped)?
                    == Some(Ordering::Equal)
            }
            _ => false,
        };
        if !equal {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Compare two paths in their canonical typed order under the originating
/// request's projected-node ceiling, value bounds and storage.
///
/// Unlike equality, ordering cannot treat an incomparable map key as unequal:
/// that would turn an unsupported comparison into a valid ordering decision.
#[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
pub fn runtime_value_path_cmp(
    left: &RuntimeValuePath,
    right: &RuntimeValuePath,
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<Ordering, RuntimeValuePathCompareFailure> {
    admit_path_pair(bounds, owner)?;

    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ValuePathStep, ValuePathSubject,
    };

    fn text_pair(
        left: &str,
        right: &str,
        bounds: &Bounds,
    ) -> Result<Ordering, RuntimeValuePathCompareFailure> {
        for (index, (left_byte, right_byte)) in left.bytes().zip(right.bytes()).enumerate() {
            if index % 64 == 0 {
                bounds
                    .poll()
                    .map_err(RuntimeValuePathCompareFailure::Stopped)?;
            }
            let order = left_byte.cmp(&right_byte);
            if order != Ordering::Equal {
                return Ok(order);
            }
        }
        Ok(left.len().cmp(&right.len()))
    }
    fn observation(
        left: &filament_semantic_value::value_path::ObservationIdentity,
        right: &filament_semantic_value::value_path::ObservationIdentity,
        bounds: &Bounds,
    ) -> Result<Ordering, RuntimeValuePathCompareFailure> {
        let order = text_pair(&left.authority, &right.authority, bounds)?;
        if order != Ordering::Equal {
            return Ok(order);
        }
        text_pair(&left.identity, &right.identity, bounds)
    }
    fn invocation(
        left: &InvocationIdentity,
        right: &InvocationIdentity,
        bounds: &Bounds,
    ) -> Result<Ordering, RuntimeValuePathCompareFailure> {
        match (left, right) {
            (InvocationIdentity::Observation(left), InvocationIdentity::Observation(right)) => {
                observation(left, right, bounds)
            }
            (InvocationIdentity::Document(left), InvocationIdentity::Document(right)) => {
                for (left, right) in [
                    (&left.authority, &right.authority),
                    (&left.identity, &right.identity),
                    (&left.revision_namespace, &right.revision_namespace),
                    (&left.revision, &right.revision),
                ] {
                    let order = text_pair(left, right, bounds)?;
                    if order != Ordering::Equal {
                        return Ok(order);
                    }
                }
                Ok(Ordering::Equal)
            }
            (InvocationIdentity::Observation(_), InvocationIdentity::Document(_)) => {
                Ok(Ordering::Less)
            }
            (InvocationIdentity::Document(_), InvocationIdentity::Observation(_)) => {
                Ok(Ordering::Greater)
            }
        }
    }
    fn binding(
        left: &InvocationBinding,
        right: &InvocationBinding,
        bounds: &Bounds,
    ) -> Result<Ordering, RuntimeValuePathCompareFailure> {
        match (left, right) {
            (InvocationBinding::Parameter(left), InvocationBinding::Parameter(right)) => {
                text_pair(left, right, bounds)
            }
            (InvocationBinding::Result, InvocationBinding::Result)
            | (InvocationBinding::Receiver, InvocationBinding::Receiver) => Ok(Ordering::Equal),
            (InvocationBinding::Parameter(_), _) => Ok(Ordering::Less),
            (_, InvocationBinding::Parameter(_)) => Ok(Ordering::Greater),
            (InvocationBinding::Result, InvocationBinding::Receiver) => Ok(Ordering::Less),
            (InvocationBinding::Receiver, InvocationBinding::Result) => Ok(Ordering::Greater),
        }
    }
    fn subject(
        left: &ValuePathSubject,
        right: &ValuePathSubject,
        bounds: &Bounds,
    ) -> Result<Ordering, RuntimeValuePathCompareFailure> {
        match (left, right) {
            (ValuePathSubject::Object(left), ValuePathSubject::Object(right)) => {
                Ok(left.cmp(right))
            }
            (
                ValuePathSubject::Invocation {
                    invocation: left_invocation,
                    binding: left_binding,
                },
                ValuePathSubject::Invocation {
                    invocation: right_invocation,
                    binding: right_binding,
                },
            ) => {
                let order = invocation(left_invocation, right_invocation, bounds)?;
                if order != Ordering::Equal {
                    Ok(order)
                } else {
                    binding(left_binding, right_binding, bounds)
                }
            }
            (ValuePathSubject::Population(left), ValuePathSubject::Population(right)) => {
                Ok(left.cmp(right))
            }
            (ValuePathSubject::Built(left), ValuePathSubject::Built(right)) => Ok(left.cmp(right)),
            (ValuePathSubject::Object(_), _) => Ok(Ordering::Less),
            (_, ValuePathSubject::Object(_)) => Ok(Ordering::Greater),
            (ValuePathSubject::Invocation { .. }, _) => Ok(Ordering::Less),
            (_, ValuePathSubject::Invocation { .. }) => Ok(Ordering::Greater),
            (ValuePathSubject::Population(_), _) => Ok(Ordering::Less),
            (_, ValuePathSubject::Population(_)) => Ok(Ordering::Greater),
        }
    }
    fn step_rank(step: &ValuePathStep) -> u8 {
        match step {
            ValuePathStep::Field(_) => 0,
            ValuePathStep::OptionValue => 1,
            ValuePathStep::Member(_) => 2,
            ValuePathStep::Index(_) => 3,
            ValuePathStep::MapKey(_) => 4,
            ValuePathStep::Reference(_) => 5,
        }
    }

    let root_order = observation(&left.observation, &right.observation, bounds)?;
    let root_order = if root_order == Ordering::Equal {
        subject(&left.subject, &right.subject, bounds)?
    } else {
        root_order
    };
    if root_order != Ordering::Equal {
        return Ok(root_order);
    }
    for (left_step, right_step) in left.steps.iter().zip(&right.steps) {
        admit_path_pair(bounds, owner)?;
        let order = step_rank(left_step).cmp(&step_rank(right_step));
        if order != Ordering::Equal {
            return Ok(order);
        }
        let order = match (left_step, right_step) {
            (ValuePathStep::Field(left), ValuePathStep::Field(right))
            | (ValuePathStep::Member(left), ValuePathStep::Member(right)) => {
                text_pair(left, right, bounds)?
            }
            (ValuePathStep::OptionValue, ValuePathStep::OptionValue) => Ordering::Equal,
            (ValuePathStep::Index(left), ValuePathStep::Index(right)) => left.cmp(right),
            (ValuePathStep::Reference(left), ValuePathStep::Reference(right)) => left.cmp(right),
            (ValuePathStep::MapKey(left), ValuePathStep::MapKey(right)) => {
                compare_keys_bounded(left, right, bounds)
                    .map_err(RuntimeValuePathCompareFailure::Stopped)?
                    .ok_or(RuntimeValuePathCompareFailure::IncomparableMapKey)?
            }
            _ => return Err(RuntimeValuePathCompareFailure::InvalidStepRank),
        };
        if order != Ordering::Equal {
            return Ok(order);
        }
    }
    Ok(left.steps.len().cmp(&right.steps.len()))
}

fn admit_path_pair(
    bounds: &Bounds,
    owner: &mut OutputAdmission,
) -> Result<(), RuntimeValuePathCompareFailure> {
    bounds
        .poll()
        .map_err(RuntimeValuePathCompareFailure::Stopped)?;
    owner
        .admit_projected_nodes(2)
        .map_err(RuntimeValuePathCompareFailure::Admission)
}

#[cfg(test)]
mod tests {
    use super::{
        runtime_value_path_cmp, semantic_incomplete_equal, RuntimeValuePathCompareFailure,
        SemanticIncompleteCompareFailure,
    };
    use crate::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use crate::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use alloc::boxed::Box;
    use alloc::vec;
    use filament_exact::{
        Bounds, Cancel, PhysicalStop, Stop, StorageBudget, StorageClass, ValueLimits,
    };
    use filament_semantic_value::catalog::projection::{
        incomplete_fields, FieldFormatter, ProjectionError, ProjectionFailure,
    };
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ObservationIdentity, RuntimeValuePath,
        ValuePathStep, ValuePathSubject,
    };
    use ix_trace_rs::trace;
    use std::cmp::Ordering;

    #[derive(Debug)]
    struct Cause(&'static str);

    impl IncompleteCoded for Cause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("type", self.0)?;
            Ok(Some(()))
        }
    }

    fn context() -> (Bounds, StorageBudget) {
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 64,
                text_scalars: 64,
                normalized_scalars: 64,
                unit_edges: 64,
                value_occurrences: 64,
            },
            Cancel::new(),
        );
        (bounds, StorageBudget::new(StorageClass::Builder, 1 << 20))
    }

    fn incomplete(value: &'static str) -> SemanticIncomplete {
        SemanticIncomplete {
            code: "incomplete_population".into(),
            cause: "unclosed-subtypes".into(),
            fields: IncompleteFields::Unprojected,
            occurrence_index: Some(3),
            value_path: None,
            source: Some(Box::new(Cause(value))),
        }
    }

    fn path(step: &str) -> RuntimeValuePath {
        let identity = |identity: &str| ObservationIdentity {
            authority: "test".into(),
            identity: identity.into(),
        };
        RuntimeValuePath {
            observation: identity("observation"),
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Observation(identity("invocation")),
                binding: InvocationBinding::Result,
            },
            steps: vec![ValuePathStep::Member(step.into())],
        }
    }

    /// Semantic finding identity includes every funded family field and refusal remains typed.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn semantic_incomplete_comparison_projects_both_sources_under_one_owner() {
        let left = incomplete("Vehicle");
        let right = incomplete("Vehicle");
        let (bounds, storage) = context();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 1_000,
        });
        assert!(
            semantic_incomplete_equal(&left, &right, &bounds, &storage, &mut owner)
                .expect("both owner hooks complete")
        );
        let different = incomplete("Aircraft");
        assert!(
            !semantic_incomplete_equal(&left, &different, &bounds, &storage, &mut owner)
                .expect("both owner hooks complete")
        );

        let denied = StorageBudget::new(StorageClass::Builder, 0);
        assert!(matches!(
            semantic_incomplete_equal(&left, &right, &bounds, &denied, &mut owner),
            Err(SemanticIncompleteCompareFailure::Projection(
                ProjectionError::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit { .. }))
            ))
        ));
    }

    /// Comparing materialized fields stops when their nodes cannot be admitted.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn semantic_incomplete_projected_field_comparison_admits_nodes() {
        let (bounds, storage) = context();
        let fields = incomplete_fields(
            &Cause("a long projected value"),
            &bounds,
            &storage,
            &mut |_| Ok::<(), core::convert::Infallible>(()),
        )
        .expect("hook admission succeeds")
        .expect("projection completes")
        .expect("fields are available");
        let projected = || SemanticIncomplete {
            code: "incomplete_population".into(),
            cause: "unclosed-subtypes".into(),
            fields: IncompleteFields::Projected(Some(fields.clone())),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        };
        let left = projected();
        let right = projected();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 1 });
        assert!(matches!(
            semantic_incomplete_equal(&left, &right, &bounds, &storage, &mut owner),
            Err(SemanticIncompleteCompareFailure::Admission(
                OutputAdmissionFailure::ProjectedNodes { limit: 1, .. }
            ))
        ));
    }

    /// Canonical path ordering distinguishes typed step text and reports owner refusal.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn runtime_path_order_is_exact_and_funded() {
        let left = path("a");
        let right = path("b");
        let (bounds, storage) = context();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 1_000,
        });
        assert_eq!(
            runtime_value_path_cmp(&left, &right, &bounds, &storage, &mut owner)
                .expect("funded typed comparison completes"),
            Ordering::Less
        );
        let mut refused = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        assert!(matches!(
            runtime_value_path_cmp(&left, &right, &bounds, &storage, &mut refused),
            Err(RuntimeValuePathCompareFailure::Admission(
                OutputAdmissionFailure::ProjectedNodes { limit: 0, .. }
            ))
        ));
    }
}
