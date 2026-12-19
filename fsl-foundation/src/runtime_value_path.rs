// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded exact comparisons for shared FR-207 runtime value paths.

use core::cmp::Ordering;
use filament_exact::{compare_keys, Bounds, Stop, StorageBudget};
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
    /// The request's output owner refused comparison work.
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
    /// The request's output owner refused work or retained projection bytes.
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
            projected_fields_equal(left, right, owner)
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
        // Charge traversal before advancing either projected field iterator.
        owner
            .admit_work(1)
            .map_err(SemanticIncompleteCompareFailure::Admission)?;
        match (left.next(), right.next()) {
            (Some(left), Some(right)) => {
                let comparison_work = u64::try_from(left.0.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(u64::try_from(left.1.len()).unwrap_or(u64::MAX))
                    .saturating_add(u64::try_from(right.0.len()).unwrap_or(u64::MAX))
                    .saturating_add(u64::try_from(right.1.len()).unwrap_or(u64::MAX));
                owner
                    .admit_work(comparison_work)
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
    let mut retain = |bytes| owner.admit_output_materialization(bytes);
    match incomplete_fields(source as &dyn IncompleteCoded, bounds, storage, &mut retain)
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
/// canonical path wire values. Structural traversal work and typed key work
/// are charged to the caller's originating request owner. This comparison
/// retains no wire bytes; callers that serialize a path must separately use
/// the canonical path wire serializer and charge those retained bytes there.
#[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
pub fn runtime_value_path_equal(
    left: &RuntimeValuePath,
    right: &RuntimeValuePath,
    bounds: &Bounds,
    storage: &StorageBudget,
    owner: &mut OutputAdmission,
) -> Result<bool, RuntimeValuePathCompareFailure> {
    let structural_work = path_structural_work(left)
        .checked_add(path_structural_work(right))
        .ok_or(RuntimeValuePathCompareFailure::Admission(
            OutputAdmissionFailure::Work {
                limit: owner.work_limit(),
                consumed: owner.work_units(),
                requested: u64::MAX,
            },
        ))?;
    owner
        .admit_work(structural_work)
        .map_err(RuntimeValuePathCompareFailure::Admission)?;

    if left.observation != right.observation
        || left.subject != right.subject
        || left.steps.len() != right.steps.len()
    {
        return Ok(false);
    }

    for (left, right) in left.steps.iter().zip(&right.steps) {
        let equal = match (left, right) {
            (ValuePathStep::Field(left), ValuePathStep::Field(right))
            | (ValuePathStep::Member(left), ValuePathStep::Member(right)) => left == right,
            (ValuePathStep::OptionValue, ValuePathStep::OptionValue) => true,
            (ValuePathStep::Index(left), ValuePathStep::Index(right)) => left == right,
            (ValuePathStep::Reference(left), ValuePathStep::Reference(right)) => left == right,
            (ValuePathStep::MapKey(left), ValuePathStep::MapKey(right)) => {
                compare_keys(left, right, bounds, storage)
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

/// Compare two paths in their canonical typed order, charging traversal and
/// map-key comparison work to the originating request owner.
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
    let structural_work = path_structural_work(left)
        .checked_add(path_structural_work(right))
        .ok_or(RuntimeValuePathCompareFailure::Admission(
            OutputAdmissionFailure::Work {
                limit: owner.work_limit(),
                consumed: owner.work_units(),
                requested: u64::MAX,
            },
        ))?;
    owner
        .admit_work(structural_work)
        .map_err(RuntimeValuePathCompareFailure::Admission)?;

    use filament_semantic_value::value_path::{
        InvocationBinding, InvocationIdentity, ValuePathStep, ValuePathSubject,
    };

    fn text_pair(left: &str, right: &str) -> Ordering {
        left.cmp(right)
    }
    fn observation(
        left: &filament_semantic_value::value_path::ObservationIdentity,
        right: &filament_semantic_value::value_path::ObservationIdentity,
    ) -> Ordering {
        (&left.authority, &left.identity).cmp(&(&right.authority, &right.identity))
    }
    fn invocation(left: &InvocationIdentity, right: &InvocationIdentity) -> Ordering {
        match (left, right) {
            (InvocationIdentity::Observation(left), InvocationIdentity::Observation(right)) => {
                observation(left, right)
            }
            (InvocationIdentity::Document(left), InvocationIdentity::Document(right)) => (
                &left.authority,
                &left.identity,
                &left.revision_namespace,
                &left.revision,
            )
                .cmp(&(
                    &right.authority,
                    &right.identity,
                    &right.revision_namespace,
                    &right.revision,
                )),
            (InvocationIdentity::Observation(_), InvocationIdentity::Document(_)) => Ordering::Less,
            (InvocationIdentity::Document(_), InvocationIdentity::Observation(_)) => {
                Ordering::Greater
            }
        }
    }
    fn binding(left: &InvocationBinding, right: &InvocationBinding) -> Ordering {
        match (left, right) {
            (InvocationBinding::Parameter(left), InvocationBinding::Parameter(right)) => {
                text_pair(left, right)
            }
            (InvocationBinding::Result, InvocationBinding::Result)
            | (InvocationBinding::Receiver, InvocationBinding::Receiver) => Ordering::Equal,
            (InvocationBinding::Parameter(_), _) => Ordering::Less,
            (_, InvocationBinding::Parameter(_)) => Ordering::Greater,
            (InvocationBinding::Result, InvocationBinding::Receiver) => Ordering::Less,
            (InvocationBinding::Receiver, InvocationBinding::Result) => Ordering::Greater,
        }
    }
    fn subject(left: &ValuePathSubject, right: &ValuePathSubject) -> Ordering {
        match (left, right) {
            (ValuePathSubject::Object(left), ValuePathSubject::Object(right)) => left.cmp(right),
            (
                ValuePathSubject::Invocation {
                    invocation: left_invocation,
                    binding: left_binding,
                },
                ValuePathSubject::Invocation {
                    invocation: right_invocation,
                    binding: right_binding,
                },
            ) => invocation(left_invocation, right_invocation)
                .then_with(|| binding(left_binding, right_binding)),
            (ValuePathSubject::Population(left), ValuePathSubject::Population(right)) => {
                left.cmp(right)
            }
            (ValuePathSubject::Built(left), ValuePathSubject::Built(right)) => left.cmp(right),
            (ValuePathSubject::Object(_), _) => Ordering::Less,
            (_, ValuePathSubject::Object(_)) => Ordering::Greater,
            (ValuePathSubject::Invocation { .. }, _) => Ordering::Less,
            (_, ValuePathSubject::Invocation { .. }) => Ordering::Greater,
            (ValuePathSubject::Population(_), _) => Ordering::Less,
            (_, ValuePathSubject::Population(_)) => Ordering::Greater,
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

    let root_order = (&left.observation.authority, &left.observation.identity)
        .cmp(&(&right.observation.authority, &right.observation.identity))
        .then_with(|| subject(&left.subject, &right.subject));
    if root_order != Ordering::Equal {
        return Ok(root_order);
    }
    for (left_step, right_step) in left.steps.iter().zip(&right.steps) {
        let order = step_rank(left_step).cmp(&step_rank(right_step));
        if order != Ordering::Equal {
            return Ok(order);
        }
        let order = match (left_step, right_step) {
            (ValuePathStep::Field(left), ValuePathStep::Field(right))
            | (ValuePathStep::Member(left), ValuePathStep::Member(right)) => left.cmp(right),
            (ValuePathStep::OptionValue, ValuePathStep::OptionValue) => Ordering::Equal,
            (ValuePathStep::Index(left), ValuePathStep::Index(right)) => left.cmp(right),
            (ValuePathStep::Reference(left), ValuePathStep::Reference(right)) => left.cmp(right),
            (ValuePathStep::MapKey(left), ValuePathStep::MapKey(right)) => {
                compare_keys(left, right, bounds, storage)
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

fn path_structural_work(path: &RuntimeValuePath) -> u64 {
    let labels = path
        .observation
        .authority
        .len()
        .saturating_add(path.observation.identity.len())
        .saturating_add(match &path.subject {
            filament_semantic_value::value_path::ValuePathSubject::Invocation {
                invocation,
                binding,
            } => {
                let invocation_bytes = match invocation {
                    filament_semantic_value::value_path::InvocationIdentity::Observation(id) => {
                        id.authority.len().saturating_add(id.identity.len())
                    }
                    filament_semantic_value::value_path::InvocationIdentity::Document(id) => id
                        .authority
                        .len()
                        .saturating_add(id.identity.len())
                        .saturating_add(id.revision_namespace.len())
                        .saturating_add(id.revision.len()),
                };
                invocation_bytes.saturating_add(match binding {
                    filament_semantic_value::value_path::InvocationBinding::Parameter(name) => {
                        name.len()
                    }
                    filament_semantic_value::value_path::InvocationBinding::Result
                    | filament_semantic_value::value_path::InvocationBinding::Receiver => 0,
                })
            }
            _ => 0,
        })
        .saturating_add(path.steps.iter().fold(0_usize, |total, step| {
            total.saturating_add(match step {
                ValuePathStep::Field(name) | ValuePathStep::Member(name) => name.len(),
                _ => 0,
            })
        }));
    u64::try_from(labels)
        .unwrap_or(u64::MAX)
        .saturating_add(u64::try_from(path.steps.len()).unwrap_or(u64::MAX))
        .saturating_add(1)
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
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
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
            work_units: 1_000,
            output_bytes: 1_000,
        });
        assert!(
            semantic_incomplete_equal(&left, &right, &bounds, &storage, &mut owner)
                .expect("both owner hooks complete")
        );
        assert!(owner.output_bytes() > 0);

        let different = incomplete("Aircraft");
        assert!(
            !semantic_incomplete_equal(&left, &different, &bounds, &storage, &mut owner)
                .expect("both owner hooks complete")
        );

        let mut denied = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000,
            output_bytes: 0,
        });
        assert!(matches!(
            semantic_incomplete_equal(&left, &right, &bounds, &storage, &mut denied),
            Err(SemanticIncompleteCompareFailure::Projection(
                ProjectionError::Caller(OutputAdmissionFailure::OutputBytes { limit: 0, .. })
            ))
        ));
        assert_eq!(denied.output_bytes(), 0);
    }

    /// Projected field iteration and string comparison stop on the same owner when work is exhausted.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn semantic_incomplete_projected_field_comparison_requires_work() {
        let (bounds, storage) = context();
        let project = |owner: &mut OutputAdmission| {
            let mut retain = |bytes| owner.admit_output_materialization(bytes);
            incomplete_fields(
                &Cause("a long projected value"),
                &bounds,
                &storage,
                &mut retain,
            )
            .expect("hook admission succeeds")
            .expect("projection completes")
            .expect("fields are available")
        };
        // The projection's own work, measured, so the owner below holds exactly
        // one unit beyond it.
        let mut probe = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000,
            output_bytes: 1_000,
        });
        drop(project(&mut probe));
        let limit = probe.work_units() + 1;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: limit,
            output_bytes: 1_000,
        });
        let fields = project(&mut owner);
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
        // The hook's projection and prior caller work leave exactly one unit.
        owner.admit_work(1).expect("prior hook work fits");

        let comparison = semantic_incomplete_equal(&left, &right, &bounds, &storage, &mut owner);
        assert!(
            matches!(
                &comparison,
                Err(SemanticIncompleteCompareFailure::Admission(
                    OutputAdmissionFailure::Work { limit: bound, consumed, .. }
                )) if *bound == limit && *consumed == limit
            ),
            "comparison={comparison:?}, work={}",
            owner.work_units()
        );
        assert_eq!(owner.work_units(), limit);
    }

    /// Canonical path ordering distinguishes typed step text and reports owner refusal.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn runtime_path_order_is_exact_and_funded() {
        let left = path("a");
        let right = path("b");
        let (bounds, storage) = context();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000,
            output_bytes: 0,
        });
        assert_eq!(
            runtime_value_path_cmp(&left, &right, &bounds, &storage, &mut owner)
                .expect("funded typed comparison completes"),
            Ordering::Less
        );
        assert!(owner.work_units() > 0);

        let mut refused = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        assert!(matches!(
            runtime_value_path_cmp(&left, &right, &bounds, &storage, &mut refused),
            Err(RuntimeValuePathCompareFailure::Admission(
                OutputAdmissionFailure::Work { limit: 0, .. }
            ))
        ));
    }
}
