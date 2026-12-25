// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facade's call-aware requirement association (FR-395): run one call as
//! FR-100's [`run`](crate::spine::run) does and return, with its outcome, the
//! identities of the requirement items that belong to the selected function.
//!
//! The members come from the same compile as the call.
//! The check stage recorded each `value-validity` record's owner (FR-062
//! "Owner"); this module reads that field and recomputes nothing. A consumer
//! reaches [`run_with_requirements`] and its result types through the
//! `fsl_replay` root and never names [`crate::spine`] (FR-060 T12-A).

use filament_checked::model::capability::Capability;
use filament_exact::{planned_equality, Outcome, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::exec::Exec;
use fsl_foundation::RequestIndex;
use fsl_semantics::check::RequirementMap;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;
use std::sync::Arc;

use crate::spine::{Call, CallArgument, CallOutcome, RunRefusal, RunRequest};

/// One requirement item of the selected call: the record's occurrence key and
/// the item's request index (FR-075), the position of the key in the
/// package's records.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallRequirement {
    occurrence: OccurrenceKey,
    request_index: RequestIndex,
}

impl CallRequirement {
    /// The item of the record at `occurrence`, at `request_index`.
    pub(crate) fn new(occurrence: OccurrenceKey, request_index: RequestIndex) -> Self {
        Self {
            occurrence,
            request_index,
        }
    }

    /// The record's occurrence key, which is the item's `occurrence()`.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The item's request index in the package order.
    pub fn request_index(&self) -> RequestIndex {
        self.request_index
    }
}

/// The requirement items of the selected call (FR-395 Outputs): the call as
/// received and its members in ascending occurrence-key order. The pairing key
/// of a member and its item is its request index.
#[derive(Debug)]
pub struct CallRequirements {
    function: String,
    arguments: Vec<CallArgument>,
    members: Vec<CallRequirement>,
    temporal_selections: Arc<[fsl_package_base::TemporalClockSelection]>,
}

impl CallRequirements {
    /// The genuine clock selections retained by this call's compilation.
    #[implements("FR-621-AC-31")]
    pub fn temporal_selections(&self) -> &[fsl_package_base::TemporalClockSelection] {
        &self.temporal_selections
    }

    /// The selected function's name, as received.
    pub fn function(&self) -> &str {
        &self.function
    }

    /// The selected call's arguments, in the order they were received.
    pub fn arguments(&self) -> &[CallArgument] {
        &self.arguments
    }

    /// The members, in ascending occurrence-key order. Empty for a function
    /// with no scalar operation application; that is not a refusal.
    pub fn members(&self) -> &[CallRequirement] {
        &self.members
    }

    /// Whether `other` is the same call: the same function name and the same
    /// set of (parameter, value) pairs, whatever order the arguments arrived
    /// in (FR-395 "Selected call"). Values compare by the kernel's value
    /// equality, and populations by their id, so a call is the same call as
    /// itself whatever its argument kinds.
    ///
    /// # Errors
    ///
    /// The original kernel stop when equality did not decide: a stopped
    /// comparison says nothing about whether the calls are the same.
    #[implements("FR-395-AC-11")]
    pub fn same_call(&self, other: &Self, exec: &Exec) -> Result<bool, Stop> {
        if self.function != other.function || self.arguments.len() != other.arguments.len() {
            return Ok(false);
        }
        for argument in &self.arguments {
            exec.bounds().poll()?;
            let mut named = None;
            let mut duplicate = false;
            for candidate in &other.arguments {
                exec.bounds().poll()?;
                if candidate.parameter == argument.parameter {
                    if named.is_some() {
                        duplicate = true;
                        break;
                    }
                    named = Some(candidate);
                }
            }
            let same = if let (Some(candidate), false) = (named, duplicate) {
                same_value(&argument.value, &candidate.value, exec)?
            } else {
                false
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Internal operations on [`CallRequirements`] used by higher replay layers.
#[doc(hidden)]
pub trait CallRequirementsExt: Sized {
    /// The requirement items `members` of `call`, its argument values
    /// copied under the route's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying an argument value.
    fn new(call: &Call, members: Vec<CallRequirement>, exec: &Exec) -> Result<Self, Stop>;
    fn with_temporal_selections(
        self,
        selections: Arc<[fsl_package_base::TemporalClockSelection]>,
    ) -> Self;
}

impl CallRequirementsExt for CallRequirements {
    fn new(call: &Call, members: Vec<CallRequirement>, exec: &Exec) -> Result<Self, Stop> {
        let (bounds, storage) = (exec.bounds(), exec.storage().budget());
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(call.arguments.len())
            .map_err(|_| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: call
                        .arguments
                        .len()
                        .saturating_mul(std::mem::size_of::<CallArgument>()),
                })
            })?;
        for argument in &call.arguments {
            arguments.push(CallArgument {
                parameter: argument.parameter.clone(),
                value: argument.value.checked_copy(bounds, storage)?,
            });
        }
        Ok(Self {
            function: call.function.clone(),
            arguments,
            members,
            temporal_selections: Arc::default(),
        })
    }
    #[implements("FR-621-AC-31")]
    fn with_temporal_selections(
        mut self,
        selections: Arc<[fsl_package_base::TemporalClockSelection]>,
    ) -> Self {
        self.temporal_selections = selections;
        self
    }
}

/// Whether two argument values are equal: a population by its id (the
/// kernel's equality refuses a population pair), any other value by the
/// kernel's planned equality under the route's bounds.
#[implements("FR-395-AC-11")]
fn same_value(left: &Value, right: &Value, exec: &Exec) -> Result<bool, Stop> {
    match (left, right) {
        (Value::Population(left), Value::Population(right)) => Ok(left == right),
        _ => match planned_equality(left, right, exec.bounds(), exec.storage().budget()) {
            Outcome::Completed(equal) => Ok(equal),
            Outcome::Stopped(stop) => Err(stop),
        },
    }
}

/// What [`run_with_requirements`] returns: `run`'s outcome and the selected
/// call's [`CallRequirements`], all from one compile.
#[derive(Debug)]
pub struct RunWithRequirements {
    package_name: LibraryName,
    outcome: CallOutcome,
    backend: Option<filament_eval::ExecutionBackendChoice>,
    requirements: CallRequirements,
}

impl RunWithRequirements {
    /// The engine actually entered, absent for a pre-evaluation admission result.
    #[implements("FR-100-AC-27")]
    pub fn backend(&self) -> Option<filament_eval::ExecutionBackendChoice> {
        self.backend
    }
    /// The compiled package's library name: the identity of the source unit
    /// the run compiled.
    pub fn package_name(&self) -> &LibraryName {
        &self.package_name
    }

    /// The call's outcome, as `run` returns it for the same inputs.
    pub fn outcome(&self) -> &CallOutcome {
        &self.outcome
    }

    /// The selected call's requirement items.
    pub fn requirements(&self) -> &CallRequirements {
        &self.requirements
    }

    /// The outcome and the requirement items.
    pub fn into_parts(self) -> (CallOutcome, CallRequirements) {
        (self.outcome, self.requirements)
    }
}

/// Compile the request's unit once, call its function as FR-100's
/// [`run`](crate::spine::run) does, and return the call's outcome with the
/// requirement items whose owner is the selected function (FR-395).
/// Arguments do not select items: the members of a call whose outcome is
/// refused, undefined or incomplete are those of a completed call.
///
/// `read` is handed the checked unit the call was compiled into and the
/// call's requirement items once the call has run, and what it returns comes
/// back beside the run (FR-961 step 3). It sees the same compile as the call,
/// so what it settles describes the package that was executed; it is not
/// called when the run refuses before the call.
///
/// # Errors
///
/// The refusals are `run`'s, and a refusal before the call returns no
/// members. A `value-validity` record with no owner, or one whose owner names
/// no function of the package, is a `RunRefusal::Fault` of stage `spine-run`
/// and invariant `requirement-owner-known`.
#[implements("FR-621-AC-31", "FR-100-AC-27")]
pub fn run_with_requirements<W: super::SourceWriter, T>(
    request: RunRequest<'_>,
    exec: &Exec,
    read: impl FnOnce(&crate::spine::CheckedUnit, &CallRequirements) -> T,
) -> Result<(RunWithRequirements, T), Box<RunRefusal>> {
    let library_name = package_name_of(&request.unit.package_name)?;
    let call = request.call;
    let (outcome, (requirements, read)) = crate::spine::run_reading_with_policy::<W, _>(
        request,
        crate::spine::CallEmissionPolicy::Requirements,
        |checked, _, _, selections| {
            let graph = checked.package().checker_record();
            let members = associate(graph.requirements(), graph, &call.function)
                .map_err(|fault| Box::new(RunRefusal::Fault(fault)))?;
            let requirements = CallRequirements::new(call, members, exec)
                .map_err(|stop| requirements_stop(exec, stop))?
                .with_temporal_selections(Arc::from(selections));
            let read = read(checked, &requirements);
            Ok((requirements, read))
        },
    )?;
    Ok((
        RunWithRequirements {
            package_name: library_name,
            backend: outcome.backend,
            outcome: outcome.outcome,
            requirements,
        },
        read,
    ))
}

/// [`run_with_requirements`] without the call: the unit is compiled and its
/// requirement items handed to `read`, and nothing is evaluated. A run whose
/// caller already holds an interruption settles its items this way (FR-961).
///
/// # Errors
///
/// The refusals `run` makes before the call.
#[implements("FR-961-AC-5")]
pub fn compile_with_requirements<W: super::SourceWriter, T>(
    request: RunRequest<'_>,
    exec: &Exec,
    read: impl FnOnce(&crate::spine::CheckedUnit, &CallRequirements) -> T,
) -> Result<T, Box<RunRefusal>> {
    let call = request.call;
    crate::spine::compile_reading_with_policy::<W, _>(
        request,
        crate::spine::CallEmissionPolicy::Requirements,
        |checked, _, _, selections| {
            let requirements = call_requirements_for(checked, call, exec)?
                .with_temporal_selections(Arc::from(selections));
            Ok(read(checked, &requirements))
        },
    )
}

/// Read the selected call's requirement items from an already checked unit.
/// This is the compile-reuse counterpart of `run_with_requirements` for a
/// caller that has already executed the call against that checked package.
pub fn call_requirements_for(
    checked: &crate::spine::CheckedUnit,
    call: &crate::spine::Call,
    exec: &Exec,
) -> Result<CallRequirements, Box<RunRefusal>> {
    let graph = checked.package().checker_record();
    let members = associate(graph.requirements(), graph, &call.function)
        .map_err(|fault| Box::new(RunRefusal::Fault(fault)))?;
    CallRequirements::new(call, members, exec).map_err(|stop| requirements_stop(exec, stop))
}

/// A kernel stop copying the selected call's arguments: a cancellation is
/// carried as one, every other stop as its record. A semantic stop copying an
/// admitted value breaks an established invariant.
fn requirements_stop(exec: &Exec, stop: Stop) -> Box<RunRefusal> {
    super::call::stop_refusal(exec, stop)
}

/// The library name the manifest's package name spells.
#[doc(hidden)]
pub fn package_name_of(name: &str) -> Result<LibraryName, Box<RunRefusal>> {
    LibraryName::new(name).map_err(|_| {
        Box::new(RunRefusal::Fault(InternalFault::new(
            "spine-run",
            "package-name-is-a-library-name",
        )))
    })
}

/// The association step (FR-395 "Association rule"): the members of
/// `function`, one per record it owns, in ascending key order with each
/// record's position in `records` as its request index. Every
/// `value-validity` record must have an owner that names a function of
/// `graph`, a function synthesized from a clause included; otherwise no member list is returned.
#[doc(hidden)]
pub fn associate(
    records: &RequirementMap,
    graph: &SourceCheckedGraph,
    function: &str,
) -> Result<Vec<CallRequirement>, InternalFault> {
    let mut members = Vec::new();
    for (position, (occurrence, record)) in records.iter().enumerate() {
        let owner = record.owner();
        if record.requirements().kind() == Capability::ValueValidity
            && !owner.is_some_and(|name| graph.declares_function(name))
        {
            return Err(InternalFault::new("spine-run", "requirement-owner-known"));
        }
        if owner == Some(function) {
            members.push(CallRequirement::new(
                occurrence.clone(),
                RequestIndex::new(position),
            ));
        }
    }
    Ok(members)
}

#[cfg(test)]
mod tests {

    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    use super::*;
    use crate::spine::{self, DependencyInput, ParseRequest, SpineLimits};
    use filament_exact::Cancel;

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n\
        function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }\n";

    fn checked(test: impl FnOnce(&SourceCheckedGraph)) {
        let source = SourceIdentity::new("a", "u");
        let limits = SpineLimits::default();
        let cancel = Cancel::new();
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        let parsed = spine::parse(
            &ParseRequest {
                source: &source,
                path: "unit.native",
                bytes: SOURCE.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .expect("parses")
        .into_value();
        let models = spine::select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            &bounds,
            &storage,
        )
        .expect("selects")
        .into_value();
        let unit = spine::check::<fsl_package::UseEmissionBudget>(
            &parsed,
            crate::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &bounds,
                &storage,
            ),
        )
        .expect("checks")
        .into_value();
        test(unit.package().checker_record());
    }

    /// FR-395-AC-10: a `value-validity` record with no owner, or with an
    /// owner no function bears, is a `spine-run` fault with invariant
    /// `requirement-owner-known` and no partial member list; unaltered
    /// records associate.
    #[trace("TC-1089", "FR-395-AC-10")]
    #[test]
    fn a_record_with_a_missing_or_unknown_owner_is_a_fault() {
        checked(|graph| {
            let records = graph.requirements();
            let members = associate(records, graph, "sq").expect("unaltered records associate");
            assert_eq!(members.len(), 3);
            for owner in [None, Some("ghost".to_owned())] {
                let mut altered = records.clone();
                let first = altered.values_mut().next().expect("a record");
                *first = first.clone().with_owner(owner.clone());
                let fault = associate(&altered, graph, "sq").expect_err("a fault");
                assert_eq!(fault.stage(), "spine-run", "{owner:?}");
                assert_eq!(fault.invariant(), "requirement-owner-known", "{owner:?}");
            }
        });
    }

    /// FR-395-AC-11: argument values compare by kernel equality, and a
    /// population by its id, so a call is the same call as itself.
    #[trace("TC-1089", "FR-395-AC-11")]
    #[test]
    fn a_population_argument_is_equal_to_itself_and_not_to_another() {
        use filament_exact::{Integer, PopulationId};
        let bounds = crate::route::test_bounds();
        let exec = crate::route::route_exec(&bounds);
        let population = |fill| {
            let id = PopulationId::construct(
                crate::fixture_node(fill),
                exec.bounds(),
                exec.storage().budget(),
            )
            .expect("a fixture population id is well formed");
            Value::Population(id)
        };
        assert!(same_value(&population(1), &population(1), &exec).unwrap());
        assert!(!same_value(&population(1), &population(2), &exec).unwrap());
        let integer = |value: i64| Value::Integer(Integer::from(value));
        assert!(same_value(&integer(3), &integer(3), &exec).unwrap());
        assert!(!same_value(&integer(3), &integer(4), &exec).unwrap());

        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let stopped_bounds = crate::route::route_bounds(crate::route::test_limits(), &cancel);
        let stopped_exec = crate::route::route_exec(&stopped_bounds);
        assert!(matches!(
            same_value(&integer(3), &integer(3), &stopped_exec),
            Err(Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            })
        ));
    }

    #[trace("TC-1089", "FR-395-AC-11")]
    #[test]
    fn a_value_bound_stop_keeps_its_setting_and_bound() {
        use filament_exact::{Integer, ValueLimits};

        let bounds = crate::route::route_bounds(
            ValueLimits {
                integer_bits: 1,
                ..crate::route::test_limits()
            },
            &filament_exact::Cancel::new(),
        );
        let exec = crate::route::route_exec(&bounds);
        let value = Value::Integer(Integer::from(3_i64));
        let stopped = same_value(&value, &value, &exec);
        assert!(
            matches!(
                &stopped,
                Err(Stop::ValueLimit {
                    limit: filament_exact::LimitKind::IntegerBits,
                    bound: 1,
                    ..
                })
            ),
            "same_value must preserve the value-limit setting and bound: {stopped:?}"
        );
    }
}
