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

use filament_exact::{planned_equality, Cancel, Meter, Outcome, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{RequestIndex, SourceIdentity};
use fsl_semantics::check::{Capability, RequirementMap};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;
use std::sync::Arc;

use crate::spine::{
    default_accounting, Call, CallArgument, CallOutcome, DependencyInput, ProfileCatalogInput,
    RunRefusal, SpineLimits,
};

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
#[derive(Clone, Debug)]
pub struct CallRequirements {
    function: String,
    arguments: Vec<CallArgument>,
    members: Vec<CallRequirement>,
    temporal_selections: Arc<[fsl_package::TemporalClockSelection]>,
}

impl CallRequirements {
    /// The requirement items `members` of `call`.
    pub(crate) fn new(call: &Call, members: Vec<CallRequirement>) -> Self {
        Self {
            function: call.function.clone(),
            arguments: call.arguments.clone(),
            members,
            temporal_selections: Arc::default(),
        }
    }

    #[implements("FR-621-AC-31")]
    pub(crate) fn with_temporal_selections(
        mut self,
        selections: Arc<[fsl_package::TemporalClockSelection]>,
    ) -> Self {
        self.temporal_selections = selections;
        self
    }

    /// The genuine clock selections retained by this call's compilation.
    #[implements("FR-621-AC-31")]
    pub fn temporal_selections(&self) -> &[fsl_package::TemporalClockSelection] {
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
    pub fn same_call(&self, other: &Self) -> bool {
        if self.function != other.function || self.arguments.len() != other.arguments.len() {
            return false;
        }
        self.arguments.iter().all(|argument| {
            let mut named = other
                .arguments
                .iter()
                .filter(|candidate| candidate.parameter == argument.parameter);
            matches!(
                (named.next(), named.next()),
                (Some(candidate), None)
                    if same_value(&argument.value, &candidate.value)
            )
        })
    }
}

/// Whether two argument values are equal: a population by its id (the
/// kernel's equality refuses a population pair), any other value by the
/// kernel's planned equality under unlimited accounting.
fn same_value(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Population(left), Value::Population(right)) => left == right,
        _ => matches!(
            planned_equality(left, right, &mut Meter::new(default_accounting(u64::MAX))),
            Outcome::Completed(true)
        ),
    }
}

/// What [`run_with_requirements`] returns: `run`'s outcome and the selected
/// call's [`CallRequirements`], all from one compile.
#[derive(Debug)]
pub struct RunWithRequirements {
    package_name: LibraryName,
    outcome: CallOutcome,
    requirements: CallRequirements,
}

impl RunWithRequirements {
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

/// Compile `run.bytes` once, call `run.call`'s function as FR-100's
/// [`run`](crate::spine::run) does, and return the call's
/// outcome with the requirement items whose owner is the selected function
/// (FR-395). Arguments do not select items: the members of a call whose
/// outcome is refused, undefined or incomplete are those of a completed call.
///
/// The refusals are `run`'s, and a refusal before the call returns no
/// members. A `value-validity` record with no owner, or one whose owner names
/// no function of the package, is a `RunRefusal::Fault` of stage `spine-run`
/// and invariant `requirement-owner-known`.
pub fn run_with_requirements(
    run: &RequirementsRun<'_>,
) -> Result<RunWithRequirements, Box<RunRefusal>> {
    run_with_requirements_reading(run, |_, _| ()).map(|(run, ())| run)
}

/// Read the selected call's requirement items from an already checked unit.
/// This is the compile-reuse counterpart of `run_with_requirements` for a
/// caller that has already executed the call against that checked package.
pub fn call_requirements_for(
    checked: &crate::spine::CheckedUnit,
    call: &crate::spine::Call,
) -> Result<CallRequirements, Box<RunRefusal>> {
    let graph = checked.package().graph();
    let members = associate(graph.requirements(), graph, &call.function)
        .map_err(|fault| Box::new(RunRefusal::Fault(fault)))?;
    Ok(CallRequirements::new(call, members))
}

/// The inputs of one [`run_with_requirements`] or
/// [`run_with_requirements_reading`] run: `run`'s
/// arguments (FR-100), the request's fields, the object context and the
/// cancel handle.
pub struct RequirementsRun<'a> {
    /// The program's source identity.
    pub source: SourceIdentity,
    /// The package name the program compiles under.
    pub package_name: String,
    /// The program's request-selected path.
    pub path: &'a str,
    /// The program's bytes.
    pub bytes: &'a [u8],
    /// The admitted domain packages.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The supplied library dependencies.
    pub dependencies: &'a DependencyInput,
    /// The spine's stage limits.
    pub limits: SpineLimits,
    /// The call.
    pub call: &'a Call,
    /// The call's object context.
    pub objects: &'a ObjectEnvironment,
    /// The run's cancel handle.
    pub cancel: &'a Cancel,
}

/// [`run_with_requirements`], handing `read` the checked unit the call was
/// compiled into and the call's requirement items once the call has run, and
/// returning what `read` returns beside the run (FR-961 step 3). `read` sees
/// the same compile as the call, so what it settles describes the package
/// that was executed; it is not called when the run refuses before the call.
///
/// # Errors
///
/// As [`run_with_requirements`].
pub fn run_with_requirements_reading<T>(
    run: &RequirementsRun<'_>,
    read: impl FnOnce(&crate::spine::CheckedUnit, &CallRequirements) -> T,
) -> Result<(RunWithRequirements, T), Box<RunRefusal>> {
    run_with_requirements_reading_and_profile_catalog(run, None, read)
}

/// [`run_with_requirements_reading`] with the request's optional extension
/// catalog available while the program is parsed and checked.
pub fn run_with_requirements_reading_and_profile_catalog<T>(
    run: &RequirementsRun<'_>,
    profile_catalog: Option<ProfileCatalogInput<'_>>,
    read: impl FnOnce(&crate::spine::CheckedUnit, &CallRequirements) -> T,
) -> Result<(RunWithRequirements, T), Box<RunRefusal>> {
    run_with_requirements_reading_and_profile_catalog_and_integer_division(
        run,
        profile_catalog,
        None,
        read,
    )
}

/// [`run_with_requirements_reading_and_profile_catalog`] with an optional
/// caller-selected integer-division law for the program unit (FR-767).
#[implements("FR-621-AC-31")]
pub fn run_with_requirements_reading_and_profile_catalog_and_integer_division<T>(
    run: &RequirementsRun<'_>,
    profile_catalog: Option<ProfileCatalogInput<'_>>,
    integer_division: Option<crate::AdmittedIntegerDivision>,
    read: impl FnOnce(&crate::spine::CheckedUnit, &CallRequirements) -> T,
) -> Result<(RunWithRequirements, T), Box<RunRefusal>> {
    let library_name = package_name_of(&run.package_name)?;
    let (outcome, (requirements, read)) = crate::spine::run_reading_with_integer_division(
        run.source.clone(),
        run.package_name.clone(),
        run.path,
        run.bytes,
        run.packages,
        run.dependencies,
        run.limits,
        run.call,
        run.objects,
        &fsl_eval::execution::SuppliedBackends::default(),
        &fsl_eval::execution::PrepareLimits::default(),
        profile_catalog,
        integer_division,
        crate::spine::CallEmissionPolicy::Requirements,
        run.cancel,
        |checked, _, _, selections| {
            let graph = checked.package().graph();
            let members = associate(graph.requirements(), graph, &run.call.function)
                .map_err(|fault| Box::new(RunRefusal::Fault(fault)))?;
            let requirements = CallRequirements::new(run.call, members)
                .with_temporal_selections(Arc::from(selections));
            let read = read(checked, &requirements);
            Ok((requirements, read))
        },
    )?;
    Ok((
        RunWithRequirements {
            package_name: library_name,
            outcome,
            requirements,
        },
        read,
    ))
}

/// The library name the manifest's package name spells.
pub(crate) fn package_name_of(name: &str) -> Result<LibraryName, Box<RunRefusal>> {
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
pub(crate) fn associate(
    records: &RequirementMap,
    graph: &CheckedGraph,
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
    use crate::spine::{self, ParseRequest};

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n\
        function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }\n";

    fn checked(test: impl FnOnce(&CheckedGraph)) {
        let source = SourceIdentity::new("a", "u");
        let limits = SpineLimits::default();
        let cancel = Cancel::new();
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
            &cancel,
        )
        .expect("selects")
        .into_value();
        let unit = spine::check(
            &parsed,
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            &cancel,
        )
        .expect("checks")
        .into_value();
        test(unit.package().graph());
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
        let population = |fill| Value::Population(PopulationId::new(crate::fixture_node(fill)));
        assert!(same_value(&population(1), &population(1)));
        assert!(!same_value(&population(1), &population(2)));
        let integer = |value: i64| Value::Integer(Integer::from(value));
        assert!(same_value(&integer(3), &integer(3)));
        assert!(!same_value(&integer(3), &integer(4)));
    }
}
