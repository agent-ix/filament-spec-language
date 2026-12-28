// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 Behavior: the step relation of one subject between two state
//! copies, and the facts about one copy that the relation reads.
//!
//! An application is one operation applied to one receiver and one argument
//! vector, in ascending order of receiver key, then operation name, then
//! argument vector in FR-120's domain order. Its disjunct conjoins the
//! operation's precondition clauses on the `from` copy, its postcondition
//! clauses relating `from` and `to`, and its frame, each clause printed as its
//! definedness condition conjoined with its value. Under infinite-trace the
//! proof-query stutter, which equates every field of the two copies and has no
//! other conjunct, comes last.
//!
//! The facts about a copy are read from that copy and literals alone: each
//! application's precondition and postcondition failures (ADR-018 UE-6) and,
//! when a query needs it, whether the copy is terminal, by FR-120's candidate
//! post-states expanded as literals.

use std::rc::Rc;

use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::{Bounds, Stop, StorageBudget, Value};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use crate::simulation::model::{ParameterValues, ResultValues, SymbolicOperation, SymbolicSubject};
use crate::smt::expression::{Reader, Sym, Views};
use crate::smt::layout::{
    dummy_terms, translated_sort, value_terms, FieldSort, FieldTerms, StateCopy, StateLayout,
    StateRef,
};
use crate::smt::script::{ChargedTerms, ChargedTextBuilder, Script, Sort, Term};
use crate::smt::{Measure, Refusal, SmtEncodingRefusal};

/// One application: a receiver, an operation of it and an argument vector.
pub(crate) struct Application<'s, 'a> {
    receiver: usize,
    operation_index: usize,
    operation: &'s SymbolicOperation<'a>,
    arguments: Vec<ApplicationArgument>,
}

/// One argument of an application: a listed value or a typed query symbol.
pub(crate) enum ApplicationArgument {
    Value(Value),
    Symbol(usize),
}

/// Refuse a parameter only when its declared type has no SMT translation;
/// preserve the existing finite-domain rule for declared results.
///
/// # Errors
///
/// [`Refusal::ParameterDomain`] naming an unsupported parameter type or a
/// declared result outside the existing finite-domain policy.
#[implements("FR-315-AC-69")]
pub(crate) fn check_domains(
    subject: &SymbolicSubject<'_>,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<(), SmtEncodingRefusal> {
    for object in &subject.objects {
        for operation in &object.operations {
            for ((name, value_type), domain) in operation.parameters.iter().zip(&operation.domains)
            {
                if !is_enumerated(domain) && translated_sort(value_type, bounds, storage)?.is_err()
                {
                    return Err(Refusal::ParameterDomain {
                        operation: operation.name.clone(),
                        parameter: name.clone(),
                    }
                    .into());
                }
            }
            if let ResultValues::Declared(domain) = &operation.result {
                if !is_enumerated(domain) {
                    return Err(Refusal::ParameterDomain {
                        operation: operation.name.clone(),
                        parameter: "result".to_owned(),
                    }
                    .into());
                }
            }
        }
    }
    Ok(())
}

/// The positions of the subject's objects whose type conforms to `sup`, in
/// object order.
///
/// # Errors
/// The kernel stop of a bounded conformance test.
pub(crate) fn conforming_objects(
    subject: &SymbolicSubject<'_>,
    sup: &filament_exact::EffectiveId,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<usize>, filament_exact::Stop> {
    let mut conforming = Vec::new();
    for (index, object) in subject.objects.iter().enumerate() {
        if subject
            .types
            .conforms(&object.type_id, sup, bounds, storage)?
        {
            conforming.push(index);
        }
    }
    Ok(conforming)
}

/// Whether `domain` is enumerated: its values are listed, not unbounded or
/// more than FR-120 enumerates. The one place a domain is decided.
fn is_enumerated(domain: &ParameterValues) -> bool {
    match domain {
        ParameterValues::Values(_) => true,
        ParameterValues::TooMany(_) | ParameterValues::Unbounded => false,
    }
}

/// The applications of one step: receivers times operations times argument
/// vectors, summed over the operations. Saturates.
#[implements("FR-315-AC-69")]
pub(crate) fn count_applications(subject: &SymbolicSubject<'_>) -> u64 {
    let mut total: u64 = 0;
    for object in &subject.objects {
        for operation in &object.operations {
            let mut count: u64 = 1;
            for domain in &operation.domains {
                let size = match domain {
                    ParameterValues::Values(values) => {
                        u64::try_from(values.len()).unwrap_or(u64::MAX)
                    }
                    ParameterValues::TooMany(_) => 1,
                    ParameterValues::Unbounded => 1,
                };
                count = count.saturating_mul(size);
            }
            total = total.saturating_add(count);
        }
    }
    total
}

/// Whether any translated operation parameter is represented by a free SMT
/// symbol instead of finite enumeration.
#[implements("FR-315-AC-69")]
pub(crate) fn has_symbolic_parameters(subject: &SymbolicSubject<'_>) -> bool {
    subject
        .objects
        .iter()
        .flat_map(|object| &object.operations)
        .any(|operation| {
            operation.domains.iter().any(|domain| {
                matches!(
                    domain,
                    ParameterValues::TooMany(_) | ParameterValues::Unbounded
                )
            })
        })
}

/// The count of non-enumerated parameter dimensions represented by symbols
/// in one transition tuple.
#[implements("FR-315-AC-69")]
pub(crate) fn symbolic_parameter_count(subject: &SymbolicSubject<'_>) -> u64 {
    subject
        .objects
        .iter()
        .flat_map(|object| &object.operations)
        .flat_map(|operation| &operation.domains)
        .filter(|domain| {
            matches!(
                domain,
                ParameterValues::TooMany(_) | ParameterValues::Unbounded
            )
        })
        .count() as u64
}

/// Every application of the subject, in step-disjunct order, its argument
/// values copied under `bounds` and `storage`.
///
/// # Errors
///
/// [`Refusal::TooLarge`] for `applications`, before any vector is
/// built; the stop of a copy.
#[implements("FR-315-AC-69")]
pub(crate) fn applications<'s, 'a>(
    subject: &'s SymbolicSubject<'a>,
    max_applications: u64,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Vec<Application<'s, 'a>>, SmtEncodingRefusal> {
    let total = count_applications(subject);
    if total > max_applications {
        return Err(Refusal::TooLarge {
            measure: Measure::Applications,
            value: total,
            limit: max_applications,
            setting: Measure::Applications.setting(),
        }
        .into());
    }
    let mut applications = Vec::new();
    for (receiver, object) in subject.objects.iter().enumerate() {
        for (operation_index, operation) in object.operations.iter().enumerate() {
            for arguments in argument_vectors(operation, bounds, storage)? {
                applications.push(Application {
                    receiver,
                    operation_index,
                    operation,
                    arguments,
                });
            }
        }
    }
    Ok(applications)
}

/// Declare the translated non-enumerated parameter constants for one state
/// copy, in receiver, operation, parameter order.
#[implements("FR-315-AC-69")]
pub(crate) fn declare_parameters(
    subject: &SymbolicSubject<'_>,
    copy: &StateCopy,
    script: &mut Script,
    route: (&Bounds, &StorageBudget),
) -> Result<(), SmtEncodingRefusal> {
    for (receiver, object) in subject.objects.iter().enumerate() {
        for (operation_index, operation) in object.operations.iter().enumerate() {
            for (parameter, ((_, value_type), domain)) in operation
                .parameters
                .iter()
                .zip(&operation.domains)
                .enumerate()
            {
                if matches!(domain, ParameterValues::Values(_)) {
                    continue;
                }
                let Ok(sort) = translated_sort(value_type, route.0, route.1)? else {
                    continue;
                };
                let (name, sort) = match sort {
                    FieldSort::Bool => (
                        format!(
                            "{}.a{receiver}.o{operation_index}.p{parameter}",
                            copy.parameter_name()
                        ),
                        Sort::Bool,
                    ),
                    FieldSort::Int(_) => (
                        format!(
                            "{}.a{receiver}.o{operation_index}.p{parameter}",
                            copy.parameter_name()
                        ),
                        Sort::Int,
                    ),
                    _ => continue,
                };
                script.declare(&name, sort)?;
            }
        }
    }
    Ok(())
}

/// Type-range assertions for the translated symbolic parameters of one copy.
#[implements("FR-315-AC-69")]
pub(crate) fn parameter_ranges(
    subject: &SymbolicSubject<'_>,
    copy: &StateCopy,
    route: (&Bounds, &StorageBudget),
) -> Result<Vec<Term>, SmtEncodingRefusal> {
    let mut ranges = Vec::new();
    for (receiver, object) in subject.objects.iter().enumerate() {
        for (operation_index, operation) in object.operations.iter().enumerate() {
            for (parameter, ((_, value_type), domain)) in operation
                .parameters
                .iter()
                .zip(&operation.domains)
                .enumerate()
            {
                if matches!(domain, ParameterValues::Values(_)) {
                    continue;
                }
                let Ok(sort) = translated_sort(value_type, route.0, route.1)? else {
                    continue;
                };
                let FieldSort::Int(Some((lower, upper))) = sort else {
                    continue;
                };
                let symbol = Term::constant(
                    format!(
                        "{}.a{receiver}.o{operation_index}.p{parameter}",
                        copy.parameter_name()
                    ),
                    route.0,
                    route.1,
                )?;
                ranges.push(symbol.within(&lower, &upper, route.0, route.1)?);
            }
        }
    }
    Ok(ranges)
}

/// Every argument vector of `operation`, the first parameter most
/// significant, each parameter's values in domain order, each value copied
/// under `bounds` and `storage`.
///
/// # Errors
/// The stop of a copy.
fn argument_vectors(
    operation: &SymbolicOperation<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Vec<ApplicationArgument>>, Stop> {
    let mut vectors: Vec<Vec<ApplicationArgument>> = vec![Vec::new()];
    for domain in &operation.domains {
        let values: Vec<ApplicationArgument> = match domain {
            ParameterValues::Values(values) => values
                .iter()
                .map(|value| {
                    value
                        .checked_copy(bounds, storage)
                        .map(ApplicationArgument::Value)
                })
                .collect::<Result<_, _>>()?,
            ParameterValues::TooMany(_) | ParameterValues::Unbounded => {
                vec![ApplicationArgument::Symbol(
                    vectors.first().map_or(0, Vec::len),
                )]
            }
        };
        let mut extended = Vec::new();
        for prefix in &vectors {
            for value in &values {
                let mut vector = Vec::with_capacity(prefix.len() + 1);
                for held in prefix {
                    vector.push(match held {
                        ApplicationArgument::Value(value) => {
                            ApplicationArgument::Value(value.checked_copy(bounds, storage)?)
                        }
                        ApplicationArgument::Symbol(index) => ApplicationArgument::Symbol(*index),
                    });
                }
                vector.push(match value {
                    ApplicationArgument::Value(value) => {
                        ApplicationArgument::Value(value.checked_copy(bounds, storage)?)
                    }
                    ApplicationArgument::Symbol(index) => ApplicationArgument::Symbol(*index),
                });
                extended.push(vector);
            }
        }
        vectors = extended;
    }
    Ok(vectors)
}

/// The step disjuncts between two copies.
#[derive(Debug)]
pub(crate) struct StepRelation {
    operations: Vec<Term>,
    stutter: Option<Term>,
}

impl StepRelation {
    /// The relation between `from` and `to` over `applications`; the
    /// proof-query stutter last when `stutter`.
    ///
    /// # Errors
    ///
    /// [`Refusal::OutOfFragment`] naming the first construct of an
    /// applicable clause outside the fragment.
    #[implements("FR-315-AC-69")]
    pub(crate) fn build(
        subject: &SymbolicSubject<'_>,
        layout: &StateLayout,
        applications: &[Application<'_, '_>],
        (from, to): (&StateCopy, &StateCopy),
        stutter: bool,
        route: (&Bounds, &StorageBudget),
    ) -> Result<Self, SmtEncodingRefusal> {
        let before = Views::of(StateRef::Copy(from.clone()));
        let across = Views {
            pre: StateRef::Copy(from.clone()),
            post: StateRef::Copy(to.clone()),
            current: StateRef::Copy(to.clone()),
        };
        let mut operations = Vec::new();
        for application in applications {
            operations.push(application.disjunct(
                subject,
                layout,
                (from, to),
                (&before, &across),
                route,
            )?);
        }
        let stutter = stutter
            .then(|| {
                Term::all(
                    layout.agreements(to, from, route.0, route.1)?,
                    route.0,
                    route.1,
                )
            })
            .transpose()?;
        Ok(Self {
            operations,
            stutter,
        })
    }

    /// The disjuncts in order, the stutter last.
    pub(crate) fn disjuncts(&self) -> impl Iterator<Item = &Term> {
        self.operations.iter().chain(self.stutter.iter())
    }

    /// Some operation disjunct holds (no stutter), the disjuncts copied
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn operation_step(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Term, Stop> {
        Term::any(
            Term::copies(&self.operations, bounds, storage)?,
            bounds,
            storage,
        )
    }

    /// The transition assertion: some disjunct holds, the disjuncts copied
    /// under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn transition(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Term, Stop> {
        Term::any(
            Term::copies(self.disjuncts(), bounds, storage)?,
            bounds,
            storage,
        )
    }
}

/// What reading one copy gives: each application's failures, and whether the
/// copy is terminal.
#[derive(Debug)]
pub(crate) struct CopyFacts {
    precondition_failures: ChargedTerms,
    postcondition_failures: ChargedTerms,
    terminal: Option<Term>,
}

/// Keep the refusal of the earliest row of FR-315's table.
fn keep(best: &mut Option<SmtEncodingRefusal>, refusal: SmtEncodingRefusal) {
    if best.as_ref().is_none_or(|held| refusal.row() < held.row()) {
        *best = Some(refusal);
    }
}

impl CopyFacts {
    /// Read `copy`. The terminal condition is built when `terminal`.
    ///
    /// # Errors
    ///
    /// The refusal of the earliest row of FR-315's table that any
    /// application's reading meets: [`Refusal::FieldDomain`],
    /// [`Refusal::TooLarge`] for `candidates`, or
    /// [`Refusal::OutOfFragment`].
    #[implements("FR-315-AC-70")]
    pub(crate) fn read(
        (subject, layout): (&SymbolicSubject<'_>, &StateLayout),
        applications: &[Application<'_, '_>],
        copy: &StateCopy,
        terminal: bool,
        max_candidates: u64,
        route: (&Bounds, &StorageBudget),
    ) -> Result<Self, SmtEncodingRefusal> {
        let mut best = None;
        let facts = Self::read_each(
            (subject, layout),
            applications,
            copy,
            (terminal, max_candidates),
            route,
            &mut best,
        )?;
        match best {
            Some(refusal) => Err(refusal),
            None => Ok(facts),
        }
    }

    /// A copy of the facts under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            precondition_failures: Term::copies(&self.precondition_failures, bounds, storage)?,
            postcondition_failures: Term::copies(&self.postcondition_failures, bounds, storage)?,
            terminal: self.terminal(bounds, storage)?,
        })
    }

    /// Read each application; a refusal is kept in `best`, and a stop ends
    /// the reading.
    fn read_each(
        (subject, layout): (&SymbolicSubject<'_>, &StateLayout),
        applications: &[Application<'_, '_>],
        copy: &StateCopy,
        (terminal, max_candidates): (bool, u64),
        route: (&Bounds, &StorageBudget),
        best: &mut Option<SmtEncodingRefusal>,
    ) -> Result<Self, SmtEncodingRefusal> {
        let before = Views::of(StateRef::Copy(copy.clone()));
        let mut precondition_failures = ChargedTerms::new(route.1)?;
        let mut postcondition_failures = ChargedTerms::new(route.1)?;
        let mut enumerated_enabled = Vec::new();
        let mut symbolic_exclusions = Vec::new();
        for application in applications {
            match Self::read_application(
                (subject, layout),
                application,
                (copy, &before),
                (terminal, max_candidates),
                route,
            ) {
                Ok((pre, post, enable)) => {
                    precondition_failures.push(application.failure_witness(pre, copy, route)?)?;
                    postcondition_failures.push(application.failure_witness(post, copy, route)?)?;
                    if terminal {
                        if let Some(enable) = enable {
                            if application.has_symbolic_arguments() {
                                symbolic_exclusions
                                    .push(application.terminal_exclusion(enable, copy, route)?);
                            } else {
                                enumerated_enabled.push(enable);
                            }
                        }
                    }
                }
                Err(stop @ SmtEncodingRefusal::Stopped(_)) => return Err(stop),
                Err(refusal) => keep(best, refusal),
            }
        }
        let terminal = if terminal {
            Some(Term::all(
                std::iter::once(Term::not(
                    Term::any(enumerated_enabled, route.0, route.1)?,
                    route.0,
                    route.1,
                )?)
                .chain(symbolic_exclusions),
                route.0,
                route.1,
            )?)
        } else {
            None
        };
        Ok(Self {
            precondition_failures,
            postcondition_failures,
            terminal,
        })
    }

    /// The precondition failure, the postcondition failure and, when
    /// `terminal`, the enabledness of one application at `copy`.
    fn read_application(
        (subject, layout): (&SymbolicSubject<'_>, &StateLayout),
        application: &Application<'_, '_>,
        (copy, before): (&StateCopy, &Views),
        (terminal, max_candidates): (bool, u64),
        route: (&Bounds, &StorageBudget),
    ) -> Result<(Term, Term, Option<Term>), SmtEncodingRefusal> {
        let (bounds, storage) = route;
        let mut earlier: Vec<Term> = Vec::new();
        let mut failures = Vec::new();
        for clause in &application.operation.preconditions {
            let (value, defined) =
                application.read((subject, layout), clause, before, None, route)?;
            let mut failure = Term::copies(&earlier, bounds, storage)?;
            failure.push(Term::not(
                defined.checked_copy(bounds, storage)?,
                bounds,
                storage,
            )?)?;
            failures.push(Term::all(failure, bounds, storage)?);
            earlier.push(Term::all([defined, value], bounds, storage)?);
        }
        let precondition_failure = Term::any(failures, bounds, storage)?;
        let results = application.results(route)?;

        // A postcondition read on the copy itself shows whether any of its
        // clauses holds a construct with a definedness condition.
        let probe = Views {
            pre: StateRef::Copy(copy.clone()),
            post: StateRef::Copy(copy.clone()),
            current: StateRef::Copy(copy.clone()),
        };
        let mut partial = false;
        for result in &results {
            for clause in &application.operation.postconditions {
                partial |= !application
                    .read((subject, layout), clause, &probe, result.as_ref(), route)?
                    .1
                    .is_truth(true);
            }
        }
        if !partial && !terminal {
            return Ok((precondition_failure, Term::truth(false), None));
        }
        let mut ready = Vec::new();
        let mut broken = Vec::new();
        for candidate in application.candidates((subject, layout), copy, max_candidates, route)? {
            let views = Views {
                pre: StateRef::Copy(copy.clone()),
                post: candidate.clone(),
                current: candidate,
            };
            let mut accepted: Vec<Term> = Vec::new();
            for result in &results {
                let mut holds_all = Vec::new();
                let mut kept = Vec::new();
                let mut undefined = Vec::new();
                for clause in &application.operation.postconditions {
                    let (value, defined) = application.read(
                        (subject, layout),
                        clause,
                        &views,
                        result.as_ref(),
                        route,
                    )?;
                    holds_all.push(Term::all(
                        [
                            defined.checked_copy(bounds, storage)?,
                            value.checked_copy(bounds, storage)?,
                        ],
                        bounds,
                        storage,
                    )?);
                    kept.push(
                        defined
                            .checked_copy(bounds, storage)?
                            .implies(value, bounds, storage)?,
                    );
                    undefined.push(Term::not(defined, bounds, storage)?);
                }
                let holds_here = Term::all(holds_all, bounds, storage)?;
                // FR-120 stops at the first result the postcondition
                // accepts, so a later result's failure needs every earlier
                // one rejected.
                let mut failure = Term::copies(&accepted, bounds, storage)?;
                for term in &mut failure[..] {
                    *term =
                        Term::not(std::mem::replace(term, Term::truth(false)), bounds, storage)?;
                }
                failure.push(Term::all(
                    [
                        Term::all(kept, bounds, storage)?,
                        Term::any(undefined, bounds, storage)?,
                    ],
                    bounds,
                    storage,
                )?)?;
                broken.push(Term::all(failure, bounds, storage)?);
                ready.push(holds_here.checked_copy(bounds, storage)?);
                accepted.push(holds_here);
            }
        }
        let enabled = if terminal {
            let mut enabled = Term::copies(&earlier, bounds, storage)?;
            enabled.push(Term::any(ready, bounds, storage)?)?;
            Some(Term::all(enabled, bounds, storage)?)
        } else {
            None
        };
        let postcondition_failure = if partial {
            Term::all(
                earlier
                    .into_iter()
                    .chain([Term::any(broken, bounds, storage)?]),
                bounds,
                storage,
            )?
        } else {
            Term::truth(false)
        };
        Ok((precondition_failure, postcondition_failure, enabled))
    }

    /// Some application's precondition is undefined on the copy, after the
    /// clauses before it hold.
    pub(crate) fn precondition_failures(&self) -> &[Term] {
        &self.precondition_failures
    }

    /// Some application is a candidate step with an undefined postcondition
    /// and no false one.
    pub(crate) fn postcondition_failures(&self) -> &[Term] {
        &self.postcondition_failures
    }

    /// The copy is terminal: no application is enabled; a copy under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn terminal(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Term>, Stop> {
        self.terminal
            .as_ref()
            .map(|terminal| terminal.checked_copy(bounds, storage))
            .transpose()
    }
}

impl Application<'_, '_> {
    /// The transition FR-120 gives this application: the step label `μ_U`
    /// reads (FR-315 "Hyper self-composition queries").
    pub(crate) fn transition(
        &self,
        subject: &SymbolicSubject<'_>,
        route: (&Bounds, &StorageBudget),
    ) -> Result<ModelTransition, SmtEncodingRefusal> {
        let receiver = subject
            .objects
            .get(self.receiver)
            .ok_or_else(|| SmtEncodingRefusal::fault("an application has a receiver"))?;
        let arguments = self
            .arguments
            .iter()
            .map(|argument| match argument {
                ApplicationArgument::Value(value) => {
                    value.checked_copy(route.0, route.1).map_err(Into::into)
                }
                ApplicationArgument::Symbol(_) => Err(SmtEncodingRefusal::fault(
                    "a concrete transition label has no symbolic arguments",
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        self.operation.transition(&receiver.reference, &arguments)
    }

    /// The application as a refusal names it: the operation applied to its
    /// arguments, led by the receiver's key when the subject holds several
    /// objects.
    ///
    /// # Errors
    /// The kernel stop of rendering an argument.
    pub(crate) fn label(
        &self,
        subject: &SymbolicSubject<'_>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<String, filament_exact::Stop> {
        let receiver = if subject.objects.len() > 1 {
            subject
                .objects
                .get(self.receiver)
                .map(|object| object.key.as_str())
        } else {
            None
        };
        let arguments = self
            .arguments
            .iter()
            .map(|argument| match argument {
                ApplicationArgument::Value(value) => value.checked_copy(bounds, storage),
                ApplicationArgument::Symbol(index) => Ok(Value::Integer(
                    filament_exact::Integer::from(i64::try_from(*index).unwrap_or(i64::MAX)),
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        self.operation.label(receiver, &arguments, bounds, storage)
    }
}

impl<'s, 'a> Application<'s, 'a> {
    /// The receiver's index among the subject's objects.
    pub(crate) const fn receiver(&self) -> usize {
        self.receiver
    }

    /// The operation applied.
    pub(crate) const fn operation(&self) -> &'s SymbolicOperation<'a> {
        self.operation
    }

    /// The clause symbols for this application's complete argument tuple.
    #[implements("FR-315-AC-69")]
    pub(crate) fn argument_symbols(
        &self,
        subject: &SymbolicSubject<'_>,
        copy: &StateCopy,
        route: (&Bounds, &StorageBudget),
    ) -> Result<Vec<Option<Sym>>, SmtEncodingRefusal> {
        self.arguments
            .iter()
            .enumerate()
            .map(|(index, argument)| match argument {
                ApplicationArgument::Value(value) => {
                    symbol_of(subject, value, route).map_err(Into::into)
                }
                ApplicationArgument::Symbol(_) => {
                    let Some((_, value_type)) = self.operation.parameters.get(index) else {
                        return Ok(None);
                    };
                    let Ok(sort) = translated_sort(value_type, route.0, route.1)? else {
                        return Ok(None);
                    };
                    let symbol = format!(
                        "{}.a{}.o{}.p{}",
                        copy.parameter_name(),
                        self.receiver,
                        self.operation_index,
                        index
                    );
                    Ok(match sort {
                        FieldSort::Bool => {
                            Some(Sym::Bool(Term::constant(symbol, route.0, route.1)?))
                        }
                        FieldSort::Int(_) => {
                            Some(Sym::Int(Term::constant(symbol, route.0, route.1)?))
                        }
                        _ => None,
                    })
                }
            })
            .collect()
    }

    pub(crate) fn has_symbolic_arguments(&self) -> bool {
        self.arguments
            .iter()
            .any(|argument| matches!(argument, ApplicationArgument::Symbol(_)))
    }

    /// Existentially bind a separate admissible tuple for an operation
    /// partiality witness. A failure means at least one translated argument
    /// tuple makes the precondition or postcondition undefined.
    #[implements("FR-315-AC-70")]
    fn failure_witness(
        &self,
        failure: Term,
        copy: &StateCopy,
        route: (&Bounds, &StorageBudget),
    ) -> Result<Term, SmtEncodingRefusal> {
        if failure.is_truth(false) {
            return Ok(failure);
        }
        let symbolic: Vec<(usize, FieldSort)> = self
            .arguments
            .iter()
            .enumerate()
            .filter_map(|(index, argument)| {
                if !matches!(argument, ApplicationArgument::Symbol(_)) {
                    return None;
                }
                let (_, value_type) = self.operation.parameters.get(index)?;
                let Ok(sort) = translated_sort(value_type, route.0, route.1).ok()? else {
                    return None;
                };
                Some((index, sort))
            })
            .collect();
        failure_witness_for_symbols(
            failure,
            &symbolic,
            self.receiver,
            self.operation_index,
            &self.operation.name,
            copy,
            route,
        )
    }

    #[implements("FR-315-AC-70")]
    fn terminal_exclusion(
        &self,
        enabled: Term,
        copy: &StateCopy,
        route: (&Bounds, &StorageBudget),
    ) -> Result<Term, SmtEncodingRefusal> {
        let symbolic: Vec<(usize, FieldSort)> = self
            .arguments
            .iter()
            .enumerate()
            .filter_map(|(index, argument)| {
                if !matches!(argument, ApplicationArgument::Symbol(_)) {
                    return None;
                }
                let (_, value_type) = self.operation.parameters.get(index)?;
                let Ok(sort) = translated_sort(value_type, route.0, route.1).ok()? else {
                    return None;
                };
                match sort {
                    FieldSort::Bool | FieldSort::Int(_) => Some((index, sort)),
                    _ => None,
                }
            })
            .collect();
        if symbolic.len()
            != self
                .arguments
                .iter()
                .filter(|argument| matches!(argument, ApplicationArgument::Symbol(_)))
                .count()
        {
            return Err(Refusal::OutOfFragment {
                form: "a symbolic parameter without a terminal quantifier sort",
                locus: crate::smt::refusal::ExpressionLocus {
                    clause: self.operation.name.clone(),
                    node: 0,
                    component: Some("parameter".to_owned()),
                },
            }
            .into());
        }
        if symbolic.is_empty() {
            return Ok(Term::not(enabled, route.0, route.1)?);
        }
        let mut ranges = Vec::new();
        let body = enabled.text(route.0, route.1)?;
        let mut substitutions = Vec::new();
        for (index, sort) in &symbolic {
            let free = format!(
                "{}.a{}.o{}.p{}",
                copy.parameter_name(),
                self.receiver,
                self.operation_index,
                index
            );
            let bound =
                quantified_parameter_name('u', copy, self.receiver, self.operation_index, *index);
            substitutions.push((free, bound.clone()));
            match sort {
                FieldSort::Bool => {}
                FieldSort::Int(range) => {
                    if let Some((lower, upper)) = range {
                        ranges.push(
                            Term::constant(&bound, route.0, route.1)?
                                .within(lower, upper, route.0, route.1)?,
                        );
                    }
                }
                _ => {
                    return Err(Refusal::OutOfFragment {
                        form: "a symbolic parameter without a terminal quantifier sort",
                        locus: crate::smt::refusal::ExpressionLocus {
                            clause: self.operation.name.clone(),
                            node: 0,
                            component: Some("parameter".to_owned()),
                        },
                    }
                    .into());
                }
            }
        }
        let guard = Term::all(ranges, route.0, route.1)?.text(route.0, route.1)?;
        let mut formula = ChargedTextBuilder::new(route.1)?;
        formula.push_str("(forall (", route.0)?;
        for (declaration_index, (index, sort)) in symbolic.iter().enumerate() {
            if declaration_index != 0 {
                formula.push_str(" ", route.0)?;
            }
            let bound =
                quantified_parameter_name('u', copy, self.receiver, self.operation_index, *index);
            formula.push_str("(", route.0)?;
            formula.push_str(&bound, route.0)?;
            formula.push_str(
                match sort {
                    FieldSort::Bool => " Bool)",
                    FieldSort::Int(_) => " Int)",
                    _ => unreachable!(),
                },
                route.0,
            )?;
        }
        formula.push_str(") (=> ", route.0)?;
        formula.push_str(guard.as_str(), route.0)?;
        formula.push_str(" (not ", route.0)?;
        append_substituted(body.as_str(), &substitutions, &mut formula, route.0)?;
        formula.push_str(")))", route.0)?;
        Ok(Term::raw_charged(formula.finish(), route.0, route.1)?)
    }

    /// The application's step disjunct between `from` and `to`, as one
    /// conjunction of [`Self::conjuncts`].
    pub(crate) fn disjunct(
        &self,
        subject: &SymbolicSubject<'_>,
        layout: &StateLayout,
        copies: (&StateCopy, &StateCopy),
        views: (&Views, &Views),
        route: (&Bounds, &StorageBudget),
    ) -> Result<Term, SmtEncodingRefusal> {
        let (bounds, storage) = route;
        Ok(Term::all(
            self.conjuncts(subject, layout, copies, views, route)?,
            bounds,
            storage,
        )?)
    }

    /// The conjuncts of the application's step disjunct between `from` and `to`: its
    /// precondition clauses on `from` (read through `before`), its
    /// postcondition relating the two copies (read through `across`), and
    /// its frame, each clause its definedness conjoined with its value.
    pub(crate) fn conjuncts(
        &self,
        subject: &SymbolicSubject<'_>,
        layout: &StateLayout,
        (from, to): (&StateCopy, &StateCopy),
        (before, across): (&Views, &Views),
        route: (&Bounds, &StorageBudget),
    ) -> Result<Vec<Term>, SmtEncodingRefusal> {
        let mut conjuncts = Vec::new();
        for clause in &self.operation.preconditions {
            let (value, defined) = self.read((subject, layout), clause, before, None, route)?;
            conjuncts.push(Term::all([defined, value], route.0, route.1)?);
        }
        if matches!(self.operation.result, ResultValues::None) {
            for clause in &self.operation.postconditions {
                let (value, defined) = self.read((subject, layout), clause, across, None, route)?;
                conjuncts.push(Term::all([defined, value], route.0, route.1)?);
            }
        } else {
            let mut alternatives = Vec::new();
            for result in &self.results(route)? {
                let mut clauses = Vec::new();
                for clause in &self.operation.postconditions {
                    let (value, defined) =
                        self.read((subject, layout), clause, across, result.as_ref(), route)?;
                    clauses.push(Term::all([defined, value], route.0, route.1)?);
                }
                alternatives.push(Term::all(clauses, route.0, route.1)?);
            }
            conjuncts.push(Term::any(alternatives, route.0, route.1)?);
        }
        conjuncts.extend(self.frame(subject, layout, from, to, route)?);
        Ok(conjuncts)
    }
}

/// Bind the symbolic parameters occurring in a partial-application failure
/// to one independent, range-guarded tuple.
fn failure_witness_for_symbols(
    failure: Term,
    symbolic: &[(usize, FieldSort)],
    receiver: usize,
    operation_index: usize,
    operation_name: &str,
    copy: &StateCopy,
    route: (&Bounds, &StorageBudget),
) -> Result<Term, SmtEncodingRefusal> {
    if failure.is_truth(false) || symbolic.is_empty() {
        return Ok(failure);
    }
    let mut ranges = Vec::new();
    let body = failure.text(route.0, route.1)?;
    let mut substitutions = Vec::new();
    for (index, sort) in symbolic {
        let free = format!(
            "{}.a{}.o{}.p{}",
            copy.parameter_name(),
            receiver,
            operation_index,
            index
        );
        let bound = quantified_parameter_name('f', copy, receiver, operation_index, *index);
        substitutions.push((free, bound.clone()));
        match sort {
            FieldSort::Bool => {}
            FieldSort::Int(range) => {
                if let Some((lower, upper)) = range {
                    ranges.push(
                        Term::constant(&bound, route.0, route.1)?
                            .within(lower, upper, route.0, route.1)?,
                    );
                }
            }
            _ => {
                return Err(Refusal::OutOfFragment {
                    form: "a symbolic partiality witness without an SMT sort",
                    locus: crate::smt::refusal::ExpressionLocus {
                        clause: operation_name.to_owned(),
                        node: 0,
                        component: Some("parameter".to_owned()),
                    },
                }
                .into());
            }
        }
    }
    let guard = Term::all(ranges, route.0, route.1)?.text(route.0, route.1)?;
    let mut formula = ChargedTextBuilder::new(route.1)?;
    formula.push_str("(exists (", route.0)?;
    for (declaration_index, (index, sort)) in symbolic.iter().enumerate() {
        if declaration_index != 0 {
            formula.push_str(" ", route.0)?;
        }
        let bound = quantified_parameter_name('f', copy, receiver, operation_index, *index);
        formula.push_str("(", route.0)?;
        formula.push_str(&bound, route.0)?;
        formula.push_str(
            match sort {
                FieldSort::Bool => " Bool)",
                FieldSort::Int(_) => " Int)",
                _ => unreachable!(),
            },
            route.0,
        )?;
    }
    formula.push_str(") (and ", route.0)?;
    formula.push_str(guard.as_str(), route.0)?;
    formula.push_str(" ", route.0)?;
    append_substituted(body.as_str(), &substitutions, &mut formula, route.0)?;
    formula.push_str("))", route.0)?;
    Ok(Term::raw_charged(formula.finish(), route.0, route.1)?)
}

/// The binder for one operation parameter at `copy`'s state and trace.
fn quantified_parameter_name(
    kind: char,
    copy: &StateCopy,
    receiver: usize,
    operation_index: usize,
    parameter_index: usize,
) -> String {
    let position = copy.name().strip_prefix('s').unwrap_or(copy.name());
    if kind == 'u' {
        format!("{kind}{position}.{receiver}.{operation_index}.{parameter_index}")
    } else {
        format!("{kind}{position}.a{receiver}.o{operation_index}.p{parameter_index}")
    }
}

/// Append one token-aware simultaneous substitution directly into a charged
/// formula buffer. SMT-LIB symbols in this encoding are separated by spaces
/// and parentheses, so no intermediate formula-sized string is needed.
fn append_substituted(
    source: &str,
    substitutions: &[(String, String)],
    output: &mut ChargedTextBuilder,
    bounds: &Bounds,
) -> Result<(), Stop> {
    let mut token_start = 0;
    for (index, character) in source.char_indices() {
        if character.is_whitespace() || "()".contains(character) {
            if token_start < index {
                let token = &source[token_start..index];
                let replacement = substitutions
                    .iter()
                    .find_map(|(free, bound)| (free == token).then_some(bound.as_str()))
                    .unwrap_or(token);
                output.push_str(replacement, bounds)?;
            }
            output.push_str(&source[index..index + character.len_utf8()], bounds)?;
            token_start = index + character.len_utf8();
        }
    }
    if token_start < source.len() {
        let token = &source[token_start..];
        let replacement = substitutions
            .iter()
            .find_map(|(free, bound)| (free == token).then_some(bound.as_str()))
            .unwrap_or(token);
        output.push_str(replacement, bounds)?;
    }
    Ok(())
}

#[cfg(test)]
mod symbolic_parameter_tests {
    use super::{
        append_substituted, failure_witness_for_symbols, quantified_parameter_name, FieldSort,
        StateCopy, Term,
    };
    use crate::smt::script::ChargedTextBuilder;
    use filament_exact::{Integer, StorageBox};
    use ix_trace_rs::trace;

    #[trace("TC-900", "FR-315-AC-70")]
    #[test]
    fn terminal_binder_substitution_keeps_parameter_indices_distinct() {
        let source = "(and (= s0.a0.o0.p1 1) (= s0.a0.o0.p10 2))";
        let substitutions = [
            ("s0.a0.o0.p1".to_owned(), "u0.0.0.1".to_owned()),
            ("s0.a0.o0.p10".to_owned(), "u0.0.0.10".to_owned()),
        ];
        let (bounds, storage) = crate::test_support::context();
        let mut output = ChargedTextBuilder::new(&storage).expect("builder is admitted");
        append_substituted(source, &substitutions, &mut output, &bounds)
            .expect("substitution is admitted");
        let bound = output.finish();
        assert_eq!(bound.as_str(), "(and (= u0.0.0.1 1) (= u0.0.0.10 2))");
    }

    /// FR-315-AC-70: the final failure is existential over its own bounded
    /// tuple, so an induction premise excludes every failing argument even
    /// when the transition tuple has a different defined value.
    #[trace("TC-900", "FR-315-AC-70")]
    #[test]
    fn partiality_failure_binds_an_independent_range_guarded_tuple() {
        let (bounds, storage) = crate::test_support::context();
        let lower = StorageBox::admitted(Integer::from(0_i64), &bounds, &storage)
            .expect("range endpoint is admitted");
        let upper = StorageBox::admitted(Integer::from(70_000_i64), &bounds, &storage)
            .expect("range endpoint is admitted");
        let failure = Term::raw("(= s0.a0.o0.p0 70000)", &bounds, &storage)
            .expect("failure term is admitted");
        let witness = failure_witness_for_symbols(
            failure,
            &[(0, FieldSort::Int(Some((lower.clone(), upper.clone()))))],
            0,
            0,
            "widen",
            &StateCopy::at(0),
            (&bounds, &storage),
        )
        .expect("the translated parameter has a bounded Int sort");
        let expected = "(exists ((f0.a0.o0.p0 Int)) (and (and (<= 0 f0.a0.o0.p0) (<= f0.a0.o0.p0 70000)) (= f0.a0.o0.p0 70000)))";
        let text = witness.text(&bounds, &storage).expect("the witness prints");
        assert_eq!(text, expected);
        let premise = Term::not(witness, &bounds, &storage)
            .expect("the witness negation is admitted")
            .text(&bounds, &storage)
            .expect("the induction premise prints");
        assert_eq!(premise, format!("(not {expected})"));
        assert!(!text.contains("s0.a0.o0.p0"));

        assert_eq!(
            quantified_parameter_name('u', &StateCopy::at(1), 0, 0, 0),
            "u1.0.0.0"
        );
        let joint = StateCopy::hyper(1, "a");
        assert_eq!(
            quantified_parameter_name('f', &joint, 0, 0, 0),
            "f1.a.a0.o0.p0"
        );
        assert_eq!(
            quantified_parameter_name('u', &joint, 0, 0, 0),
            "u1.a.0.0.0"
        );
        assert_eq!(
            quantified_parameter_name('u', &joint, 0, 0, 1),
            "u1.a.0.0.1"
        );
        let hyper_witness = failure_witness_for_symbols(
            Term::raw("(= s1.a.a0.o0.p0 70000)", &bounds, &storage)
                .expect("failure term is admitted"),
            &[(0, FieldSort::Int(Some((lower, upper))))],
            0,
            0,
            "widen",
            &joint,
            (&bounds, &storage),
        )
        .expect("the hyper copy has a translated bounded parameter");
        assert_eq!(
            hyper_witness.text(&bounds, &storage).expect("the witness prints"),
            "(exists ((f1.a.a0.o0.p0 Int)) (and (and (<= 0 f1.a.a0.o0.p0) (<= f1.a.a0.o0.p0 70000)) (= f1.a.a0.o0.p0 70000)))"
        );
    }
}

/// The clause `clause` of an operation applied to the object `receiver`,
/// with `arguments` (one per declared parameter of `operation`) and
/// `result` bound as symbols, read over `views`: its Boolean and its
/// definedness. The refinement encoding binds terms evaluated over another
/// subject's copy, where a step relation binds literals.
pub(crate) fn read_bound(
    (subject, layout): (&SymbolicSubject<'_>, &StateLayout),
    clause: &CheckedStateClause,
    views: &Views,
    (receiver, operation, arguments, result): (
        usize,
        &SymbolicOperation<'_>,
        &[Option<Sym>],
        Option<Sym>,
    ),
    route: (&Bounds, &StorageBudget),
) -> Result<(Term, Term), SmtEncodingRefusal> {
    let (bounds, storage) = route;
    let mut slots = vec![Some(Sym::Object(receiver))];
    let mut declared = clause.parameters().iter().skip(1);
    if clause.binds_result() {
        declared.next();
        slots.push(result);
    }
    for (name, _) in declared {
        let value = match operation
            .parameters
            .iter()
            .position(|(parameter, _)| parameter == name)
            .and_then(|position| arguments.get(position))
        {
            Some(Some(sym)) => Some(sym.checked_copy(bounds, storage)?),
            _ => None,
        };
        slots.push(value);
    }
    let reads = clause.reads().collect();
    Reader::new(
        layout,
        subject,
        clause.name(),
        clause.observation(),
        reads,
        views,
        slots,
        route,
    )
    .boolean(clause.body().root())
}

/// Whether `operation` applied to `receiver` may write `field` of `object`.
pub(crate) fn writes(
    subject: &SymbolicSubject<'_>,
    operation: &SymbolicOperation<'_>,
    receiver: usize,
    (object, field): (usize, usize),
) -> bool {
    let field = &subject.objects[object].fields[field];
    operation.modifies.contains(&field.key)
        || (object == receiver && operation.receiver_modifies.contains(&field.key))
}

/// The values an operation's result takes, in FR-120's result order, each
/// copied under `bounds` and `storage`; one absent value for an operation
/// with no result.
///
/// # Errors
/// The stop of a copy.
pub(crate) fn result_values(
    operation: &SymbolicOperation<'_>,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Vec<Option<Value>>, Stop> {
    match &operation.result {
        ResultValues::Declared(ParameterValues::Values(values)) => values
            .iter()
            .map(|value| value.checked_copy(bounds, storage).map(Some))
            .collect(),
        _ => Ok(vec![None]),
    }
}

impl<'a> Application<'_, 'a> {
    /// The values the operation's result takes, in FR-120's result order;
    /// one absent value for an operation with no result.
    fn results(&self, route: (&Bounds, &StorageBudget)) -> Result<Vec<Option<Value>>, Stop> {
        result_values(self.operation, route)
    }

    /// The clause's body as a Boolean and its definedness, with `self`, the
    /// parameters, the arguments and `result` bound.
    fn read(
        &self,
        (subject, layout): (&SymbolicSubject<'_>, &StateLayout),
        clause: &CheckedStateClause,
        views: &Views,
        result: Option<&Value>,
        route: (&Bounds, &StorageBudget),
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        // An argument of no SMT sort binds no symbol, and a read of it
        // refuses.
        let copy = match &views.pre {
            StateRef::Copy(copy) => copy,
            StateRef::Candidate { base, .. } => base,
        };
        let arguments = self.argument_symbols(subject, copy, route)?;
        let result = match result {
            Some(value) => symbol_of(subject, value, route)?,
            None => None,
        };
        read_bound(
            (subject, layout),
            clause,
            views,
            (self.receiver, self.operation, &arguments, result),
            route,
        )
    }
    /// Whether the frame lets the operation write `field` of `object`.
    fn writes(&self, subject: &SymbolicSubject<'_>, object: usize, field: usize) -> bool {
        writes(subject, self.operation, self.receiver, (object, field))
    }

    /// Every field the frame does not let the operation write is unchanged,
    /// copy `to` with copy `from`.
    fn frame(
        &self,
        subject: &SymbolicSubject<'_>,
        layout: &StateLayout,
        from: &StateCopy,
        to: &StateCopy,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<Vec<Term>, Stop> {
        let mut frame = Vec::new();
        for (index, object) in subject.objects.iter().enumerate() {
            for field in 0..object.fields.len() {
                if !self.writes(subject, index, field) {
                    frame.extend(layout.unchanged(to, from, index, field, bounds, storage)?);
                }
            }
        }
        Ok(frame)
    }

    /// The candidate post-states over `base`, in FR-120's order: objects in
    /// order, the fields they may be written in declaration order, the last
    /// varying fastest, an optional field's absence before its values.
    ///
    /// # Errors
    ///
    /// [`Refusal::FieldDomain`] for the first written field, in
    /// object and field order, with no finite domain, then
    /// [`Refusal::TooLarge`] for `candidates`.
    fn candidates(
        &self,
        (subject, layout): (&SymbolicSubject<'_>, &StateLayout),
        base: &StateCopy,
        max_candidates: u64,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<Vec<StateRef>, SmtEncodingRefusal> {
        for (index, object) in subject.objects.iter().enumerate() {
            for (field, symbolic) in object.fields.iter().enumerate() {
                if self.writes(subject, index, field) && symbolic.domain_len.is_none() {
                    return Err(Refusal::FieldDomain {
                        object: object.key.clone(),
                        field: symbolic.name.clone(),
                    }
                    .into());
                }
            }
        }
        // (object, field in layout order, values with absence first)
        let mut dimensions: Vec<((usize, usize), Vec<FieldTerms>)> = Vec::new();
        let mut count: u64 = 1;
        for (index, object) in subject.objects.iter().enumerate() {
            let mut order: Vec<usize> = (0..object.fields.len()).collect();
            order.sort_by_key(|field| object.fields[*field].declared);
            for field in order {
                if !self.writes(subject, index, field) {
                    continue;
                }
                let symbolic = &object.fields[field];
                let radix = symbolic
                    .domain_len
                    .unwrap_or(0)
                    .saturating_add(u128::from(symbolic.optional));
                count = count.saturating_mul(u64::try_from(radix).unwrap_or(u64::MAX));
                if count > max_candidates {
                    return Err(Refusal::TooLarge {
                        measure: Measure::Candidates,
                        value: count,
                        limit: max_candidates,
                        setting: Measure::Candidates.setting(),
                    }
                    .into());
                }
                let sort = layout.objects()[index].fields()[field].sort();
                let mut options = Vec::new();
                if symbolic.optional {
                    let mut absent = dummy_terms(sort, bounds, storage)?;
                    absent.present = Some(Term::literal(false));
                    options.push(absent);
                }
                for value in &symbolic.values {
                    let mut terms = value_terms(sort, value, bounds, storage)?
                        .ok_or_else(|| SmtEncodingRefusal::fault("candidate-value-sort"))?;
                    terms.present = symbolic.optional.then(|| Term::literal(true));
                    options.push(terms);
                }
                dimensions.push(((index, field), options));
            }
        }
        let mut candidates = Vec::new();
        let mut digits = vec![0usize; dimensions.len()];
        if dimensions.iter().any(|(_, options)| options.is_empty()) {
            return Ok(candidates);
        }
        loop {
            let written = dimensions
                .iter()
                .zip(&digits)
                .map(|((at, options), digit)| {
                    Ok((*at, options[*digit].checked_copy(bounds, storage)?))
                })
                .collect::<Result<Vec<((usize, usize), FieldTerms)>, Stop>>()?;
            candidates.push(StateRef::Candidate {
                base: base.clone(),
                written: Rc::new(written),
            });
            let mut position = digits.len();
            loop {
                let Some(previous) = position.checked_sub(1) else {
                    return Ok(candidates);
                };
                position = previous;
                digits[position] += 1;
                if digits[position] < dimensions[position].1.len() {
                    break;
                }
                digits[position] = 0;
            }
        }
    }
}

/// The symbol `value` binds, an integer copied under the route's bounds and
/// storage; none for a value of no SMT sort.
///
/// # Errors
/// The stop of a copy.
pub(crate) fn symbol_of(
    subject: &SymbolicSubject<'_>,
    value: &Value,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Option<Sym>, Stop> {
    Ok(match value {
        Value::Boolean(value) => Some(Sym::Bool(Term::literal(*value))),
        Value::Integer(value) => Some(Sym::Int(Term::integer(
            value.checked_copy(bounds, storage)?,
            bounds,
            storage,
        )?)),
        Value::Enum(member) => Some(Sym::Int(Term::int(
            i64::from(member.rank()),
            bounds,
            storage,
        )?)),
        Value::Reference(reference) => subject
            .objects
            .iter()
            .position(|object| object.reference == *reference)
            .map(Sym::Object),
        _ => None,
    })
}
