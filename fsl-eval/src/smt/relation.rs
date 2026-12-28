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
use crate::smt::layout::{dummy_terms, value_terms, FieldTerms, StateCopy, StateLayout, StateRef};
use crate::smt::script::{ChargedTerms, Term};
use crate::smt::{Measure, Refusal, SmtEncodingRefusal};

/// One application: a receiver, an operation of it and an argument vector.
pub(crate) struct Application<'s, 'a> {
    receiver: usize,
    operation: &'s SymbolicOperation<'a>,
    arguments: Vec<Value>,
}

/// Refuse `parameter-domain` for the first parameter, in object, operation
/// and parameter order, or declared result, that is not enumerated: it has no
/// finite domain, or more values than FR-120 enumerates.
///
/// # Errors
///
/// [`Refusal::ParameterDomain`] naming the operation and the
/// parameter, or `result`.
#[implements("FR-315-AC-63")]
pub(crate) fn check_domains(subject: &SymbolicSubject<'_>) -> Result<(), SmtEncodingRefusal> {
    for object in &subject.objects {
        for operation in &object.operations {
            for ((name, _), domain) in operation.parameters.iter().zip(&operation.domains) {
                if !is_enumerated(domain) {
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
                    ParameterValues::TooMany(size) => u64::try_from(*size).unwrap_or(u64::MAX),
                    ParameterValues::Unbounded => 0,
                };
                count = count.saturating_mul(size);
            }
            total = total.saturating_add(count);
        }
    }
    total
}

/// Every application of the subject, in step-disjunct order, its argument
/// values copied under `bounds` and `storage`.
///
/// # Errors
///
/// [`Refusal::TooLarge`] for `applications`, before any vector is
/// built; the stop of a copy.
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
        for operation in &object.operations {
            for arguments in argument_vectors(operation, bounds, storage)? {
                applications.push(Application {
                    receiver,
                    operation,
                    arguments,
                });
            }
        }
    }
    Ok(applications)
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
) -> Result<Vec<Vec<Value>>, Stop> {
    let mut vectors: Vec<Vec<Value>> = vec![Vec::new()];
    for domain in &operation.domains {
        let ParameterValues::Values(values) = domain else {
            return Ok(Vec::new());
        };
        let mut extended = Vec::new();
        for prefix in &vectors {
            for value in values {
                let mut vector = Vec::with_capacity(prefix.len() + 1);
                for held in prefix {
                    vector.push(held.checked_copy(bounds, storage)?);
                }
                vector.push(value.checked_copy(bounds, storage)?);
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
        let mut enabled = Vec::new();
        for application in applications {
            match Self::read_application(
                (subject, layout),
                application,
                (copy, &before),
                (terminal, max_candidates),
                route,
            ) {
                Ok((pre, post, enable)) => {
                    precondition_failures.push(pre)?;
                    postcondition_failures.push(post)?;
                    enabled.extend(enable);
                }
                Err(stop @ SmtEncodingRefusal::Stopped(_)) => return Err(stop),
                Err(refusal) => keep(best, refusal),
            }
        }
        let terminal = terminal
            .then(|| Term::not(Term::any(enabled, route.0, route.1)?, route.0, route.1))
            .transpose()?;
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
    ) -> Result<ModelTransition, SmtEncodingRefusal> {
        let receiver = subject
            .objects
            .get(self.receiver)
            .ok_or_else(|| SmtEncodingRefusal::fault("an application has a receiver"))?;
        self.operation
            .transition(&receiver.reference, &self.arguments)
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
        self.operation
            .label(receiver, &self.arguments, bounds, storage)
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

    /// The argument values, one per declared parameter.
    pub(crate) fn arguments(&self) -> &[Value] {
        &self.arguments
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
        let arguments = self
            .arguments
            .iter()
            .map(|value| symbol_of(subject, value, route))
            .collect::<Result<Vec<Option<Sym>>, Stop>>()?;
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
