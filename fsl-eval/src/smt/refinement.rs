// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Refinement queries" (FSpec FR-468, FR-146): the per-step
//! simulation queries of a refinement, whose refutations FR-314's
//! `check_refinement_smt_proof` checks.
//!
//! [`encode_refinement_query`] encodes the `Initial` query or the `Step`
//! query of one step row, by its declaration position, over the concrete
//! subject's state copies `s0` (and `s1`). `map(s)` is read as terms: each
//! abstract object is the key-preserving image of a concrete object, and
//! each of its fields is its mapping row read over the concrete copy with
//! `self` bound to that object, together with the row's definedness.
//!
//! Every assertion is printed in FR-315's refinement-query normal form
//! ([`Term::normal`]), which removes the shapes its rules name (double
//! negation, constant operands, nested junctions, implications, foldable
//! arithmetic); arithmetic atoms keep their built orientation. The
//! script is FR-315's normative order, which FR-314 compares byte for
//! byte: `(set-logic QF_LIA)`; the `declare-const` commands of `s0`, then of
//! `s1`; the range assertions of `s0`, then of `s1`; for `Initial` the
//! concrete initial-state predicate on `s0`; the hypothesis list `H` on `s0`
//! (the concrete model's invariant clauses in ascending name order, each over
//! the objects whose type conforms to its context in reference-key order);
//! then one assertion and `(check-sat)`. For `Initial` the assertion is
//! `(or (not D) (not R))`, `R` the disjunction over the abstract initial
//! states of `map(s0)`'s field equalities with each. For `Step { row }` it
//! is the row disjunction: over the row's applications, the operation
//! disjunct's conjuncts followed by `(or (not D_a) (not R_a))`; the normal
//! form prints a disjunct equal to an earlier one once. `D` conjoins the definedness of the
//! receiver, the arguments, the mapping rows over `s0`, then over `s1`.
//!
//! The encoding reads no encoding limit (FR-314 "Encoding limits"). It
//! checks FR-315's refinement refusals first, in order: a hidden or history
//! field, an `any` row, a protocol step class, a row that binds the result,
//! a `_` argument; then the subject refusals; then `out-of-fragment` over the
//! terms of the query.

use filament_checked::model::refinement::{
    CheckedRefinement, CheckedRow, CheckedStepClass, CheckedStepTarget,
};
use std::rc::Rc;

use filament_checked::model::observation::Observation;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use fsl_package_base::CheckedPackage;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::model_subject::ModelSubject;
use crate::simulation::model::{ModelSystem, SymbolicSubject};
use crate::smt::expression::{Encoded, Reader, Sym, Views};
use crate::smt::layout::{value_term, FieldTerms, StateCopy, StateLayout, StateRef};
use crate::smt::refusal::ExpressionLocus;
use crate::smt::relation::{
    applications, check_domains, declare_parameters, has_symbolic_parameters, parameter_ranges,
    read_bound, result_values, symbol_of, writes, Application,
};
use crate::smt::script::{Script, Term};
use crate::smt::{Measure, Refusal, SmtEncodingRefusal};

/// FR-314's request of a refinement item: the recompiled package, the
/// refinement node, and the re-admitted concrete and abstract subjects. It
/// is not FR-338's `CertificateRequest`, which holds one model subject and a
/// temporal item.
pub struct RefinementCertificateRequest<'a> {
    /// The recompiled package that declares the refinement.
    pub package: &'a CheckedPackage,
    /// The refinement's node key (FSpec FR-375).
    pub refinement: NodeKey,
    /// The concrete subject.
    pub concrete: &'a ModelSubject<'a>,
    /// The abstract subject.
    pub abstract_: &'a ModelSubject<'a>,
}

/// Which refinement query to encode.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RefinementQueryKind {
    /// The initial query: every concrete initial state maps to an abstract
    /// initial state.
    Initial,
    /// The step query of the step row at this zero-based declaration
    /// position.
    Step {
        /// The row's position.
        row: u64,
    },
}

/// `subject-admission`, the refusal of a subject that did not admit.
fn subject_admission(
    failure: fsl_semantics::model::observation::AdmissionFailure,
) -> SmtEncodingRefusal {
    Refusal::SubjectAdmission(Box::new(failure)).into()
}

/// `out-of-fragment` at the construct `form` of `clause`.
fn out_of_fragment(clause: &str, form: &'static str) -> SmtEncodingRefusal {
    Refusal::OutOfFragment {
        form,
        locus: ExpressionLocus {
            clause: clause.to_owned(),
            node: 0,
            component: None,
        },
    }
    .into()
}

/// The authored spelling of the step row at `position`.
fn step_spelling(
    refinement: &CheckedRefinement,
    position: u64,
) -> Result<&str, SmtEncodingRefusal> {
    usize::try_from(position)
        .ok()
        .and_then(|position| refinement.steps().get(position))
        .map(|step| step.spelling())
        .ok_or_else(|| SmtEncodingRefusal::fault("every step row has its source facts"))
}

/// The refinement `request` names.
fn refinement_of<'p>(
    request: &RefinementCertificateRequest<'p>,
) -> Result<&'p CheckedRefinement, SmtEncodingRefusal> {
    use filament_checked::model::refinement::RefinementEmissionFailure;
    let mut failure = None;
    for refinement in request.package.checked().refinements() {
        match refinement.emission() {
            Ok(emission) if *emission.identity() == request.refinement => {
                return Ok(refinement);
            }
            Ok(_) => {}
            Err(error) => failure = failure.or(Some(error)),
        }
    }
    Err(match failure {
        Some(RefinementEmissionFailure::MissingSubject) => {
            SmtEncodingRefusal::fault("the refinement selects its model subjects")
        }
        Some(RefinementEmissionFailure::MissingRows) => {
            SmtEncodingRefusal::fault("the refinement rows are lowered to node keys")
        }
        Some(RefinementEmissionFailure::Encoding) => {
            SmtEncodingRefusal::fault("the refinement emits its V2 body")
        }
        None => SmtEncodingRefusal::fault("the request names a refinement of its package"),
    })
}

/// Encode the refinement query `kind` of `request` as an SMT-LIB 2 script
/// in the canonical printing (FR-315 "Refinement queries").
///
/// # Errors
///
/// [`SmtEncodingRefusal`]: `refinement-any-row` for an `any` row,
/// `refinement-open-argument` for a row with a `_` argument,
/// `out-of-fragment` for a mapping row, receiver or argument outside
/// `QF_LIA`, the subject refusals of FR-315's table, or a fault when the
/// request names no refinement of its package; no script is written.
#[implements("FR-315-AC-69", "FR-315-AC-72")]
pub fn encode_refinement_query(
    request: &RefinementCertificateRequest<'_>,
    kind: RefinementQueryKind,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    let refinement = refinement_of(request)?;
    let row = match kind {
        RefinementQueryKind::Initial => None,
        RefinementQueryKind::Step { row } => {
            let source = usize::try_from(row)
                .ok()
                .and_then(|row| refinement.steps().get(row))
                .ok_or_else(|| {
                    SmtEncodingRefusal::fault("the step row is a row of the refinement")
                })?;
            Some((row, source))
        }
    };
    // Refusal 1: a hidden or history field.
    if let Some(hidden) = refinement
        .objects()
        .iter()
        .find_map(|object| object.hidden().first())
    {
        return Err(out_of_fragment(&hidden.node, "a hidden field"));
    }
    if let Some(history) = refinement.history().first() {
        return Err(out_of_fragment(history.field(), "a history field"));
    }
    // Refusals 2 to 5, for the row of a step query.
    let operation = match row {
        None => None,
        Some((position, row)) => {
            let spelling = step_spelling(refinement, position)?;
            if matches!(row.target(), CheckedStepTarget::Any) {
                return Err(Refusal::RefinementAnyRow { row: position }.into());
            }
            let CheckedStepClass::Operation(operation) = &row.class() else {
                return Err(out_of_fragment(spelling, "a protocol step class"));
            };
            if let CheckedStepTarget::Abstract {
                binds_result,
                arguments,
                ..
            } = &row.target()
            {
                if *binds_result {
                    return Err(out_of_fragment(
                        spelling,
                        "a step row that binds the abstract result",
                    ));
                }
                if let Some(open) = arguments.iter().position(Option::is_none) {
                    return Err(Refusal::RefinementOpenArgument {
                        row: position,
                        argument: u64::try_from(open).unwrap_or(u64::MAX),
                    }
                    .into());
                }
            }
            Some(operation)
        }
    };

    let concrete_system = ModelSystem::new(request.concrete.simulation.clone(), ctx)
        .map_err(|failure| SmtEncodingRefusal::admission(failure, subject_admission))?;
    let abstract_system = ModelSystem::new(request.abstract_.simulation.clone(), ctx)
        .map_err(|failure| SmtEncodingRefusal::admission(failure, subject_admission))?;
    let concrete = concrete_system.symbolic(ctx)?;
    let abstract_ = abstract_system.symbolic(ctx)?;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let concrete_layout = StateLayout::of(&concrete, bounds, storage)?;
    let abstract_layout = StateLayout::of(&abstract_, bounds, storage)?;
    let sides = Sides {
        refinement,
        concrete: (&concrete, &concrete_layout),
        abstract_: (&abstract_, &abstract_layout),
        preimages: preimages(refinement, &concrete, &abstract_)?,
        bounds,
        storage,
    };

    let first = StateCopy::at(0);
    let second = StateCopy::at(1);
    let copies: Vec<&StateCopy> = match row {
        None => vec![&first],
        Some(_) => vec![&first, &second],
    };
    let mut script = if row.is_some() && has_symbolic_parameters(&concrete) {
        Script::new_lia(storage)?
    } else {
        Script::new(storage)?
    };
    for (index, copy) in copies.iter().enumerate() {
        concrete_layout.declare(copy, &mut script, bounds, storage)?;
        if row.is_some() && index == 0 {
            declare_parameters(&concrete, copy, &mut script, (bounds, storage))?;
        }
    }
    for (index, copy) in copies.iter().enumerate() {
        for range in concrete_layout.ranges(copy, bounds, storage)? {
            script.assert(&range.normal(bounds, storage)?, bounds, storage)?;
        }
        if row.is_some() && index == 0 {
            for range in parameter_ranges(&concrete, copy, (bounds, storage))? {
                script.assert(&range.normal(bounds, storage)?, bounds, storage)?;
            }
        }
    }
    if row.is_none() {
        let initial = concrete_layout.initial(&first, &concrete, bounds, storage)?;
        script.assert(&initial.normal(bounds, storage)?, bounds, storage)?;
    }
    for hypothesis in sides.hypotheses(request.package, &first)? {
        script.assert(&hypothesis.normal(bounds, storage)?, bounds, storage)?;
    }
    let negated = match (row, operation) {
        (Some((position, row)), Some(operation)) => {
            let spelling = step_spelling(refinement, position)?;
            check_domains(&concrete, (bounds, storage))?;
            let built = applications(&concrete, u64::MAX, (bounds, storage))?;
            let before = Views::of(StateRef::Copy(first.clone()));
            let across = Views {
                pre: StateRef::Copy(first.clone()),
                post: StateRef::Copy(second.clone()),
                current: StateRef::Copy(second.clone()),
            };
            let mut disjuncts: Vec<Term> = Vec::new();
            for application in built.iter().filter(|found| found.operation().is(operation)) {
                let mut conjuncts = application.conjuncts(
                    &concrete,
                    &concrete_layout,
                    (&first, &second),
                    (&before, &across),
                    (bounds, storage),
                )?;
                let (defined, rule) = sides.rule(row, spelling, application, (&first, &second))?;
                conjuncts.push(refuted(defined, rule, bounds, storage)?);
                disjuncts.push(Term::all(conjuncts, bounds, storage)?);
            }
            Term::any(disjuncts, bounds, storage)?
        }
        _ => sides.initial_negation(&first)?,
    };
    script.assert(&negated.normal(bounds, storage)?, bounds, storage)?;
    if script.closing_command_exceeded() {
        return Err(Refusal::TooLarge {
            measure: Measure::ScriptBytes,
            value: u64::MAX,
            limit: crate::smt::script::MAX_SCRIPT_BYTES as u64,
            setting: Measure::ScriptBytes.setting(),
        }
        .into());
    }
    Ok(script.render()?)
}

/// The two subjects of a refinement query and how their objects pair.
struct Sides<'q, 'a> {
    refinement: &'q CheckedRefinement,
    concrete: (&'q SymbolicSubject<'a>, &'q StateLayout),
    abstract_: (&'q SymbolicSubject<'a>, &'q StateLayout),
    /// For each abstract object, the index of its concrete preimage.
    preimages: Vec<usize>,
    bounds: &'q Bounds,
    storage: &'q StorageBudget,
}

/// The concrete preimage of each abstract object: the object of the
/// population the abstract one's population is the image of, under the
/// same key (FR-140).
fn preimages(
    refinement: &CheckedRefinement,
    concrete: &SymbolicSubject<'_>,
    abstract_: &SymbolicSubject<'_>,
) -> Result<Vec<usize>, SmtEncodingRefusal> {
    abstract_
        .objects
        .iter()
        .map(|object| {
            let population = refinement
                .populations()
                .iter()
                .find(|row| *row.abstract_population() == object.population)
                .map(|row| row.concrete_population())
                .ok_or_else(|| {
                    SmtEncodingRefusal::fault("every abstract population has a population row")
                })?;
            concrete
                .objects
                .iter()
                .position(|candidate| {
                    candidate.population == *population && candidate.key == object.key
                })
                .ok_or_else(|| {
                    SmtEncodingRefusal::fault(
                        "every abstract object is the image of a concrete object",
                    )
                })
        })
        .collect()
}

/// `map(s)` at one concrete copy: each abstract field's terms, and the
/// definedness of every row read.
struct Mapped {
    fields: Vec<((usize, usize), FieldTerms)>,
    /// Each mapping row's definedness, in (abstract object key, field name)
    /// order.
    defined: Vec<Term>,
}

impl Mapped {
    fn terms(&self, at: (usize, usize)) -> Option<&FieldTerms> {
        self.fields
            .iter()
            .find(|(field, _)| *field == at)
            .map(|(_, terms)| terms)
    }

    /// The mapped state as a state the abstract clauses read.
    fn state(&self, (bounds, storage): (&Bounds, &StorageBudget)) -> Result<StateRef, Stop> {
        let written = self
            .fields
            .iter()
            .map(|(at, terms)| Ok((*at, terms.checked_copy(bounds, storage)?)))
            .collect::<Result<Vec<_>, Stop>>()?;
        Ok(StateRef::Candidate {
            // Every field is written, so the base copy is never read.
            base: StateCopy::at(0),
            written: Rc::new(written),
        })
    }
}

/// `D` as FR-315 prints it: the conjunction of `parts`, and the literal
/// `true` when the query reads nothing that can be undefined.
fn definedness(
    parts: impl IntoIterator<Item = Term>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Term, Stop> {
    Ok(match Term::all(parts, bounds, storage)? {
        none if none.is_truth(true) => Term::literal(true),
        defined => defined,
    })
}

/// `(or (not D) (not R))`.
fn refuted(
    defined: Term,
    rule: Term,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Term, Stop> {
    Term::or(
        [
            Term::not(defined, bounds, storage)?,
            Term::not(rule, bounds, storage)?,
        ],
        bounds,
        storage,
    )
}

/// Field equality of two mapped fields (FR-315 "Field equality").
fn agree(
    later: &FieldTerms,
    earlier: &FieldTerms,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Term, Stop> {
    let copy = |term: &Term| term.checked_copy(bounds, storage);
    Ok(match (&later.present, &earlier.present) {
        (Some(is_present), Some(was_present)) => Term::all(
            [
                copy(is_present)?.equal(copy(was_present)?, bounds, storage)?,
                Term::any(
                    [
                        Term::not(copy(is_present)?, bounds, storage)?,
                        copy(&later.value)?.equal(copy(&earlier.value)?, bounds, storage)?,
                    ],
                    bounds,
                    storage,
                )?,
            ],
            bounds,
            storage,
        )?,
        _ => copy(&later.value)?.equal(copy(&earlier.value)?, bounds, storage)?,
    })
}

/// A copy of the values bound to a clause's slots, under `bounds` and
/// `storage`.
fn copy_bindings(
    bindings: &[Option<Sym>],
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Vec<Option<Sym>>, Stop> {
    bindings
        .iter()
        .map(|binding| {
            binding
                .as_ref()
                .map(|sym| sym.checked_copy(bounds, storage))
                .transpose()
        })
        .collect()
}

/// The terms a mapping row's value gives a field of `optional` presence.
fn field_terms(
    sym: &Sym,
    optional: bool,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<FieldTerms>, Stop> {
    Ok(match sym {
        Sym::Option { present, value } => {
            if !optional {
                return Ok(None);
            }
            let value = match value.as_ref() {
                Sym::Bool(value) | Sym::Int(value) => value.checked_copy(bounds, storage)?,
                _ => return Ok(None),
            };
            Some(FieldTerms {
                value,
                present: Some(present.checked_copy(bounds, storage)?),
                representation: None,
                parts: Vec::new(),
            })
        }
        Sym::Bool(value) | Sym::Int(value) => Some(FieldTerms {
            value: value.checked_copy(bounds, storage)?,
            present: optional.then(|| Term::literal(true)),
            representation: None,
            parts: Vec::new(),
        }),
        Sym::Object(_) | Sym::String(_) | Sym::Exact(_, _) => None,
        Sym::Structured(_, terms) if !optional => Some(terms.checked_copy(bounds, storage)?),
        Sym::Structured(_, terms) => {
            let mut terms = terms.checked_copy(bounds, storage)?;
            terms.present = optional.then(|| Term::literal(true));
            Some(terms)
        }
        Sym::Exact(_, _) => None,
    })
}

impl<'q> Sides<'q, '_> {
    /// The limits and storage the query's terms are built under.
    fn route(&self) -> (&'q Bounds, &'q StorageBudget) {
        (self.bounds, self.storage)
    }

    /// Read the mapping or step row `row` named `site` over `copy`, with
    /// `slots` bound in slot order.
    fn read_row(
        &self,
        row: &CheckedRow,
        site: &str,
        copy: &StateCopy,
        slots: Vec<Option<Sym>>,
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let (subject, layout) = self.concrete;
        let views = Views::of(StateRef::Copy(copy.clone()));
        Reader::new(
            layout,
            subject,
            site,
            Observation::Current,
            row.reads().collect(),
            &views,
            slots,
            self.route(),
        )
        .value(row.body().root())
    }

    /// `map(copy)`.
    fn map(&self, copy: &StateCopy) -> Result<Mapped, SmtEncodingRefusal> {
        let (concrete, _) = self.concrete;
        let (abstract_, abstract_layout) = self.abstract_;
        let mut fields = Vec::new();
        let mut defined = Vec::new();
        for (index, object) in abstract_.objects.iter().enumerate() {
            let preimage = self.preimages[index];
            let source = &concrete.objects[preimage];
            let row = self
                .refinement
                .objects()
                .iter()
                .find(|row| *row.concrete_type() == source.type_key)
                .ok_or_else(|| {
                    out_of_fragment(
                        &source.key,
                        "a concrete object whose type no object row maps",
                    )
                })?;
            if *row.abstract_type() != object.type_key {
                return Err(SmtEncodingRefusal::fault(
                    "an object maps to the abstract object of its key",
                ));
            }
            let layout = &abstract_layout.objects()[index];
            for (field, declared) in object.fields.iter().enumerate() {
                let mapping = row
                    .fields()
                    .iter()
                    .find(|mapping| *mapping.field() == declared.key)
                    .ok_or_else(|| {
                        SmtEncodingRefusal::fault(
                            "a refinement with no hidden field maps every field",
                        )
                    })?;
                let site = format!("{}.{}", object.key, declared.name);
                let encoded = self.read_row(
                    mapping.expression(),
                    &site,
                    copy,
                    vec![Some(Sym::Object(preimage))],
                )?;
                let optional = layout.fields()[field].is_optional();
                let terms = field_terms(&encoded.sym, optional, self.bounds, self.storage)?
                    .ok_or_else(|| out_of_fragment(&site, "a mapping row of another sort"))?;
                defined.push(encoded.defined);
                fields.push(((index, field), terms));
            }
        }
        Ok(Mapped { fields, defined })
    }

    /// The hypothesis list `H` on `copy`: one assertion per (invariant
    /// clause, object) pair, the invariant clauses whose context is an
    /// object type of the concrete model in ascending name order (FR-120's
    /// "Invariants" order), each over the concrete objects whose type
    /// conforms to its context in ascending reference-key order.
    fn hypotheses(
        &self,
        package: &CheckedPackage,
        copy: &StateCopy,
    ) -> Result<Vec<Term>, SmtEncodingRefusal> {
        let (subject, layout) = self.concrete;
        let mut clauses: Vec<&CheckedStateClause> = package
            .checked()
            .state_clauses()
            .iter()
            .filter(|clause| {
                clause.is_invariant()
                    && self
                        .refinement
                        .concrete_object_types()
                        .contains(clause.context())
            })
            .collect();
        // Stable, so two clauses of one name keep their package order.
        clauses.sort_by(|left, right| left.name().cmp(right.name()));
        let views = Views::of(StateRef::Copy(copy.clone()));
        let mut hypotheses = Vec::new();
        for clause in clauses {
            for (index, object) in subject.objects.iter().enumerate() {
                if !subject.types.conforms(
                    &object.type_id,
                    clause.context(),
                    self.bounds,
                    self.storage,
                )? {
                    continue;
                }
                let (value, defined) = Reader::new(
                    layout,
                    subject,
                    clause.name(),
                    clause.observation(),
                    clause.reads().collect(),
                    &views,
                    vec![Some(Sym::Object(index))],
                    self.route(),
                )
                .boolean(clause.body().root())?;
                hypotheses.push(Term::all([defined, value], self.bounds, self.storage)?);
            }
        }
        Ok(hypotheses)
    }

    /// The negation of "`map(copy)` is defined and equals an abstract
    /// initial state".
    fn initial_negation(&self, copy: &StateCopy) -> Result<Term, SmtEncodingRefusal> {
        let (abstract_, _) = self.abstract_;
        let mapped = self.map(copy)?;
        let mut states = Vec::new();
        for state in &abstract_.initial {
            let mut conjuncts = Vec::new();
            for (index, values) in state.iter().enumerate() {
                for (field, value) in values.iter().enumerate() {
                    let terms = mapped.terms((index, field)).ok_or_else(|| {
                        SmtEncodingRefusal::fault("the mapped state holds every abstract field")
                    })?;
                    match (value, &terms.present) {
                        (None, Some(present)) => conjuncts.push(Term::not(
                            present.checked_copy(self.bounds, self.storage)?,
                            self.bounds,
                            self.storage,
                        )?),
                        (None, None) => conjuncts.push(Term::literal(false)),
                        (Some(value), _) => {
                            let term =
                                value_term(value, self.bounds, self.storage)?.ok_or_else(|| {
                                    SmtEncodingRefusal::fault("an initial value of no SMT sort")
                                })?;
                            let copy = terms.checked_copy(self.bounds, self.storage)?;
                            conjuncts.extend(copy.present);
                            conjuncts.push(copy.value.equal(term, self.bounds, self.storage)?);
                        }
                    }
                }
            }
            states.push(Term::all(conjuncts, self.bounds, self.storage)?);
        }
        Ok(refuted(
            definedness(mapped.defined, self.bounds, self.storage)?,
            Term::any(states, self.bounds, self.storage)?,
            self.bounds,
            self.storage,
        )?)
    }

    /// `D_a` and `R_a` of the row for `application` over (`map(from)`,
    /// `map(to)`): `stutter` leaves the mapped state unchanged; an abstract
    /// operation's transition holds with its receiver and arguments read at
    /// `from`. `D_a` conjoins the receiver's, the arguments' and the mapping
    /// rows' definedness, over `from` then `to`.
    fn rule(
        &self,
        row: &filament_checked::model::refinement::CheckedStepRow,
        spelling: &str,
        application: &Application<'_, '_>,
        (from, to): (&StateCopy, &StateCopy),
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let (bounds, storage) = self.route();
        let before = self.map(from)?;
        let after = self.map(to)?;
        let mapped = Term::copies(before.defined.iter().chain(&after.defined), bounds, storage)?;
        match &row.target() {
            CheckedStepTarget::Stutter => {
                let mut conjuncts = Vec::new();
                for (at, later) in &after.fields {
                    let earlier = before.terms(*at).ok_or_else(|| {
                        SmtEncodingRefusal::fault("both mapped states hold every abstract field")
                    })?;
                    conjuncts.push(agree(later, earlier, self.route())?);
                }
                Ok((
                    definedness(mapped, bounds, storage)?,
                    Term::all(conjuncts, bounds, storage)?,
                ))
            }
            CheckedStepTarget::Abstract {
                operation,
                receiver,
                arguments,
                ..
            } => {
                let (concrete, _) = self.concrete;
                let mut bindings = vec![Some(Sym::Object(application.receiver()))];
                bindings.extend(application.argument_symbols(concrete, from, self.route())?);
                let site = format!("step {spelling}");
                let target = self.read_row(
                    receiver,
                    &site,
                    from,
                    copy_bindings(&bindings, self.route())?,
                )?;
                let Sym::Object(receiver) = &target.sym else {
                    return Err(out_of_fragment(&site, "a receiver that is no object"));
                };
                let receiver = self
                    .preimages
                    .iter()
                    .position(|preimage| preimage == receiver)
                    .ok_or_else(|| out_of_fragment(&site, "a receiver with no abstract image"))?;
                let mut defined = vec![target.defined];
                let mut supplied = Vec::new();
                for argument in arguments.iter().flatten() {
                    let encoded = self.read_row(
                        argument,
                        &site,
                        from,
                        copy_bindings(&bindings, self.route())?,
                    )?;
                    defined.push(encoded.defined);
                    supplied.push(Some(encoded.sym));
                }
                defined.extend(mapped);
                let rule = self.transition(operation, receiver, &supplied, (&before, &after))?;
                Ok((definedness(defined, bounds, storage)?, rule))
            }
            _ => Err(out_of_fragment(spelling, "a protocol step class")),
        }
    }

    /// The abstract operation `operation` applied to the abstract object
    /// `receiver` with `arguments`, from `before` to `after`: its
    /// precondition, its postcondition (some result value, for an operation
    /// that declares one) and its frame. `false` when the receiver has no
    /// such operation.
    fn transition(
        &self,
        operation: &filament_checked::key::DeclarationKey,
        receiver: usize,
        arguments: &[Option<Sym>],
        (before, after): (&Mapped, &Mapped),
    ) -> Result<Term, SmtEncodingRefusal> {
        let (subject, layout) = self.abstract_;
        let Some(declared) = subject.objects[receiver]
            .operations
            .iter()
            .find(|found| found.is(operation))
        else {
            return Ok(Term::literal(false));
        };
        let route = self.route();
        let before_state = before.state(route)?;
        let after_state = after.state(route)?;
        let pre = Views::of(before_state.clone());
        let across = Views {
            pre: before_state,
            post: after_state.clone(),
            current: after_state,
        };
        let mut conjuncts = Vec::new();
        for clause in &declared.preconditions {
            let (value, defined) = read_bound(
                (subject, layout),
                clause,
                &pre,
                (receiver, declared, arguments, None),
                route,
            )?;
            conjuncts.push(Term::all([defined, value], route.0, route.1)?);
        }
        let mut alternatives = Vec::new();
        let results = result_values(declared, route)?;
        for result in &results {
            let result = match result {
                Some(value) => Some(symbol_of(subject, value, route)?.ok_or_else(|| {
                    Refusal::ParameterDomain {
                        operation: declared.name.clone(),
                        parameter: "result".to_owned(),
                    }
                })?),
                None => None,
            };
            let mut clauses = Vec::new();
            for clause in &declared.postconditions {
                let result = match &result {
                    Some(sym) => Some(sym.checked_copy(route.0, route.1)?),
                    None => None,
                };
                let (value, defined) = read_bound(
                    (subject, layout),
                    clause,
                    &across,
                    (receiver, declared, arguments, result),
                    route,
                )?;
                clauses.push(Term::all([defined, value], route.0, route.1)?);
            }
            alternatives.push(clauses);
        }
        // The postcondition part as Step relation prints it: the clauses
        // themselves for an operation with no result, else the disjunction
        // over its result values.
        match (results.as_slice(), alternatives.pop()) {
            ([None], Some(clauses)) => conjuncts.extend(clauses),
            (_, last) => {
                alternatives.extend(last);
                conjuncts.push(Term::any(
                    alternatives
                        .into_iter()
                        .map(|clauses| Term::all(clauses, route.0, route.1))
                        .collect::<Result<Vec<_>, _>>()?,
                    route.0,
                    route.1,
                )?);
            }
        }
        for (at, later) in &after.fields {
            if !writes(subject, declared, receiver, *at) {
                let earlier = before.terms(*at).ok_or_else(|| {
                    SmtEncodingRefusal::fault("both mapped states hold every abstract field")
                })?;
                conjuncts.push(agree(later, earlier, route)?);
            }
        }
        Ok(Term::all(conjuncts, route.0, route.1)?)
    }
}
