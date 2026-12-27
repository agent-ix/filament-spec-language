// SPDX-License-Identifier: AGPL-3.0-or-later
//! The walks over terms and S-expressions, each on the heap-stack driver of
//! [`fold`](super::fold) so none recurses with the nesting of its input
//! (ADR-030 D-1.2, FR-356-AC-5).

use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::slice;

use filament_exact::{Integer, IntegerArithmetic, Rational, RationalArithmetic, Stop};
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;

use super::super::exact_ops::{self, Route};
use super::fold::{run, Advance, Entered, Fold};
use super::{
    add_term, application_sort, atom, boolean_literal, negated, negated_integer, op, poll,
    sorted_vars, Check, Interrupt, Linear, Names, Op, Operator, Polynomial, Query, Sexpr, Sort,
    Term, Unsorted,
};

/// The nodes directly below `term`, in order.
fn kids(term: &Term) -> slice::Iter<'_, Rc<Term>> {
    match term {
        Term::App(_, args) => args.iter(),
        Term::Binder { body, .. } => slice::from_ref(body).iter(),
        Term::Symbol(_) | Term::Number { .. } | Term::Other(_) => [].iter(),
    }
}

// ---------------------------------------------------------------------
// free_symbols
// ---------------------------------------------------------------------

struct Free<'a> {
    bound: &'a mut Vec<Rc<str>>,
    free: &'a mut HashSet<Rc<str>>,
}

struct FreeFrame<'t> {
    rest: slice::Iter<'t, Rc<Term>>,
    restore: Option<usize>,
}

impl<'t> Fold<'t> for Free<'_> {
    type Node = &'t Term;
    type Frame = FreeFrame<'t>;
    type Out = ();

    fn enter(&mut self, term: &'t Term) -> Entered<FreeFrame<'t>, ()> {
        match term {
            Term::Symbol(name) => {
                if !self.bound.contains(name) {
                    self.free.insert(name.clone());
                }
                Entered::Leaf(())
            }
            Term::App(_, args) => Entered::Node(FreeFrame {
                rest: args.iter(),
                restore: None,
            }),
            Term::Binder { vars, body, .. } => {
                let depth = self.bound.len();
                self.bound.extend(vars.iter().map(|(name, _)| name.clone()));
                Entered::Node(FreeFrame {
                    rest: slice::from_ref(body).iter(),
                    restore: Some(depth),
                })
            }
            Term::Number { .. } | Term::Other(_) => Entered::Leaf(()),
        }
    }

    fn advance(&mut self, frame: &mut FreeFrame<'t>, _child: Option<()>) -> Advance<&'t Term, ()> {
        match frame.rest.next() {
            Some(child) => Advance::Descend(&**child),
            None => {
                if let Some(depth) = frame.restore {
                    self.bound.truncate(depth);
                }
                Advance::Return(())
            }
        }
    }
}

/// The symbols that occur free in `term`.
#[implements("FR-356-AC-5")]
pub(super) fn free_symbols(term: &Term, bound: &mut Vec<Rc<str>>, free: &mut HashSet<Rc<str>>) {
    run(&mut Free { bound, free }, term);
}

// ---------------------------------------------------------------------
// ExpandedNodes
// ---------------------------------------------------------------------

/// Expanded term sizes without walking a shared alias once per occurrence.
/// Keep each cached term alive so its allocation identity cannot be reused.
pub(super) struct ExpandedNodes<'a, 'ctx> {
    ctx: &'a EvalContext<'ctx>,
    counts: HashMap<*const Term, (Rc<Term>, u128)>,
}

impl<'a, 'ctx> ExpandedNodes<'a, 'ctx> {
    pub(super) fn new(ctx: &'a EvalContext<'ctx>) -> Self {
        Self {
            ctx,
            counts: HashMap::new(),
        }
    }

    /// Each reference contributes the full size of the term it names.
    #[implements("FR-314-AC-21", "FR-356-AC-5")]
    pub(super) fn count(&mut self, term: &Rc<Term>) -> Result<u128, Interrupt> {
        run(self, term)
    }

    fn retain(&mut self, term: &Rc<Term>, count: u128) -> Result<u128, Interrupt> {
        self.counts.try_reserve(1).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Allocation {
                requested_bytes: self
                    .counts
                    .len()
                    .saturating_add(1)
                    .saturating_mul(size_of::<(*const Term, (Rc<Term>, u128))>()),
            })
        })?;
        self.counts.insert(Rc::as_ptr(term), (term.clone(), count));
        Ok(count)
    }
}

pub(super) struct NodesFrame<'t> {
    term: &'t Rc<Term>,
    rest: slice::Iter<'t, Rc<Term>>,
    sum: u128,
}

impl<'t> Fold<'t> for ExpandedNodes<'_, '_> {
    type Node = &'t Rc<Term>;
    type Frame = NodesFrame<'t>;
    type Out = Result<u128, Interrupt>;

    fn enter(&mut self, term: Self::Node) -> Entered<Self::Frame, Self::Out> {
        if let Err(stop) = poll(self.ctx) {
            return Entered::Leaf(Err(stop));
        }
        if let Some((_, count)) = self.counts.get(&Rc::as_ptr(term)) {
            return Entered::Leaf(Ok(*count));
        }
        Entered::Node(NodesFrame {
            term,
            rest: kids(term),
            sum: 1,
        })
    }

    fn advance(
        &mut self,
        frame: &mut Self::Frame,
        child: Option<Self::Out>,
    ) -> Advance<Self::Node, Self::Out> {
        match child {
            Some(Ok(count)) => frame.sum = frame.sum.saturating_add(count),
            Some(Err(stop)) => return Advance::Return(Err(stop)),
            None => {}
        }
        match frame.rest.next() {
            Some(child) => Advance::Descend(child),
            None => Advance::Return(self.retain(frame.term, frame.sum)),
        }
    }
}

// ---------------------------------------------------------------------
// substitute
// ---------------------------------------------------------------------

type Map = HashMap<Rc<str>, Rc<Term>>;

struct Substitute<'m> {
    root: &'m Map,
    /// The map of the node being entered: `None` is the root map.
    current: Option<Rc<Map>>,
}

impl Substitute<'_> {
    fn map(&self) -> &Map {
        self.current.as_deref().unwrap_or(self.root)
    }
}

enum Shape<'t> {
    App(&'t Rc<str>),
    Binder(&'t Rc<str>, Vec<(Rc<str>, Rc<str>)>),
}

struct SubstituteFrame<'t> {
    shape: Shape<'t>,
    rest: slice::Iter<'t, Rc<Term>>,
    map: Option<Rc<Map>>,
    done: Vec<Rc<Term>>,
}

impl<'t> Fold<'t> for Substitute<'_> {
    type Node = &'t Rc<Term>;
    type Frame = SubstituteFrame<'t>;
    type Out = Rc<Term>;

    fn enter(&mut self, term: &'t Rc<Term>) -> Entered<SubstituteFrame<'t>, Rc<Term>> {
        if self.map().is_empty() {
            return Entered::Leaf(term.clone());
        }
        match &**term {
            Term::Symbol(name) => Entered::Leaf(
                self.map()
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| term.clone()),
            ),
            Term::App(head, args) => Entered::Node(SubstituteFrame {
                shape: Shape::App(head),
                rest: args.iter(),
                map: self.current.clone(),
                done: Vec::with_capacity(args.len()),
            }),
            Term::Binder {
                quantifier,
                vars,
                body,
            } => {
                let mut inner = self.map().clone();
                for (name, _) in vars {
                    inner.remove(name);
                }
                let mut captured = HashSet::new();
                for image in inner.values() {
                    free_symbols(image, &mut Vec::new(), &mut captured);
                }
                let mut renamed = Vec::with_capacity(vars.len());
                let mut avoid = captured.clone();
                free_symbols(body, &mut Vec::new(), &mut avoid);
                for (name, sort) in vars {
                    if captured.contains(name) {
                        let mut fresh = format!("{name}'");
                        while avoid.contains(fresh.as_str()) {
                            fresh.push('\'');
                        }
                        let fresh: Rc<str> = fresh.into();
                        avoid.insert(fresh.clone());
                        inner.insert(name.clone(), Rc::new(Term::Symbol(fresh.clone())));
                        renamed.push((fresh, sort.clone()));
                    } else {
                        renamed.push((name.clone(), sort.clone()));
                    }
                }
                Entered::Node(SubstituteFrame {
                    shape: Shape::Binder(quantifier, renamed),
                    rest: slice::from_ref(body).iter(),
                    map: Some(Rc::new(inner)),
                    done: Vec::with_capacity(1),
                })
            }
            Term::Number { .. } | Term::Other(_) => Entered::Leaf(term.clone()),
        }
    }

    fn advance(
        &mut self,
        frame: &mut SubstituteFrame<'t>,
        child: Option<Rc<Term>>,
    ) -> Advance<&'t Rc<Term>, Rc<Term>> {
        frame.done.extend(child);
        if let Some(next) = frame.rest.next() {
            self.current = frame.map.clone();
            return Advance::Descend(next);
        }
        let done = std::mem::take(&mut frame.done);
        Advance::Return(match &mut frame.shape {
            Shape::App(head) => Term::app(head, done),
            Shape::Binder(quantifier, vars) => Rc::new(Term::Binder {
                quantifier: (*quantifier).clone(),
                vars: std::mem::take(vars),
                body: done.into_iter().next().unwrap_or_else(|| unreachable!()),
            }),
        })
    }
}

/// `term` with each free symbol of `map`'s domain replaced by its image,
/// renaming a bound variable that an image would capture.
#[implements("FR-356-AC-5")]
pub(super) fn substitute(term: &Rc<Term>, map: &Map) -> Rc<Term> {
    run(
        &mut Substitute {
            root: map,
            current: None,
        },
        term,
    )
}

// ---------------------------------------------------------------------
// alpha_equal
// ---------------------------------------------------------------------

struct Alpha {
    pairs: Vec<(Rc<str>, Rc<str>)>,
}

enum AlphaFrame<'t> {
    App {
        xs: &'t [Rc<Term>],
        ys: &'t [Rc<Term>],
        index: usize,
        reordered: bool,
        reorderable: bool,
    },
    Binder {
        depth: usize,
        bodies: (&'t Term, &'t Term),
    },
}

impl<'t> Fold<'t> for Alpha {
    type Node = (&'t Term, &'t Term);
    type Frame = AlphaFrame<'t>;
    type Out = bool;

    fn enter(&mut self, (left, right): (&'t Term, &'t Term)) -> Entered<AlphaFrame<'t>, bool> {
        match (left, right) {
            (Term::Symbol(x), Term::Symbol(y)) => Entered::Leaf(
                match self.pairs.iter().rev().find(|(a, b)| a == x || b == y) {
                    Some((a, b)) => a == x && b == y,
                    None => x == y,
                },
            ),
            (Term::App(f, xs), Term::App(g, ys)) => {
                if f != g || xs.len() != ys.len() {
                    return Entered::Leaf(false);
                }
                Entered::Node(AlphaFrame::App {
                    xs,
                    ys,
                    index: 0,
                    reordered: false,
                    reorderable: op(f) == Some(Op::Eq) && xs.len() == 2,
                })
            }
            (
                Term::Binder {
                    quantifier: q,
                    vars: xs,
                    body: a,
                },
                Term::Binder {
                    quantifier: r,
                    vars: ys,
                    body: b,
                },
            ) => {
                if q != r
                    || xs.len() != ys.len()
                    || xs.iter().zip(ys).any(|((_, s), (_, t))| s != t)
                {
                    return Entered::Leaf(false);
                }
                let depth = self.pairs.len();
                self.pairs.extend(
                    xs.iter()
                        .zip(ys)
                        .map(|((x, _), (y, _))| (x.clone(), y.clone())),
                );
                Entered::Node(AlphaFrame::Binder {
                    depth,
                    bodies: (a, b),
                })
            }
            _ => Entered::Leaf(left == right),
        }
    }

    fn advance(
        &mut self,
        frame: &mut AlphaFrame<'t>,
        child: Option<bool>,
    ) -> Advance<(&'t Term, &'t Term), bool> {
        match frame {
            AlphaFrame::Binder { depth, bodies } => match child {
                None => Advance::Descend(*bodies),
                Some(same) => {
                    self.pairs.truncate(*depth);
                    Advance::Return(same)
                }
            },
            AlphaFrame::App {
                xs,
                ys,
                index,
                reordered,
                reorderable,
            } => {
                match child {
                    None => {}
                    Some(true) => *index += 1,
                    Some(false) if *reorderable && !*reordered => {
                        *reordered = true;
                        *index = 0;
                    }
                    Some(false) => return Advance::Return(false),
                }
                if !*reordered {
                    return match (xs.get(*index), ys.get(*index)) {
                        (Some(x), Some(y)) => Advance::Descend((&**x, &**y)),
                        _ => Advance::Return(true),
                    };
                }
                match *index {
                    0 => Advance::Descend((&*xs[0], &*ys[1])),
                    1 => Advance::Descend((&*xs[1], &*ys[0])),
                    _ => Advance::Return(true),
                }
            }
        }
    }
}

/// Whether `left` and `right` are equal up to the renaming of bound
/// variables (and the orientation of equalities).
#[implements("FR-356-AC-5")]
pub(super) fn alpha_equal(left: &Term, right: &Term) -> bool {
    run(&mut Alpha { pairs: Vec::new() }, (left, right))
}

// ---------------------------------------------------------------------
// render
// ---------------------------------------------------------------------

enum Piece<'s> {
    Sexpr(&'s Sexpr),
    Text(&'static str),
}

/// `sexpr` printed back with single spaces, for a form read only
/// syntactically.
#[implements("FR-356-AC-5")]
pub(super) fn render(sexpr: &Sexpr) -> String {
    let mut text = String::new();
    let mut stack = vec![Piece::Sexpr(sexpr)];
    while let Some(piece) = stack.pop() {
        match piece {
            Piece::Text(literal) => text.push_str(literal),
            Piece::Sexpr(Sexpr::Atom(atom)) => text.push_str(atom),
            Piece::Sexpr(Sexpr::List(items)) => {
                text.push('(');
                stack.push(Piece::Text(")"));
                for (index, item) in items.iter().enumerate().rev() {
                    stack.push(Piece::Sexpr(item));
                    if index > 0 {
                        stack.push(Piece::Text(" "));
                    }
                }
            }
        }
    }
    text
}

// ---------------------------------------------------------------------
// Names::term
// ---------------------------------------------------------------------

struct Reader<'n, 'r> {
    names: &'n mut Names<'r>,
}

enum ReadFrame<'t> {
    /// `(! body :attribute ...)`.
    Annotated {
        body: &'t Sexpr,
        attributes: &'t [Sexpr],
    },
    Binder {
        quantifier: &'t Rc<str>,
        vars: Vec<(Rc<str>, Rc<str>)>,
        depth: usize,
        body: &'t Sexpr,
    },
    Let {
        bindings: slice::Iter<'t, Sexpr>,
        map: Map,
        waiting: Option<Rc<str>>,
        depth: Option<usize>,
        body: &'t Sexpr,
    },
    App {
        head: &'t Rc<str>,
        rest: slice::Iter<'t, Sexpr>,
        args: Vec<Rc<Term>>,
    },
}

impl Reader<'_, '_> {
    /// The `:named` and other attributes after an annotated term.
    fn annotate(&mut self, term: &Rc<Term>, attributes: &[Sexpr]) -> bool {
        let mut attributes = attributes.iter();
        while let Some(key) = attributes.next() {
            let Sexpr::Atom(key) = key else {
                return false;
            };
            if !key.starts_with(':') {
                return false;
            }
            if &**key == ":named" {
                let Some(Sexpr::Atom(name)) = attributes.next() else {
                    return false;
                };
                self.names.terms.insert(name.clone(), term.clone());
            } else if attributes
                .clone()
                .next()
                .is_some_and(|value| !matches!(value, Sexpr::Atom(v) if v.starts_with(':')))
            {
                attributes.next();
            }
        }
        true
    }

    /// The application of `head` to read `args`. A literal the route stops
    /// is held for the read, which returns the stop.
    fn apply(&mut self, head: &Rc<str>, args: Vec<Rc<Term>>) -> Option<Rc<Term>> {
        let route = self.names.route;
        // `(- n)` of a literal is the literal `-n`, as the query printer
        // writes negatives.
        if &**head == "-" {
            if let [arg] = args.as_slice() {
                if let Term::Number { value, real } = &**arg {
                    let value = self.names.held(negated(value, route))?;
                    return Some(Rc::new(Term::Number { value, real: *real }));
                }
            }
        }
        if &**head == "/" {
            if let [numerator, denominator] = args.as_slice() {
                if let (Term::Number { value: n, .. }, Term::Number { value: d, .. }) =
                    (&**numerator, &**denominator)
                {
                    if !d.is_zero() {
                        let value = self
                            .names
                            .held(exact_ops::rational(RationalArithmetic::Divide(n, d), route))?;
                        return Some(Rc::new(Term::Number { value, real: true }));
                    }
                }
            }
        }
        if !self.names.bound.contains(head) {
            if let Some((parameters, body)) = self.names.functions.get(head) {
                if parameters.len() != args.len() {
                    return None;
                }
                let map = parameters.iter().cloned().zip(args).collect();
                return Some(substitute(body, &map));
            }
        }
        Some(Term::app(head, args))
    }
}

impl<'t> Fold<'t> for Reader<'_, '_> {
    type Node = &'t Sexpr;
    type Frame = ReadFrame<'t>;
    type Out = Option<Rc<Term>>;

    fn enter(&mut self, sexpr: &'t Sexpr) -> Entered<ReadFrame<'t>, Option<Rc<Term>>> {
        let items = match sexpr {
            Sexpr::Atom(atom) => return Entered::Leaf(Some(self.names.atom(atom))),
            Sexpr::List(items) => items,
        };
        let Some((head, rest)) = items.split_first() else {
            return Entered::Leaf(None);
        };
        let Sexpr::Atom(head) = head else {
            return Entered::Leaf(Some(Rc::new(Term::Other(render(sexpr).into()))));
        };
        match &**head {
            "!" => match rest.split_first() {
                Some((body, attributes)) => {
                    Entered::Node(ReadFrame::Annotated { body, attributes })
                }
                None => Entered::Leaf(None),
            },
            "forall" | "exists" | "lambda" | "choice" => {
                let [Sexpr::List(declared), body] = rest else {
                    return Entered::Leaf(None);
                };
                let Some(vars) = sorted_vars(declared) else {
                    return Entered::Leaf(None);
                };
                let depth = self.names.bound.len();
                self.names
                    .bound
                    .extend(vars.iter().map(|(name, _)| name.clone()));
                Entered::Node(ReadFrame::Binder {
                    quantifier: head,
                    vars,
                    depth,
                    body,
                })
            }
            "let" => {
                // `let` is read as the substitution it abbreviates.
                let [Sexpr::List(bindings), body] = rest else {
                    return Entered::Leaf(None);
                };
                Entered::Node(ReadFrame::Let {
                    bindings: bindings.iter(),
                    map: HashMap::new(),
                    waiting: None,
                    depth: None,
                    body,
                })
            }
            "_" | "as" => Entered::Leaf(Some(Rc::new(Term::Other(render(sexpr).into())))),
            _ => Entered::Node(ReadFrame::App {
                head,
                rest: rest.iter(),
                args: Vec::with_capacity(rest.len()),
            }),
        }
    }

    fn advance(
        &mut self,
        frame: &mut ReadFrame<'t>,
        child: Option<Option<Rc<Term>>>,
    ) -> Advance<&'t Sexpr, Option<Rc<Term>>> {
        match frame {
            ReadFrame::Annotated { body, attributes } => match child {
                None => Advance::Descend(*body),
                Some(None) => Advance::Return(None),
                Some(Some(term)) => {
                    let attributes = *attributes;
                    Advance::Return(self.annotate(&term, attributes).then_some(term))
                }
            },
            ReadFrame::Binder {
                quantifier,
                vars,
                depth,
                body,
            } => match child {
                None => Advance::Descend(*body),
                Some(read) => {
                    self.names.bound.truncate(*depth);
                    Advance::Return(read.map(|body| {
                        Rc::new(Term::Binder {
                            quantifier: (*quantifier).clone(),
                            vars: std::mem::take(vars),
                            body,
                        })
                    }))
                }
            },
            ReadFrame::Let {
                bindings,
                map,
                waiting,
                depth,
                body,
            } => {
                if let Some(read) = child {
                    if let Some(depth) = *depth {
                        self.names.bound.truncate(depth);
                        return Advance::Return(read.map(|read| substitute(&read, map)));
                    }
                    let (Some(name), Some(value)) = (waiting.take(), read) else {
                        return Advance::Return(None);
                    };
                    map.insert(name, value);
                }
                if let Some(binding) = bindings.next() {
                    let Sexpr::List(pair) = binding else {
                        return Advance::Return(None);
                    };
                    let [Sexpr::Atom(name), value] = pair.as_slice() else {
                        return Advance::Return(None);
                    };
                    *waiting = Some(name.clone());
                    return Advance::Descend(value);
                }
                *depth = Some(self.names.bound.len());
                self.names.bound.extend(map.keys().cloned());
                Advance::Descend(*body)
            }
            ReadFrame::App { head, rest, args } => {
                match child {
                    None => {}
                    Some(None) => return Advance::Return(None),
                    Some(Some(arg)) => args.push(arg),
                }
                match rest.next() {
                    Some(next) => Advance::Descend(next),
                    None => Advance::Return(self.apply(head, std::mem::take(args))),
                }
            }
        }
    }
}

/// Read `sexpr` as a term, recording each `:named` proxy it introduces.
#[implements("FR-356-AC-5")]
pub(super) fn read_term(names: &mut Names<'_>, sexpr: &Sexpr) -> Option<Rc<Term>> {
    run(&mut Reader { names }, sexpr)
}

// ---------------------------------------------------------------------
// sort_of
// ---------------------------------------------------------------------

struct Sorting<'a> {
    query: &'a Query,
    scope: &'a mut Vec<(Rc<str>, Sort)>,
}

struct SortFrame<'t> {
    node: &'t Term,
    rest: slice::Iter<'t, Rc<Term>>,
    sorts: Vec<Sort>,
    depth: usize,
}

impl<'t> Fold<'t> for Sorting<'_> {
    type Node = &'t Term;
    type Frame = SortFrame<'t>;
    type Out = Result<Sort, Unsorted>;

    fn enter(&mut self, term: &'t Term) -> Entered<SortFrame<'t>, Result<Sort, Unsorted>> {
        match term {
            Term::Symbol(name) => {
                if let Some((_, sort)) = self.scope.iter().rev().find(|(bound, _)| bound == name) {
                    return Entered::Leaf(Ok(sort.clone()));
                }
                Entered::Leaf(match boolean_literal(name) {
                    Some(_) => Ok(Sort::Bool),
                    None => self.query.sorts.get(name).cloned().ok_or(Unsorted::Unknown),
                })
            }
            Term::Number { real, .. } => {
                Entered::Leaf(Ok(if *real { Sort::Real } else { Sort::Int }))
            }
            Term::App(_, args) => Entered::Node(SortFrame {
                node: term,
                rest: args.iter(),
                sorts: Vec::with_capacity(args.len()),
                depth: 0,
            }),
            Term::Binder { vars, .. } => {
                let depth = self.scope.len();
                self.scope.extend(
                    vars.iter()
                        .map(|(name, sort)| (name.clone(), Sort::named(sort))),
                );
                Entered::Node(SortFrame {
                    node: term,
                    rest: kids(term),
                    sorts: Vec::new(),
                    depth,
                })
            }
            Term::Other(_) => Entered::Leaf(Err(Unsorted::Unknown)),
        }
    }

    fn advance(
        &mut self,
        frame: &mut SortFrame<'t>,
        child: Option<Result<Sort, Unsorted>>,
    ) -> Advance<&'t Term, Result<Sort, Unsorted>> {
        match frame.node {
            Term::Binder {
                quantifier, vars, ..
            } => {
                let Some(body) = child else {
                    return match frame.rest.next() {
                        Some(body) => Advance::Descend(&**body),
                        None => Advance::Return(Err(Unsorted::Unknown)),
                    };
                };
                self.scope.truncate(frame.depth);
                let body = match body {
                    Ok(body) => body,
                    Err(error) => return Advance::Return(Err(error)),
                };
                Advance::Return(match super::quantifier(quantifier) {
                    Some(super::Quantifier::Forall | super::Quantifier::Exists)
                        if body == Sort::Bool =>
                    {
                        Ok(Sort::Bool)
                    }
                    Some(super::Quantifier::Forall | super::Quantifier::Exists) => {
                        Err(Unsorted::IllSorted)
                    }
                    Some(super::Quantifier::Choice) => match vars.as_slice() {
                        [(_, sort)] if body == Sort::Bool => Ok(Sort::named(sort)),
                        [_] => Err(Unsorted::IllSorted),
                        _ => Err(Unsorted::Unknown),
                    },
                    _ => Err(Unsorted::Unknown),
                })
            }
            Term::App(head, _) => {
                match child {
                    None => {}
                    Some(Ok(sort)) => frame.sorts.push(sort),
                    Some(Err(error)) => return Advance::Return(Err(error)),
                }
                match frame.rest.next() {
                    Some(arg) => Advance::Descend(&**arg),
                    None => Advance::Return(application_sort(head, &frame.sorts)),
                }
            }
            Term::Symbol(_) | Term::Number { .. } | Term::Other(_) => {
                unreachable!("a leaf has no frame")
            }
        }
    }
}

/// The sort of `term` over `query`'s declarations and the variables of
/// `scope`, innermost last.
#[implements("FR-356-AC-5")]
pub(super) fn sort_of(
    term: &Term,
    query: &Query,
    scope: &mut Vec<(Rc<str>, Sort)>,
) -> Result<Sort, Unsorted> {
    run(&mut Sorting { query, scope }, term)
}

// ---------------------------------------------------------------------
// evaluate_integer
// ---------------------------------------------------------------------

struct Evaluate<'r> {
    route: &'r dyn Route,
}

struct EvaluateFrame<'t> {
    operator: Operator,
    args: &'t [Rc<Term>],
    index: usize,
    value: Integer,
}

impl<'t> Fold<'t> for Evaluate<'_> {
    type Node = &'t Term;
    type Frame = EvaluateFrame<'t>;
    type Out = Result<Option<Integer>, Stop>;

    fn enter(&mut self, term: &'t Term) -> Entered<EvaluateFrame<'t>, Self::Out> {
        match term {
            Term::Number { value, real: false } if value.is_integer() => {
                Entered::Leaf(exact_ops::copy_integer(value.numerator(), self.route).map(Some))
            }
            Term::App(name, args) if !args.is_empty() => match Operator::of(name) {
                Some(operator @ (Operator::Add | Operator::Sub | Operator::Mul)) => {
                    Entered::Node(EvaluateFrame {
                        operator,
                        args,
                        index: 0,
                        value: if operator == Operator::Mul {
                            Integer::one()
                        } else {
                            Integer::zero()
                        },
                    })
                }
                _ => Entered::Leaf(Ok(None)),
            },
            _ => Entered::Leaf(Ok(None)),
        }
    }

    fn advance(
        &mut self,
        frame: &mut EvaluateFrame<'t>,
        child: Option<Self::Out>,
    ) -> Advance<&'t Term, Self::Out> {
        if let Some(child) = child {
            let child = match child {
                Ok(Some(child)) => child,
                other => return Advance::Return(other),
            };
            let value = match (frame.operator, frame.index) {
                (Operator::Add, _) => {
                    exact_ops::integer(IntegerArithmetic::Add(&frame.value, &child), self.route)
                }
                (Operator::Mul, _) => exact_ops::integer(
                    IntegerArithmetic::Multiply(&frame.value, &child),
                    self.route,
                ),
                (_, 1) => Ok(child),
                _ => exact_ops::integer(
                    IntegerArithmetic::Subtract(&frame.value, &child),
                    self.route,
                ),
            };
            match value {
                Ok(value) => frame.value = value,
                Err(stop) => return Advance::Return(Err(stop)),
            }
        }
        match frame.args.get(frame.index) {
            Some(next) => {
                frame.index += 1;
                Advance::Descend(&**next)
            }
            None if frame.operator == Operator::Sub && frame.args.len() == 1 => Advance::Return(
                exact_ops::integer(IntegerArithmetic::Negate(&frame.value), self.route).map(Some),
            ),
            None => Advance::Return(Ok(Some(std::mem::take(&mut frame.value)))),
        }
    }
}

/// Evaluate only closed integer-literal arithmetic expressions, each
/// operation admitted against `route`.
#[implements("FR-356-AC-5")]
pub(super) fn evaluate_integer(term: &Term, route: &dyn Route) -> Result<Option<Integer>, Stop> {
    run(&mut Evaluate { route }, term)
}

/// Evaluate the checked Boolean literal expressions and closed integer relations.
#[implements("FR-314-AC-21")]
pub(super) fn evaluate_boolean(term: &Term, route: &dyn Route) -> Result<Option<bool>, Stop> {
    let literal = |term: &Term| match term {
        Term::Symbol(name) => boolean_literal(name),
        _ => None,
    };
    let Term::App(operator, arguments) = term else {
        return Ok(literal(term));
    };
    match (op(operator), arguments.as_slice()) {
        (Some(Op::Not), [operand]) => Ok(literal(operand).map(|value| !value)),
        (Some(operator @ (Op::Eq | Op::Le | Op::Ge)), [left, right]) => {
            let Some(left) = evaluate_integer(left, route)? else {
                return Ok(None);
            };
            let Some(right) = evaluate_integer(right, route)? else {
                return Ok(None);
            };
            Ok(Some(match operator {
                Op::Eq => left == right,
                Op::Le => left <= right,
                _ => left >= right,
            }))
        }
        (Some(operator @ (Op::And | Op::Or)), [_, _, ..]) => {
            let conjunction = operator == Op::And;
            let mut result = conjunction;
            for argument in arguments {
                let Some(value) = literal(argument) else {
                    return Ok(None);
                };
                result = if conjunction {
                    result && value
                } else {
                    result || value
                };
            }
            Ok(Some(result))
        }
        _ => Ok(None),
    }
}

// ---------------------------------------------------------------------
// aci_normal
// ---------------------------------------------------------------------

struct Aci;

struct AciFrame<'t> {
    node: &'t Term,
    rest: slice::Iter<'t, Rc<Term>>,
    done: Vec<Rc<Term>>,
}

/// The junction of already normalized `pending` operands, flattened, with
/// its neutral constants dropped, duplicates merged and the rest ordered.
fn junction(conjunction: bool, mut pending: Vec<Rc<Term>>) -> Rc<Term> {
    let (name, neutral, absorbing) = if conjunction {
        ("and", "true", "false")
    } else {
        ("or", "false", "true")
    };
    let mut kept: Vec<Rc<Term>> = Vec::new();
    while let Some(term) = pending.pop() {
        let same_head = matches!(&*term, Term::App(head, _) if &**head == name);
        if same_head {
            if let Term::App(_, nested) = &*term {
                pending.extend(nested.iter().cloned());
            }
        } else if term.is_symbol(absorbing) {
            return Rc::new(Term::Symbol(absorbing.into()));
        } else if term.is_symbol(neutral) {
            continue;
        } else if !kept.contains(&term) {
            kept.push(term);
        }
    }
    kept.sort();
    match kept.len() {
        0 => Rc::new(Term::Symbol(neutral.into())),
        1 => kept.pop().unwrap_or_else(|| unreachable!()),
        _ => Term::app(name, kept),
    }
}

impl<'t> Fold<'t> for Aci {
    type Node = &'t Rc<Term>;
    type Frame = AciFrame<'t>;
    type Out = Option<Rc<Term>>;

    fn enter(&mut self, term: &'t Rc<Term>) -> Entered<AciFrame<'t>, Option<Rc<Term>>> {
        match &**term {
            Term::App(..) | Term::Binder { .. } => Entered::Node(AciFrame {
                node: term,
                rest: kids(term),
                done: Vec::new(),
            }),
            Term::Symbol(_) | Term::Number { .. } | Term::Other(_) => {
                Entered::Leaf(Some(Rc::clone(term)))
            }
        }
    }

    fn advance(
        &mut self,
        frame: &mut AciFrame<'t>,
        child: Option<Option<Rc<Term>>>,
    ) -> Advance<&'t Rc<Term>, Option<Rc<Term>>> {
        match child {
            None => {}
            Some(None) => return Advance::Return(None),
            Some(Some(done)) => frame.done.push(done),
        }
        if let Some(next) = frame.rest.next() {
            return Advance::Descend(next);
        }
        let done = std::mem::take(&mut frame.done);
        Advance::Return(match frame.node {
            Term::App(name, _)
                if matches!(Operator::of(name), Some(Operator::And | Operator::Or)) =>
            {
                Some(junction(Operator::of(name) == Some(Operator::And), done))
            }
            Term::App(name, _) => Some(Term::app(name, done)),
            Term::Binder {
                quantifier, vars, ..
            } => done.into_iter().next().map(|body| {
                Rc::new(Term::Binder {
                    quantifier: quantifier.clone(),
                    vars: vars.clone(),
                    body,
                })
            }),
            Term::Symbol(_) | Term::Number { .. } | Term::Other(_) => {
                unreachable!("a leaf has no frame")
            }
        })
    }
}

/// Canonicalize just the associative, commutative and idempotent Boolean
/// junctions, with their neutral and absorbing constants.
#[implements("FR-356-AC-5")]
pub(super) fn aci_normal(term: &Rc<Term>) -> Option<Rc<Term>> {
    run(&mut Aci, term)
}

// ---------------------------------------------------------------------
// polynomial
// ---------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Combine {
    Add,
    Sub,
    Mul,
}

struct Normalizing<'a, 'm> {
    query: &'a Query,
    ctx: &'a EvalContext<'m>,
}

struct PolynomialFrame<'t> {
    combine: Combine,
    args: &'t [Rc<Term>],
    index: usize,
    result: Polynomial,
}

fn add_into(
    into: &mut Polynomial,
    from: Polynomial,
    factor: &Integer,
    ctx: &EvalContext<'_>,
) -> Result<(), Interrupt> {
    for (monomial, coefficient) in from {
        poll(ctx)?;
        let route = ctx;
        let coefficient =
            exact_ops::integer(IntegerArithmetic::Multiply(&coefficient, factor), route)?;
        add_term(into, monomial, coefficient, route)?;
    }
    Ok(())
}

fn multiply(
    result: &Polynomial,
    part: &Polynomial,
    ctx: &EvalContext<'_>,
) -> Result<Polynomial, Interrupt> {
    let mut product = Polynomial::new();
    for (left, a) in result {
        for (right, b) in part {
            poll(ctx)?;
            let route = ctx;
            let mut monomial = Vec::new();
            exact_ops::growth(&mut monomial, left.len() + right.len(), route)?;
            monomial.extend(left.iter().cloned());
            monomial.extend(right.iter().cloned());
            monomial.sort();
            poll(ctx)?;
            let coefficient = exact_ops::integer(IntegerArithmetic::Multiply(a, b), route)?;
            add_term(&mut product, monomial, coefficient, route)?;
        }
    }
    Ok(product)
}

impl<'t> Fold<'t> for Normalizing<'_, '_> {
    type Node = &'t Term;
    type Frame = PolynomialFrame<'t>;
    type Out = Result<Option<Polynomial>, Interrupt>;

    fn enter(&mut self, term: &'t Term) -> Entered<PolynomialFrame<'t>, Self::Out> {
        if let Err(interrupt) = poll(self.ctx) {
            return Entered::Leaf(Err(interrupt));
        }
        match term {
            Term::Number { value, real: false } if value.is_integer() => {
                let mut result = Polynomial::new();
                if !value.numerator().is_zero() {
                    match exact_ops::copy_integer(value.numerator(), self.ctx) {
                        Ok(coefficient) => result.insert(Vec::new(), coefficient),
                        Err(stop) => return Entered::Leaf(Err(stop.into())),
                    };
                }
                Entered::Leaf(Ok(Some(result)))
            }
            Term::Number { .. } => Entered::Leaf(Ok(None)),
            Term::Symbol(name) if sort_of(term, self.query, &mut Vec::new()) == Ok(Sort::Int) => {
                let mut result = Polynomial::new();
                result.insert(vec![Rc::new(Term::Symbol(name.clone()))], Integer::one());
                Entered::Leaf(Ok(Some(result)))
            }
            Term::Symbol(_) | Term::Binder { .. } | Term::Other(_) => Entered::Leaf(Ok(None)),
            Term::App(name, args) if !args.is_empty() => {
                let (combine, result) = match Operator::of(name) {
                    Some(Operator::Add) => (Combine::Add, Polynomial::new()),
                    Some(Operator::Sub) => (Combine::Sub, Polynomial::new()),
                    Some(Operator::Mul) => (
                        Combine::Mul,
                        Polynomial::from([(Vec::new(), Integer::one())]),
                    ),
                    _ => return Entered::Leaf(Ok(None)),
                };
                Entered::Node(PolynomialFrame {
                    combine,
                    args,
                    index: 0,
                    result,
                })
            }
            Term::App(_, _) => Entered::Leaf(Ok(None)),
        }
    }

    fn advance(
        &mut self,
        frame: &mut PolynomialFrame<'t>,
        child: Option<Self::Out>,
    ) -> Advance<&'t Term, Self::Out> {
        if let Some(child) = child {
            let part = match child {
                Ok(Some(part)) => part,
                other => return Advance::Return(other),
            };
            let combined = match (frame.combine, frame.index) {
                (Combine::Add, _) => add_into(&mut frame.result, part, &Integer::one(), self.ctx),
                (Combine::Sub, 1) => {
                    frame.result = part;
                    Ok(())
                }
                (Combine::Sub, _) => {
                    add_into(&mut frame.result, part, &Integer::from(-1_i64), self.ctx)
                }
                (Combine::Mul, _) => {
                    multiply(&frame.result, &part, self.ctx).map(|product| frame.result = product)
                }
            };
            if let Err(interrupt) = combined {
                return Advance::Return(Err(interrupt));
            }
        }
        if let Some(next) = frame.args.get(frame.index) {
            frame.index += 1;
            return Advance::Descend(&**next);
        }
        if frame.combine == Combine::Sub && frame.args.len() == 1 {
            for value in frame.result.values_mut() {
                match negated_integer(value, self.ctx) {
                    Ok(negative) => *value = negative,
                    Err(stop) => return Advance::Return(Err(stop.into())),
                }
            }
        }
        Advance::Return(Ok(Some(std::mem::take(&mut frame.result))))
    }
}

/// Exact integer-polynomial normalisation used only by the two admitted
/// cvc5 polynomial rules. `None` is an unsupported or non-Int shape.
#[implements("FR-356-AC-5")]
pub(super) fn polynomial(
    term: &Term,
    query: &Query,
    ctx: &EvalContext<'_>,
) -> Result<Option<Polynomial>, Interrupt> {
    run(&mut Normalizing { query, ctx }, term)
}

// ---------------------------------------------------------------------
// linear
// ---------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape2 {
    Plus,
    Negate,
    Minus,
    Times,
    Divide,
}

struct Linearize<'r> {
    route: &'r dyn Route,
}

struct LinearFrame<'t> {
    shape: Shape2,
    args: &'t [Rc<Term>],
    index: usize,
    sum: Option<Linear>,
    factor: Rational,
    variable: Option<Linear>,
}

impl Linearize<'_> {
    /// The frame of `shape` over `args`: an empty sum and a unit factor.
    fn frame<'t>(&self, shape: Shape2, args: &'t [Rc<Term>]) -> Result<LinearFrame<'t>, Stop> {
        Ok(LinearFrame {
            shape,
            args,
            index: 0,
            sum: Some(Linear::zero(self.route)?),
            factor: exact_ops::whole(&Integer::one(), self.route)?,
            variable: None,
        })
    }

    /// Fold the read `part` into `frame`: `Some` when the frame returns.
    fn fold_part(
        &self,
        frame: &mut LinearFrame<'_>,
        part: Linear,
    ) -> Result<Option<Option<Linear>>, Stop> {
        let route = self.route;
        let minus = || negated(&exact_ops::whole(&Integer::one(), route)?, route);
        match (frame.shape, frame.index) {
            (Shape2::Plus, _) => {
                if let Some(sum) = &mut frame.sum {
                    sum.plus(&part, route)?;
                }
            }
            (Shape2::Negate, _) => return Ok(Some(Some(part.scaled(&minus()?, route)?))),
            (Shape2::Minus, 1) => frame.sum = Some(part),
            (Shape2::Minus, _) => {
                let negative = part.scaled(&minus()?, route)?;
                if let Some(sum) = &mut frame.sum {
                    sum.plus(&negative, route)?;
                }
            }
            (Shape2::Times, _) => {
                if part.is_constant() {
                    frame.factor = exact_ops::rational(
                        RationalArithmetic::Multiply(&frame.factor, &part.constant),
                        route,
                    )?;
                } else if frame.variable.is_none() {
                    frame.variable = Some(part);
                } else {
                    return Ok(Some(None));
                }
            }
            (Shape2::Divide, 1) => {
                // The denominator was read first.
                if !part.is_constant() || part.constant.is_zero() {
                    return Ok(Some(None));
                }
                frame.factor = exact_ops::rational(
                    RationalArithmetic::Divide(
                        &exact_ops::whole(&Integer::one(), route)?,
                        &part.constant,
                    ),
                    route,
                )?;
            }
            (Shape2::Divide, _) => return Ok(Some(Some(part.scaled(&frame.factor, route)?))),
        }
        Ok(None)
    }
}

impl<'t> Fold<'t> for Linearize<'_> {
    type Node = &'t Rc<Term>;
    type Frame = LinearFrame<'t>;
    type Out = Result<Option<Linear>, Stop>;

    fn enter(&mut self, term: &'t Rc<Term>) -> Entered<LinearFrame<'t>, Self::Out> {
        let shape = match &**term {
            Term::Number { value, .. } => {
                return Entered::Leaf(
                    exact_ops::copy_rational(value, self.route)
                        .map(|value| Some(Linear::constant(value))),
                );
            }
            Term::App(head, args) => match (&**head, args.as_slice()) {
                ("+", [_, ..]) => Some((Shape2::Plus, args)),
                ("-", [_]) => Some((Shape2::Negate, args)),
                ("-", [_, ..]) => Some((Shape2::Minus, args)),
                ("*", [_, ..]) => Some((Shape2::Times, args)),
                ("/", [_, _]) => Some((Shape2::Divide, args)),
                _ => None,
            },
            _ => None,
        };
        match shape {
            Some((shape, args)) => match self.frame(shape, args) {
                Ok(frame) => Entered::Node(frame),
                Err(stop) => Entered::Leaf(Err(stop)),
            },
            None => Entered::Leaf(atom(term, self.route).map(Some)),
        }
    }

    fn advance(
        &mut self,
        frame: &mut LinearFrame<'t>,
        child: Option<Self::Out>,
    ) -> Advance<&'t Rc<Term>, Self::Out> {
        if let Some(child) = child {
            let part = match child {
                Ok(Some(part)) => part,
                other => return Advance::Return(other),
            };
            match self.fold_part(frame, part) {
                Ok(None) => {}
                Ok(Some(done)) => return Advance::Return(Ok(done)),
                Err(stop) => return Advance::Return(Err(stop)),
            }
        }
        let position = if frame.shape == Shape2::Divide {
            // The denominator, then the numerator.
            [1, 0].get(frame.index).copied()
        } else {
            Some(frame.index).filter(|&at| at < frame.args.len())
        };
        if let Some(at) = position {
            frame.index += 1;
            return Advance::Descend(&frame.args[at]);
        }
        Advance::Return(match frame.shape {
            Shape2::Plus | Shape2::Minus => Ok(frame.sum.take()),
            Shape2::Times => match frame.variable.take() {
                Some(variable) => variable.scaled(&frame.factor, self.route).map(Some),
                None => exact_ops::copy_rational(&frame.factor, self.route)
                    .map(|factor| Some(Linear::constant(factor))),
            },
            Shape2::Negate | Shape2::Divide => unreachable!("these return with their child"),
        })
    }
}

/// `term` as a linear combination of atoms, its exact arithmetic admitted
/// against `route`, or `None` when it is not linear (a product of two
/// non-constant terms, a division by a non-constant or by zero).
#[implements("FR-356-AC-5")]
pub(super) fn linear(term: &Rc<Term>, route: &dyn Route) -> Result<Option<Linear>, Stop> {
    run(&mut Linearize { route }, term)
}

// ---------------------------------------------------------------------
// search
// ---------------------------------------------------------------------

/// The level of the premise chain the resolution search is at.
struct Level<'r> {
    clause: Vec<Rc<Term>>,
    next: &'r Rc<[Rc<Term>]>,
    position: usize,
    pivots: Vec<(Rc<Term>, bool)>,
    tried: usize,
    undecided: bool,
}

fn open_level<'r>(
    clause: Vec<Rc<Term>>,
    rest: &'r [Rc<[Rc<Term>]>],
    position: usize,
    wanted: &HashSet<&Rc<Term>>,
) -> Result<Level<'r>, Check> {
    let Some(next) = rest.get(position) else {
        return Err((super::set(&clause) == *wanted).into());
    };
    let mut pivots: Vec<(Rc<Term>, bool)> = Vec::new();
    for literal in &clause {
        let (base, negative) = super::polarity(literal);
        let complemented = next.iter().any(|other| {
            let (b, n) = super::polarity(other);
            b == base && n != negative
        });
        if complemented && !pivots.iter().any(|(b, n)| b == base && *n == negative) {
            pivots.push((base.clone(), negative));
        }
    }
    Ok(Level {
        clause,
        next,
        position,
        pivots,
        tried: 0,
        undecided: false,
    })
}

/// The bounded search over the choices of pivots, one level per premise
/// after the first, on a heap stack.
#[implements("FR-356-AC-5")]
pub(super) fn search(
    clause: Vec<Rc<Term>>,
    rest: &[Rc<[Rc<Term>]>],
    wanted: &HashSet<&Rc<Term>>,
    budget: &mut usize,
) -> Check {
    let mut stack = match open_level(clause, rest, 0, wanted) {
        Ok(level) => vec![level],
        Err(check) => return check,
    };
    let mut finished: Option<Check> = None;
    loop {
        let Some(level) = stack.last_mut() else {
            return finished.unwrap_or(Check::Fails);
        };
        match finished.take() {
            Some(Check::Holds) => return Check::Holds,
            Some(Check::Undecided) => level.undecided = true,
            Some(Check::Fails) | None => {}
        }
        let Some(pivot) = level.pivots.get(level.tried) else {
            let check = if level.undecided {
                Check::Undecided
            } else {
                Check::Fails
            };
            stack.pop();
            if stack.is_empty() {
                return check;
            }
            finished = Some(check);
            continue;
        };
        if *budget == 0 {
            stack.pop();
            if stack.is_empty() {
                return Check::Undecided;
            }
            finished = Some(Check::Undecided);
            continue;
        }
        *budget -= 1;
        let resolved = super::resolve(&level.clause, level.next, (&pivot.0, pivot.1));
        level.tried += 1;
        let position = level.position + 1;
        match open_level(resolved, rest, position, wanted) {
            Ok(child) => stack.push(child),
            Err(check) => finished = Some(check),
        }
    }
}
