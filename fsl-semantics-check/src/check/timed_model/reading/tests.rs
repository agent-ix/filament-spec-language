// SPDX-License-Identifier: AGPL-3.0-or-later
use fsl_forms::{ArmForm, BuiltinType, CaseForm, DeclaredName, FunctionDeclaration, TypeForm};
use ix_trace_rs::trace;

use super::super::stack_safe_fixture::{located, Fixture, Tree};
use super::*;
use crate::check::exact_ops::Exact;
use crate::check::test_exact::{bounds, cancelled_exec, exact, storage};
use crate::small_stack::on_small_stack;
use fsl_forms::IntegerLiteral;

/// How deep the deep tests nest: a native frame per level overflows the
/// 512 KiB stack long before it.
const DEEP: usize = 100_000;

fn point(at: usize) -> Span {
    Span { start: at, end: at }
}

// -- `fold` --

/// A fold failure preserved by the recursive and stack-safe fixture paths.
#[derive(Debug)]
enum FoldFailure {
    Wide(u64),
    Stopped(filament_exact::Stop),
}

/// A fold outcome whose width or Stop remains available to the caller.
fn folded(result: Result<Option<Known>, Unfolded>) -> Result<Option<Known>, FoldFailure> {
    match result {
        Ok(known) => Ok(known),
        Err(Unfolded::Wide(bits)) => Err(FoldFailure::Wide(bits)),
        Err(Unfolded::Stopped(stop)) => Err(FoldFailure::Stopped(stop)),
    }
}

fn bounded_fold(result: Result<Known, u64>) -> Result<Option<Known>, FoldFailure> {
    match result {
        Ok(known) => Ok(Some(known)),
        Err(bits) => Err(FoldFailure::Wide(bits)),
    }
}

fn completed<T>(result: Result<T, FoldFailure>) -> Result<T, filament_exact::Stop> {
    match result {
        Ok(value) => Ok(value),
        Err(FoldFailure::Stopped(stop)) => Err(stop),
        Err(FoldFailure::Wide(bits)) => panic!("fixture value exceeds {bits} bits"),
    }
}

/// The body of `fold` before it was made stack-safe.
fn fold_recursive<'k>(
    expression: &Expression,
    resolve: &dyn Fn(ExprId) -> Option<&'k Known>,
    id: ExprId,
    bits: u64,
) -> Result<Option<Known>, FoldFailure> {
    let Some(node) = expression.get(id).map(|node| node.node()) else {
        return Ok(None);
    };
    let again = |id: ExprId| fold_recursive(expression, resolve, id, bits);
    match node {
        ExprNode::Integer(value) => {
            let integer = value
                .to_integer(bounds(), storage())
                .map_err(FoldFailure::Stopped)?;
            bounded_fold(bounded(integer, bits))
        }
        ExprNode::Boolean(value) => Ok(Some(Known::Boolean(*value))),
        ExprNode::Name(name) if name.segments.len() == 1 => resolve(id)
            .map(|known| known.copy(exact()))
            .transpose()
            .map_err(FoldFailure::Stopped),
        ExprNode::Name(name) => Ok(Some(Known::Union {
            member: member_of(name),
            payload: Vec::new(),
        })),
        ExprNode::Call { name, arguments } if name.segments.len() > 1 => {
            let mut payload = Vec::with_capacity(arguments.len());
            for argument in arguments {
                match again(*argument)? {
                    Some(known) => payload.push(known),
                    None => return Ok(None),
                }
            }
            Ok(Some(Known::Union {
                member: member_of(name),
                payload,
            }))
        }
        ExprNode::Negate(operand) => match again(*operand)? {
            Some(Known::Integer(ref value)) => {
                let negated = exact().neg(value).map_err(FoldFailure::Stopped)?;
                bounded_fold(bounded(negated, bits))
            }
            _ => Ok(None),
        },
        ExprNode::Not(operand) => match again(*operand)? {
            Some(Known::Boolean(value)) => Ok(Some(Known::Boolean(!value))),
            _ => Ok(None),
        },
        ExprNode::Binary {
            operator,
            left,
            right,
        } => {
            let (Some(left), Some(right)) = (again(*left)?, again(*right)?) else {
                return Ok(None);
            };
            folded(operate(*operator, &left, &right, bits, exact()))
        }
        _ => Ok(None),
    }
}

/// `left` then `right`, in one list.
fn joined<T>(mut left: Vec<T>, right: Vec<T>) -> Vec<T> {
    left.extend(right);
    left
}

fn qualified(text: &str) -> NameForm {
    NameForm {
        name: text.to_owned(),
        segments: text.split("::").map(str::to_owned).collect(),
        span: point(0),
    }
}

/// A constant expression of the shapes `fold` reads.
#[derive(Clone)]
enum Term {
    Integer(u64),
    Boolean(bool),
    Single,
    Qualified,
    Other,
    Call(Vec<Term>),
    Negate(Box<Term>),
    Not(Box<Term>),
    Binary(BinaryOperator, Box<Term>, Box<Term>),
}

fn push_term(term: &Term, tree: &mut Tree) -> ExprId {
    match term {
        Term::Integer(value) => tree.push(ExprNode::Integer(IntegerLiteral::from(*value))),
        Term::Boolean(value) => tree.push(ExprNode::Boolean(*value)),
        Term::Single => tree.name("x"),
        Term::Qualified => tree.push(ExprNode::Name(qualified("U::a"))),
        Term::Other => tree.push(ExprNode::Null),
        Term::Call(arguments) => {
            let arguments = arguments.iter().map(|term| push_term(term, tree)).collect();
            tree.push(ExprNode::Call {
                name: qualified("U::m"),
                arguments,
            })
        }
        Term::Negate(operand) => {
            let operand = push_term(operand, tree);
            tree.push(ExprNode::Negate(operand))
        }
        Term::Not(operand) => {
            let operand = push_term(operand, tree);
            tree.push(ExprNode::Not(operand))
        }
        Term::Binary(operator, left, right) => {
            let left = push_term(left, tree);
            let right = push_term(right, tree);
            tree.push(ExprNode::Binary {
                operator: *operator,
                left,
                right,
            })
        }
    }
}

/// FR-356-AC-11: the stack-safe `fold` returns what the recursive body
/// does, wide results and unknown operands included, over the constant
/// expressions of up to two levels.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_reading_fold_matches_recursive() -> Result<(), filament_exact::Stop> {
    let leaves = vec![
        Term::Integer(5),
        Term::Integer(1 << 40),
        Term::Boolean(true),
        Term::Single,
        Term::Qualified,
        Term::Other,
    ];
    let operators = [
        BinaryOperator::Add,
        BinaryOperator::Subtract,
        BinaryOperator::Multiply,
        BinaryOperator::IntegerDiv,
        BinaryOperator::Less,
        BinaryOperator::Equal,
        BinaryOperator::And,
        BinaryOperator::Implies,
    ];
    let mut one = leaves.clone();
    for leaf in &leaves {
        one.push(Term::Negate(Box::new(leaf.clone())));
        one.push(Term::Not(Box::new(leaf.clone())));
        for other in &leaves {
            one.push(Term::Call(vec![leaf.clone(), other.clone()]));
            for operator in operators {
                one.push(Term::Binary(
                    operator,
                    Box::new(leaf.clone()),
                    Box::new(other.clone()),
                ));
            }
        }
    }
    let mut all = one.clone();
    for inner in &one {
        all.push(Term::Negate(Box::new(inner.clone())));
        all.push(Term::Not(Box::new(inner.clone())));
        for leaf in &leaves {
            all.push(Term::Call(vec![inner.clone(), leaf.clone()]));
            for operator in [
                BinaryOperator::Add,
                BinaryOperator::And,
                BinaryOperator::Equal,
            ] {
                all.push(Term::Binary(
                    operator,
                    Box::new(inner.clone()),
                    Box::new(leaf.clone()),
                ));
                all.push(Term::Binary(
                    operator,
                    Box::new(leaf.clone()),
                    Box::new(inner.clone()),
                ));
            }
        }
    }
    let seven = Known::Integer(Integer::from(7_u64));
    let resolve = |_: ExprId| Some(&seven);
    let (mut known, mut unknown, mut wide) = (0, 0, 0);
    for term in &all {
        let mut tree = Tree::new();
        push_term(term, &mut tree);
        let expression = tree.expression();
        let root = expression.root_id();
        for bits in [8, 64] {
            let old = match fold_recursive(&expression, &resolve, root, bits) {
                Err(FoldFailure::Stopped(stop)) => return Err(stop),
                result => result,
            };
            let new = folded(fold(&expression, &resolve, root, bits, exact()));
            let new = match new {
                Err(FoldFailure::Stopped(stop)) => return Err(stop),
                result => result,
            };
            match (old, new) {
                (Ok(old), Ok(new)) => {
                    assert_eq!(old, new);
                    match old {
                        Some(_) => known += 1,
                        None => unknown += 1,
                    }
                }
                (Err(FoldFailure::Wide(old)), Err(FoldFailure::Wide(new))) => {
                    assert_eq!(old, new);
                    wide += 1;
                }
                (old, new) => panic!("recursive {old:?} against stack-safe {new:?}"),
            }
        }
    }
    assert!(
        known > 1000 && unknown > 1000 && wide > 100,
        "{known} {unknown} {wide}"
    );
    Ok(())
}

/// FR-356-AC-11: `fold` of a negation chain, a sum chain and a union
/// value, each 100,000 levels deep, runs on a 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_reading_fold_deep() -> Result<(), filament_exact::Stop> {
    on_small_stack(|| -> Result<(), filament_exact::Stop> {
        let resolve = |_: ExprId| None;
        let mut tree = Tree::new();
        let mut at = tree.push(ExprNode::Integer(IntegerLiteral::from(1_u64)));
        for _ in 0..DEEP {
            at = tree.push(ExprNode::Negate(at));
        }
        let expression = tree.expression();
        let negated = completed(folded(fold(
            &expression,
            &resolve,
            expression.root_id(),
            64,
            exact(),
        )))?;
        assert_eq!(negated, Some(Known::Integer(Integer::from(1_u64))));

        let mut tree = Tree::new();
        let mut at = tree.push(ExprNode::Integer(IntegerLiteral::from(1_u64)));
        for _ in 0..DEEP {
            let one = tree.push(ExprNode::Integer(IntegerLiteral::from(1_u64)));
            at = tree.push(ExprNode::Binary {
                operator: BinaryOperator::Add,
                left: at,
                right: one,
            });
        }
        let expression = tree.expression();
        let sum = completed(folded(fold(
            &expression,
            &resolve,
            expression.root_id(),
            64,
            exact(),
        )))?;
        assert_eq!(sum, Some(Known::Integer(Integer::from(DEEP as u64 + 1))));

        let mut tree = Tree::new();
        let mut at = tree.push(ExprNode::Integer(IntegerLiteral::from(1_u64)));
        for _ in 0..DEEP {
            at = tree.push(ExprNode::Call {
                name: qualified("U::m"),
                arguments: vec![at],
            });
        }
        let expression = tree.expression();
        let union = completed(folded(fold(
            &expression,
            &resolve,
            expression.root_id(),
            64,
            exact(),
        )))?
        .expect("a constant");
        let mut levels = 0;
        let mut held = &union;
        while let Known::Union { payload, .. } = held {
            held = &payload[0];
            levels += 1;
        }
        assert_eq!(levels, DEEP);
        assert!(matches!(held, Known::Integer(_)));
        Ok(())
    })
}

/// FR-356-AC-8: a union value 100,000 levels deep drops on a 512 KiB
/// stack.
#[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_drop_known() {
    on_small_stack(|| {
        let mut known = Known::Boolean(true);
        for _ in 0..DEEP {
            known = Known::Union {
                member: "m".to_owned(),
                payload: vec![known, Known::Boolean(false)],
            };
        }
        drop(known);
    });
}

// -- `Body::is_place` --

/// `is_place` before it was made stack-safe.
fn is_place_recursive(body: &Body<'_>, id: ExprId, declarations: &Declarations<'_>) -> bool {
    match body.node(id) {
        Some(ExprNode::Name(_)) => body
            .parameter(declarations, id)
            .is_some_and(|parameter| parameter.slot == ClockSlot::Clock),
        Some(ExprNode::Field { .. }) => body.is_clock_field(id, declarations),
        Some(ExprNode::If {
            then, otherwise, ..
        }) => {
            is_place_recursive(body, *then, declarations)
                && is_place_recursive(body, *otherwise, declarations)
        }
        Some(ExprNode::Call { name, .. }) => declarations
            .named(name)
            .is_some_and(|called| called.result == ClockSlot::Clock),
        _ => false,
    }
}

fn slot_type() -> TypeForm {
    TypeForm::builtin(BuiltinType::Boolean, point(0))
}

/// The clock-reading declaration `name` over `parameters`, with body
/// `body`.
fn declaration(
    name: &str,
    parameters: &[(&str, ClockSlot)],
    result: ClockSlot,
    body: Expression,
) -> ClockReadingDeclaration {
    ClockReadingDeclaration {
        function: FunctionDeclaration::new(
            name,
            parameters
                .iter()
                .map(|(name, _)| ((*name).to_owned(), slot_type()))
                .collect(),
            slot_type(),
            None,
            body,
        ),
        parameters: parameters.iter().map(|(_, slot)| *slot).collect(),
        result,
    }
}

/// The declarations the place and reading tests call.
fn library() -> Vec<ClockReadingDeclaration> {
    let mut library = Vec::new();
    let clock = ClockSlot::Clock;
    let data = ClockSlot::Data;
    // `pick(c) = c`.
    let mut tree = Tree::new();
    tree.name("c");
    library.push(declaration(
        "pick",
        &[("c", clock)],
        clock,
        tree.expression(),
    ));
    // `twice(c) = pick(pick(c))`.
    let mut tree = Tree::new();
    let c = tree.name("c");
    let inner = tree.call("pick", vec![c]);
    tree.call("pick", vec![inner]);
    library.push(declaration(
        "twice",
        &[("c", clock)],
        clock,
        tree.expression(),
    ));
    // `choose(c, d, k) = if k then c else d`.
    let mut tree = Tree::new();
    let (k, c, d) = (tree.name("k"), tree.name("c"), tree.name("d"));
    tree.push(ExprNode::If {
        condition: k,
        then: c,
        otherwise: d,
    });
    library.push(declaration(
        "choose",
        &[("c", clock), ("d", clock), ("k", data)],
        clock,
        tree.expression(),
    ));
    // `bad(c) = 5`.
    let mut tree = Tree::new();
    tree.push(ExprNode::Integer(IntegerLiteral::from(5_u64)));
    library.push(declaration(
        "bad",
        &[("c", clock)],
        clock,
        tree.expression(),
    ));
    // `idle(k) = not k`.
    let mut tree = Tree::new();
    let k = tree.name("k");
    tree.push(ExprNode::Not(k));
    library.push(declaration("idle", &[("k", data)], data, tree.expression()));
    // `gate(c, k) = idle(k) and idle(k)`.
    let mut tree = Tree::new();
    let (first, second) = (tree.name("k"), tree.name("k"));
    let (left, right) = (
        tree.call("idle", vec![first]),
        tree.call("idle", vec![second]),
    );
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::And,
        left,
        right,
    });
    library.push(declaration(
        "gate",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    // `pass(c, k) = gate(pick(c), k)`.
    let mut tree = Tree::new();
    let (c, k) = (tree.name("c"), tree.name("k"));
    let picked = tree.call("pick", vec![c]);
    tree.call("gate", vec![picked, k]);
    library.push(declaration(
        "pass",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    // `stable(k) = idle(k) and (not idle(k) or idle(true))`.
    let mut tree = Tree::new();
    let k = tree.name("k");
    let first = tree.call("idle", vec![k]);
    let k = tree.name("k");
    let second = tree.call("idle", vec![k]);
    let negated = tree.push(ExprNode::Not(second));
    let yes = tree.push(ExprNode::Boolean(true));
    let third = tree.call("idle", vec![yes]);
    let either = tree.push(ExprNode::Binary {
        operator: BinaryOperator::Or,
        left: negated,
        right: third,
    });
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::And,
        left: first,
        right: either,
    });
    library.push(declaration(
        "stable",
        &[("k", data)],
        data,
        tree.expression(),
    ));
    // Clock-bound comparisons: the bound is a data parameter, an integer,
    // a negation, or the comparison has no constraint operator.
    // `below(c, k) = c < k`.
    let mut tree = Tree::new();
    let (c, k) = (tree.name("c"), tree.name("k"));
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::Less,
        left: c,
        right: k,
    });
    library.push(declaration(
        "below",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    // `within(c) = 5 >= c`: the place on the right, mirrored.
    let mut tree = Tree::new();
    let five = tree.push(ExprNode::Integer(IntegerLiteral::from(5_u64)));
    let c = tree.name("c");
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::GreaterOrEqual,
        left: five,
        right: c,
    });
    library.push(declaration(
        "within",
        &[("c", clock)],
        data,
        tree.expression(),
    ));
    // `owing(c) = c < -5`.
    let mut tree = Tree::new();
    let c = tree.name("c");
    let five = tree.push(ExprNode::Integer(IntegerLiteral::from(5_u64)));
    let negated = tree.push(ExprNode::Negate(five));
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::Less,
        left: c,
        right: negated,
    });
    library.push(declaration(
        "owing",
        &[("c", clock)],
        data,
        tree.expression(),
    ));
    // `odd(c) = c + 5`: no constraint operator.
    let mut tree = Tree::new();
    let c = tree.name("c");
    let five = tree.push(ExprNode::Integer(IntegerLiteral::from(5_u64)));
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::Add,
        left: c,
        right: five,
    });
    library.push(declaration("odd", &[("c", clock)], data, tree.expression()));
    // `gated(c, k) = if k then below(c, k) else idle(k)`: an `if` that
    // reads a clock, selected by a data argument.
    let mut tree = Tree::new();
    let (c, k) = (tree.name("c"), tree.name("k"));
    let condition = tree.name("k");
    let then = tree.call("below", vec![c, k]);
    let again = tree.name("k");
    let otherwise = tree.call("idle", vec![again]);
    tree.push(ExprNode::If {
        condition,
        then,
        otherwise,
    });
    library.push(declaration(
        "gated",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    // `spin(c, k) = if k then c else spin(c, k)`: a recursive place.
    let mut tree = Tree::new();
    let (condition, c) = (tree.name("k"), tree.name("c"));
    let (c2, k2) = (tree.name("c"), tree.name("k"));
    let again = tree.call("spin", vec![c2, k2]);
    tree.push(ExprNode::If {
        condition,
        then: c,
        otherwise: again,
    });
    library.push(declaration(
        "spin",
        &[("c", clock), ("k", data)],
        clock,
        tree.expression(),
    ));
    // `ping(c, k) = pong(c, k)` and `pong(c, k) = if k then below(c, k)
    // else ping(c, k)`: a recursive predicate through two declarations.
    let mut tree = Tree::new();
    let (c, k) = (tree.name("c"), tree.name("k"));
    tree.call("pong", vec![c, k]);
    library.push(declaration(
        "ping",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    let mut tree = Tree::new();
    let (condition, c, k) = (tree.name("k"), tree.name("c"), tree.name("k"));
    let then = tree.call("below", vec![c, k]);
    let (c, k) = (tree.name("c"), tree.name("k"));
    let otherwise = tree.call("ping", vec![c, k]);
    tree.push(ExprNode::If {
        condition,
        then,
        otherwise,
    });
    library.push(declaration(
        "pong",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    // `grow(c, k) = within(c) and grow(c, k)`: a recursive predicate
    // that splits on `and`.
    let mut tree = Tree::new();
    let c = tree.name("c");
    let left = tree.call("within", vec![c]);
    let (c, k) = (tree.name("c"), tree.name("k"));
    let right = tree.call("grow", vec![c, k]);
    tree.push(ExprNode::Binary {
        operator: BinaryOperator::And,
        left,
        right,
    });
    library.push(declaration(
        "grow",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    // `bears(r, k) = idle(k)`: a Bearing parameter the body never reads.
    let mut tree = Tree::new();
    let k = tree.name("k");
    tree.call("idle", vec![k]);
    library.push(declaration(
        "bears",
        &[("r", ClockSlot::Bearing), ("k", data)],
        data,
        tree.expression(),
    ));
    // `cased(c, k) = case k of Member(b) => below(c, k)`: a `case` that
    // reads a clock.
    let mut tree = Tree::new();
    let scrutinee = tree.name("k");
    let (c, k) = (tree.name("c"), tree.name("k"));
    let body = tree.call("below", vec![c, k]);
    let at = Span { start: 0, end: 0 };
    tree.push(ExprNode::Case(CaseForm {
        scrutinee,
        arms: vec![ArmForm {
            member: NameForm {
                name: "Member".to_owned(),
                segments: Box::new(["Member".to_owned()]),
                span: at,
            },
            binders: vec![DeclaredName {
                name: "b".to_owned(),
                span: at,
            }],
            body,
            span: at,
        }],
        span: at,
    }));
    library.push(declaration(
        "cased",
        &[("c", clock), ("k", data)],
        data,
        tree.expression(),
    ));
    library
}

/// A node of a place expression body.
#[derive(Clone)]
enum Branch {
    /// The `Clock` parameter `c`.
    Parameter,
    /// The `Data` parameter `k`.
    Data,
    /// `pick(c)`.
    Pick,
    /// `idle(k)`.
    Idle,
    Integer,
    If(Box<Branch>, Box<Branch>),
}

fn push_branch(branch: &Branch, tree: &mut Tree) -> ExprId {
    match branch {
        Branch::Parameter => tree.name("c"),
        Branch::Data => tree.name("k"),
        Branch::Pick => {
            let c = tree.name("c");
            tree.call("pick", vec![c])
        }
        Branch::Idle => {
            let k = tree.name("k");
            tree.call("idle", vec![k])
        }
        Branch::Integer => tree.push(ExprNode::Integer(IntegerLiteral::from(1_u64))),
        Branch::If(then, otherwise) => {
            let condition = tree.name("k");
            let then = push_branch(then, tree);
            let otherwise = push_branch(otherwise, tree);
            tree.push(ExprNode::If {
                condition,
                then,
                otherwise,
            })
        }
    }
}

/// Run `body` over the body `branch` of a declaration `host(c, k)`.
fn over_host<R>(
    branch: &Branch,
    body: impl FnOnce(&Body<'_>, ExprId, &Declarations<'_>) -> R,
) -> R {
    let mut tree = Tree::new();
    push_branch(branch, &mut tree);
    let mut declared = library();
    declared.push(declaration(
        "host",
        &[("c", ClockSlot::Clock), ("k", ClockSlot::Data)],
        ClockSlot::Clock,
        tree.expression(),
    ));
    let spellings = ModelSpellings::default();
    let owners = BTreeMap::new();
    let declarations = Declarations::new(&declared, &[], &spellings, &owners);
    let host = declared.last().expect("the host");
    let body_of = Body::of(host);
    let root = body_of.expression().root_id();
    body(&body_of, root, &declarations)
}

/// FR-356-AC-11: the stack-safe `is_place` answers as the recursive
/// body does over the `if` trees of up to two levels.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_is_place_matches_recursive() {
    let leaves = [
        Branch::Parameter,
        Branch::Data,
        Branch::Pick,
        Branch::Idle,
        Branch::Integer,
    ];
    let mut all: Vec<Branch> = leaves.to_vec();
    for then in &leaves {
        for otherwise in &leaves {
            all.push(Branch::If(
                Box::new(then.clone()),
                Box::new(otherwise.clone()),
            ));
        }
    }
    let one = all.clone();
    for then in &one {
        for otherwise in &one {
            all.push(Branch::If(
                Box::new(then.clone()),
                Box::new(otherwise.clone()),
            ));
        }
    }
    let (mut places, mut others) = (0, 0);
    for branch in &all {
        let (old, new) = over_host(branch, |body, root, declarations| {
            (
                is_place_recursive(body, root, declarations),
                body.is_place(root, declarations),
            )
        });
        assert_eq!(old, new);
        if old {
            places += 1;
        } else {
            others += 1;
        }
    }
    assert!(places > 10 && others > 100, "{places} {others}");
}

/// FR-356-AC-11: `is_place` of an `if` chain 100,000 levels deep, on
/// either branch, runs on a 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_is_place_deep() {
    on_small_stack(|| {
        for (bottom, expected) in [(Branch::Parameter, true), (Branch::Integer, false)] {
            let mut tree = Tree::new();
            let mut at = push_branch(&bottom, &mut tree);
            for level in 0..DEEP {
                let condition = tree.name("k");
                let other = tree.name("c");
                at = if level % 2 == 0 {
                    tree.push(ExprNode::If {
                        condition,
                        then: at,
                        otherwise: other,
                    })
                } else {
                    tree.push(ExprNode::If {
                        condition,
                        then: other,
                        otherwise: at,
                    })
                };
            }
            let mut declared = library();
            declared.push(declaration(
                "host",
                &[("c", ClockSlot::Clock), ("k", ClockSlot::Data)],
                ClockSlot::Clock,
                tree.expression(),
            ));
            let spellings = ModelSpellings::default();
            let owners = BTreeMap::new();
            let declarations = Declarations::new(&declared, &[], &spellings, &owners);
            let host = declared.last().expect("the host");
            let body = Body::of(host);
            assert_eq!(
                body.is_place(body.expression().root_id(), &declarations),
                expected
            );
        }
    });
}

// -- the reading of calls: `site_places`, `predicate` and the bodies
// they enter --

/// The reading of calls before it was made stack-safe: each argument,
/// place expression and Boolean node read by a native call.
mod oracle {
    use super::*;

    #[derive(Clone)]
    enum OldCurrent<'b, 'e> {
        Outer(Frame<'b, 'e>),
        Inner(Rc<Entered<'e>>),
    }

    impl<'b, 'e> OldCurrent<'b, 'e> {
        fn frame(&self) -> Frame<'_, 'e> {
            match self {
                Self::Outer(frame) => *frame,
                Self::Inner(entered) => Frame {
                    body: &entered.body,
                    environment: &entered.environment,
                    site: entered.site,
                    unfoldings: entered.unfoldings,
                },
            }
        }
    }

    enum OldStep<'e> {
        Done((Dnf, Dnf)),
        Negate(ExprId),
        Split {
            operator: BinaryOperator,
            left: ExprId,
            right: ExprId,
        },
        Read {
            id: ExprId,
            into: Option<Entered<'e>>,
        },
    }

    enum OldPending<'b, 'e> {
        Swap,
        Right {
            operator: BinaryOperator,
            right: ExprId,
            current: OldCurrent<'b, 'e>,
            depth: usize,
        },
        Join {
            operator: BinaryOperator,
            left: (Dnf, Dnf),
        },
    }

    enum OldPlacesStep<'e> {
        Done(Places),
        Read {
            id: ExprId,
            into: Option<Entered<'e>>,
        },
    }

    impl<'e, 'f, 'c> Expansion<'e, 'f, 'c> {
        pub(super) fn site_places_old(
            &self,
            id: ExprId,
            budget: &mut PartBudget,
        ) -> Result<Option<Places>, CheckCause> {
            if let Some(clock) = self.located.clock(id) {
                return Ok(Some(vec![(
                    Vec::new(),
                    Place {
                        via: Vec::new(),
                        clock,
                        parameter: None,
                    },
                )]));
            }
            // A `Clock` parameter: one place for each clock field of its range,
            // the one an instance binds it to.
            if let Some(parameter) = self.located.parameter(id) {
                budget.charge(parameter.range.len())?;
                return Ok(Some(
                    parameter
                        .range
                        .iter()
                        .map(|clock| {
                            (
                                Vec::new(),
                                Place {
                                    via: Vec::new(),
                                    clock: *clock,
                                    parameter: Some(parameter.position),
                                },
                            )
                        })
                        .collect(),
                ));
            }
            match self.located.node(id) {
                Some(ExprNode::If {
                    condition,
                    then,
                    otherwise,
                }) => {
                    if self.located.reads_clock(*condition) {
                        return Err(timed(self.located.outside(*condition)));
                    }
                    let (Some(then), Some(otherwise)) = (
                        self.site_places_old(*then, budget)?,
                        self.site_places_old(*otherwise, budget)?,
                    ) else {
                        return Ok(None);
                    };
                    let mut places = guarded(then, (DataLiteral::Site(*condition), true));
                    places.extend(guarded(otherwise, (DataLiteral::Site(*condition), false)));
                    budget.charge(places.len())?;
                    Ok(Some(places))
                }
                Some(ExprNode::Call { name, arguments }) => {
                    let Some(declaration) = self.declarations.named(name) else {
                        return Ok(None);
                    };
                    if declaration.result != ClockSlot::Clock {
                        return Ok(None);
                    }
                    budget.unfold(1, self.located.span(id))?;
                    let environment =
                        self.site_arguments_old(declaration, arguments, id, budget)?;
                    let body = Body::of(declaration);
                    let frame = Frame {
                        body: &body,
                        environment: &environment,
                        site: id,
                        unfoldings: 1,
                    };
                    let mut stack = vec![declaration.function.name.clone()];
                    self.places_old(&frame, body.expression().root_id(), &mut stack, budget)
                        .map(Some)
                }
                _ => Ok(None),
            }
        }

        pub(super) fn predicate_old(
            &self,
            id: ExprId,
            budget: &mut PartBudget,
        ) -> Result<Option<(Dnf, Dnf)>, CheckCause> {
            let Some(ExprNode::Call { name, arguments }) = self.located.node(id) else {
                return Ok(None);
            };
            let Some(declaration) = self.declarations.named(name) else {
                return Ok(None);
            };
            if declaration.result == ClockSlot::Clock {
                // A place expression: the comparison that reads it expands it.
                return Ok(None);
            }
            budget.unfold(1, self.located.span(id))?;
            let environment = self.site_arguments_old(declaration, arguments, id, budget)?;
            let body = Body::of(declaration);
            let frame = Frame {
                body: &body,
                environment: &environment,
                site: id,
                unfoldings: 1,
            };
            let mut stack = vec![declaration.function.name.clone()];
            self.boolean_old(&frame, body.expression().root_id(), &mut stack, budget)
                .map(Some)
        }

        fn site_arguments_old(
            &self,
            declaration: &ClockReadingDeclaration,
            arguments: &[ExprId],
            call: ExprId,
            budget: &mut PartBudget,
        ) -> Result<BTreeMap<String, Argument>, CheckCause> {
            let mut bound = BTreeMap::new();
            for ((name, type_form), (slot, argument)) in declaration.function.parameters.iter().zip(
                declaration
                    .parameters
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied()),
            ) {
                let span = self.located.span(argument);
                let read = match slot {
                    ClockSlot::Clock => match self.site_places_old(argument, budget)? {
                        Some(places) => Argument::Places(places),
                        // A clock of another object, read through a binder, is a
                        // clock read outside a constraint, at the call.
                        None if self.located.reads_clock(argument) => {
                            return Err(timed(self.located.outside(call)));
                        }
                        None => {
                            return Err(timed(TemporalCause::NotAPlaceExpression { span }));
                        }
                    },
                    ClockSlot::Bearing if matches!(type_form.head, TypeFormHead::Collection(_)) => {
                        Argument::Path(self.site_collection(argument)?)
                    }
                    ClockSlot::Bearing => {
                        Argument::Path(self.site_record(declaration, type_form, argument)?)
                    }
                    ClockSlot::Data => {
                        if self.located.reads_clock(argument) {
                            return Err(timed(self.located.outside(argument)));
                        }
                        if let Some(path) = self.site_object(declaration, type_form, argument) {
                            // `self`, or an object `self` refers to.
                            Argument::Path(path)
                        } else {
                            Argument::Value {
                                term: DataLiteral::Site(argument),
                                constant: Box::new(retained_constant(
                                    self.located.constant(argument, self.clocks),
                                )),
                                known: self.site_known(argument, budget)?,
                            }
                        }
                    }
                };
                bound.insert(name.clone(), read);
            }
            Ok(bound)
        }

        fn body_arguments_old(
            &self,
            frame: &Frame<'_, 'e>,
            called: &ClockReadingDeclaration,
            arguments: &[ExprId],
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<BTreeMap<String, Argument>, CheckCause> {
            let body = frame.body;
            let mut bound = BTreeMap::new();
            for ((name, type_form), (slot, argument)) in called.function.parameters.iter().zip(
                called
                    .parameters
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied()),
            ) {
                let read = match slot {
                    ClockSlot::Clock => {
                        Argument::Places(self.places_old(frame, argument, stack, budget)?)
                    }
                    ClockSlot::Bearing => {
                        if let Some(passed) = body
                            .parameter(self.declarations, argument)
                            .and_then(|parameter| frame.environment.get(parameter.name))
                        {
                            passed.copy(exact()).expect("within the fixture limits")
                        } else {
                            let (root, steps) = body.path(argument).ok_or_else(|| {
                                timed(TemporalCause::NotAPlaceExpression {
                                    span: body.span(argument),
                                })
                            })?;
                            let mut path = self.prefix(frame, root)?;
                            path.extend(steps);
                            let expected = self.declarations.record_type(called, type_form);
                            if expected.as_ref().map(|(_, key)| key)
                                != self.clocks.model.record_at(self.context.clone(), &path)
                            {
                                return Err(timed(TemporalCause::NotAPlaceExpression {
                                    span: body.span(argument),
                                }));
                            }
                            Argument::Path(path)
                        }
                    }
                    ClockSlot::Data => {
                        if let Some(passed) = body
                            .parameter(self.declarations, argument)
                            .and_then(|parameter| frame.environment.get(parameter.name))
                        {
                            passed.copy(exact()).expect("within the fixture limits")
                        } else if matches!(body.node(argument), Some(ExprNode::SelfRef))
                            && self.declarations.object_type(called, type_form).is_some()
                        {
                            Argument::Path(Vec::new())
                        } else {
                            let constant = match body.node(argument) {
                                Some(ExprNode::Quantity(quantity)) => {
                                    self.clocks.quantity(quantity)
                                }
                                Some(ExprNode::Negate(operand))
                                    if matches!(
                                        body.node(*operand),
                                        Some(ExprNode::Quantity(_))
                                    ) =>
                                {
                                    Err(TemporalCause::NegativeClockConstant {
                                        span: body.span(argument),
                                    })
                                }
                                _ => Err(TemporalCause::ClockBoundNotConstant {
                                    span: body.span(argument),
                                }),
                            };
                            let known = self.known(frame, argument, budget)?;
                            let term = match &known {
                                Some(known @ (Known::Integer(_) | Known::Boolean(_))) => {
                                    self.literal(frame, known)?
                                }
                                _ => self.formed(frame, argument)?,
                            };
                            Argument::Value {
                                term,
                                constant: Box::new(retained_constant(constant)),
                                known,
                            }
                        }
                    }
                };
                bound.insert(name.clone(), read);
            }
            Ok(bound)
        }

        fn enter_old(
            &self,
            frame: &Frame<'_, 'e>,
            called: &'e ClockReadingDeclaration,
            arguments: &[ExprId],
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<Entered<'e>, CheckCause> {
            let name = &called.function.name;
            let recursive = stack.contains(name);
            budget.unfold(
                frame.unfoldings.saturating_add(1),
                self.located.span(frame.site),
            )?;
            let environment = self.body_arguments_old(frame, called, arguments, stack, budget)?;
            if recursive && !environment.values().all(Argument::is_constant) {
                return Err(self.unfolding_refusal(name, frame.site));
            }
            if !recursive {
                stack.push(name.clone());
            }
            Ok(Entered {
                body: Body::of(called),
                environment,
                site: frame.site,
                unfoldings: frame.unfoldings.saturating_add(1),
            })
        }

        fn places_old(
            &self,
            frame: &Frame<'_, 'e>,
            id: ExprId,
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<Places, CheckCause> {
            let depth = stack.len();
            let read = self.read_places_old(OldCurrent::Outer(*frame), id, stack, budget);
            stack.truncate(depth);
            read
        }

        fn read_places_old(
            &self,
            start: OldCurrent<'_, 'e>,
            mut id: ExprId,
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<Places, CheckCause> {
            let mut current = start;
            loop {
                match self.places_step_old(&current.frame(), id, stack, budget)? {
                    OldPlacesStep::Done(places) => return Ok(places),
                    OldPlacesStep::Read { id: next, into } => {
                        id = next;
                        if let Some(into) = into {
                            current = OldCurrent::Inner(Rc::new(into));
                        }
                    }
                }
            }
        }

        fn places_step_old(
            &self,
            frame: &Frame<'_, 'e>,
            id: ExprId,
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<OldPlacesStep<'e>, CheckCause> {
            let body = frame.body;
            let not_a_place = || {
                timed(TemporalCause::NotAPlaceExpression {
                    span: body.span(id),
                })
            };
            match body.node(id) {
                Some(ExprNode::Name(_)) => match body
                    .parameter(self.declarations, id)
                    .and_then(|parameter| frame.environment.get(parameter.name))
                {
                    Some(Argument::Places(places)) => Ok(OldPlacesStep::Done(places.clone())),
                    _ => Err(not_a_place()),
                },
                Some(ExprNode::Field { .. }) => {
                    let (root, steps) = body.path(id).ok_or_else(not_a_place)?;
                    let mut path = self.prefix(frame, root)?;
                    path.extend(steps);
                    // A clock of another object: the leading reference fields
                    // select the object holding it (FR-230-AC-10's `peer`).
                    let (walked, holder) = self
                        .clocks
                        .model
                        .through_references(self.context.clone(), &path);
                    let (via, rest) = path.split_at(walked);
                    let clock = self
                        .clocks
                        .fields
                        .iter()
                        .position(|clock| {
                            clock.path == rest
                                && self
                                    .clocks
                                    .model
                                    .conforms(holder.clone(), clock.owner.clone())
                        })
                        .map(ClockId::from_index)
                        .ok_or_else(not_a_place)?;
                    Ok(OldPlacesStep::Done(vec![(
                        Vec::new(),
                        Place {
                            parameter: None,
                            via: via.to_vec(),
                            clock,
                        },
                    )]))
                }
                Some(ExprNode::If {
                    condition,
                    then,
                    otherwise,
                }) => {
                    // A condition over constants keeps the branch it selects.
                    match self.known(frame, *condition, budget)? {
                        Some(Known::Boolean(true)) => {
                            return Ok(OldPlacesStep::Read {
                                id: *then,
                                into: None,
                            });
                        }
                        Some(Known::Boolean(false)) => {
                            return Ok(OldPlacesStep::Read {
                                id: *otherwise,
                                into: None,
                            });
                        }
                        _ => {}
                    }
                    // A recursive unfolding has no finite set of places for a
                    // condition that is not a constant.
                    let name = &body.declaration.function.name;
                    if self.declarations.cycle(name).is_some() {
                        return Err(self.unfolding_refusal(name, frame.site));
                    }
                    // The condition is data: a clock read there selects no place.
                    let (selected, rejected) =
                        self.boolean_old(frame, *condition, stack, budget)?;
                    if selected
                        .iter()
                        .chain(&rejected)
                        .any(|(_, clocks)| !clocks.is_empty())
                    {
                        return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                            span: body.span(*condition),
                        }));
                    }
                    let then = self.places_old(frame, *then, stack, budget)?;
                    let otherwise = self.places_old(frame, *otherwise, stack, budget)?;
                    let mut places = Vec::new();
                    for (condition, branch) in [(selected, then), (rejected, otherwise)] {
                        for (literals, _) in condition {
                            for (selecting, place) in &branch {
                                places.push((
                                    literals.iter().chain(selecting).cloned().collect(),
                                    place.clone(),
                                ));
                            }
                        }
                    }
                    budget.charge(places.len())?;
                    Ok(OldPlacesStep::Done(places))
                }
                Some(ExprNode::Call { name, arguments }) => {
                    let called = self
                        .declarations
                        .named(name)
                        .filter(|called| called.result == ClockSlot::Clock)
                        .ok_or_else(not_a_place)?;
                    let entered = self.enter_old(frame, called, arguments, stack, budget)?;
                    Ok(OldPlacesStep::Read {
                        id: entered.body.expression().root_id(),
                        into: Some(entered),
                    })
                }
                _ => Err(not_a_place()),
            }
        }

        fn boolean_old(
            &self,
            frame: &Frame<'_, 'e>,
            id: ExprId,
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<(Dnf, Dnf), CheckCause> {
            let depth = stack.len();
            let read = self.read_boolean_old(OldCurrent::Outer(*frame), id, stack, budget);
            stack.truncate(depth);
            read
        }

        fn read_boolean_old(
            &self,
            start: OldCurrent<'_, 'e>,
            mut id: ExprId,
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<(Dnf, Dnf), CheckCause> {
            let mut current = start;
            let mut pending: Vec<OldPending<'_, 'e>> = Vec::new();
            loop {
                let mut read = match self.boolean_step_old(&current.frame(), id, stack, budget)? {
                    OldStep::Done(read) => read,
                    OldStep::Negate(operand) => {
                        pending.push(OldPending::Swap);
                        id = operand;
                        continue;
                    }
                    OldStep::Split {
                        operator,
                        left,
                        right,
                    } => {
                        // Each operand left unread is held, so the node limit
                        // bounds how many.
                        budget.charge(1)?;
                        pending.push(OldPending::Right {
                            operator,
                            right,
                            current: current.clone(),
                            depth: stack.len(),
                        });
                        id = left;
                        continue;
                    }
                    OldStep::Read { id: next, into } => {
                        id = next;
                        if let Some(into) = into {
                            current = OldCurrent::Inner(Rc::new(into));
                        }
                        continue;
                    }
                };
                loop {
                    match pending.pop() {
                        None => return Ok(read),
                        Some(OldPending::Swap) => read = (read.1, read.0),
                        Some(OldPending::Right {
                            operator,
                            right,
                            current: resumed,
                            depth,
                        }) => {
                            stack.truncate(depth);
                            pending.push(OldPending::Join {
                                operator,
                                left: read,
                            });
                            current = resumed;
                            id = right;
                            break;
                        }
                        Some(OldPending::Join {
                            operator,
                            left: (lp, ln),
                        }) => {
                            let (rp, rn) = read;
                            read = match operator {
                                BinaryOperator::And => (budget.product(&lp, &rp)?, joined(ln, rn)),
                                BinaryOperator::Or => (joined(lp, rp), budget.product(&ln, &rn)?),
                                _ => (joined(ln, rp), budget.product(&lp, &rn)?),
                            };
                        }
                    }
                }
            }
        }

        fn boolean_step_old(
            &self,
            frame: &Frame<'_, 'e>,
            id: ExprId,
            stack: &mut Stack,
            budget: &mut PartBudget,
        ) -> Result<OldStep<'e>, CheckCause> {
            let body = frame.body;
            let name = &body.declaration.function.name;
            let truth = || vec![(Vec::new(), Vec::new())];
            let done = |read| Ok(OldStep::Done(read));
            match body.node(id) {
                Some(ExprNode::Boolean(true)) => done((truth(), Vec::new())),
                Some(ExprNode::Boolean(false)) => done((Vec::new(), truth())),
                Some(ExprNode::Not(operand)) => Ok(OldStep::Negate(*operand)),
                // An `if` that reads a clock keeps the branch its condition
                // selects; a condition that is not a constant has no finite set
                // of atomic constraints.
                Some(ExprNode::If {
                    condition,
                    then,
                    otherwise,
                }) if body.first_clock_read(id, self.declarations).is_some() => {
                    let selected = match self.known(frame, *condition, budget)? {
                        Some(Known::Boolean(true)) => *then,
                        Some(Known::Boolean(false)) => *otherwise,
                        _ => return Err(self.unfolding_refusal(name, frame.site)),
                    };
                    Ok(OldStep::Read {
                        id: selected,
                        into: None,
                    })
                }
                // A `case` that reads a clock keeps the arm its scrutinee
                // selects, its binders bound to the payload.
                Some(ExprNode::Case(case))
                    if body.first_clock_read(id, self.declarations).is_some() =>
                {
                    let Some(mut scrutinee) = self.known(frame, case.scrutinee, budget)? else {
                        return Err(self.unfolding_refusal(name, frame.site));
                    };
                    let Known::Union { member, payload } = &mut scrutinee else {
                        return Err(self.unfolding_refusal(name, frame.site));
                    };
                    let (member, payload) = (member.clone(), std::mem::take(payload));
                    let Some(arm) = case.arms.iter().find(|arm| {
                        arm.member.segments.last() == Some(&member)
                            && arm.binders.len() == payload.len()
                    }) else {
                        return Err(self.unfolding_refusal(name, frame.site));
                    };
                    let mut environment = frame
                        .environment
                        .iter()
                        .map(|(name, argument)| {
                            (
                                name.clone(),
                                argument.copy(exact()).expect("within the fixture limits"),
                            )
                        })
                        .collect::<BTreeMap<_, _>>();
                    for (binder, value) in arm.binders.iter().zip(payload) {
                        environment.insert(
                            binder.name.clone(),
                            Argument::Value {
                                term: self.literal(frame, &value)?,
                                constant: Box::new(Err(ConstantFailure::NotConstant(
                                    body.span(arm.body),
                                ))),
                                known: Some(value),
                            },
                        );
                    }
                    Ok(OldStep::Read {
                        id: arm.body,
                        into: Some(Entered {
                            body: Body::of(body.declaration),
                            environment,
                            site: frame.site,
                            unfoldings: frame.unfoldings,
                        }),
                    })
                }
                Some(ExprNode::Binary {
                    operator:
                        operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies),
                    left,
                    right,
                }) if body.first_clock_read(id, self.declarations).is_some() => {
                    Ok(OldStep::Split {
                        operator: *operator,
                        left: *left,
                        right: *right,
                    })
                }
                Some(ExprNode::Binary {
                    operator,
                    left,
                    right,
                }) if body.is_place(*left, self.declarations)
                    || body.is_place(*right, self.declarations) =>
                {
                    let Some(op) = crate::check::timed_model::clock_op_of(*operator) else {
                        return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                            span: body.span(id),
                        }));
                    };
                    let (place, bound, op) = if body.is_place(*left, self.declarations) {
                        (*left, *right, op)
                    } else {
                        (
                            *right,
                            *left,
                            crate::check::timed_model::clock_op_mirrored(op),
                        )
                    };
                    let places = self.places_old(frame, place, stack, budget)?;
                    let bound = self.bound(frame, bound)?;
                    done(
                        constraints(places, op, &bound, self.located.span(frame.site), exact())
                            .expect("within the fixture limits"),
                    )
                }
                Some(ExprNode::Call { name, arguments })
                    if self
                        .declarations
                        .named(name)
                        .is_some_and(|called| called.result != ClockSlot::Clock) =>
                {
                    let Some(called) = self.declarations.named(name) else {
                        return Err(timed(self.located.outside(frame.site)));
                    };
                    let entered = self.enter_old(frame, called, arguments, stack, budget)?;
                    Ok(OldStep::Read {
                        id: entered.body.expression().root_id(),
                        into: Some(entered),
                    })
                }
                // A quantifier over a clock collection (FR-230 "Quantified
                // reads"): read at the call site, its source the receiver's
                // collection its argument names.
                Some(ExprNode::Query {
                    query: BinderQuery::Forall | BinderQuery::Exists,
                    ..
                }) => match self.quantified(frame, id, budget)? {
                    Some(read) => done(read),
                    None => {
                        let literal = self.formed(frame, id)?;
                        done((
                            vec![(vec![(literal.clone(), true)], Vec::new())],
                            vec![(vec![(literal, false)], Vec::new())],
                        ))
                    }
                },
                // A data predicate: read at the call site.
                _ => {
                    let literal = self.formed(frame, id)?;
                    done((
                        vec![(vec![(literal.clone(), true)], Vec::new())],
                        vec![(vec![(literal, false)], Vec::new())],
                    ))
                }
            }
        }
    }
}

/// A clock argument of a call at the call site.
#[derive(Clone)]
enum ClockArgument {
    /// `self.x`, a clock the located tree reads.
    Place,
    /// A node that is no place.
    Nothing,
    /// A name no declaration has.
    Unknown,
    Pick(Box<ClockArgument>),
    Twice(Box<ClockArgument>),
    Bad(Box<ClockArgument>),
    Choose(Box<ClockArgument>, Box<ClockArgument>, DataArgument),
}

/// A data argument of a call at the call site.
#[derive(Clone)]
enum DataArgument {
    True,
    False,
    Integer,
    /// `self.x`, which a data argument may not read.
    Clock,
}

/// A call site: a place expression or a predicate call.
#[derive(Clone)]
enum Site {
    Places(ClockArgument),
    Gate(ClockArgument, DataArgument),
    Pass(ClockArgument, DataArgument),
    Stable(DataArgument),
    Idle(DataArgument),
    /// A predicate over a clock and a data argument.
    Predicate(&'static str, ClockArgument, DataArgument),
    /// A predicate over a clock argument only.
    OfClock(&'static str, ClockArgument),
    /// The recursive place `spin`.
    Spin(ClockArgument, DataArgument),
    /// `bears`, over a Bearing argument: `self`, or the clock `self.x`.
    Bears(bool, DataArgument),
}

fn push_data(argument: &DataArgument, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
    match argument {
        DataArgument::True => tree.push(ExprNode::Boolean(true)),
        DataArgument::False => tree.push(ExprNode::Boolean(false)),
        DataArgument::Integer => tree.push(ExprNode::Integer(IntegerLiteral::from(5_u64))),
        DataArgument::Clock => {
            let read = tree.self_field("x");
            reads.push(read);
            read
        }
    }
}

fn push_clock(argument: &ClockArgument, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
    match argument {
        ClockArgument::Place => {
            let read = tree.self_field("x");
            reads.push(read);
            read
        }
        ClockArgument::Nothing => tree.push(ExprNode::Integer(IntegerLiteral::from(3_u64))),
        ClockArgument::Unknown => tree.name("nope"),
        ClockArgument::Pick(inner) => {
            let inner = push_clock(inner, tree, reads);
            tree.call("pick", vec![inner])
        }
        ClockArgument::Twice(inner) => {
            let inner = push_clock(inner, tree, reads);
            tree.call("twice", vec![inner])
        }
        ClockArgument::Bad(inner) => {
            let inner = push_clock(inner, tree, reads);
            tree.call("bad", vec![inner])
        }
        ClockArgument::Choose(first, second, selector) => {
            let first = push_clock(first, tree, reads);
            let second = push_clock(second, tree, reads);
            let selector = push_data(selector, tree, reads);
            tree.call("choose", vec![first, second, selector])
        }
    }
}

fn push_site(site: &Site, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
    match site {
        Site::Places(argument) => push_clock(argument, tree, reads),
        Site::Gate(clock, data) | Site::Pass(clock, data) => {
            let clock_node = push_clock(clock, tree, reads);
            let data_node = push_data(data, tree, reads);
            let name = if matches!(site, Site::Gate(..)) {
                "gate"
            } else {
                "pass"
            };
            tree.call(name, vec![clock_node, data_node])
        }
        Site::Predicate(_, clock, data) | Site::Spin(clock, data) => {
            let clock_node = push_clock(clock, tree, reads);
            let data_node = push_data(data, tree, reads);
            let name = if let Site::Predicate(name, ..) = site {
                *name
            } else {
                "spin"
            };
            tree.call(name, vec![clock_node, data_node])
        }
        Site::OfClock(name, clock) => {
            let clock_node = push_clock(clock, tree, reads);
            tree.call(name, vec![clock_node])
        }
        Site::Bears(own, data) => {
            let bearing = if *own {
                tree.name("self")
            } else {
                let read = tree.self_field("x");
                reads.push(read);
                read
            };
            let data_node = push_data(data, tree, reads);
            tree.call("bears", vec![bearing, data_node])
        }
        Site::Stable(data) | Site::Idle(data) => {
            let data_node = push_data(data, tree, reads);
            let name = if matches!(site, Site::Stable(_)) {
                "stable"
            } else {
                "idle"
            };
            tree.call(name, vec![data_node])
        }
    }
}

/// Run `body` over the call site `site`, in a located tree reading the
/// clock `self.x`, with the declarations `declared`, under a roomy context or
/// one whose cancellation was already requested.
fn over_site<R>(
    fixture: &Fixture,
    declared: &[ClockReadingDeclaration],
    build: impl FnOnce(&mut Tree, &mut Vec<ExprId>) -> ExprId,
    cancelled: bool,
    body: impl FnOnce(&Expansion<'_, '_, '_>, ExprId, &mut PartBudget<'_>) -> R,
) -> R {
    let mut tree = Tree::new();
    let mut reads = Vec::new();
    build(&mut tree, &mut reads);
    let form = tree.form();
    let root = form.expression.root_id();
    let mut located = located(&form);
    located.clock = vec![None; form.expression.len()];
    located.first = vec![None; form.expression.len()];
    for read in &reads {
        located.clock[read.index()] = Some(ClockId::from_index(0));
        located.first[read.index()] = Some(point(read.index()));
    }
    let x = fixture.place("x", vec![ClockPlaceStep::Field("x".to_owned())]);
    fixture.with_clocks(declared, vec![x], |clocks| {
        let expansion = Expansion {
            located: &located,
            clocks,
            declarations: clocks.declarations,
            context: fixture.context.clone(),
        };
        let exec = if cancelled {
            cancelled_exec()
        } else {
            crate::check::stage_exec::StageExec::roomy()
        };
        let locate = |_: Span| None;
        let mut budget = PartBudget {
            limit: u64::MAX,
            used: 0,
            exact: Exact::new(exec.bounds(), exec.storage()),
            locate: &locate,
        };
        body(&expansion, root, &mut budget)
    })
}

fn is_predicate(site: &Site) -> bool {
    !matches!(site, Site::Places(_) | Site::Spin(..))
}

/// FR-356-AC-11: the stack-safe reading of a call returns what the
/// recursive reading does, the parts spent and the refusal it stops at
/// included, over call sites whose arguments are calls, places, data
/// and refusals, under a roomy context and under one already cancelled.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_reading_arguments_matches_recursive() {
    use ClockArgument as C;
    let place = || Box::new(C::Place);
    let clocks = vec![
        C::Place,
        C::Nothing,
        C::Unknown,
        C::Pick(place()),
        C::Twice(place()),
        C::Pick(Box::new(C::Pick(place()))),
        C::Bad(place()),
        C::Twice(Box::new(C::Bad(place()))),
        C::Choose(place(), Box::new(C::Pick(place())), DataArgument::True),
        C::Choose(place(), Box::new(C::Pick(place())), DataArgument::False),
        C::Choose(place(), place(), DataArgument::Integer),
        C::Choose(
            Box::new(C::Bad(place())),
            Box::new(C::Unknown),
            DataArgument::Integer,
        ),
    ];
    let data = [
        DataArgument::True,
        DataArgument::False,
        DataArgument::Integer,
        DataArgument::Clock,
    ];
    let mut sites: Vec<Site> = clocks.iter().cloned().map(Site::Places).collect();
    for clock in &clocks {
        for argument in &data {
            sites.push(Site::Gate(clock.clone(), argument.clone()));
            sites.push(Site::Pass(clock.clone(), argument.clone()));
        }
    }
    let place_clocks = [C::Place, C::Nothing, C::Pick(place()), C::Bad(place())];
    for clock in &place_clocks {
        for name in ["below", "gated", "ping", "pong", "grow", "cased"] {
            for argument in &data {
                sites.push(Site::Predicate(name, clock.clone(), argument.clone()));
            }
        }
        for name in ["within", "owing", "odd"] {
            sites.push(Site::OfClock(name, clock.clone()));
        }
        for argument in &data {
            sites.push(Site::Spin(clock.clone(), argument.clone()));
        }
    }
    for own in [true, false] {
        for argument in &data {
            sites.push(Site::Bears(own, argument.clone()));
        }
    }
    for argument in &data {
        sites.push(Site::Stable(argument.clone()));
        sites.push(Site::Idle(argument.clone()));
    }
    let fixture = Fixture::new();
    let declared = library();
    // The refusals the new declarations are there to reach.
    const KINDS: [&str; 4] = [
        "ClockReadingCycle",
        "ClockBoundNotConstant",
        "ClockReadOutsideConstraint",
        "NegativeClockConstant",
    ];
    let mut seen = std::collections::BTreeSet::new();
    let (mut accepted, mut refused, mut exhausted) = (0, 0, 0);
    for site in &sites {
        // A recursive declaration read to completion would unfold forever on
        // both sides: it is read under an already-cancelled context only.
        let recursive = matches!(
            site,
            Site::Spin(..) | Site::Predicate("ping" | "pong" | "grow", ..)
        );
        let modes: &[bool] = if recursive { &[true] } else { &[false, true] };
        for cancelled in modes.iter().copied() {
            let old = over_site(
                &fixture,
                &declared,
                |t, r| push_site(site, t, r),
                cancelled,
                |expansion, root, budget| {
                    let read = if is_predicate(site) {
                        format!("{:?}", expansion.predicate_old(root, budget))
                    } else {
                        format!("{:?}", expansion.site_places_old(root, budget))
                    };
                    format!("{read} {}", budget.used)
                },
            );
            let new = over_site(
                &fixture,
                &declared,
                |t, r| push_site(site, t, r),
                cancelled,
                |expansion, root, budget| {
                    let read = if is_predicate(site) {
                        format!("{:?}", expansion.predicate(root, budget))
                    } else {
                        format!("{:?}", expansion.site_places(root, budget))
                    };
                    format!("{read} {}", budget.used)
                },
            );
            assert_eq!(old, new);
            for kind in KINDS {
                if old.contains(kind) {
                    seen.insert(kind);
                }
            }
            if old.starts_with("Ok(Some") {
                accepted += 1;
            } else if old.contains("Cancelled") {
                exhausted += 1;
            } else {
                refused += 1;
            }
        }
    }
    assert!(
        accepted > 50 && refused > 50 && exhausted > 50,
        "{accepted} {refused} {exhausted}"
    );
    assert!(seen.len() >= 3, "{seen:?}");
}

/// FR-356-AC-11: reading a call site whose arguments nest 100,000 calls
/// deep, a predicate site over such an argument, a declaration whose
/// body nests 100,000 calls and one whose body nests 2,000 `if`s on a
/// condition that is no constant, runs on a 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_reading_arguments_deep() {
    on_small_stack(|| {
        let fixture = Fixture::new();
        let mut declared = library();
        // `nest(c) = pick(pick(... c ...))`, 100,000 calls deep.
        let mut tree = Tree::new();
        let mut at = tree.name("c");
        for _ in 0..DEEP {
            at = tree.call("pick", vec![at]);
        }
        declared.push(declaration(
            "nest",
            &[("c", ClockSlot::Clock)],
            ClockSlot::Clock,
            tree.expression(),
        ));
        // `deepif(c, k) = if k then (if k then ... else c) else c`.
        //
        // The depth is 2,000, not 100,000, for its cost: a condition
        // that is no constant reads both branches, so each level
        // clones the places of the levels below it, and a body of N
        // levels clones O(N^2) places (about 2,000 * 2,000 / 2 =
        // 2 million for N = 2,000; 100,000 levels would be 5 billion).
        // The 100,000-level depth is covered by the `nest` and `pick`
        // cases below, which clone no places per level.
        let mut tree = Tree::new();
        let mut at = tree.name("c");
        for _ in 0..2_000 {
            let (condition, other) = (tree.name("k"), tree.name("c"));
            at = tree.push(ExprNode::If {
                condition,
                then: at,
                otherwise: other,
            });
        }
        declared.push(declaration(
            "deepif",
            &[("c", ClockSlot::Clock), ("k", ClockSlot::Data)],
            ClockSlot::Clock,
            tree.expression(),
        ));
        let places = |build: &dyn Fn(&mut Tree, &mut Vec<ExprId>) -> ExprId| {
            over_site(
                &fixture,
                &declared,
                build,
                false,
                |expansion, root, budget| {
                    expansion
                        .site_places(root, budget)
                        .map(|read| read.map(|places| places.len()))
                },
            )
        };

        // `pick(pick(... self.x ...))` at the site, 100,000 calls deep.
        let nested = places(&|tree, reads| {
            let mut at = tree.self_field("x");
            reads.push(at);
            for _ in 0..DEEP {
                at = tree.call("pick", vec![at]);
            }
            at
        });
        assert!(matches!(nested, Ok(Some(1))));
        // `nest(self.x)`: the body nests the calls.
        let body = places(&|tree, reads| {
            let x = tree.self_field("x");
            reads.push(x);
            tree.call("nest", vec![x])
        });
        assert!(matches!(body, Ok(Some(1))));
        // `deepif(self.x, 5)`: a condition that is no constant.
        let conditions = places(&|tree, reads| {
            let x = tree.self_field("x");
            reads.push(x);
            let five = tree.push(ExprNode::Integer(IntegerLiteral::from(5_u64)));
            tree.call("deepif", vec![x, five])
        });
        assert!(matches!(conditions, Ok(Some(_))), "{conditions:?}");
        // `gate(pick(... self.x ...), true)`.
        let gated = over_site(
            &fixture,
            &declared,
            |tree, reads| {
                let mut at = tree.self_field("x");
                reads.push(at);
                for _ in 0..DEEP {
                    at = tree.call("pick", vec![at]);
                }
                let yes = tree.push(ExprNode::Boolean(true));
                tree.call("gate", vec![at, yes])
            },
            false,
            |expansion, root, budget| expansion.predicate(root, budget).map(|read| read.is_some()),
        );
        assert!(matches!(gated, Ok(true)));
    });
}
