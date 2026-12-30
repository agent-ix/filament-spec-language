// SPDX-License-Identifier: AGPL-3.0-or-later

use std::fmt::Write;

use fsl_eval::simulation::model::native_ir::{
    NativeClause, NativeExpression, NativeLiteral, NativeObservation, NativeValueDomain,
};

pub(super) const VALUE_BITS: u8 = 4;
pub(super) const MAX_VALUE: u8 = (1 << VALUE_BITS) - 1;

#[derive(Clone, Copy)]
enum Literal {
    Boolean(bool),
    Integer(u8),
}

impl Literal {
    fn smt(self) -> String {
        match self {
            Self::Boolean(value) => value.to_string(),
            Self::Integer(value) => bv(value, VALUE_BITS),
        }
    }

    fn boolean(self) -> Option<bool> {
        match self {
            Self::Boolean(value) => Some(value),
            Self::Integer(_) => None,
        }
    }
}

#[derive(Clone, Copy)]
enum Binary {
    And,
    Or,
    Implies,
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl Binary {
    fn smt(self) -> &'static str {
        match self {
            Self::And => "and",
            Self::Or => "or",
            Self::Implies => "=>",
            Self::Equal => "=",
            Self::NotEqual => "distinct",
            Self::Less => "bvult",
            Self::LessEqual => "bvule",
            Self::Greater => "bvugt",
            Self::GreaterEqual => "bvuge",
        }
    }

    fn partial(self, left: Option<Literal>, right: Option<Literal>) -> Option<Literal> {
        use Literal::{Boolean, Integer};
        let result = match (self, left, right) {
            (Self::And, Some(Boolean(false)), _) | (Self::And, _, Some(Boolean(false))) => false,
            (Self::Or, Some(Boolean(true)), _) | (Self::Or, _, Some(Boolean(true))) => true,
            (Self::Implies, Some(Boolean(false)), _) | (Self::Implies, _, Some(Boolean(true))) => {
                true
            }
            (Self::And, Some(Boolean(left)), Some(Boolean(right))) => left && right,
            (Self::Or, Some(Boolean(left)), Some(Boolean(right))) => left || right,
            (Self::Implies, Some(Boolean(left)), Some(Boolean(right))) => !left || right,
            (Self::Equal, Some(Boolean(left)), Some(Boolean(right))) => left == right,
            (Self::NotEqual, Some(Boolean(left)), Some(Boolean(right))) => left != right,
            (Self::Equal, Some(Integer(left)), Some(Integer(right))) => left == right,
            (Self::NotEqual, Some(Integer(left)), Some(Integer(right))) => left != right,
            (Self::Less, Some(Integer(left)), Some(Integer(right))) => left < right,
            (Self::LessEqual, Some(Integer(left)), Some(Integer(right))) => left <= right,
            (Self::Greater, Some(Integer(left)), Some(Integer(right))) => left > right,
            (Self::GreaterEqual, Some(Integer(left)), Some(Integer(right))) => left >= right,
            _ => return None,
        };
        Some(Boolean(result))
    }
}

#[derive(Clone, Copy)]
enum Term {
    Literal(Literal),
    Field { field: usize, pre: bool },
    Not(usize),
    Binary(Binary, usize, usize),
}

impl Term {
    fn smt(self, pre: usize, post: usize) -> String {
        match self {
            Self::Literal(value) => value.smt(),
            Self::Field { field, pre: before } => state(if before { pre } else { post }, field),
            Self::Not(value) => format!("(not l{value})"),
            Self::Binary(op, left, right) => format!("({} l{left} l{right})", op.smt()),
        }
    }
}

/// The total Boolean fragment of the checked native scalar arena. Force-pre
/// and ordinary observations can share all subexpressions with equal meaning.
pub(super) struct Formula {
    nodes: Vec<Term>,
    root: usize,
}

impl Formula {
    pub(super) fn lower(clause: &NativeClause, fields: &[u32]) -> Option<Self> {
        let mut nodes = Vec::new();
        let mut lowered = Vec::<[Option<usize>; 2]>::new();
        for checked in &clause.nodes {
            let mut ids = [None; 2];
            for (phase, result) in ids.iter_mut().enumerate() {
                let child = |index: usize| lowered.get(index)?.get(phase).copied().flatten();
                let binary = |op, left, right| Some(Term::Binary(op, child(left)?, child(right)?));
                let term = match &checked.expression {
                    NativeExpression::Literal(NativeLiteral::Boolean(value)) => {
                        Some(Term::Literal(Literal::Boolean(*value)))
                    }
                    NativeExpression::Literal(NativeLiteral::Integer(offset)) => {
                        let (lower, _) = integer_domain(&checked.domain)?;
                        let value = u64::from(lower).checked_add(*offset)?;
                        if value > u64::from(MAX_VALUE) {
                            return None;
                        }
                        Some(Term::Literal(Literal::Integer(u8::try_from(value).ok()?)))
                    }
                    NativeExpression::Field {
                        object: Some(object),
                        field,
                        observation,
                    } if matches!(
                        clause.nodes.get(*object)?.expression,
                        NativeExpression::Local(0)
                    ) =>
                    {
                        Some(Term::Field {
                            field: fields.iter().position(|candidate| candidate == field)?,
                            pre: phase == 1 || matches!(observation, NativeObservation::Pre),
                        })
                    }
                    NativeExpression::Local(0) => None,
                    NativeExpression::IntegerIdentity(value) => {
                        *result = Some(child(*value)?);
                        continue;
                    }
                    NativeExpression::Pre(value) => {
                        *result = Some(lowered.get(*value)?[1]?);
                        continue;
                    }
                    NativeExpression::Coerce {
                        value,
                        lower,
                        upper,
                    } => {
                        let (from_low, from_high) =
                            integer_domain(&clause.nodes.get(*value)?.domain)?;
                        if lower.parse::<u8>().ok()? > from_low
                            || upper.parse::<u8>().ok()? < from_high
                        {
                            return None;
                        }
                        *result = Some(child(*value)?);
                        continue;
                    }
                    NativeExpression::Not(value) => Some(Term::Not(child(*value)?)),
                    NativeExpression::And(left, right) => binary(Binary::And, *left, *right),
                    NativeExpression::Or(left, right) => binary(Binary::Or, *left, *right),
                    NativeExpression::Implies(left, right) => {
                        binary(Binary::Implies, *left, *right)
                    }
                    NativeExpression::Equal(left, right) => binary(Binary::Equal, *left, *right),
                    NativeExpression::NotEqual(left, right) => {
                        binary(Binary::NotEqual, *left, *right)
                    }
                    NativeExpression::Less(left, right) => binary(Binary::Less, *left, *right),
                    NativeExpression::LessEqual(left, right) => {
                        binary(Binary::LessEqual, *left, *right)
                    }
                    NativeExpression::Greater(left, right) => {
                        binary(Binary::Greater, *left, *right)
                    }
                    NativeExpression::GreaterEqual(left, right) => {
                        binary(Binary::GreaterEqual, *left, *right)
                    }
                    _ => return None,
                };
                if let Some(term) = term {
                    *result = Some(nodes.len());
                    nodes.push(term);
                }
            }
            lowered.push(ids);
        }
        Some(Self {
            nodes,
            root: lowered.get(clause.root)?[0]?,
        })
    }

    pub(super) fn smt(&self, pre: usize, post: usize) -> String {
        let mut out = String::new();
        for (index, node) in self.nodes.iter().enumerate() {
            let _ = write!(out, "(let ((l{index} {})) ", node.smt(pre, post));
        }
        let _ = write!(out, "l{}", self.root);
        out.extend(std::iter::repeat_n(')', self.nodes.len()));
        out
    }

    /// False only when every completion of the unknown fields makes the
    /// clause false. Used to relax a concrete step to a local field update.
    pub(super) fn permits(&self, field: usize, before: u8, after: u8) -> bool {
        let mut values: Vec<Option<Literal>> = Vec::new();
        for node in &self.nodes {
            let value = match *node {
                Term::Literal(value) => Some(value),
                Term::Field { field: read, pre } => {
                    (read == field).then_some(Literal::Integer(if pre { before } else { after }))
                }
                Term::Not(value) => values[value]
                    .and_then(Literal::boolean)
                    .map(|value| Literal::Boolean(!value)),
                Term::Binary(op, left, right) => op.partial(values[left], values[right]),
            };
            values.push(value);
        }
        !matches!(values[self.root], Some(Literal::Boolean(false)))
    }
}

pub(super) fn integer_domain(domain: &NativeValueDomain) -> Option<(u8, u8)> {
    let NativeValueDomain::Integer { lower, upper, .. } = domain else {
        return None;
    };
    Some((lower.parse().ok()?, upper.parse().ok()?))
}

pub(super) fn bv(value: impl std::fmt::Display, width: u8) -> String {
    format!("(_ bv{value} {width})")
}

pub(super) fn state(depth: usize, field: usize) -> String {
    format!("s{depth}f{field}")
}

pub(super) fn and(clauses: impl IntoIterator<Item = String>) -> String {
    let mut clauses = clauses.into_iter();
    let Some(first) = clauses.next() else {
        return "true".to_owned();
    };
    let Some(second) = clauses.next() else {
        return first;
    };
    let mut result = format!("(and {first} {second}");
    for clause in clauses {
        let _ = write!(result, " {clause}");
    }
    result.push(')');
    result
}
