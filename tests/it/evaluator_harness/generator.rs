// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-402 "The corpus", item 2: FSL's own deterministic generator. SplitMix64,
//! case `i` drawing from the stream seeded `0x5153_4C37 + i`; no random or
//! property-testing dependency.

use std::collections::BTreeMap;

use filament_exact::LimitKind;

use super::admission::{boolean_argument, integer_argument};
use super::fixed::{HEADER, TRUNCATING};
use super::CaseSpec;

/// The number of generated cases.
pub(crate) const COUNT: u64 = 256;

const SEED: u64 = 0x5153_4C37;

/// SplitMix64.
struct SplitMix64(u64);

impl SplitMix64 {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A draw in `0..bound`.
    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }

    /// A draw in `low..=high`.
    fn between(&mut self, low: i64, high: i64) -> i64 {
        let span = u64::try_from(high - low + 1).expect("an ascending range");
        low + i64::try_from(self.below(span)).expect("a draw below the span")
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Kind {
    Int,
    Bool,
}

impl Kind {
    fn declared(self) -> &'static str {
        match self {
            Self::Int => "Int[-1000, 1000]",
            Self::Bool => "Boolean",
        }
    }

    fn result(self) -> &'static str {
        match self {
            Self::Int => "Integer",
            Self::Bool => "Boolean",
        }
    }
}

struct Signature {
    parameters: Vec<Kind>,
    result: Kind,
}

/// One function body under construction.
struct Body<'a> {
    rng: &'a mut SplitMix64,
    /// The signatures of `f0..`, all of them.
    signatures: &'a [Signature],
    /// The function being written.
    index: usize,
}

fn literal(value: i64) -> String {
    if value < 0 {
        format!("({value})")
    } else {
        value.to_string()
    }
}

impl Body<'_> {
    fn parameters(&self, kind: Kind) -> Vec<usize> {
        self.signatures[self.index]
            .parameters
            .iter()
            .enumerate()
            .filter(|(_, parameter)| **parameter == kind)
            .map(|(position, _)| position)
            .collect()
    }

    fn callees(&self, result: Kind) -> Vec<usize> {
        (self.index + 1..self.signatures.len())
            .filter(|callee| self.signatures[*callee].result == result)
            .collect()
    }

    /// A call to a higher-numbered function: each argument is a parameter of
    /// the parameter's own type or a literal in its domain.
    fn call(&mut self, callee: usize) -> String {
        let kinds = self.signatures[callee].parameters.iter().copied().collect::<Vec<_>>();
        let arguments: Vec<String> = kinds.into_iter().map(|kind| self.argument(kind)).collect();
        format!("f{callee}({})", arguments.join(", "))
    }

    fn argument(&mut self, kind: Kind) -> String {
        let own = self.parameters(kind);
        if !own.is_empty() && self.rng.below(2) == 0 {
            let pick = own[self.rng.below(own.len() as u64) as usize];
            return format!("p{pick}");
        }
        match kind {
            Kind::Int => literal(self.rng.between(-1000, 1000)),
            Kind::Bool => (self.rng.below(2) == 0).to_string(),
        }
    }

    fn integer(&mut self, depth: u32) -> String {
        let callees = self.callees(Kind::Int);
        let own = self.parameters(Kind::Int);
        let choices = if depth == 0 { 2 } else { 7 };
        match self.rng.below(choices) {
            0 => literal(self.rng.between(-1000, 1000)),
            // A parameter read is written `(p + 0)` so that no operand is a bare
            // `Int[-1000, 1000]` local: the checker coerces an operand to the
            // range of a peer operand, and refuses what it cannot prove inside it.
            1 if !own.is_empty() => {
                format!("(p{} + 0)", own[self.rng.below(own.len() as u64) as usize])
            }
            1 => literal(self.rng.between(-1000, 1000)),
            2 | 3 => {
                let operator = ["+", "-", "*"][self.rng.below(3) as usize];
                let left = self.integer(depth - 1);
                let right = self.integer(depth - 1);
                format!("({left} {operator} {right})")
            }
            4 => {
                let operator = ["div", "rem"][self.rng.below(2) as usize];
                let dividend = self.integer(depth - 1);
                let divisor = self.rng.between(1, 9);
                format!("(({dividend} {operator} {divisor}) + 0)")
            }
            5 => {
                let condition = self.boolean(depth - 1);
                let then = self.integer(depth - 1);
                let otherwise = self.integer(depth - 1);
                format!("(if {condition} then {then} else {otherwise})")
            }
            _ if !callees.is_empty() => {
                let callee = callees[self.rng.below(callees.len() as u64) as usize];
                self.call(callee)
            }
            _ => literal(self.rng.between(-1000, 1000)),
        }
    }

    fn boolean(&mut self, depth: u32) -> String {
        let callees = self.callees(Kind::Bool);
        let own = self.parameters(Kind::Bool);
        let choices = if depth == 0 { 2 } else { 7 };
        match self.rng.below(choices) {
            0 => (self.rng.below(2) == 0).to_string(),
            1 if !own.is_empty() => {
                format!("p{}", own[self.rng.below(own.len() as u64) as usize])
            }
            1 => (self.rng.below(2) == 0).to_string(),
            2 | 3 => {
                let comparison = ["<", "<=", "="][self.rng.below(3) as usize];
                let left = self.integer(depth - 1);
                let right = self.integer(depth - 1);
                format!("({left} {comparison} {right})")
            }
            4 => {
                let connective = ["and", "or"][self.rng.below(2) as usize];
                let left = self.boolean(depth - 1);
                let right = self.boolean(depth - 1);
                format!("({left} {connective} {right})")
            }
            5 => format!("(not {})", self.boolean(depth - 1)),
            _ if !callees.is_empty() => {
                let callee = callees[self.rng.below(callees.len() as u64) as usize];
                self.call(callee)
            }
            _ => (self.rng.below(2) == 0).to_string(),
        }
    }

    /// A body of expression depth at most 4; either kind may be an `if`.
    fn root(&mut self, kind: Kind) -> String {
        match kind {
            Kind::Int => self.integer(3),
            Kind::Bool => self.boolean(3),
        }
    }
}

/// The generated case `i` (0 to 255).
pub(crate) fn case(i: u64) -> CaseSpec {
    let mut rng = SplitMix64(SEED + i);
    let functions = 1 + rng.below(3) as usize;
    let kind = |rng: &mut SplitMix64| {
        if rng.below(2) == 0 {
            Kind::Int
        } else {
            Kind::Bool
        }
    };
    let signatures: Vec<Signature> = (0..functions)
        .map(|_| {
            let count = 1 + rng.below(3) as usize;
            Signature {
                parameters: (0..count).map(|_| kind(&mut rng)).collect(),
                result: kind(&mut rng),
            }
        })
        .collect();
    let mut declared: Vec<String> = Vec::new();
    for (index, signature) in signatures.iter().enumerate() {
        let parameters: Vec<String> = signature
            .parameters
            .iter()
            .enumerate()
            .map(|(position, parameter)| format!("p{position}: {}", parameter.declared()))
            .collect();
        let body = Body {
            rng: &mut rng,
            signatures: &signatures,
            index,
        }
        .root(signature.result);
        declared.push(format!(
            "function f{index} using v({}): {} pure {{ {body} }}\n",
            parameters.join(", "),
            signature.result.result(),
        ));
    }
    // A callee is declared before its callers: `f2` first, `f0` last.
    declared.reverse();
    let declarations = declared.concat();
    let arguments = signatures[0]
        .parameters
        .iter()
        .map(|parameter| match parameter {
            Kind::Int => integer_argument(i128::from(rng.between(-1000, 1000))),
            Kind::Bool => boolean_argument(rng.below(2) == 0),
        })
        .collect();
    let limits = if i % 2 == 0 {
        BTreeMap::new()
    } else {
        BTreeMap::from([(LimitKind::WorkUnits, rng.below(2001))])
    };
    let header = if declarations.contains(" div ") || declarations.contains(" rem ") {
        format!("{HEADER}{TRUNCATING}")
    } else {
        HEADER.to_owned()
    };
    CaseSpec {
        case_id: format!("gen/{i:03}"),
        text: format!("{header}{declarations}"),
        function: "f0".to_owned(),
        arguments,
        limits,
    }
}

/// All generated cases, in `case_id` order.
pub(crate) fn cases() -> Vec<CaseSpec> {
    (0..COUNT).map(case).collect()
}
