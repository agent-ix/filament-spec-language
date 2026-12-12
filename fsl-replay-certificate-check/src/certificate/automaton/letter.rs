// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned guard algebra over native alphabet storage.
pub(super) use fsl_eval::automaton::{Atom, Guard, Letter};

pub(super) trait CheckerGuard: Sized {
    fn checker_always() -> Self;
    fn checker_requiring(self, atom: Atom) -> Self;
    fn checker_forbidding(self, atom: Atom) -> Self;
    fn checker_is_satisfiable(self) -> bool;
    fn checker_admits(self, letter: Letter) -> bool;
    fn checker_conjoined(self, other: Self) -> Self;
    fn checker_covers(self, other: Self) -> bool;
    fn checker_negated_literals(self) -> impl Iterator<Item = Self>;
}

impl CheckerGuard for Guard {
    fn checker_always() -> Self {
        Self {
            required: 0,
            forbidden: 0,
        }
    }
    fn checker_requiring(self, atom: Atom) -> Self {
        Self {
            required: self.required | (1u64 << atom.index()),
            ..self
        }
    }
    fn checker_forbidding(self, atom: Atom) -> Self {
        Self {
            forbidden: self.forbidden | (1u64 << atom.index()),
            ..self
        }
    }
    fn checker_is_satisfiable(self) -> bool {
        self.required & self.forbidden == 0
    }
    fn checker_admits(self, letter: Letter) -> bool {
        letter.bits() & self.required == self.required && letter.bits() & self.forbidden == 0
    }
    fn checker_conjoined(self, other: Self) -> Self {
        Self {
            required: self.required | other.required,
            forbidden: self.forbidden | other.forbidden,
        }
    }
    fn checker_covers(self, other: Self) -> bool {
        self.required & !other.required == 0 && self.forbidden & !other.forbidden == 0
    }
    fn checker_negated_literals(self) -> impl Iterator<Item = Self> {
        let Self {
            required,
            forbidden,
        } = self;
        let positive = (0..u64::BITS).filter_map(move |bit| {
            (required >> bit & 1 == 1).then_some(Self {
                required: 0,
                forbidden: 1u64 << bit,
            })
        });
        let negative = (0..u64::BITS).filter_map(move |bit| {
            (forbidden >> bit & 1 == 1).then_some(Self {
                required: 1u64 << bit,
                forbidden: 0,
            })
        });
        positive.chain(negative)
    }
}
