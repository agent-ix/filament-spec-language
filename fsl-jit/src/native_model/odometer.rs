// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical mixed-radix iteration for finite native domains and frames.

use fsl_eval::simulation::NativeValueDomain;

use super::compile::{decimal_cmp, decimal_distance};

/// Last dimension varies fastest, matching EN-1's reference frame odometer.
pub(super) struct Odometer {
    radices: Vec<u128>,
    digits: Vec<u128>,
    started: bool,
    done: bool,
}

impl Odometer {
    pub(super) fn new(radices: Vec<u128>) -> Option<Self> {
        if radices.iter().any(|radix| *radix == 0) {
            return None;
        }
        let digits = vec![0; radices.len()];
        Some(Self {
            radices,
            digits,
            started: false,
            done: false,
        })
    }

    pub(super) fn next(&mut self) -> Option<&[u128]> {
        if self.done {
            return None;
        }
        if !self.started {
            self.started = true;
            return Some(&self.digits);
        }
        for index in (0..self.digits.len()).rev() {
            if self.digits[index] + 1 < self.radices[index] {
                self.digits[index] += 1;
                for digit in &mut self.digits[index + 1..] {
                    *digit = 0;
                }
                return Some(&self.digits);
            }
        }
        self.done = true;
        None
    }
}

pub(super) fn cardinality(domain: &NativeValueDomain) -> Option<u128> {
    Some(match domain {
        NativeValueDomain::Boolean => 2,
        NativeValueDomain::Binary64 => 1_u128 << 64,
        NativeValueDomain::Integer { lower, upper, .. } => {
            if decimal_cmp(upper, lower)?.is_lt() {
                return None;
            }
            u128::from(decimal_distance(upper, lower)?).checked_add(1)?
        }
        NativeValueDomain::Enumeration { variants, .. } => variants.len() as u128,
        NativeValueDomain::Reference { identities, .. } => identities.len() as u128,
        NativeValueDomain::Optional { inner, .. } => cardinality(inner)?.checked_add(2)?,
    })
}

#[cfg(test)]
mod tests {
    use super::{cardinality, Odometer};
    use fsl_eval::simulation::NativeValueDomain;

    #[test]
    fn option_dimension_counts_null_none_and_each_some_value() {
        let option = NativeValueDomain::Optional {
            inner: Box::new(NativeValueDomain::Boolean),
            depth: 1,
        };
        assert_eq!(cardinality(&option), Some(4));
    }

    #[test]
    fn last_finite_dimension_varies_fastest_in_reference_order() {
        let mut odometer = Odometer::new(vec![2, 3]).expect("both dimensions are nonempty");
        let candidates =
            std::iter::from_fn(|| odometer.next().map(<[u128]>::to_vec)).collect::<Vec<_>>();

        assert_eq!(
            candidates,
            vec![
                vec![0, 0],
                vec![0, 1],
                vec![0, 2],
                vec![1, 0],
                vec![1, 1],
                vec![1, 2],
            ],
        );
    }
}
