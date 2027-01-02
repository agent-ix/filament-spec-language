// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepared predicate selection and reads over the borrowed row.

mod current;
mod preparation;
pub(super) use current::CurrentPredicates;
