// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned FR-338 contexts, state algebras and formula-aware key admission.

mod algebra;
mod bounded;
mod buchi;
mod context;
mod instance;
mod reading;
mod safety;

#[cfg(test)]
mod tests;

pub(crate) use bounded::Bounded;
pub(crate) use bounded::CheckerOnEachStep;
pub(crate) use buchi::BuchiKeys;
pub(crate) use context::{clause, clause_from_source};
pub(crate) use instance::{instances_for, LivenessTranslation, Translation, TranslationOptions};
pub(crate) use reading::has_reference_literal;
pub(crate) use reading::over_for_run;
pub(crate) use safety::{
    is_safety_translated, is_safety_translated_from_source, Safety, SafetyKeys,
};
