// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reader of an effective view's parent links (FR-081, `model-complete.md`
//! "Chain-link derivation").
//!
//! A retained `inherit` fact names one direct parent by its effective
//! identity. [`Links::new`] is the strict reader: it refuses a link that is
//! missing, of the wrong kind, owned by another type or derived from another
//! original. [`Links::expand`] is the deterministic expansion of the retained
//! facts into the path-form facts, one inherit fact per distinct inheritance
//! path and one phase-4 fact per redefiner or subsets target carrying the
//! least path to its owner. The binder never encodes or hashes an expanded
//! path; a reader pays for one under its own `max_facts`.
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline, matching normalize's typed-failure precedent"
)]

use std::collections::{HashMap, HashSet};

use fsl_foundation::diagnostic::Code;

use crate::model::key::{
    EffectiveId, RuleRef, RULE_INHERIT, RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
};
use crate::model::normalize::{ModelRefusal, ModelRefusalCause};
use crate::model::view_declarations::{DeclarationRef, Declarations, IdRef, Inputs};
use filament_checked::key::DeclarationKey;

/// One path-form derivation fact: `{ordinal, rule, inputs}`, the inputs
/// spelling the whole inheritance path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathFact {
    /// Zero-based position in the expanded derivation.
    pub ordinal: usize,
    /// The rule that derived the fact.
    pub rule: RuleRef,
    /// The producer keys the fact consumed, the path first.
    pub inputs: Vec<DeclarationKey>,
}

/// Why an expansion did not complete.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExpandError {
    /// No declaration of the view has this identity.
    UnknownDeclaration(EffectiveId),
    /// The expansion would hold more than the reader's `max_facts`.
    Exceeds {
        /// The reader's ceiling.
        max_facts: u64,
    },
}

/// A validated set of effective declarations, readable by identity. It reads
/// every identity and fact in place and builds none.
pub struct Links<'v> {
    declarations: Declarations<'v>,
    /// Each identity's position in `declarations`, in whatever order they are
    /// held.
    by_id: HashMap<IdRef<'v>, usize>,
    /// The owning type of each member's original declaration, from the
    /// declaration that qualifies it.
    owners: HashMap<&'v DeclarationKey, &'v DeclarationKey>,
}

fn mis_wired(original: &DeclarationKey, position: usize) -> ModelRefusal {
    ModelRefusal {
        code: Code::InvalidModelBinding,
        cause: ModelRefusalCause::MisWiredLink {
            original: original.clone(),
            position,
        },
        detail: format!(
            "{} derivation fact {position} does not link to the declaration it states",
            original.node
        ),
    }
}

impl<'v> Links<'v> {
    /// Reads `declarations`, refusing the first mis-wired link or repeated
    /// parent in declaration order.
    pub fn new(declarations: impl Into<Declarations<'v>>) -> Result<Self, ModelRefusal> {
        let declarations = declarations.into();
        let by_id: HashMap<IdRef<'v>, usize> = declarations
            .iter()
            .enumerate()
            .map(|(position, entry)| (entry.id_ref(), position))
            .collect();
        let mut links = Self {
            declarations,
            by_id,
            owners: HashMap::new(),
        };
        for entry in declarations {
            let Some(owner) = entry.owner() else {
                continue;
            };
            let Some(owner) = links.find(IdRef::Held(owner)) else {
                continue;
            };
            if entry.facts().any(|fact| *fact.rule == RULE_QUALIFY) {
                links.owners.insert(entry.original(), owner.original());
            }
        }
        for entry in declarations {
            links.validate(entry)?;
        }
        Ok(links)
    }

    /// The declaration of identity `id`.
    fn find(&self, id: IdRef<'_>) -> Option<DeclarationRef<'v>> {
        let by_id: &HashMap<IdRef<'_>, usize> = &self.by_id;
        by_id
            .get(&id)
            .and_then(|&position| self.declarations.get(position))
    }

    fn validate(&self, entry: DeclarationRef<'v>) -> Result<(), ModelRefusal> {
        let original = entry.original();
        let mut linked: HashMap<IdRef<'v>, usize> = HashMap::new();
        for (position, fact) in entry.facts().enumerate() {
            if *fact.rule != RULE_INHERIT {
                if fact.parent.is_some() {
                    return Err(mis_wired(original, position));
                }
                continue;
            }
            let Some(parent_id) = fact.parent else {
                return Err(mis_wired(original, position));
            };
            if let Some(earlier) = linked.insert(parent_id, position) {
                return Err(ModelRefusal {
                    code: Code::InvalidModelBinding,
                    cause: ModelRefusalCause::DuplicateParent {
                        original: original.clone(),
                        earlier,
                        later: position,
                    },
                    detail: format!(
                        "{} derivation links the same parent at positions {earlier} and {position}",
                        original.node
                    ),
                });
            }
            if !self.link_is_exact(entry, fact.inputs, parent_id) {
                return Err(mis_wired(original, position));
            }
        }
        Ok(())
    }

    /// Whether `parent_id` is the declaration an inherit fact with `inputs`
    /// on `entry` names: for a type, a type derived from the named
    /// supertype; for a member, the named supertype's member of the same
    /// original, the supertype being a direct parent of the member's owner.
    fn link_is_exact(
        &self,
        entry: DeclarationRef<'v>,
        inputs: Inputs<'v>,
        parent_id: IdRef<'v>,
    ) -> bool {
        let Some(parent) = self.find(parent_id) else {
            return false;
        };
        match (entry.owner(), parent.owner()) {
            (None, None) => inputs
                .single()
                .is_some_and(|supertype| supertype == parent.original()),
            (Some(owner), Some(parent_owner)) => {
                let Some((supertype, member)) = inputs.pair() else {
                    return false;
                };
                let (Some(owner_entry), Some(parent_owner_entry)) = (
                    self.find(IdRef::Held(owner)),
                    self.find(IdRef::Held(parent_owner)),
                ) else {
                    return false;
                };
                member == entry.original()
                    && member == parent.original()
                    && supertype == parent_owner_entry.original()
                    && owner_entry.facts().any(|fact| {
                        *fact.rule == RULE_INHERIT && fact.parent == Some(IdRef::Held(parent_owner))
                    })
            }
            _ => false,
        }
    }

    /// The path-form derivation of the declaration `id`: its retained facts
    /// expanded through the parent identities this reader holds, in phase,
    /// input and rule order with multiplicity.
    pub fn expand(&self, id: &EffectiveId, max_facts: u64) -> Result<Vec<PathFact>, ExpandError> {
        let entry = self
            .find(IdRef::Held(id))
            .ok_or(ExpandError::UnknownDeclaration(id.clone()))?;
        let mut expanded: Vec<(u8, PathFact)> = Vec::new();
        let mut budget = Budget::new(max_facts);
        for fact in entry.facts() {
            if *fact.rule == RULE_QUALIFY {
                budget.take(1)?;
                expanded.push((2, path_fact(fact.rule.clone(), fact.inputs.to_vec())));
            } else if *fact.rule == RULE_INHERIT {
                self.expand_inherit(entry, fact.parent, &mut expanded, &mut budget)?;
            } else {
                budget.take(1)?;
                let mut inputs = self.least_path(entry, fact.inputs.first());
                inputs.extend(fact.inputs.iter().cloned());
                expanded.push((4, path_fact(fact.rule.clone(), inputs)));
            }
        }
        expanded.sort_by(|(left_phase, left), (right_phase, right)| {
            left_phase
                .cmp(right_phase)
                .then_with(|| left.inputs.cmp(&right.inputs))
                .then_with(|| rule_rank(&left.rule).cmp(&rule_rank(&right.rule)))
        });
        Ok(expanded
            .into_iter()
            .enumerate()
            .map(|(ordinal, (_, fact))| PathFact { ordinal, ..fact })
            .collect())
    }

    /// Every distinct inheritance path from `entry` through `parent`, in
    /// ascending-key depth-first order (explicit stack). A type's every
    /// prefix of a path is a fact; a member's path runs to the declaration
    /// that owns it.
    fn expand_inherit(
        &self,
        entry: DeclarationRef<'v>,
        parent: Option<IdRef<'v>>,
        out: &mut Vec<(u8, PathFact)>,
        budget: &mut Budget,
    ) -> Result<(), ExpandError> {
        let member = (!entry.is_type()).then(|| entry.original());
        let Some(first) = parent.and_then(|id| self.find(id)) else {
            return Ok(());
        };
        // Each frame is a declaration on the current path and the position of
        // the next inherit fact to follow from it.
        let mut stack: Vec<(DeclarationRef<'v>, usize)> = vec![(first, 0)];
        let mut types: Vec<DeclarationKey> = vec![self.supertype_key(first, member)];
        emit_inherit(first, &types, member, out, budget)?;
        while let Some(&(at, next)) = stack.last() {
            let step = at
                .facts()
                .enumerate()
                .skip(next)
                .find(|(_, fact)| *fact.rule == RULE_INHERIT);
            let Some((position, fact)) = step else {
                stack.pop();
                types.pop();
                continue;
            };
            if let Some(frame) = stack.last_mut() {
                frame.1 = position + 1;
            }
            let Some(child) = fact.parent.and_then(|id| self.find(id)) else {
                continue;
            };
            types.push(self.supertype_key(child, member));
            stack.push((child, 0));
            emit_inherit(child, &types, member, out, budget)?;
        }
        Ok(())
    }

    /// The supertype `parent` stands for on a path: the type itself, or the
    /// owner of the member `parent` is.
    fn supertype_key(
        &self,
        parent: DeclarationRef<'v>,
        member: Option<&DeclarationKey>,
    ) -> DeclarationKey {
        match (parent.owner(), member) {
            (Some(owner), Some(_)) => self.find(IdRef::Held(owner)).map_or_else(
                || parent.original().clone(),
                |owner| owner.original().clone(),
            ),
            _ => parent.original().clone(),
        }
    }

    /// The types from `entry`'s own type (exclusive) to the owner of
    /// `declaring` (inclusive): the first path in ascending-key depth-first
    /// order, empty when the owner is the type itself.
    fn least_path(
        &self,
        entry: DeclarationRef<'v>,
        declaring: Option<&DeclarationKey>,
    ) -> Vec<DeclarationKey> {
        let Some(target) = declaring.and_then(|key| self.owners.get(key)) else {
            return Vec::new();
        };
        let start = match entry.owner() {
            Some(owner) => self.find(IdRef::Held(owner)),
            None => Some(entry),
        };
        let Some(start) = start else {
            return Vec::new();
        };
        if start.original() == *target {
            return Vec::new();
        }
        let mut dead: HashSet<IdRef<'v>> = HashSet::new();
        let mut stack: Vec<(DeclarationRef<'v>, usize)> = vec![(start, 0)];
        while let Some(&(at, next)) = stack.last() {
            let step = at
                .facts()
                .enumerate()
                .skip(next)
                .find(|(_, fact)| *fact.rule == RULE_INHERIT);
            let Some((position, fact)) = step else {
                dead.insert(at.id_ref());
                stack.pop();
                continue;
            };
            if let Some(frame) = stack.last_mut() {
                frame.1 = position + 1;
            }
            let Some(parent) = fact.parent.and_then(|id| self.find(id)) else {
                continue;
            };
            if parent.original() == *target {
                let mut path: Vec<DeclarationKey> = stack
                    .iter()
                    .skip(1)
                    .map(|(visited, _)| visited.original().clone())
                    .collect();
                path.push(parent.original().clone());
                return path;
            }
            if !dead.contains(&parent.id_ref()) {
                stack.push((parent, 0));
            }
        }
        Vec::new()
    }
}

/// Records the inherit fact for the path `types` ending at `at`.
fn emit_inherit(
    at: DeclarationRef<'_>,
    types: &[DeclarationKey],
    member: Option<&DeclarationKey>,
    out: &mut Vec<(u8, PathFact)>,
    budget: &mut Budget,
) -> Result<(), ExpandError> {
    if member.is_some() && at.facts().any(|fact| *fact.rule == RULE_INHERIT) {
        return Ok(());
    }
    budget.take(1)?;
    out.push((3, path_fact(RULE_INHERIT, closed(types, member))));
    Ok(())
}

fn path_fact(rule: RuleRef, inputs: Vec<DeclarationKey>) -> PathFact {
    PathFact {
        ordinal: 0,
        rule,
        inputs,
    }
}

/// The types of a path followed by the member it ends at, if any.
fn closed(types: &[DeclarationKey], member: Option<&DeclarationKey>) -> Vec<DeclarationKey> {
    let mut inputs = types.to_vec();
    inputs.extend(member.cloned());
    inputs
}

/// Phase-4 rules of equal inputs order by the rule identity's bytes, which
/// puts `redefine` before `subset`.
fn rule_rank(rule: &RuleRef) -> u8 {
    if *rule == RULE_REDEFINE {
        0
    } else if *rule == RULE_SUBSET {
        1
    } else {
        2
    }
}

/// The facts a reader still admits.
struct Budget {
    remaining: u64,
    max_facts: u64,
}

impl Budget {
    fn new(max_facts: u64) -> Self {
        Self {
            remaining: max_facts,
            max_facts,
        }
    }

    fn take(&mut self, facts: u64) -> Result<(), ExpandError> {
        self.remaining = self
            .remaining
            .checked_sub(facts)
            .ok_or(ExpandError::Exceeds {
                max_facts: self.max_facts,
            })?;
        Ok(())
    }
}
