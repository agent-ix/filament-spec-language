// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked occurrence mapping for independently reconstructed history debts.

use std::collections::BTreeMap;

use fsl_eval::automaton::{
    HistoryAssertion, HistoryAssertionOwner, HistoryBuchiState, HistoryDebt, HistoryMembership,
    Occurrence,
};

use super::{
    invariant, AutomatonError, AutomatonNodeId, BuchiPhase, Config, Configuration, Node,
    SourceOccurrence, Translator, Window,
};

type Aliases = BTreeMap<AutomatonNodeId, Vec<SourceOccurrence>>;

#[derive(Debug)]
struct HistoryScope {
    owner: HistoryAssertionOwner,
    recurrence: AutomatonNodeId,
    aliases: Aliases,
}

#[derive(Debug)]
pub(super) struct HistoryProjection {
    root: Aliases,
    operands: BTreeMap<(Vec<u64>, u64), HistoryScope>,
}

impl HistoryProjection {
    pub(super) fn prepare(
        selected: &Aliases,
        dual: &Aliases,
        past: &BTreeMap<AutomatonNodeId, Vec<(Vec<u64>, fsl_eval::automaton::PastOperator)>>,
    ) -> Result<Self, AutomatonError> {
        let recurrences: BTreeMap<&[u64], _> = past
            .iter()
            .flat_map(|(&id, paths)| paths.iter().map(move |(path, _)| (path.as_slice(), id)))
            .collect();
        let signs: BTreeMap<&[u64], _> = selected
            .values()
            .flatten()
            .map(|source| (source.key.path.as_slice(), source.key.polarity))
            .collect();
        let mut root = BTreeMap::<_, Vec<_>>::new();
        let mut operands = BTreeMap::<_, HistoryScope>::new();
        for (aliases, root_form) in [(selected, true), (dual, false)] {
            for (&id, occurrences) in aliases {
                for source in occurrences {
                    let path = &source.key.path;
                    let nearest = (0..path.len()).rev().find_map(|length| {
                        let prefix = &path[..length];
                        recurrences
                            .get(prefix)
                            .map(|&recurrence| (prefix, recurrence))
                    });
                    if let Some((owner_path, recurrence)) = nearest {
                        let operand = path[owner_path.len()];
                        let polarity = *signs
                            .get(owner_path)
                            .ok_or_else(|| invariant("history-owner-has-checked-polarity"))?;
                        let scope = operands
                            .entry((owner_path.to_vec(), operand))
                            .or_insert_with(|| HistoryScope {
                                owner: HistoryAssertionOwner {
                                    past: Occurrence::new(owner_path.to_vec(), polarity),
                                    operand,
                                },
                                recurrence,
                                aliases: BTreeMap::new(),
                            });
                        scope.aliases.entry(id).or_default().push(source.clone());
                    } else if root_form {
                        root.entry(id).or_default().push(source.clone());
                    }
                }
            }
        }
        Ok(Self { root, operands })
    }

    pub(super) fn reached(
        &self,
        translator: &Translator,
        config: &Config,
        max_key_bytes: u64,
    ) -> Result<HistoryBuchiState, AutomatonError> {
        let phase = translator.activation_root.map(|root| {
            if config.selected.must.contains(&root) {
                BuchiPhase::Waiting
            } else {
                BuchiPhase::Active
            }
        });
        let mut branch = Configuration::default();
        translator.project_debts(&config.selected, &self.root, &mut branch)?;
        translator.project_memory(&config.memory, max_key_bytes, &mut branch)?;
        for (&core, paths) in &self.root {
            if is_acceptance_core(translator, core)? && config.selected.member(core) {
                branch
                    .acceptance
                    .extend(paths.iter().map(|source| source.key.clone()));
            }
        }

        let mut assertions = Vec::new();
        let mut acceptance = Vec::new();
        for scope in self.operands.values() {
            let debt = config.history.get(&(scope.recurrence, scope.owner.operand));
            if let Some(debt) = debt {
                let mut projected = Configuration::default();
                translator.project_debts(debt, &scope.aliases, &mut projected)?;
                let facts = projected
                    .obligations
                    .into_iter()
                    .map(HistoryDebt::Obligation)
                    .chain(projected.windows.into_iter().map(HistoryDebt::Window));
                assertions.extend(facts.map(|debt| HistoryAssertion {
                    owner: scope.owner.clone(),
                    debt,
                }));
            }
            for (&core, paths) in &scope.aliases {
                if is_acceptance_core(translator, core)?
                    && debt.is_none_or(|debt| debt.member(core))
                {
                    acceptance.extend(paths.iter().map(|source| HistoryMembership {
                        owner: scope.owner.clone(),
                        occurrence: source.key.clone(),
                    }));
                }
            }
        }
        Ok(HistoryBuchiState {
            phase,
            branch,
            assertions,
            acceptance,
        })
    }
}

fn is_acceptance_core(
    translator: &Translator,
    id: AutomatonNodeId,
) -> Result<bool, AutomatonError> {
    if translator.ir.core(id) != id {
        return Ok(false);
    }
    Ok(matches!(
        translator.ir.node(id)?,
        Node::Future { kind, window, .. }
            if kind.is_eventuality()
                && (matches!(window, Window::From { .. }) || translator.accept_counted_intervals)
    ))
}
