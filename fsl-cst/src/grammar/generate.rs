// SPDX-License-Identifier: AGPL-3.0-or-later
//! Grammar-derived source inputs for downstream property tests.
//!
//! This module is available with `grammar-generator`, which `test-support`
//! also enables. It derives complete
//! units directly from the parser's rule table; no parallel grammar is kept.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::{complete_v1, Grammar, Rule, Terminal};
use crate::Production;

const INFINITE: usize = usize::MAX / 4;

/// One bounded derivation of a complete unit containing a requested production.
#[derive(Clone, Debug)]
pub struct Derivation {
    /// Production whose rule was expanded inside this unit.
    pub target: Production,
    /// Source derived from the real complete-V1 grammar.
    pub source: String,
}

// `productions!` defines both the fieldless enum and `all()` in the same
// order, so production ordinals index these private dense work arrays.
fn cost(rule: &Rule, costs: &[usize]) -> usize {
    match rule {
        Rule::Terminal(_) => 1,
        Rule::Production(p) => costs[*p as usize],
        Rule::Sequence(rules) => rules
            .iter()
            .map(|rule| cost(rule, costs))
            .fold(0usize, |a, b| a.saturating_add(b).min(INFINITE)),
        Rule::Choice(rules) => rules
            .iter()
            .map(|rule| cost(rule, costs))
            .min()
            .unwrap_or(INFINITE),
        Rule::Optional(_) => 0,
        Rule::Repeat { rule, minimum, .. } => {
            cost(rule, costs).saturating_mul(*minimum).min(INFINITE)
        }
    }
}

fn targeted_cost(rule: &Rule, normal: &[usize], targeted: &[usize]) -> usize {
    match rule {
        Rule::Terminal(_) => INFINITE,
        Rule::Production(p) => targeted[*p as usize],
        Rule::Sequence(rules) => rules
            .iter()
            .enumerate()
            .map(|(selected, _)| {
                rules
                    .iter()
                    .enumerate()
                    .map(|(index, rule)| {
                        if index == selected {
                            targeted_cost(rule, normal, targeted)
                        } else {
                            cost(rule, normal)
                        }
                    })
                    .fold(0usize, |a, b| a.saturating_add(b).min(INFINITE))
            })
            .min()
            .unwrap_or(INFINITE),
        Rule::Choice(rules) => rules
            .iter()
            .map(|rule| targeted_cost(rule, normal, targeted))
            .min()
            .unwrap_or(INFINITE),
        Rule::Optional(rule) => targeted_cost(rule, normal, targeted),
        Rule::Repeat { rule, minimum, .. } => targeted_cost(rule, normal, targeted)
            .saturating_add(cost(rule, normal).saturating_mul(minimum.saturating_sub(1)))
            .min(INFINITE),
    }
}

/// Production nesting past which input bytes no longer steer a derivation:
/// deeper productions take their least-cost derivation.
pub const MAX_STEERED_DEPTH: usize = 64;

/// Rendered tokens past which input bytes no longer steer a derivation, so
/// steered repetitions cannot multiply the source past a fixed size.
const MAX_STEERED_TOKENS: usize = 4096;

/// Extra copies a steered repetition may add past its minimum.
const MAX_EXTRA_COPIES: usize = 3;

/// The input bytes that steer a derivation's choices, and the production
/// nesting reached. Without a byte, every choice is the least-cost one.
struct Steer<'d> {
    bytes: &'d [u8],
    next: usize,
    depth: usize,
}

impl<'d> Steer<'d> {
    fn new(bytes: &'d [u8]) -> Self {
        Self {
            bytes,
            next: 0,
            depth: 0,
        }
    }

    /// The next steering byte, or `None` once the bytes run out, the
    /// derivation is past [`MAX_STEERED_DEPTH`] or `rendered` tokens reach
    /// [`MAX_STEERED_TOKENS`].
    fn take(&mut self, rendered: usize) -> Option<u8> {
        if self.depth > MAX_STEERED_DEPTH || rendered >= MAX_STEERED_TOKENS {
            return None;
        }
        let byte = *self.bytes.get(self.next)?;
        self.next += 1;
        Some(byte)
    }
}

struct Builder<'a> {
    grammar: &'a Grammar,
    normal: &'a [usize],
    targeted: &'a [usize],
    target: Production,
    replacement: Option<(Production, Box<Builder<'a>>)>,
}

impl Builder<'_> {
    fn render(
        &self,
        rule: &Rule,
        seek: bool,
        timed: bool,
        steer: &mut Steer<'_>,
        tokens: &mut Vec<String>,
    ) {
        match rule {
            Rule::Terminal(terminal) => {
                let token = match terminal {
                    Terminal::Exact(word)
                    | Terminal::Literal(word)
                    | Terminal::ContextualWord(word) => (*word).to_owned(),
                    Terminal::TextValue(value) => format!("{value:?}"),
                    Terminal::EmptyCallEnd { .. } => ")".to_owned(),
                    Terminal::Text => "\"x\"".to_owned(),
                    Terminal::UnsignedInteger | Terminal::Bound => "1".to_owned(),
                    Terminal::DecimalLiteral => "1.0".to_owned(),
                    Terminal::ClockType { word, .. } => (*word).to_owned(),
                    Terminal::Identifier
                    | Terminal::CallableName(_)
                    | Terminal::MemberName
                    | Terminal::TypeIdentifier { .. } => "sample".to_owned(),
                    Terminal::ExtensionKeyword(word)
                    | Terminal::ExtensionClause(word)
                    | Terminal::ExtensionSeparator(word) => word.to_string(),
                    Terminal::End | Terminal::Peek(_) => return,
                };
                tokens.push(token);
            }
            Rule::Production(production) => {
                let start = tokens.len();
                steer.depth += 1;
                match &self.replacement {
                    Some((context, replacement)) if production == context => {
                        replacement.render(
                            &replacement.grammar[production],
                            true,
                            timed,
                            steer,
                            tokens,
                        );
                        steer.depth -= 1;
                        return;
                    }
                    _ => self.render(
                        &self.grammar[production],
                        seek && *production != self.target,
                        timed || *production == Production::TimedInterval,
                        steer,
                        tokens,
                    ),
                }
                steer.depth -= 1;
                if matches!(
                    production,
                    Production::Hex32
                        | Production::Hex64
                        | Production::ReferenceLiteral
                        | Production::StepLabel
                ) {
                    let hex = tokens.drain(start..).collect::<String>();
                    tokens.push(hex);
                }
            }
            Rule::Sequence(rules) => {
                let selected = seek
                    .then(|| {
                        rules
                            .iter()
                            .enumerate()
                            .min_by_key(|(index, _)| {
                                rules
                                    .iter()
                                    .enumerate()
                                    .map(|(other, rule)| {
                                        if *index == other {
                                            targeted_cost(rule, self.normal, self.targeted)
                                        } else {
                                            cost(rule, self.normal)
                                        }
                                    })
                                    .fold(0usize, |a, b| a.saturating_add(b).min(INFINITE))
                            })
                            .map(|(index, _)| index)
                    })
                    .flatten();
                for (index, rule) in rules.iter().enumerate() {
                    self.render(rule, selected == Some(index), timed, steer, tokens);
                }
            }
            Rule::Choice(rules) => {
                // A timed upper endpoint must be a quantity or `*`; this
                // shared choice also contains the untimed integer form.
                if timed {
                    if let Some(rule) = rules
                        .iter()
                        .find(|rule| matches!(rule, Rule::Production(Production::QuantityLiteral)))
                    {
                        self.render(rule, seek, timed, steer, tokens);
                        return;
                    }
                }
                let price = |rule: &Rule| {
                    if seek {
                        targeted_cost(rule, self.normal, self.targeted)
                    } else {
                        cost(rule, self.normal)
                    }
                };
                // A steering byte picks among the alternatives that still
                // derive a finite unit (and, when seeking, reach the target).
                let finite: Vec<&Rule> =
                    rules.iter().filter(|rule| price(rule) < INFINITE).collect();
                let steered = (finite.len() > 1)
                    .then(|| steer.take(tokens.len()))
                    .flatten()
                    .map(|byte| finite[usize::from(byte) % finite.len()]);
                if let Some(rule) = steered.or_else(|| rules.iter().min_by_key(|rule| price(rule)))
                {
                    self.render(rule, seek, timed, steer, tokens);
                }
            }
            Rule::Optional(rule) => {
                if seek {
                    self.render(rule, true, timed, steer, tokens);
                } else if cost(rule, self.normal) < INFINITE
                    && steer.take(tokens.len()).is_some_and(|byte| byte & 1 == 1)
                {
                    self.render(rule, false, timed, steer, tokens);
                }
            }
            Rule::Repeat { rule, minimum, .. } => {
                for index in 0..(*minimum).max(usize::from(seek)) {
                    self.render(rule, seek && index == 0, timed, steer, tokens);
                }
                if cost(rule, self.normal) < INFINITE {
                    for _ in 0..MAX_EXTRA_COPIES {
                        if !steer.take(tokens.len()).is_some_and(|byte| byte & 1 == 1) {
                            break;
                        }
                        self.render(rule, false, timed, steer, tokens);
                    }
                }
            }
        }
    }
}

fn context_edges(
    rule: &Rule,
    normal: &[usize],
    context: usize,
    output: &mut Vec<(Production, usize)>,
) {
    match rule {
        Rule::Terminal(_) => {}
        Rule::Production(production) => output.push((*production, context)),
        Rule::Sequence(rules) => {
            for (selected, rule) in rules.iter().enumerate() {
                let siblings = rules
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| *index != selected)
                    .map(|(_, rule)| cost(rule, normal))
                    .fold(context, |a, b| a.saturating_add(b).min(INFINITE));
                context_edges(rule, normal, siblings, output);
            }
        }
        Rule::Choice(rules) => {
            for rule in rules {
                context_edges(rule, normal, context, output);
            }
        }
        Rule::Optional(rule) => context_edges(rule, normal, context, output),
        Rule::Repeat { rule, minimum, .. } => {
            let copies = cost(rule, normal).saturating_mul(minimum.saturating_sub(1));
            context_edges(
                rule,
                normal,
                context.saturating_add(copies).min(INFINITE),
                output,
            );
        }
    }
}

type Contexts = Vec<Vec<(Production, usize)>>;

fn contexts(grammar: &Grammar, normal: &[usize]) -> Contexts {
    let mut graph = vec![Vec::new(); Production::all().len()];
    for (parent, rule) in grammar {
        let mut edges = Vec::new();
        context_edges(rule, normal, 1, &mut edges);
        for (child, weight) in edges {
            graph[child as usize].push((*parent, weight));
        }
    }
    graph
}

fn target_costs(
    contexts: &[Vec<(Production, usize)>],
    normal: &[usize],
    target: Production,
) -> Vec<usize> {
    let mut targeted = vec![INFINITE; Production::all().len()];
    targeted[target as usize] = normal[target as usize];
    let mut frontier = BinaryHeap::from([Reverse((normal[target as usize], target))]);
    while let Some(Reverse((distance, child))) = frontier.pop() {
        if targeted[child as usize] != distance {
            continue;
        }
        for &(parent, weight) in &contexts[child as usize] {
            let candidate = distance.saturating_add(weight).min(INFINITE);
            if candidate < targeted[parent as usize] {
                targeted[parent as usize] = candidate;
                frontier.push(Reverse((candidate, parent)));
            }
        }
    }
    targeted
}

/// The grammar table with its least-cost and per-target costs, computed once.
struct Table {
    grammar: Grammar,
    normal: Vec<usize>,
    contexts: Contexts,
    /// Every production a complete unit can contain, in grammar-table
    /// order, with its targeted costs.
    targets: Vec<(Production, Vec<usize>)>,
}

impl Table {
    fn get() -> &'static Self {
        static TABLE: std::sync::OnceLock<Table> = std::sync::OnceLock::new();
        TABLE.get_or_init(Self::new)
    }

    fn new() -> Self {
        let grammar = complete_v1();
        let mut normal = vec![INFINITE; Production::all().len()];
        for _ in 0..grammar.len() {
            let previous = normal.clone();
            for (production, rule) in &grammar {
                normal[*production as usize] =
                    cost(rule, &previous).saturating_add(1).min(INFINITE);
            }
            if normal == previous {
                break;
            }
        }
        let contexts = contexts(&grammar, &normal);
        let targets = grammar
            .keys()
            .copied()
            .map(|target| (target, target_costs(&contexts, &normal, target)))
            .filter(|(_, targeted)| targeted[Production::CompleteUnit as usize] < INFINITE)
            .collect();
        Self {
            grammar,
            normal,
            contexts,
            targets,
        }
    }

    /// The complete unit for target `index` of [`Self::targets`], its
    /// choices steered by `steer`.
    fn derive(&self, index: usize, steer: &mut Steer<'_>) -> Derivation {
        let (target, targeted) = &self.targets[index];
        let target = *target;
        let builder = Builder {
            grammar: &self.grammar,
            normal: &self.normal,
            targeted,
            target,
            replacement: None,
        };
        // `a.step.op` is also an ordinary member path. In a `holds`
        // condition that earlier grammar branch wins; MatchBlock is the
        // grammar's unambiguous hyper-expression context.
        let step_context;
        let builder = if target == Production::StepLabel {
            step_context = target_costs(&self.contexts, &self.normal, Production::MatchBlock);
            Builder {
                grammar: &self.grammar,
                normal: &self.normal,
                targeted: &step_context,
                target: Production::MatchBlock,
                replacement: Some((Production::MatchBlock, Box::new(builder))),
            }
        } else {
            builder
        };
        let mut tokens = Vec::new();
        builder.render(
            &Rule::Production(Production::CompleteUnit),
            true,
            false,
            steer,
            &mut tokens,
        );
        Derivation {
            target,
            source: tokens.join(" "),
        }
    }
}

/// Derive one bounded complete-unit context per grammar-table production.
///
/// The finite least-cost calculation bounds recursion without filtering parser
/// results. The caller must check admission and actual CST coverage: ambiguous
/// grammar alternatives can derive identical source, so a derivation alone is
/// deliberately not reported as parser coverage.
pub fn covering_derivations() -> Vec<Derivation> {
    let table = Table::get();
    (0..table.targets.len())
        .map(|index| table.derive(index, &mut Steer::new(&[])))
        .collect()
}

/// The productions [`steered_derivation`] can target, in the order its
/// selector bytes index them: every production a complete unit can contain.
pub fn steered_targets() -> Vec<Production> {
    Table::get()
        .targets
        .iter()
        .map(|(target, _)| *target)
        .collect()
}

/// Derive one complete unit from the real grammar table, steered by `data`.
///
/// The first byte (two bytes, little-endian, when there are more than 256
/// targets) selects the target production from [`steered_targets`]; the
/// derivation seeks it on its least-cost path. Each later byte steers one
/// decision on the way: which alternative of a choice, whether an optional
/// part is present, and whether a repetition adds another copy (at most
/// `MAX_EXTRA_COPIES` past its minimum). A choice steered while seeking
/// picks only among alternatives that still reach the target.
///
/// Once the bytes run out, the production nesting passes
/// [`MAX_STEERED_DEPTH`], or the unit reaches `MAX_STEERED_TOKENS` tokens,
/// every remaining decision takes its least-cost derivation, so every input
/// yields a finite, bounded unit. With no steering bytes the unit is the target's
/// [`covering_derivations`] entry.
pub fn steered_derivation(data: &[u8]) -> Derivation {
    let table = Table::get();
    let count = table.targets.len();
    let width = if count > 256 { 2 } else { 1 };
    let mut selector = [0u8; 2];
    for (slot, byte) in selector.iter_mut().zip(data.iter().take(width)) {
        *slot = *byte;
    }
    let index = usize::from(u16::from_le_bytes(selector)) % count;
    let rest = data.get(width..).unwrap_or(&[]);
    table.derive(index, &mut Steer::new(rest))
}

#[cfg(test)]
mod tests {
    use super::{covering_derivations, Steer, Table, MAX_STEERED_DEPTH};
    use ix_trace_rs::trace;

    /// QSL-2114: past [`MAX_STEERED_DEPTH`] steering stops while bytes
    /// remain. A derivation that starts at the cap takes no byte and is the
    /// target's least-cost unit, though the same bytes steer it from the
    /// root.
    #[trace("TC-903")]
    #[test]
    fn steering_stops_past_the_depth_cap_while_bytes_remain() {
        let bytes = [0xFF; 64];
        let mut steer = Steer::new(&bytes);
        steer.depth = MAX_STEERED_DEPTH;
        assert_eq!(steer.take(0), Some(0xFF));
        steer.depth = MAX_STEERED_DEPTH + 1;
        assert_eq!(steer.take(0), None);
        assert_eq!(steer.next, 1);

        let table = Table::get();
        let unsteered = covering_derivations();
        for (index, least_cost) in unsteered.iter().enumerate() {
            // The unit's own production is then at depth `MAX_STEERED_DEPTH + 1`.
            let mut capped = Steer::new(&bytes);
            capped.depth = MAX_STEERED_DEPTH;
            let derivation = table.derive(index, &mut capped);
            assert_eq!(capped.next, 0, "{:?}", least_cost.target);
            assert_eq!(derivation.source, least_cost.source);

            let mut root = Steer::new(&bytes);
            let steered = table.derive(index, &mut root);
            assert!(root.next > 0, "{:?}", least_cost.target);
            assert_ne!(steered.source, least_cost.source, "{:?}", least_cost.target);
        }
    }
}
