// SPDX-License-Identifier: AGPL-3.0-or-later
//! The hyper clause and step relation while checking and lowering (FR-400).
//!
//! A checked clause is the provider's `CheckedHyperClause` plus the FSL facts
//! the provider omits. Lowering needs what neither holds once published: the
//! name each condition slot was bound under and the compound units typing
//! formed. A draft carries all of it and is published once, with the claim
//! occurrence the package build assigns, as the provider record and its
//! [`HyperClauseFacts`]. A draft is never public.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_checked::model::hyper::{
    AtomSlot, CheckedAtomCondition, CheckedHyperClause, CheckedModelRelation, CheckedQuantifier,
    CheckedStepPredicate, CopyGroup, HyperForm, HyperIdentity, ObjectParameter, RelationExecution,
};
use filament_checked::model::observation::Observation;
use filament_checked::model::operation::OperationKey;
use filament_checked::model::temporal::{CheckedFormula, TemporalClaim, TemporalProfile};
use filament_checked::CheckedBody;
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::quantity::UnitTable;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use crate::check::hyper_clause::MatchPart;
use crate::check::source_facts::{HyperClauseFacts, RelationFacts};

/// What lowering reads of one `holds` atom's condition beside the provider's
/// record: the name each slot was bound under, the compound units typing
/// formed and the span of each model read.
#[derive(Debug, Default)]
pub(crate) struct AtomData {
    pub(crate) slot_names: Vec<String>,
    pub(crate) formed_units: UnitTable,
    pub(crate) read_spans: BTreeMap<Location, Span>,
}

/// What lowering reads of one `match` conjunct beside the provider's record.
#[derive(Debug, Default)]
pub(crate) struct ConjunctData {
    /// The name each slot of the condition was bound under.
    pub(crate) slot_names: Vec<String>,
    /// The compound units typing formed, which lowering keys.
    pub(crate) formed_units: UnitTable,
    /// The operation as the label writes it, for each distinct step read of
    /// the conjunct in order; `None` for a read of no argument.
    pub(crate) written: Vec<Option<String>>,
}

/// `group` restricted to the classes without fairness.
///
/// EN-1 can quotient only these classes: a fair variable must retain its own
/// slot throughout a concrete behaviour.
#[implements("FR-174-AC-5", "FR-400-AC-70")]
fn fairness_preserving_copy_group(
    quantifiers: &[CheckedQuantifier],
    group: &CopyGroup,
) -> CopyGroup {
    use filament_checked::construct;

    let fair = |name: &str| {
        quantifiers
            .iter()
            .any(|quantifier| quantifier.variable() == name && !quantifier.fairness().is_empty())
    };
    let classes: Vec<Vec<String>> = group
        .classes()
        .iter()
        .filter(|class| !class.iter().any(|name| fair(name)))
        .cloned()
        .collect();
    let kept = |position: usize| {
        quantifiers.get(position).is_some_and(|quantifier| {
            classes
                .iter()
                .any(|class| class.contains(&quantifier.variable().to_owned()))
        })
    };
    let generators = group
        .generators()
        .iter()
        .filter(|generator| kept(generator.first()))
        .map(|generator| {
            construct::copy_generator(
                generator.first(),
                generator.second(),
                generator.atoms().to_vec(),
            )
        })
        .collect();
    construct::copy_group(classes, generators)
}

/// A hyper clause over `behaviours` while checking and lowering.
#[derive(Debug)]
pub(crate) struct HyperClauseDraft {
    pub(crate) name: String,
    pub(crate) profile: TemporalProfile,
    pub(crate) quantifiers: Vec<CheckedQuantifier>,
    pub(crate) parameters: Vec<ObjectParameter>,
    pub(crate) align_skip: Vec<OperationKey>,
    pub(crate) formula: CheckedFormula,
    pub(crate) form: Option<HyperForm>,
    pub(crate) copy_group: CopyGroup,
    pub(crate) mu_universal: Vec<CheckedStepPredicate>,
    pub(crate) mu_existential: Vec<CheckedStepPredicate>,
    pub(crate) atom_slots: Vec<AtomSlot>,
    pub(crate) atoms: BTreeMap<usize, CheckedAtomCondition>,
    pub(crate) package_atoms: BTreeMap<usize, (NodeKey, usize)>,
    pub(crate) identity: HyperIdentity,
    pub(crate) claim: TemporalClaim,
    /// The authenticated model identity of each subject alias of a package
    /// form; a source clause keeps none.
    pub(crate) subject_models: Option<BTreeMap<String, Arc<str>>>,
    pub(crate) facts: HyperClauseFacts,
    pub(crate) atom_data: BTreeMap<usize, AtomData>,
    pub(crate) universal_data: Vec<ConjunctData>,
    pub(crate) existential_data: Vec<ConjunctData>,
}

impl HyperClauseDraft {
    /// The declared clause name.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// The one temporal profile the clause was checked under.
    pub(crate) fn profile(&self) -> TemporalProfile {
        self.profile
    }

    /// The quantifier prefix, in source order.
    pub(crate) fn quantifiers(&self) -> &[CheckedQuantifier] {
        &self.quantifiers
    }

    /// The object parameters, in source order.
    pub(crate) fn parameters(&self) -> &[ObjectParameter] {
        &self.parameters
    }

    /// The operations whose steps the traces skip when they align.
    pub(crate) fn align_skip(&self) -> &[OperationKey] {
        &self.align_skip
    }

    /// One entry per atom slot, in slot order (FR-487 "Atom slots").
    pub(crate) fn atom_slots(&self) -> &[AtomSlot] {
        &self.atom_slots
    }

    /// The checked body, over indexed atoms.
    pub(crate) fn body(&self) -> &CheckedFormula {
        &self.formula
    }

    /// The `match` conjuncts that read universal variables only.
    pub(crate) fn mu_universal(&self) -> &[CheckedStepPredicate] {
        &self.mu_universal
    }

    /// The `match` conjuncts that read an existential variable.
    pub(crate) fn mu_existential(&self) -> &[CheckedStepPredicate] {
        &self.mu_existential
    }

    /// What lowering reads of the `match` conjunct `index` of `part`.
    pub(crate) fn conjunct_data(&self, part: MatchPart, index: usize) -> Option<&ConjunctData> {
        match part {
            MatchPart::Universal => self.universal_data.get(index),
            MatchPart::Existential => self.existential_data.get(index),
        }
    }

    /// The provider record of this draft, assembled into a package at
    /// `occurrence` (`None` for a clause no package assembled), and its
    /// facts.
    pub(crate) fn publish(
        self,
        occurrence: Option<OccurrenceKey>,
    ) -> (CheckedHyperClause, HyperClauseFacts) {
        let fairness_preserving =
            fairness_preserving_copy_group(&self.quantifiers, &self.copy_group);
        (
            filament_checked::construct::checked_hyper_clause(
                self.name,
                self.profile,
                self.quantifiers,
                self.parameters,
                self.align_skip,
                self.formula,
                self.form,
                self.copy_group,
                self.mu_universal,
                self.mu_existential,
                self.atom_slots,
                self.atoms,
                self.package_atoms,
                self.identity,
                None,
                occurrence,
                self.claim,
                self.subject_models,
                fairness_preserving,
            ),
            self.facts,
        )
    }

    /// The distinct subject aliases, in order of first use.
    pub(crate) fn aliases(&self) -> &[String] {
        self.identity.aliases()
    }

    /// The span of the clause's declaration.
    pub(crate) fn span(&self) -> Span {
        self.facts.span
    }

    /// The checked condition of each `holds` atom with what lowering reads
    /// of it, by arena index.
    pub(crate) fn atom_conditions(
        &self,
    ) -> impl Iterator<Item = (usize, &CheckedAtomCondition, &AtomData)> {
        self.atoms.iter().filter_map(|(index, condition)| {
            self.atom_data
                .get(index)
                .map(|data| (*index, condition, data))
        })
    }

    /// Hand the compound units typing formed to lowering, which keys them.
    pub(crate) fn take_formed_units(&mut self) -> Vec<UnitTable> {
        let mut units = Vec::new();
        for data in self.atom_data.values_mut() {
            units.push(std::mem::take(&mut data.formed_units));
        }
        for data in self
            .universal_data
            .iter_mut()
            .chain(&mut self.existential_data)
        {
            units.push(std::mem::take(&mut data.formed_units));
        }
        units
    }
}

/// A step relation while checking and lowering.
#[derive(Debug)]
pub(crate) struct RelationDraft {
    pub(crate) name: String,
    pub(crate) executions: Vec<RelationExecution>,
    pub(crate) aliases: Vec<String>,
    pub(crate) typed_body: CheckedBody,
    pub(crate) parameters: Vec<(String, ValueType)>,
    pub(crate) component_reads: BTreeMap<Location, (usize, Observation)>,
    pub(crate) claim: TemporalClaim,
    /// The selected model alias of each execution, in source order.
    pub(crate) execution_aliases: Vec<String>,
    pub(crate) facts: RelationFacts,
}

impl RelationDraft {
    /// The draft of an already published relation, so a graph can finish its
    /// step relations again once an abstraction relation is bound.
    /// Its body and parameter types are copied under `exact`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of a copy.
    pub(crate) fn of_published(
        relation: &CheckedModelRelation,
        facts: &RelationFacts,
        exact: crate::check::exact_ops::Exact<'_>,
    ) -> Result<Self, filament_exact::Stop> {
        let (bounds, storage) = (exact.bounds(), exact.storage());
        Ok(Self {
            name: relation.name().to_owned(),
            executions: relation.executions().to_vec(),
            aliases: relation.aliases().to_vec(),
            typed_body: relation.body().checked_copy(bounds, storage)?,
            parameters: crate::check::declaration_copy::parameters(
                relation.parameters(),
                bounds,
                storage,
            )?,
            component_reads: relation.component_reads().clone(),
            claim: relation.claim().clone(),
            execution_aliases: relation.execution_aliases().to_vec(),
            facts: facts.clone(),
        })
    }

    /// The provider record of this draft, assembled at the step-relation
    /// node `identity` and claim `occurrence`, and its facts.
    pub(crate) fn publish(
        self,
        identity: Option<NodeKey>,
        occurrence: Option<OccurrenceKey>,
    ) -> (CheckedModelRelation, RelationFacts) {
        (
            filament_checked::construct::checked_model_relation(
                self.name,
                self.executions,
                self.aliases,
                self.typed_body,
                self.parameters,
                self.component_reads,
                self.claim,
                identity,
                occurrence,
                self.execution_aliases,
            ),
            self.facts,
        )
    }

    /// The span of the relation's declaration.
    pub(crate) fn span(&self) -> Span {
        self.facts.span
    }

    /// The selected model alias for each execution, in source order.
    pub(crate) fn execution_aliases(&self) -> &[String] {
        &self.execution_aliases
    }
}
