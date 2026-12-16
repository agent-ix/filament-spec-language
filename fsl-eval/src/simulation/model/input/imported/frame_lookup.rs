// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepay the pinned operation resolver without taking over its selection rule.

use std::mem::size_of;

use filament_checked::model::operation::{OperationDeclaration, OperationLookup, OperationTable};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{EffectiveId, OriginalDeclarationKey};
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_semantics::model::observation::ModelView;
use ix_trace_rs::implements;

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "frame-effective-operation",
};

#[derive(Default)]
struct Rows {
    owners: u128,
    declarations_work: u128,
    named: u128,
    /// Upper bound for one comparison or copy, including all identity bytes.
    identity: u128,
}

impl Rows {
    // An ancestry query checks equality, reads two ordered identity indexes,
    // and searches one array of ancestor positions. Each index has at most
    // one entry per admitted owner. Include one step around each search.
    fn conformance_work(&self) -> u128 {
        let index = self.owners.saturating_add(1);
        let lookup = index.saturating_mul(self.identity.saturating_add(1));
        lookup
            .saturating_mul(2)
            .saturating_add(index)
            .saturating_add(self.identity)
            .saturating_add(1)
    }

    fn bound(&self) -> (u128, u128) {
        let paired = self.named.saturating_mul(self.named);
        // The outer scan visits every owner table row. Resolving one row
        // copies keys for the object lookup and its conformance query.
        let owner_lookup = self
            .owners
            .saturating_add(1)
            .saturating_mul(self.identity.saturating_add(1));
        let owner_work = owner_lookup
            .saturating_add(self.conformance_work())
            .saturating_add(self.identity.saturating_mul(3))
            .saturating_add(1);
        // Each pair checks inequality and can copy both keys for conformance.
        let pair_work = self
            .conformance_work()
            .saturating_add(self.identity.saturating_mul(3))
            .saturating_add(1);
        // All candidates may survive. Charge the three growing vectors
        // (candidates, nearest, ambiguous owners), including capacity growth.
        let vector_slots = self.named.saturating_mul(3 * 8);
        let vector_bytes =
            vector_slots.saturating_mul(size_of::<(EffectiveId, &OperationDeclaration)>() as u128);
        let copies = self
            .owners
            .saturating_mul(3)
            .saturating_add(paired.saturating_mul(2))
            .saturating_add(self.named.saturating_mul(3));
        let work = self
            .owners
            .saturating_mul(owner_work)
            .saturating_add(self.declarations_work)
            .saturating_add(paired.saturating_mul(pair_work))
            .saturating_add(self.named.saturating_mul(self.identity.saturating_mul(3)))
            .saturating_add(vector_slots);
        let storage = copies
            .saturating_mul(self.identity)
            .saturating_add(vector_slots)
            .saturating_add(vector_bytes);
        (work, storage)
    }
}

#[implements("FR-1039-AC-19", "FR-940-AC-76")]
fn identity_size(
    identity: &EffectiveId,
    preparation: &mut InputPreparation<'_>,
) -> Result<u128, InputPreparationFailure> {
    let mut bound = 1_u128;
    for key in identity.owner_chain() {
        preparation.work(1)?;
        let component = key.package().len() as u128 + key.node().len() as u128;
        // One chain entry and two strings, with their ownership/copy units.
        bound = bound.saturating_add(component + size_of::<OriginalDeclarationKey>() as u128 + 4);
    }
    Ok(bound)
}

#[implements("FR-1039-AC-19", "FR-940-AC-76")]
pub(super) fn resolve<'a>(
    table: &'a OperationTable,
    types: &TypeEnvironment,
    views: &[ModelView],
    context: &EffectiveId,
    name: &str,
    preparation: &mut InputPreparation<'_>,
) -> Result<OperationLookup<'a>, InputPreparationFailure> {
    preparation.at_locus(LOCUS, |preparation| {
        preparation.work(1)?;
        let mut rows = Rows {
            identity: identity_size(context, preparation)?,
            ..Rows::default()
        };
        // Bound the type environment's indexes. Count the original table's
        // normalized view identities as well: for example, an operation-owning
        // persistence interface can lack an object entry at runtime. The
        // resolver still visits that owner, then skips its declarations.
        for owner in types.object_types() {
            preparation.work(1)?;
            rows.owners = rows.owners.saturating_add(1);
            rows.identity = rows
                .identity
                .max(identity_size(owner.key_ref(), preparation)?);
        }
        let mut table_rows = 0_u128;
        for view in views {
            preparation.work(1)?;
            for identity in view.view.type_identities().values() {
                preparation.work(1)?;
                table_rows = table_rows.saturating_add(1);
                rows.identity = rows.identity.max(identity_size(identity, preparation)?);
            }
        }
        rows.owners = rows.owners.max(table_rows);
        for owner in types.object_types() {
            preparation.work(1)?;
            // Each tree key is encountered at most once in a borrowed lookup.
            preparation.work(rows.owners.saturating_add(1).saturating_mul(rows.identity))?;
            let owner = preparation.copy_effective(owner.key_ref())?;
            for operation in table.declared_by(owner) {
                let compared = 1 + name.len().min(operation.name().len()) as u128;
                preparation.work(compared)?;
                rows.declarations_work = rows.declarations_work.saturating_add(compared);
                if operation.name() == name {
                    rows.named = rows.named.saturating_add(1);
                }
            }
        }
        let (work, storage) = rows.bound();
        preparation.work(work)?;
        preparation.storage(storage, storage)?;
        let context = preparation.copy_effective(context)?;
        preparation.work(0)?;
        Ok(table.resolve(types, context, name))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::construct::{declare_operations, operation_declaration};
    use filament_checked::model::domain_package::OperationEffect;
    use filament_contract_model::NativeJoinBudget;
    use filament_exact::Cancel;
    use filament_semantic_value::declaration::ObjectTypeDeclaration;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1039-AC-19", "FR-940-AC-76")]
    fn prepaid_resolver_bound_covers_every_pair_of_incomparable_candidates() {
        let key = |name| EffectiveId::new(None, OriginalDeclarationKey::new("test", name));
        let parents = [key("A"), key("B"), key("C")];
        let context = key("D");
        let types = TypeEnvironment::new(
            [],
            parents
                .iter()
                .map(|parent| {
                    ObjectTypeDeclaration::new(parent.clone(), parent.original().node(), Vec::new())
                })
                .chain(
                    [ObjectTypeDeclaration::new(context.clone(), "D", Vec::new())
                        .with_supertypes(parents.to_vec())],
                ),
        )
        .unwrap();
        let mut table = OperationTable::default();
        for parent in &parents {
            let declaration =
                operation_declaration("go", Vec::new(), None, OperationEffect::default());
            declare_operations(&mut table, parent.clone(), vec![declaration]);
        }
        // All three distinct declaring types are on the selecting context's
        // ancestry and incomparable to each other. For this input the
        // resolver's inner scan cannot short-circuit for any candidate.
        let mut conformance_steps = 0_u128;
        let mut visit = || {
            conformance_steps += 1;
            Ok::<_, std::convert::Infallible>(())
        };
        for parent in &parents {
            assert!(types
                .conforms_with_work_ref(&context, parent, &mut visit)
                .unwrap());
            for other in &parents {
                if parent != other {
                    assert!(!types
                        .conforms_with_work_ref(other, parent, &mut visit)
                        .unwrap());
                }
            }
        }
        let owner_rows = parents.len() as u128;
        let actual_pair_visits = owner_rows * owner_rows;
        let actual_candidate_slots = 3 * owner_rows;
        let (bound_work, bound_storage) = Rows {
            owners: 4,
            named: owner_rows,
            declarations_work: 3 * owner_rows,
            identity: 64,
        }
        .bound();
        assert!(bound_work >= owner_rows + actual_pair_visits + conformance_steps);
        assert!(bound_storage >= actual_candidate_slots * size_of::<EffectiveId>() as u128);
        let cancel = Cancel::new();
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let mut preparation = InputPreparation::new(Some(&mut budget), &cancel, LOCUS);
        let resolution = resolve(&table, &types, &[], &context, "go", &mut preparation).unwrap();
        let OperationLookup::Ambiguous(owners) = resolution else {
            panic!("all three real candidates must reach the provider ambiguity result");
        };
        assert_eq!(owners, parents);
        assert!(
            u128::from(budget.consumed().work)
                >= owner_rows + actual_pair_visits + conformance_steps
        );
        assert!(
            u128::from(budget.consumed().storage)
                >= actual_candidate_slots * size_of::<EffectiveId>() as u128
        );
    }
}
