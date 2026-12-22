// SPDX-License-Identifier: AGPL-3.0-or-later
//! The identities companion's root model alias rows and their strict join.

use super::{BarePackage, IdentityFileRefusal, IdentityMember, ReadIdentityRows};
use crate::input_preparation::{InputPreparation, InputPreparationStop};
use crate::native_row::{self as charge, NativeLedger};
use filament_contract_model::{
    CheckedNodeKind, CheckedNodeOwner, CheckedPackageV2, ModelForm, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::Identifier;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ModelAliasRow {
    alias: String,
    model: String,
}

impl BarePackage<'_> {
    /// Resolve an authored alias to the canonical model identity it selects.
    ///
    /// # Errors
    /// The original native work or cancellation stop during the lookup.
    #[implements("FR-1039-AC-19")]
    pub fn model_for_alias(
        &self,
        alias: &Identifier,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<&str>, InputPreparationStop> {
        preparation.work(1)?;
        let Ok((supply, _)) = self.witness() else {
            return Ok(None);
        };
        for row in &supply.identities.model_aliases {
            preparation.work((row.alias.len().min(alias.as_str().len()) as u128) + 1)?;
            if row.alias == alias.as_str() {
                return Ok(Some(&row.model));
            }
        }
        Ok(None)
    }

    /// Resolve the authored alias selecting `model` to its source spelling.
    ///
    /// # Errors
    /// The original native work or cancellation stop during the lookup.
    #[implements("FR-1039-AC-19")]
    pub fn alias_for_model(
        &self,
        model: &str,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<&str>, InputPreparationStop> {
        preparation.work(1)?;
        let Ok((supply, _)) = self.witness() else {
            return Ok(None);
        };
        let mut selected: Option<&str> = None;
        for row in &supply.identities.model_aliases {
            preparation.work((row.model.len().min(model.len()) as u128) + 1)?;
            if row.model == model && selected.is_none_or(|alias| row.alias.as_str() < alias) {
                selected = Some(&row.alias);
            }
        }
        Ok(selected)
    }
}

impl ReadIdentityRows {
    #[implements("FR-531-AC-84")]
    pub(crate) fn with_model_aliases(
        mut self,
        aliases: &[(String, String)],
        budget: &mut NativeLedger<'_>,
    ) -> Result<Self, IdentityFileRefusal> {
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "identity-model-aliases",
        };
        if !aliases.is_empty() {
            charge::items(budget, locus, aliases.len())?;
            self.model_aliases.reserve_exact(aliases.len());
        }
        for (alias, model) in aliases {
            charge::text(budget, locus, alias)?;
            charge::text(budget, locus, model)?;
            self.model_aliases.push(ModelAliasRow {
                alias: alias.clone(),
                model: model.clone(),
            });
        }
        Ok(self)
    }

    #[implements("FR-531-AC-84")]
    pub(super) fn validate_model_aliases(
        &self,
        package: &CheckedPackageV2,
        budget: &mut NativeLedger<'_>,
    ) -> Result<(), IdentityFileRefusal> {
        let mut unique = BTreeSet::new();
        for (index, row) in self.model_aliases.iter().enumerate() {
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(index),
                form: "identity-model-aliases",
            };
            charge::work(budget, locus, (row.alias.len() as u128) + 1)?;
            charge::items(budget, locus, 1)?;
            let identifier =
                filament_exact::is_identifier(&row.alias, budget.bounds(), budget.owner())
                    .map_err(super::identity_stopped("identity-model-aliases"))?;
            if !identifier || !unique.insert(row.alias.as_str()) {
                return Err(IdentityFileRefusal::Malformed {
                    member: IdentityMember::ModelAliases,
                });
            }
            let mut joined = false;
            for node in &package.resolved_graph().nodes {
                charge::work(budget, locus, 1)?;
                let Some(CheckedNodeOwner::ModelRoot { identity }) = &node.owner else {
                    continue;
                };
                charge::work(
                    budget,
                    locus,
                    (identity.len().min(row.model.len()) as u128) + 1,
                )?;
                if identity.as_ref() == row.model
                    && package.node_kind(&node.node_id)
                        == Some(CheckedNodeKind::Model(ModelForm::ModelRoot))
                {
                    joined = true;
                    break;
                }
            }
            if !joined {
                return Err(IdentityFileRefusal::Unjoined {
                    member: IdentityMember::ModelAliases,
                    index,
                });
            }
        }
        Ok(())
    }
}
