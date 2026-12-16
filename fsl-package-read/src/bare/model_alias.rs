// SPDX-License-Identifier: AGPL-3.0-or-later
//! The identities companion's root model alias rows and their strict join.

use super::{BarePackage, IdentityFileRefusal, IdentityMember, ReadIdentityRows};
use crate::native_row as charge;
use filament_contract_model::{
    CheckedNodeKind, CheckedNodeOwner, CheckedPackageV2, ModelForm, NativeJoinBudget,
    NativeJoinLocus, NativeJoinLocusSource,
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
    #[implements("FR-1039-AC-19")]
    pub fn model_for_alias(&self, alias: &Identifier) -> Option<&str> {
        let (supply, _) = self.witness().ok()?;
        supply
            .identities
            .model_aliases
            .iter()
            .find(|row| row.alias == alias.as_str())
            .map(|row| row.model.as_str())
    }
}

impl ReadIdentityRows {
    #[implements("FR-531-AC-84")]
    pub(crate) fn with_model_aliases(
        mut self,
        aliases: &[(String, String)],
        budget: &mut NativeJoinBudget,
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
        budget: &mut NativeJoinBudget,
    ) -> Result<(), IdentityFileRefusal> {
        if self.model_aliases.is_empty() {
            return Ok(());
        }
        let parser = fsl_cst::ParserContext::new();
        let mut unique = BTreeSet::new();
        for (index, row) in self.model_aliases.iter().enumerate() {
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(index),
                form: "identity-model-aliases",
            };
            charge::work(budget, locus, (row.alias.len() as u128) + 1)?;
            charge::items(budget, locus, 1)?;
            if !parser.admits_identifier(&row.alias) || !unique.insert(row.alias.as_str()) {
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
