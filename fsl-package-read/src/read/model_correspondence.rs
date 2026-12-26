// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed projection of FR-081 model-correspondence flat terms (FR-400-AC-14).

use filament_contract_model::{
    CheckedModelCorrespondenceMember, CheckedNodeKind, CheckedNodeTag, CheckedPackageV2,
    CheckedTerm, LiteralKind, ScalarTypeForm,
};
use filament_exact::{Bounds, EffectiveId, OriginalDeclarationKey, Stop, StorageBudget};
use fsl_semantics::model::key::{
    EffectiveDeclarationPreimage, Fact, RULE_INHERIT, RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
};
use fsl_semantics::model::links::Links;
use fsl_semantics::model::normalize::ViewEntry;
use ix_trace_rs::implements;

/// Read the admitted `correspondence/model_correspondence` scalar sequences.
/// Members index a closed literal-type table; the referenced scalar type
/// determines whether each value is a text or integer in the preimage grammar.
/// Only admitted model-correspondence nodes are considered.
#[ix_trace_rs::string_edge]
#[implements("FR-400-AC-14", "FSpec-FR-322-AC-553")]
pub(super) fn read(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<EffectiveDeclarationPreimage>, Failure> {
    let mut rows = Vec::new();
    for node in package.graph().nodes() {
        if node.node_tag().as_ref() != CheckedNodeTag::Correspondence.as_wire()
            || node.semantic_form().as_ref()
                != filament_contract_model::CorrespondenceForm::ModelCorrespondence.as_wire()
        {
            continue;
        }
        let CheckedTerm::ModelCorrespondence {
            literal_types,
            members,
        } = node.resolved_body()
        else {
            return Err(Failure::Malformed);
        };
        let literal_kinds = literal_types
            .iter()
            .map(|type_id| match package.node_kind(type_id).ok_or(())? {
                CheckedNodeKind::ScalarType(ScalarTypeForm::Integer) => Ok(LiteralKind::Integer),
                CheckedNodeKind::ScalarType(ScalarTypeForm::Text) => Ok(LiteralKind::Text),
                _ => Err(()),
            })
            .collect::<Result<Vec<_>, ()>>()?;
        let mut cursor = Cursor {
            members: members.as_slice(),
            literal_kinds: &literal_kinds,
            at: 0,
            bounds,
            storage,
        };
        let mut model_rows = Vec::new();
        for _ in 0..cursor.count_bounded()? {
            let preimage = cursor.preimage()?;
            preimage.validate_derivation().map_err(|_| ())?;
            model_rows.push(preimage);
        }
        if cursor.at != members.len() {
            return Err(Failure::Malformed);
        }
        let mut declarations = Vec::with_capacity(model_rows.len());
        for preimage in &model_rows {
            declarations.push(ViewEntry {
                effective_id: preimage.identity(bounds, storage)?,
                preimage: preimage.clone(),
                visible: true,
            });
        }
        // Parent identities are meaningful only within the selected model
        // projection that emitted this node. Validate kind, owner and
        // original against that admitted selected-model declaration set.
        Links::new(&declarations).map_err(|_| ())?;
        for preimage in model_rows {
            rows.push((preimage.identity(bounds, storage)?, preimage));
        }
    }
    rows.sort_by(|(left, _), (right, _)| left.cmp(right));
    if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(Failure::Malformed);
    }
    Ok(rows.into_iter().map(|(_, preimage)| preimage).collect())
}

/// Why the correspondence rows were not read: a shape the grammar does not
/// admit, or the caller's stop.
pub(super) enum Failure {
    Malformed,
    Stopped(Stop),
}

impl From<()> for Failure {
    fn from((): ()) -> Self {
        Self::Malformed
    }
}

impl From<Stop> for Failure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

struct Cursor<'a> {
    members: &'a [CheckedModelCorrespondenceMember],
    literal_kinds: &'a [LiteralKind],
    at: usize,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl Cursor<'_> {
    fn next(&mut self) -> Result<(LiteralKind, &CheckedModelCorrespondenceMember), Failure> {
        let term = self.members.get(self.at).ok_or(())?;
        self.at += 1;
        let type_ref = usize::try_from(term.type_ref).map_err(|_| ())?;
        let kind = *self.literal_kinds.get(type_ref).ok_or(())?;
        Ok((kind, term))
    }

    fn text(&mut self) -> Result<String, Failure> {
        let (kind, literal) = self.next()?;
        if kind != LiteralKind::Text {
            return Err(Failure::Malformed);
        }
        literal.value.as_str().map(str::to_owned).ok_or(Failure::Malformed)
    }

    fn integer(&mut self) -> Result<usize, Failure> {
        let (kind, literal) = self.next()?;
        if kind != LiteralKind::Integer {
            return Err(Failure::Malformed);
        }
        literal
            .value
            .as_str()
            .or_else(|| literal.value.number_text())
            .ok_or(())?
            .parse()
            .map_err(|_| Failure::Malformed)
    }

    fn count(&mut self) -> Result<usize, Failure> {
        self.integer()
    }

    fn count_bounded(&mut self) -> Result<usize, Failure> {
        let count = self.count()?;
        if count > self.members.len().saturating_sub(self.at) {
            return Err(Failure::Malformed);
        }
        Ok(count)
    }

    #[ix_trace_rs::string_edge]
    #[implements("NFR-011-AC-4")]
    fn optional_effective_id(&mut self) -> Result<Option<EffectiveId>, Failure> {
        let marker = self.text()?;
        if marker == "none" {
            return Ok(None);
        }
        if marker != "some" {
            return Err(Failure::Malformed);
        }
        let mut depth = 1usize;
        loop {
            match self.text()?.as_str() {
                "some" => depth = depth.checked_add(1).ok_or(())?,
                "none" => break,
                _ => return Err(Failure::Malformed),
            }
        }

        // The owner chain is encoded recursively but consumed iteratively:
        // one original key per `some`, from its innermost owner outward.
        let (bounds, storage) = (self.bounds, self.storage);
        EffectiveId::from_chain((0..depth).map(|_| self.original_key()), bounds, storage)
    }

    fn original_key(&mut self) -> Result<OriginalDeclarationKey, Failure> {
        let (package, node) = (self.text()?, self.text()?);
        Ok(crate::exact::original_key(&package, &node, self.bounds, self.storage)?)
    }

    fn declaration(&mut self) -> Result<filament_checked::key::DeclarationKey, Failure> {
        Ok(filament_checked::key::DeclarationKey {
            package: self.text()?,
            node: self.text()?,
        })
    }

    fn preimage(&mut self) -> Result<EffectiveDeclarationPreimage, Failure> {
        let owner_effective_type = self.optional_effective_id()?;
        let original = self.declaration()?;
        let fact_count = self.count_bounded()?;
        let mut derivation = Vec::with_capacity(fact_count);
        for _ in 0..fact_count {
            derivation.push(self.fact()?);
        }
        Ok(EffectiveDeclarationPreimage {
            owner_effective_type,
            original,
            derivation,
        })
    }

    #[ix_trace_rs::string_edge]
    fn fact(&mut self) -> Result<Fact, Failure> {
        let ordinal = self.integer()?;
        let rule = match self.text()?.as_str() {
            RULE_QUALIFY_ID => RULE_QUALIFY,
            RULE_INHERIT_ID => RULE_INHERIT,
            RULE_SUBSET_ID => RULE_SUBSET,
            RULE_REDEFINE_ID => RULE_REDEFINE,
            _ => return Err(Failure::Malformed),
        };
        let input_count = self.count_bounded()?;
        let mut inputs = Vec::with_capacity(input_count);
        for _ in 0..input_count {
            inputs.push(self.declaration()?);
        }
        let parent = self.optional_effective_id()?;
        Ok(Fact {
            ordinal,
            rule,
            inputs,
            parent,
        })
    }
}

const RULE_QUALIFY_ID: &str = "filament.model.normalize.qualify/v1";
const RULE_INHERIT_ID: &str = "filament.model.normalize.inherit/v2";
const RULE_SUBSET_ID: &str = "filament.model.normalize.subset/v2";
const RULE_REDEFINE_ID: &str = "filament.model.normalize.redefine/v2";

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// The bytes allocated to read an identity of `links` declarations.
    fn bytes_to_read(links: usize) -> u64 {
        let mut texts = vec!["some".to_owned(); links];
        texts.push("none".to_owned());
        for level in 0..links {
            texts.extend(["p".to_owned(), format!("n{level:06}")]);
        }
        let row = |text| serde_json::json!({"type_ref": 0, "value": text});
        let members: Vec<CheckedModelCorrespondenceMember> =
            serde_json::from_value(texts.into_iter().map(row).collect())
                .expect("the rows are members");
        let (bounds, storage) = crate::term_scan::deep::limits();
        let mut cursor = Cursor {
            members: &members,
            literal_kinds: &[LiteralKind::Text],
            at: 0,
            bounds: &bounds,
            storage: &storage,
        };
        let mut read = None;
        let measured = allocation_counter::measure(|| {
            read = cursor.optional_effective_id().ok().flatten();
        });
        assert_eq!(read.expect("the chain reads").owner_chain().len(), links);
        measured.bytes_total
    }

    #[trace("NFR-011-AC-4")]
    #[test]
    fn reading_an_owner_chain_from_rows_allocates_in_proportion_to_its_length() {
        let _ = allocation_counter::measure(|| {});
        let (short, long) = (bytes_to_read(256), bytes_to_read(1024));
        assert!(long < 6 * short, "{short} bytes became {long}");
    }
}
