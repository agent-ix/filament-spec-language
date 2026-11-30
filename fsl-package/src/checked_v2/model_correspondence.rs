// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed projection of FR-081 model-correspondence flat terms (FR-400-AC-14).

use filament_contract_model::{
    CheckedModelCorrespondenceMember, CheckedNodeTag, CheckedPackageV2, CheckedTerm, LiteralKind,
};
use filament_exact::{EffectiveId, OriginalDeclarationKey};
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
pub(super) fn read(package: &CheckedPackageV2) -> Result<Vec<EffectiveDeclarationPreimage>, ()> {
    let mut rows = Vec::new();
    let graph = package.resolved_graph();
    for node in &graph.nodes {
        if node.node_tag.as_ref() != CheckedNodeTag::Correspondence.as_wire()
            || node.semantic_form.as_ref() != "model_correspondence"
        {
            continue;
        }
        let CheckedTerm::ModelCorrespondence {
            literal_types,
            members,
        } = &node.body
        else {
            return Err(());
        };
        let literal_kinds = literal_types
            .iter()
            .map(|type_id| {
                let type_node = graph
                    .nodes
                    .iter()
                    .find(|candidate| {
                        candidate.node_id == *type_id
                            && candidate.node_tag.as_ref() == CheckedNodeTag::ScalarType.as_wire()
                    })
                    .ok_or(())?;
                match type_node.semantic_form.as_ref() {
                    "integer" => Ok(LiteralKind::Integer),
                    "text" => Ok(LiteralKind::Text),
                    _ => Err(()),
                }
            })
            .collect::<Result<Vec<_>, ()>>()?;
        let mut cursor = Cursor {
            members: members.as_slice(),
            literal_kinds: &literal_kinds,
            at: 0,
        };
        let mut model_rows = Vec::new();
        for _ in 0..cursor.count_bounded()? {
            let preimage = cursor.preimage()?;
            preimage.validate_derivation().map_err(|_| ())?;
            model_rows.push(preimage);
        }
        if cursor.at != members.len() {
            return Err(());
        }
        let declarations = model_rows
            .iter()
            .cloned()
            .map(|preimage| ViewEntry {
                effective_id: preimage.identity(),
                preimage,
                visible: true,
            })
            .collect::<Vec<_>>();
        // Parent identities are meaningful only within the selected model
        // projection that emitted this node. Validate kind, owner and
        // original against that admitted selected-model declaration set.
        Links::new(&declarations).map_err(|_| ())?;
        rows.extend(model_rows);
    }
    rows.sort_by_key(EffectiveDeclarationPreimage::identity);
    if rows
        .windows(2)
        .any(|pair| pair[0].identity() == pair[1].identity())
    {
        return Err(());
    }
    Ok(rows)
}

struct Cursor<'a> {
    members: &'a [CheckedModelCorrespondenceMember],
    literal_kinds: &'a [LiteralKind],
    at: usize,
}

impl Cursor<'_> {
    fn next(&mut self) -> Result<(LiteralKind, &CheckedModelCorrespondenceMember), ()> {
        let term = self.members.get(self.at).ok_or(())?;
        self.at += 1;
        let type_ref = usize::try_from(term.type_ref).map_err(|_| ())?;
        let kind = *self.literal_kinds.get(type_ref).ok_or(())?;
        Ok((kind, term))
    }

    fn text(&mut self) -> Result<String, ()> {
        let (kind, literal) = self.next()?;
        if kind != LiteralKind::Text {
            return Err(());
        }
        literal.value.as_str().map(str::to_owned).ok_or(())
    }

    fn integer(&mut self) -> Result<usize, ()> {
        let (kind, literal) = self.next()?;
        if kind != LiteralKind::Integer {
            return Err(());
        }
        literal
            .value
            .as_str()
            .or_else(|| literal.value.number_text())
            .ok_or(())?
            .parse()
            .map_err(|_| ())
    }

    fn count(&mut self) -> Result<usize, ()> {
        self.integer()
    }

    fn count_bounded(&mut self) -> Result<usize, ()> {
        let count = self.count()?;
        if count > self.members.len().saturating_sub(self.at) {
            return Err(());
        }
        Ok(count)
    }

    #[ix_trace_rs::string_edge]
    fn optional_effective_id(&mut self) -> Result<Option<EffectiveId>, ()> {
        let marker = self.text()?;
        if marker == "none" {
            return Ok(None);
        }
        if marker != "some" {
            return Err(());
        }
        let mut depth = 1usize;
        loop {
            match self.text()?.as_str() {
                "some" => depth = depth.checked_add(1).ok_or(())?,
                "none" => break,
                _ => return Err(()),
            }
        }

        // The owner chain is encoded recursively but consumed iteratively:
        // one original key per `some`, from its innermost owner outward.
        let mut identity = None;
        for _ in 0..depth {
            let original = self.original_key()?;
            identity = Some(EffectiveId::new(identity, original));
        }
        Ok(identity)
    }

    fn original_key(&mut self) -> Result<OriginalDeclarationKey, ()> {
        Ok(OriginalDeclarationKey::new(self.text()?, self.text()?))
    }

    fn declaration(&mut self) -> Result<filament_checked::key::DeclarationKey, ()> {
        Ok(filament_checked::key::DeclarationKey {
            package: self.text()?,
            node: self.text()?,
        })
    }

    fn preimage(&mut self) -> Result<EffectiveDeclarationPreimage, ()> {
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
    fn fact(&mut self) -> Result<Fact, ()> {
        let ordinal = self.integer()?;
        let rule = match self.text()?.as_str() {
            RULE_QUALIFY_ID => RULE_QUALIFY,
            RULE_INHERIT_ID => RULE_INHERIT,
            RULE_SUBSET_ID => RULE_SUBSET,
            RULE_REDEFINE_ID => RULE_REDEFINE,
            _ => return Err(()),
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
