// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-995 declaration normalization for FR-230's source and bare clock paths.
//! Source handles are resolved against the checked declaration that owns them;
//! a short member spelling is resolved only in its actual declaring row.

use std::collections::BTreeMap;

use crate::model::fault::clock_declaration as fault;
use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, Identifier, NodeKey, SemanticStop, Stop, StorageBudget};
use filament_semantic_value::catalog::InternalFault;
use ix_trace_rs::implements;

use crate::model::clock_reference::identity::DeclarationScope;
use crate::model::clock_reference::identity::PlaceTemplate;
use crate::value::identity::SourceOwner;

mod admission;

/// One actual named member's original declaration, before URI normalization.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum OriginalClockMemberOrigin {
    /// An inline member of an authenticated source declaration.
    Source {
        /// The original declaring unit.
        owner: SourceOwner,
        /// The original qualified type and member name.
        qualified_name: Vec<Identifier>,
    },
    /// A member of an admitted original model declaration.
    Model {
        /// The actual original member key, independent of import aliases.
        declaration: DeclarationKey,
    },
}

/// The ordered original named members along a checked clock path.
/// Tuple positions, cases and collection coordinates belong to the template.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ClockDeclarationOrigin(pub Vec<OriginalClockMemberOrigin>);

/// Distinct authenticated declarations claiming one full normalized template.
#[derive(Clone, Debug, Eq, Hash, PartialEq, thiserror::Error)]
#[error("clock declarations {first:?} and {second:?} have one normalized identity")]
pub struct ClockDeclarationCollision {
    /// The first original declaration chain.
    pub first: ClockDeclarationOrigin,
    /// The competing original declaration chain.
    pub second: ClockDeclarationOrigin,
}

/// Competing original declarations for one checked declaring-type context.
#[derive(Clone, Debug, Eq, Hash, PartialEq, thiserror::Error)]
#[error("clock ownership is ambiguous between {first:?} and {second:?}")]
pub struct ClockDeclarationAmbiguity {
    /// The first authenticated candidate.
    pub first: OriginalClockMemberOrigin,
    /// The competing authenticated candidate.
    pub second: OriginalClockMemberOrigin,
}

/// Declaration resolution preserves user ambiguity separately from a broken
/// checked-path invariant.
#[derive(Clone, Debug, thiserror::Error)]
pub enum ClockDeclarationResolutionError {
    /// Complete declaration context has competing authenticated origins.
    #[error(transparent)]
    Ambiguous(Box<ClockDeclarationAmbiguity>),
    /// An admitted path no longer agrees with its declaration metadata.
    #[error("clock declaration invariant: {0:?}")]
    Fault(InternalFault),
    /// The caller's bounds or storage stopped the resolution.
    #[error("clock declaration resolution stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ClockDeclarationResolutionError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<ClockDeclarationAmbiguity> for ClockDeclarationResolutionError {
    fn from(ambiguity: ClockDeclarationAmbiguity) -> Self {
        Self::Ambiguous(Box::new(ambiguity))
    }
}

impl From<InternalFault> for ClockDeclarationResolutionError {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

/// One run-local checked place joined to its route-neutral declaration.
/// The run key indexes this context only and is never persisted in an ID.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockRunPlace {
    /// Actual checked owner type used for the existing conformance check.
    pub owner: filament_exact::EffectiveId,
    /// Shared normalized original declaration and full typed path.
    pub template: std::sync::Arc<PlaceTemplate>,
}

/// Validated static clock declarations, independent of runtime populations.
#[derive(Clone, Debug, Default)]
pub struct ClockDeclarationTable {
    entries: std::sync::Arc<BTreeMap<PlaceTemplate, ClockDeclarationOrigin>>,
    source_declarations: std::sync::Arc<SourceDeclarations>,
    run_places: std::sync::Arc<BTreeMap<NodeKey, ClockRunPlace>>,
}

impl ClockDeclarationTable {
    /// Build atomically, collapsing repeated views of the same original
    /// declaration and refusing distinct origins with one scoped template.
    pub fn from_entries(
        entries: impl IntoIterator<Item = (PlaceTemplate, ClockDeclarationOrigin)>,
    ) -> Result<Self, ClockDeclarationCollision> {
        let mut table = BTreeMap::new();
        for (template, origin) in entries {
            match table.entry(template) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(origin);
                }
                std::collections::btree_map::Entry::Occupied(entry) if entry.get() == &origin => {}
                std::collections::btree_map::Entry::Occupied(entry) => {
                    return Err(ClockDeclarationCollision {
                        first: entry.get().clone(),
                        second: origin,
                    });
                }
            }
        }
        Ok(Self {
            entries: std::sync::Arc::new(table),
            source_declarations: std::sync::Arc::default(),
            run_places: std::sync::Arc::default(),
        })
    }

    /// Attach only actual checked run nodes already represented in this
    /// atomic declaration table; no allocation key becomes declaration data.
    pub fn with_run_places(
        mut self,
        places: impl IntoIterator<Item = (NodeKey, filament_exact::EffectiveId, PlaceTemplate)>,
    ) -> Result<Self, InternalFault> {
        let mut run_places = BTreeMap::new();
        for (node, owner, template) in places {
            if !self.entries.contains_key(&template) {
                return Err(fault("run-place-has-an-admitted-original-declaration"));
            }
            let place = ClockRunPlace {
                owner,
                template: std::sync::Arc::new(template),
            };
            if let Some(previous) = run_places.insert(node, place.clone()) {
                if previous != place {
                    return Err(fault("checked-run-place-has-one-declaration"));
                }
            }
        }
        self.run_places = std::sync::Arc::new(run_places);
        Ok(self)
    }

    /// The original declared place selected by this run's actual checked key.
    pub fn run_place(&self, node: &NodeKey) -> Option<&ClockRunPlace> {
        self.run_places.get(node)
    }

    /// Actual checked places and their existing owner-conformance authority.
    pub fn run_places(&self) -> impl Iterator<Item = (&NodeKey, &ClockRunPlace)> {
        self.run_places.iter()
    }

    /// The authenticated origin of a full scoped declaration template.
    pub fn origin(&self, template: &PlaceTemplate) -> Option<&ClockDeclarationOrigin> {
        self.entries.get(template)
    }

    /// Each unique declaration in canonical template order.
    pub fn entries(&self) -> impl Iterator<Item = (&PlaceTemplate, &ClockDeclarationOrigin)> {
        self.entries.iter()
    }

    /// Attach the original declaration context used by this route's checked
    /// factory, including original population-key correspondences.
    pub fn with_source_declarations(mut self, declarations: SourceDeclarations) -> Self {
        self.source_declarations = std::sync::Arc::new(declarations);
        self
    }

    /// Original source provenance used to authenticate population scopes.
    pub fn source_declarations(&self) -> &SourceDeclarations {
        &self.source_declarations
    }

    /// Whether a clone retains the same immutable declaration storage.
    #[cfg(feature = "test-support")]
    pub fn shares_storage_for_test(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.entries, &other.entries)
            && std::sync::Arc::ptr_eq(&self.source_declarations, &other.source_declarations)
    }
}

/// Original declaration facts read from checking or an admitted package.
/// This value is not an authentication capability for caller-supplied names.
#[derive(Clone, Debug)]
pub struct SourceDeclarationFact {
    /// The declaration's retained SourceOwner.
    pub owner: SourceOwner,
    /// Transient checked node used only to join actual declaration facts.
    pub node: NodeKey,
    /// Original qualified declaration name, not an import alias.
    pub name: Vec<Identifier>,
    /// Model normalization's original declaration key, when it has one.
    pub original: Option<DeclarationKey>,
}

/// Authenticated source declaration correspondences from one checked graph.
#[derive(Clone, Debug, Default)]
pub struct SourceDeclarations {
    packages: BTreeMap<String, String>,
    checked_nodes: BTreeMap<String, String>,
    namespaces: BTreeMap<String, (String, String)>,
    declarations: BTreeMap<DeclarationKey, DeclarationScope>,
    node_scopes: BTreeMap<NodeKey, DeclarationScope>,
    model_scopes: BTreeMap<NodeKey, DeclarationScope>,
    original_nodes: BTreeMap<NodeKey, OriginalClockMemberOrigin>,
    original_declarations: BTreeMap<DeclarationKey, Vec<OriginalClockMemberOrigin>>,
}

impl SourceDeclarations {
    /// Original declaration scopes for storage and accounting regressions.
    #[cfg(feature = "test-support")]
    pub fn declarations_for_test(&self) -> &BTreeMap<DeclarationKey, DeclarationScope> {
        &self.declarations
    }

    /// Retain original model declarations from their actual checked nodes.
    /// A retained SourceOwner remains authoritative for a source-owned node.
    pub fn with_model_declarations(
        mut self,
        declarations: impl IntoIterator<Item = (NodeKey, DeclarationKey)>,
    ) -> Self {
        for (node, declaration) in declarations {
            if !self.node_scopes.contains_key(&node) {
                self.model_scopes.insert(
                    node,
                    DeclarationScope::Model {
                        identity: declaration.package,
                        declaration: declaration.node,
                    },
                );
            }
        }
        self
    }

    /// Normalize facts supplied by the checked-source or sealed-package
    /// adapter. Both routes retain source authority before rewriting URIs.
    /// Checked node spellings are rendered under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop of rendering a node is the outer result; the inner
    /// result keeps the InternalFault separate and unchanged.
    pub fn from_facts(
        facts: impl IntoIterator<Item = SourceDeclarationFact>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Self, InternalFault>, Stop> {
        Self::from_facts_located(facts, bounds, storage).map_err(|failure| failure.stop)
    }

    /// As [`Self::from_facts`], retaining the index of the fact whose node
    /// spelling encountered the first stop.
    ///
    /// # Errors
    /// The kernel stop and the zero-based source declaration fact index whose
    /// spelling was being retained when it occurred.
    #[implements("FR-621-AC-52")]
    pub fn from_facts_located(
        facts: impl IntoIterator<Item = SourceDeclarationFact>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Self, InternalFault>, SourceDeclarationStop> {
        let mut result = Self::default();
        for (index, fact) in facts.into_iter().enumerate() {
            let origin = OriginalClockMemberOrigin::Source {
                owner: fact.owner.clone(),
                qualified_name: fact.name.clone(),
            };
            result
                .original_nodes
                .insert(fact.node.clone(), origin.clone());
            let declaration = declaration_uri(&fact.owner, &fact.name);
            let scope = DeclarationScope::Source {
                authority: fact.owner.authority().to_owned(),
                identity: fact.owner.identity().to_owned(),
                declaration: declaration.clone(),
            };
            if let Some(original) = fact.original {
                result
                    .original_declarations
                    .entry(original.clone())
                    .or_default()
                    .push(origin);
                let namespace = (
                    fact.owner.authority().to_owned(),
                    fact.owner.identity().to_owned(),
                );
                match result.namespaces.entry(original.package.clone()) {
                    std::collections::btree_map::Entry::Vacant(entry) => {
                        entry.insert(namespace);
                    }
                    std::collections::btree_map::Entry::Occupied(entry)
                        if entry.get() == &namespace => {}
                    std::collections::btree_map::Entry::Occupied(_) => {
                        return Ok(Err(fault("source-package-has-one-authenticated-owner")));
                    }
                }
                result
                    .packages
                    .insert(original.package.clone(), fact.owner.identity().to_owned());
                result.declarations.insert(original, scope.clone());
            }
            result
                .checked_nodes
                .insert(
                    node_text(&fact.node, bounds, storage).map_err(|stop| {
                        SourceDeclarationStop { stop, index }
                    })?,
                    declaration,
                );
            result.node_scopes.insert(fact.node, scope);
        }
        Ok(Ok(result))
    }

    /// Original provenance of an actual checked declaration node, retaining
    /// SourceOwner priority over selected-model provenance.
    pub fn declaration_scope_for_node(&self, node: &NodeKey) -> Option<&DeclarationScope> {
        match admission::node_scope(self, node, &mut admission::Plain) {
            Ok(scope) => scope,
            Err(never) => match never {},
        }
    }

    /// Resolve an exact original declaration scope to its retained node when
    /// that scope identifies one node unambiguously. The caller must still
    /// verify the node's role in its own checked or admitted package.
    pub fn node_for_scope(&self, scope: &DeclarationScope) -> Option<&NodeKey> {
        let mut matching = self
            .node_scopes
            .iter()
            .chain(&self.model_scopes)
            .filter_map(|(node, candidate)| (candidate == scope).then_some(node));
        let node = matching.next()?;
        matching.next().is_none().then_some(node)
    }

    /// The same unambiguous original-node lookup, admitting each scope and
    /// UTF-8 byte comparison through the caller's existing work owner.
    ///
    /// # Errors
    /// The caller's original work or cancellation refusal.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn node_for_scope_with_work<E>(
        &self,
        scope: &DeclarationScope,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&NodeKey>, E> {
        fn text<E>(
            left: &str,
            right: &str,
            work: &mut impl FnMut(u64) -> Result<(), E>,
        ) -> Result<bool, E> {
            work(1)?;
            if left.len() != right.len() {
                return Ok(false);
            }
            for (left, right) in left.bytes().zip(right.bytes()) {
                work(1)?;
                if left != right {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        fn equal<E>(
            left: &DeclarationScope,
            right: &DeclarationScope,
            work: &mut impl FnMut(u64) -> Result<(), E>,
        ) -> Result<bool, E> {
            work(1)?;
            match (left, right) {
                (
                    DeclarationScope::Source {
                        authority: la,
                        identity: li,
                        declaration: ld,
                    },
                    DeclarationScope::Source {
                        authority: ra,
                        identity: ri,
                        declaration: rd,
                    },
                ) => Ok(text(la, ra, work)? && text(li, ri, work)? && text(ld, rd, work)?),
                (
                    DeclarationScope::Model {
                        identity: li,
                        declaration: ld,
                    },
                    DeclarationScope::Model {
                        identity: ri,
                        declaration: rd,
                    },
                ) => Ok(text(li, ri, work)? && text(ld, rd, work)?),
                (DeclarationScope::Source { .. }, DeclarationScope::Model { .. })
                | (DeclarationScope::Model { .. }, DeclarationScope::Source { .. }) => Ok(false),
            }
        }
        let mut found = None;
        for (node, candidate) in self.node_scopes.iter().chain(&self.model_scopes) {
            work(1)?;
            if equal(candidate, scope, work)? {
                if found.is_some() {
                    return Ok(None);
                }
                found = Some(node);
            }
        }
        Ok(found)
    }

    /// The original source scope attached to this actual checked node.
    /// Callers may not replace an absent join by a global short-name match.
    pub fn node_scope(&self, node: &NodeKey) -> Option<&DeclarationScope> {
        self.node_scopes.get(node)
    }

    /// Resolve the complete type identity already carried by a checked
    /// resolution row against actual declaration metadata. Distinct scopes
    /// sharing a rendering are refused rather than selected by map order.
    /// Checked node spellings are rendered under the caller's bounds.
    ///
    /// # Errors
    /// An ambiguity or invariant fault, or the kernel stop of rendering.
    pub fn row_scope(
        &self,
        text: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<DeclarationScope>, ClockDeclarationResolutionError> {
        let mut joined = None;
        for (node, scope) in self.node_scopes.iter().chain(&self.model_scopes) {
            if node.to_identity_text(bounds, storage)?.as_str() == text {
                retain_scope(&mut joined, scope, self.node_origin(node, scope)?)?;
            }
        }
        if joined.is_some() {
            return Ok(joined.map(|(scope, _)| scope));
        }
        let mut original = None;
        for (key, scope) in &self.declarations {
            if key.node == text {
                let origins = self
                    .original_declarations
                    .get(key)
                    .ok_or_else(|| fault("original-declaration-retains-raw-provenance"))?;
                for origin in origins {
                    retain_scope(&mut original, scope, origin.clone())?;
                }
            }
        }
        if original.is_some() {
            return Ok(original.map(|(scope, _)| scope));
        }
        let normalized = self.text(text);
        let mut found = None;
        for (node, scope) in self.node_scopes.iter().chain(&self.model_scopes) {
            let declaration = match scope {
                DeclarationScope::Source { declaration, .. }
                | DeclarationScope::Model { declaration, .. } => declaration,
            };
            if declaration == &normalized {
                retain_scope(&mut found, scope, self.node_origin(node, scope)?)?;
            }
        }
        Ok(found.map(|(scope, _)| scope))
    }

    fn node_origin(
        &self,
        node: &NodeKey,
        scope: &DeclarationScope,
    ) -> Result<OriginalClockMemberOrigin, InternalFault> {
        match scope {
            DeclarationScope::Source { .. } => self
                .original_nodes
                .get(node)
                .cloned()
                .ok_or_else(|| fault("source-declaration-retains-raw-provenance")),
            DeclarationScope::Model {
                identity,
                declaration,
            } => Ok(OriginalClockMemberOrigin::Model {
                declaration: DeclarationKey {
                    package: identity.clone(),
                    node: declaration.clone(),
                },
            }),
        }
    }

    /// Normalize the actual checked rows supplied by either route through
    /// the same original-declaration resolver and path normalizer.
    ///
    /// # Errors
    /// An ambiguity or invariant fault, or the kernel stop of rendering a
    /// checked node under the caller's bounds.
    pub fn clock_template_rows(
        &self,
        steps: &[filament_checked::model::timed::ClockPlaceStep],
        rows: &[crate::model::clock_reference::PlaceRow],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<PlaceTemplate, ClockDeclarationResolutionError> {
        let first = rows
            .first()
            .ok_or_else(|| fault("clock-field-has-a-resolved-path"))?;
        let scope = self
            .row_scope(&first.declaring_type, bounds, storage)?
            .ok_or_else(|| fault("clock-field-has-original-declaring-scope"))?;
        super::path::normalize(
            scope,
            steps,
            rows,
            |text| self.text(text),
            |declaring, member| self.member(declaring, member).map_err(Into::into),
            |text| self.row_scope(text, bounds, storage),
        )
    }

    /// Recover the same original inline member chain from either route's
    /// checked steps and resolution rows, without a second provenance join.
    /// Member identifiers are built under the caller's bounds and storage.
    ///
    /// # Errors
    /// An ambiguity or invariant fault of the declaration join, or the kernel
    /// stop of building a member identifier.
    #[ix_trace_rs::string_edge]
    pub fn clock_origin_rows(
        &self,
        steps: &[filament_checked::model::timed::ClockPlaceStep],
        rows: &[crate::model::clock_reference::PlaceRow],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ClockDeclarationOrigin, ClockDeclarationResolutionError> {
        if steps.len() != rows.len() {
            return Err(fault("clock-path-and-resolution-rows-correspond").into());
        }
        let mut members = Vec::new();
        for (step, row) in steps.iter().zip(rows) {
            let filament_checked::model::timed::ClockPlaceStep::Field(name) = step else {
                continue;
            };
            if super::identity::Decimal::new(name).is_ok() {
                continue;
            }
            let mut declaring = row.declaring_type.as_str();
            while let Some(payload) = declaring
                .strip_prefix("Option<")
                .and_then(|value| value.strip_suffix('>'))
            {
                declaring = payload;
            }
            let mut original = None;
            for (node, origin) in &self.original_nodes {
                if node.to_identity_text(bounds, storage)?.as_str() == declaring {
                    retain_original(&mut original, origin)?;
                }
            }
            for (key, origins) in &self.original_declarations {
                if key.node == declaring {
                    for origin in origins {
                        retain_original(&mut original, origin)?;
                    }
                }
            }
            if original.is_none() {
                // Emitted rows carry the full original declaration URI rather
                // than its transient structural handle. Resolve that URI
                // against authenticated metadata, then retain every matching
                // original owner/name fact; distinct origins still refuse.
                if let Some(scope) = self.row_scope(declaring, bounds, storage)? {
                    for (node, origin) in &self.original_nodes {
                        if self.node_scopes.get(node) == Some(&scope) {
                            retain_original(&mut original, origin)?;
                        }
                    }
                }
            }
            match original {
                Some(OriginalClockMemberOrigin::Source {
                    owner,
                    mut qualified_name,
                }) => {
                    let member = match Identifier::construct(name.clone(), bounds, storage) {
                        Ok(member) => member,
                        Err(Stop::Semantic(SemanticStop::InvalidIdentifier)) => {
                            return Err(fault("checked-clock-field-name-is-an-identifier").into())
                        }
                        Err(stop) => return Err(stop.into()),
                    };
                    qualified_name.push(member);
                    members.push(OriginalClockMemberOrigin::Source {
                        owner,
                        qualified_name,
                    });
                }
                Some(OriginalClockMemberOrigin::Model { .. }) => {
                    return Err(fault("source-origin-map-retains-source-declarations").into());
                }
                None => {
                    let Some(DeclarationScope::Model { identity, .. }) =
                        self.row_scope(declaring, bounds, storage)?
                    else {
                        return Err(fault("clock-member-joins-an-original-declaration").into());
                    };
                    members.push(OriginalClockMemberOrigin::Model {
                        declaration: DeclarationKey {
                            package: identity,
                            node: row.member_identity.clone(),
                        },
                    });
                }
            }
        }
        Ok(ClockDeclarationOrigin(members))
    }

    /// Retain a type handle whose actual checked/selected declaration join
    /// already resolved to `node`. This is transient lookup provenance, not
    /// an additional component of the persisted identity.
    ///
    /// # Errors
    /// The kernel stop of rendering the handle is the outer result; the inner
    /// result keeps the InternalFault separate and unchanged.
    pub fn retain_node_alias(
        &mut self,
        node: &NodeKey,
        handle: NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<(), InternalFault>, Stop> {
        let Some(scope) = self.node_scopes.get(node).cloned() else {
            return Ok(Err(fault("type-handle-joins-a-source-declaration")));
        };
        let declaration = match &scope {
            DeclarationScope::Source { declaration, .. }
            | DeclarationScope::Model { declaration, .. } => declaration.clone(),
        };
        self.checked_nodes
            .insert(node_text(&handle, bounds, storage)?, declaration);
        if let Some(origin) = self.original_nodes.get(node).cloned() {
            self.original_nodes.insert(handle.clone(), origin);
        }
        self.node_scopes.insert(handle, scope);
        Ok(Ok(()))
    }

    /// Resolve an actual catalog key only through retained declaration
    /// provenance. An unknown key is not promoted to a Model descriptor.
    pub fn catalog_scope(&self, declaration: &DeclarationKey) -> Option<&DeclarationScope> {
        match admission::catalog(self, declaration, &mut admission::Plain) {
            Ok(scope) => scope,
            Err(never) => match never {},
        }
    }

    /// Resolve the same original catalog scope from borrowed key parts.
    /// Native descriptor owners need not materialize a DeclarationKey only
    /// to query the retained original provenance. No declaration is inferred.
    ///
    /// # Errors
    /// The kernel stop of the caller's bounds or storage.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn catalog_scope_parts_with(
        &self,
        package: &str,
        node: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<&DeclarationScope>, Stop> {
        admission::catalog_parts(
            self,
            package,
            node,
            &mut admission::Bounded::new(bounds, storage)?,
        )
    }

    /// Choose the original scope from actual declaration provenance, never
    /// from the source or bare route through which the declaration is read.
    pub fn scope(&self, declaration: &DeclarationKey) -> Result<DeclarationScope, InternalFault> {
        match admission::scope(self, declaration, &mut admission::Plain) {
            Ok(scope) => scope,
            Err(never) => match never {},
        }
    }

    /// Spell an original source key by its retained SourceOwner identity.
    pub fn original_key(&self, key: &DeclarationKey) -> Result<DeclarationKey, InternalFault> {
        match admission::original(self, key, &mut admission::Plain) {
            Ok(key) => key,
            Err(never) => match never {},
        }
    }

    /// The original population scope selection: a genuine declaration node
    /// first, then retained catalog provenance, then the existing namespace
    /// or Model fallback. This creates no population from value membership.
    ///
    /// # Errors
    /// The original source-key InternalFault.
    pub fn population_scope(
        &self,
        declaration: &DeclarationKey,
        node: Option<&NodeKey>,
    ) -> Result<DeclarationScope, InternalFault> {
        match admission::population(self, declaration, node, &mut admission::Plain) {
            Ok(scope) => scope,
            Err(never) => match never {},
        }
    }

    /// The same resolution and copy sequence with cancellation polled at
    /// every step and the copies reserved against `storage`.
    ///
    /// # Errors
    /// The kernel stop of the caller's bounds or storage is the outer result.
    /// The inner result keeps the InternalFault separate and unchanged.
    pub fn population_scope_with(
        &self,
        declaration: &DeclarationKey,
        node: Option<&NodeKey>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<DeclarationScope, InternalFault>, Stop> {
        admission::population(
            self,
            declaration,
            node,
            &mut admission::Bounded::new(bounds, storage)?,
        )
    }

    /// Normalize declaration handles and selected private source URIs in a
    /// checked type spelling. This never resolves an unqualified member.
    pub fn text(&self, text: &str) -> String {
        if let Some(uri) = self.checked_nodes.get(text) {
            return uri.clone();
        }
        let mut normalized = text.to_owned();
        for (checked, uri) in &self.checked_nodes {
            if normalized.contains(checked) {
                normalized = normalized.replace(checked, uri);
            }
        }
        for (package, identity) in &self.packages {
            let prefix = format!("ix://{package}/");
            if let Some(declaration) = normalized.strip_prefix(&prefix) {
                return format!("ix://{identity}/{declaration}");
            }
        }
        normalized
    }

    /// Resolve a retained member spelling through its authenticated declaring
    /// type. In particular, W/c is never matched against an unrelated W.
    #[ix_trace_rs::string_edge]
    pub fn member(&self, declaring: &str, member: &str) -> Result<String, InternalFault> {
        let normalized = self.text(member);
        if normalized.starts_with("ix://") || normalized.contains("[slot]") {
            return Ok(normalized);
        }
        let declaring = self.text(declaring);
        let Some((_, name)) = declaring.rsplit_once('/') else {
            return Err(fault("clock-member-has-a-normalized-declaring-type"));
        };
        let prefix = format!("{name}/");
        let suffix = normalized
            .strip_prefix(&prefix)
            .ok_or_else(|| fault("clock-member-belongs-to-its-declaring-type"))?;
        Ok(format!("{declaring}/{suffix}"))
    }
}

/// A stop while retaining one ordered source declaration fact.
#[derive(Debug)]
pub struct SourceDeclarationStop {
    /// The original kernel stop.
    pub stop: Stop,
    /// The zero-based source declaration fact being retained.
    pub index: usize,
}

fn retain_original(
    selected: &mut Option<OriginalClockMemberOrigin>,
    candidate: &OriginalClockMemberOrigin,
) -> Result<(), ClockDeclarationResolutionError> {
    if let Some(previous) = selected.as_ref().filter(|previous| *previous != candidate) {
        return Err(ClockDeclarationAmbiguity {
            first: previous.clone(),
            second: candidate.clone(),
        }
        .into());
    }
    *selected = Some(candidate.clone());
    Ok(())
}

fn retain_scope(
    selected: &mut Option<(DeclarationScope, OriginalClockMemberOrigin)>,
    scope: &DeclarationScope,
    origin: OriginalClockMemberOrigin,
) -> Result<(), ClockDeclarationResolutionError> {
    if let Some((previous_scope, previous)) = selected {
        if previous_scope != scope || previous != &origin {
            return Err(ClockDeclarationAmbiguity {
                first: previous.clone(),
                second: origin,
            }
            .into());
        }
    }
    *selected = Some((scope.clone(), origin));
    Ok(())
}

fn declaration_uri(owner: &SourceOwner, name: &[filament_exact::Identifier]) -> String {
    format!(
        "ix://{}/{}",
        owner.identity(),
        name.iter()
            .map(|part| part.as_str())
            .collect::<Vec<_>>()
            .join("/")
    )
}

/// The checked node's canonical structural spelling, rendered under the
/// caller's bounds and retained as declaration lookup text.
fn node_text(node: &NodeKey, bounds: &Bounds, storage: &StorageBudget) -> Result<String, Stop> {
    let text = node.to_identity_text(bounds, storage)?;
    let mut owned = String::new();
    owned.try_reserve_exact(text.as_str().len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: text.as_str().len(),
        })
    })?;
    owned.push_str(text.as_str());
    Ok(owned)
}
