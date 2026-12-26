// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-480 "Selections and imports": a `model` alias resolves only within the
//! unit that declares it. A unit may select one domain package under several
//! aliases, and two units may bind one alias to two packages. The package's
//! declarations are projected once, under the first alias that selects it
//! (its type environment names, operation table, relationships, effects and
//! populations), and every alias of the same identity, in any unit, names
//! the same declarations. Type and node identity stay those of the package
//! declaration, independent of the alias (FSpec FR-322-AC-71, AC-132 and
//! AC-142, FR-480-AC-3).
//!
//! [`ModelSpellings`] holds each selected package's selection and type
//! names by member `T`, and each unit's model aliases bound to their
//! packages. A model-qualified type name `N::T`, and a model alias `N`
//! itself, resolve through the alias `N` the writing unit binds, so the same
//! spelling in two units can name two packages, and a unit never reaches a
//! package through another unit's alias.

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, ValueType};
use fsl_foundation::source::provenance::RawSourceRef;
use ix_trace_rs::implements;

use super::lowering::AdmittedModel;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;

/// What one package-owned type name `M::T` names.
#[derive(Debug, Default, Eq, PartialEq)]
pub(crate) struct ModelName {
    /// Every type the name binds, in resolution order.
    pub(crate) types: Vec<ValueType>,
    /// The object type the name declares, by its effective identity.
    pub(crate) object: Option<EffectiveId>,
    /// The variant type the name declares, by its effective identity.
    pub(crate) variant: Option<EffectiveId>,
}

impl ModelName {
    /// This name with every bound type copied under `bounds` and `storage`.
    fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            types: self
                .types
                .iter()
                .map(|value_type| value_type.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            object: self.object.clone(),
            variant: self.variant.clone(),
        })
    }
}

/// One selected package's type names, by member `T` of `M::T`.
pub(crate) type PackageNames = BTreeMap<String, ModelName>;

/// The member name of `name` under the qualifier `first`, `None` for a name
/// not of the form `first::T`.
#[ix_trace_rs::string_edge]
fn member_of_qualifier<'n>(name: &'n str, first: &str) -> Option<&'n str> {
    if first == super::source_model::ALIAS {
        return (!name.contains("::")).then_some(name);
    }
    name.strip_prefix(first)?.strip_prefix("::")
}

/// A package's projected type names, each under its first alias `first`, as
/// that package's names by member. A name not of the form `first::T` is not
/// the package's.
pub(crate) fn package_names<'n>(
    first: &str,
    declared: impl IntoIterator<Item = (&'n str, ModelName)>,
) -> PackageNames {
    let mut names = PackageNames::new();
    for (name, found) in declared {
        let Some(member) = member_of_qualifier(name, first) else {
            continue;
        };
        let entry = names.entry(member.to_owned()).or_default();
        entry.types.extend(found.types);
        entry.object = entry.object.take().or(found.object);
        entry.variant = entry.variant.take().or(found.variant);
    }
    names
}

/// How a unit's spelling of a qualified name reads.
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Spelled<'a> {
    /// Its qualifier is a model alias of some unit: the name of the package
    /// the writing unit binds that alias to, or `None` when the writing unit
    /// binds no such alias or its package declares no such name.
    Model(Option<&'a ModelName>),
    /// Its qualifier is no model alias: a unit or library name.
    Other,
}

/// One selected package: its selection and its type names.
#[derive(Debug)]
struct Package {
    selection: DomainPackageRef,
    names: PackageNames,
    /// The package's units by member name, as the unit graph holds them.
    units: BTreeMap<String, filament_exact::UnitId>,
    aliases: BTreeMap<String, crate::value::member::TypeArgumentAlias>,
    /// The member names of the package's Rational value types with no
    /// constraints: the unbounded `Rational`, which has no checked type
    /// (FR-505-AC-6) and no canonical-key row (FSpec FR-144-AC-33).
    unbounded_rationals: BTreeSet<String>,
    /// The namespace artifact ID for each original clause owner.
    owners: BTreeMap<DeclarationKey, String>,
}

/// Each selected package's type names and each source unit's model aliases.
#[derive(Debug, Default)]
pub(crate) struct ModelSpellings {
    /// The unit a lookup with no source unit is written in (the single-source
    /// assembly path).
    primary: Option<RawSourceRef>,
    /// Each unit's model aliases, to their package's position in `packages`.
    units: BTreeMap<RawSourceRef, BTreeMap<String, usize>>,
    /// Model aliases in each source unit's declaration order.
    declaration_order: BTreeMap<RawSourceRef, Vec<String>>,
    /// Each unit's import aliases, which a model alias of another unit
    /// leaves to the unit.
    others: BTreeMap<RawSourceRef, BTreeSet<String>>,
    /// Every unit's model aliases.
    model_aliases: BTreeSet<String>,
    /// Each selected package.
    packages: Vec<Package>,
    package_positions: BTreeMap<String, usize>,
}

impl Package {
    /// This package with its type names copied under `bounds` and `storage`.
    fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            selection: self.selection.clone(),
            names: self
                .names
                .iter()
                .map(|(member, name)| Ok((member.clone(), name.checked_copy(bounds, storage)?)))
                .collect::<Result<_, filament_exact::Stop>>()?,
            units: self.units.clone(),
            aliases: self.aliases.clone(),
            unbounded_rationals: self.unbounded_rationals.clone(),
            owners: self.owners.clone(),
        })
    }
}

impl ModelSpellings {
    /// These spellings with every package's type names copied under `bounds`
    /// and `storage`.
    ///
    /// # Errors
    ///
    /// The [`filament_exact::Stop`] of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        Ok(Self {
            primary: self.primary.clone(),
            units: self.units.clone(),
            declaration_order: self.declaration_order.clone(),
            others: self.others.clone(),
            model_aliases: self.model_aliases.clone(),
            packages: self
                .packages
                .iter()
                .map(|package| package.checked_copy(bounds, storage))
                .collect::<Result<_, _>>()?,
            package_positions: self.package_positions.clone(),
        })
    }

    /// No packages yet, with `primary` the unit a lookup with no source unit
    /// is written in.
    pub(crate) fn new(primary: RawSourceRef) -> Self {
        Self {
            primary: Some(primary),
            ..Self::default()
        }
    }

    /// Whether `name` is a model alias of some unit.
    pub(crate) fn is_model_alias(&self, name: &str) -> bool {
        self.model_aliases.contains(name)
    }

    /// Add the selected package `selection` with no names yet, returning
    /// its position.
    pub(crate) fn add_package(&mut self, selection: DomainPackageRef) -> usize {
        self.package_positions
            .insert(selection.identity.clone(), self.packages.len());
        self.packages.push(Package {
            selection,
            names: PackageNames::new(),
            units: BTreeMap::new(),
            aliases: BTreeMap::new(),
            unbounded_rationals: BTreeSet::new(),
            owners: BTreeMap::new(),
        });
        self.packages.len() - 1
    }

    /// Add each namespace's original artifact ID for the owners it lists.
    pub(crate) fn set_domain_namespaces(
        &mut self,
        package: usize,
        domain: &crate::model::domain_package::DomainPackage,
    ) {
        use crate::model::{domain_package::DomainPackageRecord, intake::type_identity_segment};
        let Some(slot) = self.packages.get_mut(package) else {
            return;
        };
        for record in &domain.records {
            let key = record.key();
            let Some(artifact) = type_identity_segment(&key.package, &key.node) else {
                continue;
            };
            match record {
                DomainPackageRecord::Namespace(namespace) => {
                    for member in &namespace.members {
                        slot.owners.insert(member.clone(), artifact.to_owned());
                    }
                }
                DomainPackageRecord::AliasType(_) => {
                    slot.aliases.insert(
                        artifact.to_owned(),
                        crate::value::member::TypeArgumentAlias {
                            package: key.package.clone(),
                            node: key.node.clone(),
                        },
                    );
                }
                _ => {}
            }
        }
    }

    /// Whether the package gives this owner the qualifier as its self alias.
    pub(crate) fn names_owner_namespace(&self, owner: &DeclarationKey, qualifier: &str) -> bool {
        self.owner_namespace(owner)
            .is_some_and(|(_, alias)| alias == qualifier)
    }

    /// The owner's self alias (FSpec FR-470).
    pub(crate) fn self_alias(&self, owner: &DeclarationKey) -> Option<&str> {
        self.owner_namespace(owner).map(|(_, alias)| alias)
    }

    /// Whether the owner's package declares a variant type named `member`.
    pub(crate) fn declares_variant(&self, owner: &DeclarationKey, member: &str) -> bool {
        self.package_positions
            .get(&owner.package)
            .and_then(|position| self.packages.get(*position))
            .and_then(|package| package.names.get(member))
            .is_some_and(|name| name.variant.is_some())
    }

    fn owner_namespace(&self, owner: &DeclarationKey) -> Option<(&Package, &str)> {
        let package = self
            .packages
            .get(*self.package_positions.get(&owner.package)?)?;
        Some((package, package.owners.get(owner)?))
    }

    /// The one package and member reachable through an owner's self alias.
    #[ix_trace_rs::string_edge]
    #[implements("FR-103-AC-15", "FR-366-AC-13", "FSpec-FR-470-AC-3")]
    fn domain_member<'p, 'n>(
        &'p self,
        owner: &DeclarationKey,
        name: &'n str,
    ) -> Option<(&'p Package, &'n str)> {
        let (qualifier, member) = name.split_once("::")?;
        let (package, alias) = self.owner_namespace(owner)?;
        (alias == qualifier).then_some((package, member))
    }

    pub(crate) fn domain_type(&self, owner: &DeclarationKey, name: &str) -> Option<&ModelName> {
        let (package, member) = self.domain_member(owner, name)?;
        package.names.get(member)
    }

    pub(crate) fn domain_unit(
        &self,
        owner: &DeclarationKey,
        name: &str,
    ) -> Option<filament_exact::UnitId> {
        let (package, member) = self.domain_member(owner, name)?;
        package.units.get(member).cloned()
    }

    pub(crate) fn domain_unbounded_rational(&self, owner: &DeclarationKey, name: &str) -> bool {
        self.domain_member(owner, name)
            .is_some_and(|(package, member)| package.unbounded_rationals.contains(member))
    }

    pub(crate) fn domain_alias(
        &self,
        owner: &DeclarationKey,
        name: &str,
    ) -> Option<crate::value::member::TypeArgumentAlias> {
        let (package, member) = self.domain_member(owner, name)?;
        package.aliases.get(member).cloned()
    }

    /// Give the package at `package` its type names.
    pub(crate) fn set_names(&mut self, package: usize, names: PackageNames) {
        if let Some(slot) = self.packages.get_mut(package) {
            slot.names = names;
        }
    }

    /// Give the package at `package` its units by member name.
    pub(crate) fn set_units(
        &mut self,
        package: usize,
        units: BTreeMap<String, filament_exact::UnitId>,
    ) {
        if let Some(slot) = self.packages.get_mut(package) {
            slot.units = units;
        }
    }

    /// Give the package at `package` the member names of its unbounded
    /// Rational value types.
    pub(crate) fn set_unbounded_rationals(&mut self, package: usize, names: BTreeSet<String>) {
        if let Some(slot) = self.packages.get_mut(package) {
            slot.unbounded_rationals = names;
        }
    }

    /// Whether `name` (`Alias::Type`), written in `unit` (the primary unit
    /// when `None`), names an unbounded package Rational value type through
    /// the unit's model alias.
    #[ix_trace_rs::string_edge]
    pub(crate) fn unbounded_rational(&self, unit: Option<&RawSourceRef>, name: &str) -> bool {
        let Some((alias, member)) = name.split_once("::") else {
            return false;
        };
        matches!(self.spelled(unit, name), Spelled::Model(_))
            && self
                .package(unit, alias)
                .is_some_and(|package| package.unbounded_rationals.contains(member))
    }

    /// The package unit `name` (`Alias::unit`), written in `unit` (the
    /// primary unit when `None`), names through the unit's model alias, for
    /// `Quantity<Alias::unit>` (FSpec FR-142-AC-19).
    #[ix_trace_rs::string_edge]
    pub(crate) fn unit(
        &self,
        unit: Option<&RawSourceRef>,
        name: &str,
    ) -> Option<filament_exact::UnitId> {
        let (alias, member) = name.split_once("::")?;
        if !matches!(self.spelled(unit, name), Spelled::Model(_)) {
            return None;
        }
        self.package(unit, alias)?.units.get(member).cloned()
    }

    /// The ids of every unit the selected packages declare.
    pub(crate) fn package_unit_ids(&self) -> Vec<filament_exact::UnitId> {
        self.packages
            .iter()
            .flat_map(|package| package.units.values().cloned())
            .collect()
    }

    /// The identities of every package `unit` (the primary unit when `None`)
    /// selects that declares a unit of the bare name `name`, in the order the
    /// unit's `model` declarations select them. It only names packages in the
    /// unresolved-unit-name diagnostic: a bare name never resolves to one
    /// (FR-505-AC-12).
    #[ix_trace_rs::string_edge]
    pub(crate) fn declaring_packages(
        &self,
        unit: Option<&RawSourceRef>,
        name: &str,
    ) -> Vec<String> {
        let Some(aliases) = unit
            .or(self.primary.as_ref())
            .and_then(|unit| self.units.get(unit))
        else {
            return Vec::new();
        };
        let indices: BTreeSet<usize> = aliases.values().copied().collect();
        indices
            .into_iter()
            .filter_map(|index| self.packages.get(index))
            .filter(|package| package.units.contains_key(name))
            .map(|package| package.selection.identity.clone())
            .collect()
    }

    /// The package `unit` (the primary unit when `None`) binds its model
    /// alias `alias` to; `None` when the unit binds no admitted model alias
    /// `alias`.
    fn package(&self, unit: Option<&RawSourceRef>, alias: &str) -> Option<&Package> {
        let package = self
            .units
            .get(unit.or(self.primary.as_ref())?)?
            .get(alias)?;
        self.packages.get(*package)
    }

    /// The selected package `unit` (the primary unit when `None`) binds its
    /// model alias `alias` to.
    pub(crate) fn selection(
        &self,
        unit: Option<&RawSourceRef>,
        alias: &str,
    ) -> Option<&DomainPackageRef> {
        self.package(unit, alias).map(|package| &package.selection)
    }

    pub(super) fn visit_authored_models<'a, B: super::SourceUseBudget>(
        &'a self,
        unit: &RawSourceRef,
        budget: &mut B,
        mut visit: impl FnMut(&'a str, &'a str, super::SourceUseLocus, &mut B) -> Result<(), B::Error>,
    ) -> Result<(), B::Error> {
        use super::SourceUseLocus::ModelAlias;

        budget.visit(0, ModelAlias(0))?;
        for (position, alias) in self.declared_aliases(Some(unit)).iter().enumerate() {
            let locus = ModelAlias(position);
            budget.visit(1, locus)?;
            if super::source_model::is_source_alias(alias) {
                continue;
            }
            if let Some(model) = self.selection(Some(unit), alias) {
                visit(alias, &model.identity, locus, budget)?;
            }
        }
        Ok(())
    }

    /// Whether `unit` (the primary unit when `None`) reads its model alias
    /// of `model` as `model`: two units may bind one alias to two packages
    /// (FR-480 "Selections and imports"), so an admitted model on another
    /// package than the unit's own binding is not the unit's. A source
    /// model, and an alias the unit does not bind, are read as before.
    #[implements("FR-480-AC-20")]
    pub(crate) fn reads(&self, unit: Option<&RawSourceRef>, model: &AdmittedModel) -> bool {
        match model.alias() {
            None | Some(super::source_model::ALIAS) => true,
            Some(alias) => self
                .selection(unit, alias)
                .is_none_or(|selection| selection.identity == model.selection().identity),
        }
    }

    /// The package identity `unit` (the primary unit when `None`) binds its
    /// model alias `alias` to.
    pub(crate) fn package_identity(
        &self,
        unit: Option<&RawSourceRef>,
        alias: &str,
    ) -> Option<&str> {
        self.selection(unit, alias)
            .map(|selection| selection.identity.as_str())
    }

    /// The model of `models` that `unit` (the primary unit when `None`)
    /// reads its model alias `alias` as: the admitted model with that alias
    /// on the package the unit binds it to. Two units may bind one alias to
    /// two packages, so the alias alone does not pick it.
    pub(crate) fn model<'m>(
        &self,
        models: &'m [AdmittedModel],
        unit: Option<&RawSourceRef>,
        alias: &str,
    ) -> Option<&'m AdmittedModel> {
        let selection = self.selection(unit, alias)?;
        models
            .iter()
            .find(|model| model.alias() == Some(alias) && model.selection() == selection)
    }

    /// `unit` selects a model under `alias`, bound to the package at
    /// `package`, or to no package when its selection did not admit.
    pub(crate) fn bind_model(&mut self, unit: &RawSourceRef, alias: &str, package: Option<usize>) {
        self.model_aliases.insert(alias.to_owned());
        let order = self.declaration_order.entry(unit.clone()).or_default();
        if !order.iter().any(|known| known == alias) {
            order.push(alias.to_owned());
        }
        if let Some(package) = package {
            self.units
                .entry(unit.clone())
                .or_default()
                .entry(alias.to_owned())
                .or_insert(package);
        }
    }

    /// The model aliases declared in this source unit, in declaration order.
    pub(crate) fn declared_aliases(&self, unit: Option<&RawSourceRef>) -> &[String] {
        unit.or(self.primary.as_ref())
            .and_then(|unit| self.declaration_order.get(unit))
            .map(Vec::as_slice)
            .unwrap_or_default()
    }

    /// `unit` declares the import alias `alias`.
    pub(crate) fn bind_other(&mut self, unit: &RawSourceRef, alias: &str) {
        self.others
            .entry(unit.clone())
            .or_default()
            .insert(alias.to_owned());
    }

    /// How `name`, written in `unit` (the primary unit when `None`), reads.
    pub(crate) fn spelled(&self, unit: Option<&RawSourceRef>, name: &str) -> Spelled<'_> {
        let Some((alias, member)) = name.split_once("::") else {
            // A name with no qualifier names a source object type when the
            // unit declares one of that name.
            return match self
                .package(unit, super::source_model::ALIAS)
                .and_then(|package| package.names.get(name))
            {
                Some(found) => Spelled::Model(Some(found)),
                None => Spelled::Other,
            };
        };
        if !self.model_aliases.contains(alias) {
            return Spelled::Other;
        }
        if unit
            .or(self.primary.as_ref())
            .and_then(|unit| self.others.get(unit))
            .is_some_and(|others| others.contains(alias))
        {
            return Spelled::Other;
        }
        Spelled::Model(
            self.package(unit, alias)
                .and_then(|package| package.names.get(member)),
        )
    }

    /// Every type `name`, written in `unit`, binds: through the unit's model
    /// alias, or `table`'s entry when its qualifier is no model alias.
    pub(crate) fn types<'a>(
        &'a self,
        unit: Option<&RawSourceRef>,
        name: &str,
        table: &'a BTreeMap<String, Vec<ValueType>>,
    ) -> &'a [ValueType] {
        match self.spelled(unit, name) {
            Spelled::Model(found) => found.map_or(&[], |found| found.types.as_slice()),
            // A source object type is seen in the unit that declares it only.
            Spelled::Other if self.is_source_type(name) => &[],
            Spelled::Other => table.get(name).map_or(&[], Vec::as_slice),
        }
    }

    /// Whether some unit declares the source object type `name`.
    pub(crate) fn is_source_type(&self, name: &str) -> bool {
        super::source_model::is_unqualified(name)
            && self.units.values().any(|aliases| {
                aliases
                    .get(super::source_model::ALIAS)
                    .and_then(|index| self.packages.get(*index))
                    .is_some_and(|package| package.names.contains_key(name))
            })
    }

    /// The object type `name`, written in `unit`, names through the unit's
    /// model alias. Every object type is package-owned, so a name whose
    /// qualifier is no model alias names none.
    pub(crate) fn object_type(
        &self,
        unit: Option<&RawSourceRef>,
        name: &str,
    ) -> Option<EffectiveId> {
        match self.spelled(unit, name) {
            Spelled::Model(found) => found.and_then(|found| found.object.clone()),
            Spelled::Other => None,
        }
    }

    /// The declarations considered by an object-type lookup in this qualifier.
    pub(crate) fn object_namespace<'a>(
        &'a self,
        unit: Option<&RawSourceRef>,
        spelling: &'a str,
    ) -> (
        &'a str,
        impl Iterator<Item = (&'a str, Option<&'a EffectiveId>)>,
    ) {
        let alias = spelling
            .split_once("::")
            .map_or(super::source_model::ALIAS, |(alias, _)| alias);
        let entries = self.package(unit, alias).into_iter().flat_map(|package| {
            package
                .names
                .iter()
                .map(|(name, row)| (name.as_str(), row.object.as_ref()))
        });
        (alias, entries)
    }

    /// The type's declared model spelling, independent of a source import
    /// alias. Source-model types keep their one-segment name.
    #[implements("FR-363-AC-9")]
    pub(crate) fn object_type_name(
        &self,
        unit: Option<&RawSourceRef>,
        object: &EffectiveId,
    ) -> Option<String> {
        self.declared_aliases(unit).iter().find_map(|alias| {
            let package = self.package(unit, alias)?;
            package.names.iter().find_map(|(member, name)| {
                (name.object.as_ref() == Some(object))
                    .then(|| super::source_model::qualified(alias, member))
            })
        })
    }

    /// Whether `name`, written in `unit`, names a package-owned type through
    /// the unit's model alias.
    pub(crate) fn declares(&self, unit: Option<&RawSourceRef>, name: &str) -> bool {
        matches!(self.spelled(unit, name), Spelled::Model(Some(_)))
    }
}

/// A table of per-model declarations keyed by the model alias and the
/// identity of the package the alias selects. Two units may bind one alias
/// to two packages (FR-480 "Selections and imports"), so the alias alone
/// does not name a model; the source models of one package's several units
/// share an alias and a package and join under that one key (FR-569).
#[derive(Clone, Debug)]
pub(crate) struct PackageTable<V>(BTreeMap<String, BTreeMap<String, V>>);

impl<V> Default for PackageTable<V> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<V> PackageTable<V> {
    /// The package a table keys `alias` on `package` by: the source models of a
    /// package's several units each carry their own identity, but are one model
    /// (FR-569), so the source alias has the one package `""`.
    fn slot<'a>(alias: &str, package: &'a str) -> &'a str {
        if alias == super::source_model::ALIAS {
            ""
        } else {
            package
        }
    }

    /// The entry of `alias` on `package`, created empty when absent.
    pub(crate) fn entry(&mut self, alias: &str, package: &str) -> &mut V
    where
        V: Default,
    {
        self.0
            .entry(alias.to_owned())
            .or_default()
            .entry(Self::slot(alias, package).to_owned())
            .or_default()
    }

    /// Record `value` as the entry of `alias` on `package`.
    pub(crate) fn insert(&mut self, alias: &str, package: &str, value: V) {
        self.0
            .entry(alias.to_owned())
            .or_default()
            .insert(Self::slot(alias, package).to_owned(), value);
    }

    /// The entry of `alias` on `package`.
    pub(crate) fn get(&self, alias: &str, package: &str) -> Option<&V> {
        self.0.get(alias)?.get(Self::slot(alias, package))
    }

    /// The entry of `alias` on the package the writing unit binds it to
    /// when `package` is known, else on the only package that binds it:
    /// `None` when several do, since the alias alone then names no model.
    pub(crate) fn read(&self, alias: &str, package: Option<&str>) -> Option<&V> {
        match package {
            Some(package) => self.get(alias, package),
            None => {
                let mut packages = self.0.get(alias)?.values();
                let only = packages.next()?;
                packages.next().is_none().then_some(only)
            }
        }
    }

    /// Every entry, by alias and then by the package that binds it.
    pub(crate) fn into_by_alias(self) -> BTreeMap<String, BTreeMap<String, V>> {
        self.0
    }

    /// `read` of every entry, by alias and then by the package that binds it.
    pub(crate) fn by_alias<T>(
        &self,
        read: impl Fn(&V) -> T,
    ) -> BTreeMap<String, BTreeMap<String, T>> {
        self.0
            .iter()
            .map(|(alias, packages)| {
                let packages = packages
                    .iter()
                    .map(|(package, entry)| (package.clone(), read(entry)))
                    .collect();
                (alias.clone(), packages)
            })
            .collect()
    }

    /// Whether some package binds `alias`.
    pub(crate) fn contains_alias(&self, alias: &str) -> bool {
        self.0.contains_key(alias)
    }

    /// Every alias, with its entries by package identity.
    pub(crate) fn aliases(&self) -> impl Iterator<Item = (&String, &BTreeMap<String, V>)> {
        self.0.iter()
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn source(identity: &str) -> RawSourceRef {
        RawSourceRef::new("repo".to_owned(), identity.to_owned()).expect("a source reference")
    }

    fn selection(identity: &str) -> DomainPackageRef {
        DomainPackageRef {
            identity: identity.to_owned(),
        }
    }

    fn scalar(value_type: ValueType) -> ModelName {
        ModelName {
            types: vec![value_type],
            ..ModelName::default()
        }
    }

    /// FR-363-AC-9: a one-segment source-model type remains bare.
    #[test]
    #[trace("FR-363-AC-9")]
    fn a_source_model_object_type_name_keeps_its_single_segment_spelling() {
        let object = crate::check::test_exact::effective_id(None, "source", "Account");
        let mut spellings = ModelSpellings::new(source("a"));
        let package = spellings.add_package(selection("source"));
        spellings.bind_model(
            &source("a"),
            super::super::source_model::ALIAS,
            Some(package),
        );
        spellings.set_names(
            package,
            package_names(
                super::super::source_model::ALIAS,
                [(
                    "Account",
                    ModelName {
                        object: Some(object.clone()),
                        ..ModelName::default()
                    },
                )],
            ),
        );

        assert_eq!(
            spellings
                .object_type_name(Some(&source("a")), &object)
                .as_deref(),
            Some("Account")
        );
    }

    /// Unit `a` selects package 0 as `M` and `N`, unit `b` binds `N` to
    /// package 1, and both declare `T`.
    fn spellings() -> ModelSpellings {
        let mut spellings = ModelSpellings::new(source("a"));
        let (x, y) = (
            spellings.add_package(selection("x")),
            spellings.add_package(selection("y")),
        );
        spellings.set_names(
            x,
            package_names(
                "M",
                [
                    ("M::T", scalar(ValueType::String)),
                    ("Q::U", scalar(ValueType::Timestamp)),
                ],
            ),
        );
        spellings.set_names(y, package_names("N", [("N::T", scalar(ValueType::Uuid))]));
        spellings.bind_model(&source("a"), "M", Some(x));
        spellings.bind_model(&source("a"), "N", Some(x));
        spellings.bind_model(&source("b"), "N", Some(y));
        spellings.bind_other(&source("b"), "M");
        spellings
    }

    /// FR-480-AC-14, AC-15, AC-16: one spelling names each unit's own package.
    #[test]
    fn each_unit_reads_a_spelling_through_its_own_alias() {
        let spellings = spellings();
        let read = |unit: &str, name: &str| match spellings.spelled(Some(&source(unit)), name) {
            Spelled::Model(found) => found.map(|name| {
                name.checked_copy(crate::check::test_exact::bounds(), crate::check::test_exact::storage())
                    .expect("within the fixture limits")
            }),
            Spelled::Other => panic!("{name} is a model spelling"),
        };
        assert_eq!(read("a", "N::T"), Some(scalar(ValueType::String)));
        assert_eq!(read("a", "M::T"), Some(scalar(ValueType::String)));
        assert_eq!(read("b", "N::T"), Some(scalar(ValueType::Uuid)));
        assert_eq!(read("a", "M::U"), None, "a name of no first alias is none");
        // No unit reaches a package through another unit's alias.
        assert_eq!(read("c", "N::T"), None);
        // The primary unit reads a spelling with no source unit.
        assert_eq!(
            spellings.spelled(None, "N::T"),
            Spelled::Model(Some(&scalar(ValueType::String)))
        );
    }

    /// FR-480 "Selections and imports": a model alias names the package its
    /// writing unit binds it to, never another unit's.
    #[test]
    fn each_unit_reads_a_model_alias_as_its_own_package() {
        let spellings = spellings();
        let read = |unit: Option<&str>, alias: &str| {
            spellings
                .selection(unit.map(source).as_ref(), alias)
                .map(|selection| selection.identity.clone())
        };
        assert_eq!(read(Some("a"), "N").as_deref(), Some("x"));
        assert_eq!(read(Some("b"), "N").as_deref(), Some("y"));
        assert_eq!(read(None, "N").as_deref(), Some("x"), "the primary unit's");
        assert_eq!(read(Some("b"), "M"), None, "b's M is an import alias");
        assert_eq!(read(Some("c"), "N"), None);
    }

    /// A unit's own non-model alias, and a qualifier no unit binds as a
    /// model alias, read the unit's table.
    #[test]
    fn a_non_model_qualifier_reads_the_table() {
        let spellings = spellings();
        let table = BTreeMap::from([("M::T".to_owned(), vec![ValueType::Boolean])]);
        assert_eq!(
            spellings.types(Some(&source("b")), "M::T", &table),
            [ValueType::Boolean]
        );
        assert_eq!(
            spellings.spelled(Some(&source("a")), "E::m"),
            Spelled::Other
        );
        assert_eq!(spellings.spelled(Some(&source("a")), "T"), Spelled::Other);
        assert!(spellings
            .types(Some(&source("c")), "M::T", &table)
            .is_empty());
    }
}
