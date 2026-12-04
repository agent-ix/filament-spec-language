// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `Value` family's closed definition roles, per-package selection admission,
//! integer-division profile admission and IEEE profile admission.
//!
//! [`divide`] and [`modulo`] evaluate integer division under an admitted law.
//! They call `filament_exact::divide`/`modulo` and carry the kernel
//! [`Outcome`](filament_exact::Outcome) straight through.
//!
//! `AdmittedIntegerDivision` is a checked term of `filament-checked` (FR-400,
//! ADR-011 X-13); this module constructs it through `filament-checked`'s
//! `construct` module and does not re-export it. Its old paths no longer
//! resolve:
//!
//! ```compile_fail,E0432
//! use fsl_semantics::value::AdmittedIntegerDivision;
//! ```
//!
//! ```compile_fail,E0432
//! use fsl_semantics::value::definition::AdmittedIntegerDivision;
//! ```
//!
//! Its new owner does:
//!
//! ```no_run
//! use filament_checked::integer_division::AdmittedIntegerDivision;
//! ```
//!
//! Profile misuse is refused here, at semantic admission, before any expression
//! is evaluated. Selection refusals use FSpec's closed
//! `selection_refusal_codes`; definition-closure refusals use the I04
//! `invalid_package` code with its closed `cause_tag` vocabulary.
//!
//! Closed role enums provide the local definition identities and package
//! selection rules used by admission. The identities are resolved by enum
//! matches, not copied into a second catalog. Admission recognizes a
//! caller-supplied [`DefinitionReference`] by authority and identity.

use ix_trace_rs::implements;

use std::collections::BTreeSet;

use filament_canonical::FixedShape;
use serde::{Deserialize, Serialize};

use filament_semantic_value::definition::{PackageCause, PackageRefusal, SelectionRefusalCode};

use super::layer::HeaderLayer;
use filament_exact::{
    ieee_intrinsic_identities, DivisionMember, DivisionProfile, Integer, IntegerDomain, Meter,
    Outcome,
};

/// FSpec's closed package-selection `trigger_vocabulary`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Trigger {
    /// The package evaluates an IEEE `float32`/`float64` type, value or operation.
    IeeeOperation,
    /// The package evaluates integer `div` or `rem`.
    IntegerDivRem,
    /// The package declares or evaluates a text type or value.
    TextBearing,
}

impl Trigger {
    /// The closed vocabulary.
    pub const ALL: [Self; 3] = [Self::IeeeOperation, Self::IntegerDivRem, Self::TextBearing];

    /// Normative spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::IeeeOperation => "ieee_operation",
            Self::IntegerDivRem => "integer_div_rem",
            Self::TextBearing => "text_bearing",
        }
    }

    /// Resolve a spelling.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|trigger| trigger.as_str() == code)
    }
}

/// A closed semantic role whose identity is used for qualification
/// applicability and package selections.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DefinitionRole {
    /// The language edition definition.
    Edition,
    /// The root value-system definition, the one row a header profile selects.
    Root,
    /// The charge-accounting definition.
    Accounting,
    /// The compound-unit definition.
    CompoundUnit,
    /// The JSON Schema for compound units.
    CompoundUnitSchema,
    /// The compound-unit test vectors.
    CompoundUnitVectors,
    /// The text profile, selected when the package is `text_bearing`.
    TextProfile,
    /// The IEEE binary32/binary64 profile, selected when the package is
    /// `ieee_operation`.
    IeeeProfile,
    /// The Euclidean `div`/`rem` law.
    IntegerDivisionEuclidean,
    /// The floored `div`/`rem` law.
    IntegerDivisionFloor,
    /// The truncating `div`/`rem` law.
    IntegerDivisionTruncating,
    /// The package-contract rule.
    RulePackageContract,
    /// The shared-grammar rule.
    RuleSharedGrammar,
    /// The rule binding the complete-value expression system.
    RuleAd005,
    /// The rule binding exact-decimal evaluation.
    RuleFr140,
    /// The rule binding text and enumeration evaluation.
    RuleFr141,
    /// The rule binding quantity and unit evaluation.
    RuleFr142,
    /// The rule binding integer-division-domain evaluation.
    RuleFr147,
    /// The rule binding IEEE floating-point profile evaluation.
    RuleFr148,
    /// The rule binding the complete equality matrix.
    RuleFr149,
}

/// A closed semantic role for model-level selections (FR-361 item 3). The
/// model root is `filament.model.complete/v1`; its state graph role is
/// `filament.state.graph/v1`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ModelRole {
    /// FSpec's `root` role.
    Root,
    /// FSpec's `state_graph` role.
    StateGraph,
    /// FSpec's `rule_manifest` role.
    RuleManifest,
    /// FSpec's `effective_declaration_schema` role.
    EffectiveDeclarationSchema,
    /// FSpec's `effective_declaration_vectors` role.
    EffectiveDeclarationVectors,
    /// FSpec's `rule_ad_006` role.
    RuleAd006,
    /// FSpec's `rule_fr_043` role.
    RuleFr043,
    /// FSpec's `rule_fr_143` role.
    RuleFr143,
    /// FSpec's `rule_fr_144` role.
    RuleFr144,
    /// FSpec's `rule_fr_150` role.
    RuleFr150,
    /// FSpec's `rule_fr_151` role.
    RuleFr151,
    /// FSpec's `rule_fr_152` role.
    RuleFr152,
    /// FSpec's `rule_fr_153` role.
    RuleFr153,
    /// FSpec's `rule_fr_154` role.
    RuleFr154,
    /// FSpec's `rule_fr_204` role.
    RuleFr204,
    /// FSpec's `rule_fr_208` role.
    RuleFr208,
    /// FSpec's `rule_fr_321` role.
    RuleFr321,
    /// FSpec's `rule_interface_003` role.
    RuleInterface003,
}

impl ModelRole {
    /// Every complete-model semantic role in enum order.
    pub const ALL: [Self; 18] = [
        Self::Root,
        Self::StateGraph,
        Self::RuleManifest,
        Self::EffectiveDeclarationSchema,
        Self::EffectiveDeclarationVectors,
        Self::RuleAd006,
        Self::RuleFr043,
        Self::RuleFr143,
        Self::RuleFr144,
        Self::RuleFr150,
        Self::RuleFr151,
        Self::RuleFr152,
        Self::RuleFr153,
        Self::RuleFr154,
        Self::RuleFr204,
        Self::RuleFr208,
        Self::RuleFr321,
        Self::RuleInterface003,
    ];

    /// Normative spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Root => "root",
            Self::StateGraph => "state_graph",
            Self::RuleManifest => "rule_manifest",
            Self::EffectiveDeclarationSchema => "effective_declaration_schema",
            Self::EffectiveDeclarationVectors => "effective_declaration_vectors",
            Self::RuleAd006 => "rule_ad_006",
            Self::RuleFr043 => "rule_fr_043",
            Self::RuleFr143 => "rule_fr_143",
            Self::RuleFr144 => "rule_fr_144",
            Self::RuleFr150 => "rule_fr_150",
            Self::RuleFr151 => "rule_fr_151",
            Self::RuleFr152 => "rule_fr_152",
            Self::RuleFr153 => "rule_fr_153",
            Self::RuleFr154 => "rule_fr_154",
            Self::RuleFr204 => "rule_fr_204",
            Self::RuleFr208 => "rule_fr_208",
            Self::RuleFr321 => "rule_fr_321",
            Self::RuleInterface003 => "rule_interface_003",
        }
    }

    /// The identity of the definition the FSL build implements for this
    /// role, published by `agent-ix`.
    pub fn identity(self) -> &'static str {
        match self {
            Self::Root => "filament.model.complete/v1",
            Self::StateGraph => "filament.state.graph/v1",
            Self::RuleManifest => "filament.model.complete.rules/v1",
            Self::EffectiveDeclarationSchema => "filament.model.effective-declaration.schema/v1",
            Self::EffectiveDeclarationVectors => "filament.model.effective-declaration.vectors/v1",
            Self::RuleAd006 => "filament.rule.ad-006/v1",
            Self::RuleFr043 => "filament.rule.fr-043/v1",
            Self::RuleFr143 => "filament.rule.fr-143/v1",
            Self::RuleFr144 => "filament.rule.fr-144/v1",
            Self::RuleFr150 => "filament.rule.fr-150/v1",
            Self::RuleFr151 => "filament.rule.fr-151/v1",
            Self::RuleFr152 => "filament.rule.fr-152/v1",
            Self::RuleFr153 => "filament.rule.fr-153/v1",
            Self::RuleFr154 => "filament.rule.fr-154/v1",
            Self::RuleFr204 => "filament.rule.fr-204/v1",
            Self::RuleFr208 => "filament.rule.fr-208/v1",
            Self::RuleFr321 => "filament.rule.fr-321/v1",
            Self::RuleInterface003 => "filament.rule.interface_003/v1",
        }
    }
}

impl ModelRole {
    /// The identity supplied for this closed role.
    pub fn reference(self) -> DefinitionReference {
        DefinitionReference {
            authority: "agent-ix".to_owned(),
            identity: self.identity().to_owned(),
        }
    }
}

/// A closed semantic role in FSpec's complete-temporal profile.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TemporalRole {
    /// The temporal layer's root definition.
    Root,
    /// The timed-model declaration rule.
    RuleFr415,
    /// The exact-rational value rule.
    RuleFr205,
}

impl TemporalRole {
    /// Every complete-temporal semantic role in enum order.
    pub const ALL: [Self; 3] = [Self::Root, Self::RuleFr415, Self::RuleFr205];

    /// The role's normative identity spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Root => "root",
            Self::RuleFr415 => "rule_fr_415",
            Self::RuleFr205 => "rule_fr_205",
        }
    }

    /// The definition identity selected for this role.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::Root => "filament.temporal.complete/v1",
            Self::RuleFr415 => "filament.rule.fr-415/v1",
            Self::RuleFr205 => "filament.rule.fr-205/v1",
        }
    }
}

impl TemporalRole {
    /// The identity supplied for this closed role.
    pub fn reference(self) -> DefinitionReference {
        DefinitionReference {
            authority: "agent-ix".to_owned(),
            identity: self.identity().to_owned(),
        }
    }
}

/// How FSpec FR-001's package-selection rules select one role.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SelectionRule {
    /// Every package selects the role.
    Always,
    /// A package selects the role exactly when the trigger is present.
    When(Trigger),
    /// A package with the trigger selects exactly one of the roles that
    /// share it; one without the trigger selects none of them.
    OneOf(Trigger),
}

/// The closed `package_selection.without_layer` roles a package
/// selects when its layers do not hold `package_selection.layer`.
const WITHOUT_LAYER: [DefinitionRole; 1] = [DefinitionRole::Edition];

/// The publishing authority of every closed semantic role.
impl DefinitionRole {
    /// Every role in enum order.
    pub const ALL: [Self; 20] = [
        Self::Edition,
        Self::Root,
        Self::Accounting,
        Self::CompoundUnit,
        Self::CompoundUnitSchema,
        Self::CompoundUnitVectors,
        Self::TextProfile,
        Self::IeeeProfile,
        Self::IntegerDivisionEuclidean,
        Self::IntegerDivisionFloor,
        Self::IntegerDivisionTruncating,
        Self::RulePackageContract,
        Self::RuleSharedGrammar,
        Self::RuleAd005,
        Self::RuleFr140,
        Self::RuleFr141,
        Self::RuleFr142,
        Self::RuleFr147,
        Self::RuleFr148,
        Self::RuleFr149,
    ];

    /// Normative spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Edition => "edition",
            Self::Root => "root",
            Self::Accounting => "accounting",
            Self::CompoundUnit => "compound_unit",
            Self::CompoundUnitSchema => "compound_unit_schema",
            Self::CompoundUnitVectors => "compound_unit_vectors",
            Self::TextProfile => "text_profile",
            Self::IeeeProfile => "ieee_profile",
            Self::IntegerDivisionEuclidean => "integer_division_euclidean",
            Self::IntegerDivisionFloor => "integer_division_floor",
            Self::IntegerDivisionTruncating => "integer_division_truncating",
            Self::RulePackageContract => "rule_package_contract",
            Self::RuleSharedGrammar => "rule_shared_grammar",
            Self::RuleAd005 => "rule_ad_005",
            Self::RuleFr140 => "rule_fr_140",
            Self::RuleFr141 => "rule_fr_141",
            Self::RuleFr142 => "rule_fr_142",
            Self::RuleFr147 => "rule_fr_147",
            Self::RuleFr148 => "rule_fr_148",
            Self::RuleFr149 => "rule_fr_149",
        }
    }

    /// The identity of the definition the FSL build implements for this
    /// role, published by `agent-ix` (ADR-011 §2.4).
    pub fn identity(self) -> &'static str {
        match self {
            Self::Edition => "ix:native",
            Self::Root => "filament.value.complete/v1",
            Self::Accounting => "filament.value.accounting/v1",
            Self::CompoundUnit => "filament.value.compound-unit/v1",
            Self::CompoundUnitSchema => "filament.value.compound-unit.schema/v1",
            Self::CompoundUnitVectors => "filament.value.compound-unit.vectors/v1",
            Self::TextProfile => "filament.value.text.unicode-17.0.0/v1",
            Self::IeeeProfile => "filament.value.ieee754-2019-default/v1",
            Self::IntegerDivisionEuclidean => "filament.value.integer-division.euclidean/v1",
            Self::IntegerDivisionFloor => "filament.value.integer-division.floor/v1",
            Self::IntegerDivisionTruncating => "filament.value.integer-division.truncating/v1",
            Self::RulePackageContract => "filament.rule.package-contract/v1",
            Self::RuleSharedGrammar => "filament.rule.shared-grammar/v1",
            Self::RuleAd005 => "filament.rule.ad-005/v1",
            Self::RuleFr140 => "filament.rule.fr-140/v1",
            Self::RuleFr141 => "filament.rule.fr-141/v1",
            Self::RuleFr142 => "filament.rule.fr-142/v1",
            Self::RuleFr147 => "filament.rule.fr-147/v1",
            Self::RuleFr148 => "filament.rule.fr-148/v1",
            Self::RuleFr149 => "filament.rule.fr-149/v1",
        }
    }

    /// The FSpec FR-001 package-selection rule that selects this role.
    fn selection_rule(self) -> SelectionRule {
        match self {
            Self::TextProfile => SelectionRule::When(Trigger::TextBearing),
            Self::IeeeProfile => SelectionRule::When(Trigger::IeeeOperation),
            Self::IntegerDivisionEuclidean
            | Self::IntegerDivisionFloor
            | Self::IntegerDivisionTruncating => SelectionRule::OneOf(Trigger::IntegerDivRem),
            Self::Edition
            | Self::Root
            | Self::Accounting
            | Self::CompoundUnit
            | Self::CompoundUnitSchema
            | Self::CompoundUnitVectors
            | Self::RulePackageContract
            | Self::RuleSharedGrammar
            | Self::RuleAd005
            | Self::RuleFr140
            | Self::RuleFr141
            | Self::RuleFr142
            | Self::RuleFr147
            | Self::RuleFr148
            | Self::RuleFr149 => SelectionRule::Always,
        }
    }

    /// Resolve a spelling.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|role| role.as_str() == code)
    }

    /// The division law this role selects, if it is a division role.
    pub fn division_profile(self) -> Option<DivisionProfile> {
        match self {
            Self::IntegerDivisionEuclidean => Some(DivisionProfile::Euclidean),
            Self::IntegerDivisionFloor => Some(DivisionProfile::Floor),
            Self::IntegerDivisionTruncating => Some(DivisionProfile::Truncating),
            Self::Edition
            | Self::Root
            | Self::Accounting
            | Self::CompoundUnit
            | Self::CompoundUnitSchema
            | Self::CompoundUnitVectors
            | Self::TextProfile
            | Self::IeeeProfile
            | Self::RulePackageContract
            | Self::RuleSharedGrammar
            | Self::RuleAd005
            | Self::RuleFr140
            | Self::RuleFr141
            | Self::RuleFr142
            | Self::RuleFr147
            | Self::RuleFr148
            | Self::RuleFr149 => None,
        }
    }
}

/// A retained DefinitionRef as it appears in a checked package: FSpec's
/// closed `{authority, identity}`, with no revision and no digest. This is
/// untrusted data; only admission turns it into authority.
#[derive(
    Clone, Debug, Deserialize, Eq, Serialize, FixedShape, Hash, Ord, PartialEq, PartialOrd,
)]
#[serde(deny_unknown_fields)]
pub struct DefinitionReference {
    /// Publishing authority.
    pub authority: String,
    /// Definition identity.
    pub identity: String,
}

/// The `DefinitionRef` associated with this closed semantic role.
impl DefinitionRole {
    /// The identity supplied for this role.
    #[implements("FR-226-AC-13")]
    pub fn reference(self) -> DefinitionReference {
        let (authority, identity) = self.reference_parts();
        DefinitionReference {
            authority: authority.to_owned(),
            identity: identity.to_owned(),
        }
    }
    #[implements("FR-226-AC-13")]
    fn reference_parts(self) -> (&'static str, &'static str) {
        ("agent-ix", self.identity())
    }
}

/// Roles every FSL package selects under FR-001.
pub fn always_roles() -> Vec<DefinitionRole> {
    DefinitionRole::ALL
        .into_iter()
        .filter(|role| matches!(role.selection_rule(), SelectionRule::Always))
        .collect()
}

/// The qualification roles selected for the union of header layers.
pub fn qualification_roles(union: &[HeaderLayer]) -> Vec<DefinitionRole> {
    if union.contains(&HeaderLayer::ValueComplete) {
        always_roles()
    } else {
        WITHOUT_LAYER.to_vec()
    }
}

/// Admit a package's selected roles under FR-001.
///
/// Checks run in the normative order and report the first failure: every
/// trigger spelling is resolved before a repeated trigger refuses.
#[ix_trace_rs::string_edge]
pub fn admit_selection(
    triggers: &[&str],
    roles: &[&str],
) -> Result<AdmittedSelection, SelectionRefusalCode> {
    let triggers = trigger_set(triggers)?;
    let parsed = roles
        .iter()
        .map(|code| DefinitionRole::from_code(code))
        .collect::<Option<Vec<_>>>()
        .ok_or(SelectionRefusalCode::SelectionUnknownRole)?;
    let selected: BTreeSet<_> = parsed.iter().copied().collect();
    if selected.len() != parsed.len() {
        return Err(SelectionRefusalCode::SelectionDuplicateRole);
    }
    let all = DefinitionRole::ALL;
    let always: Vec<_> = all
        .iter()
        .copied()
        .filter(|role| matches!(role.selection_rule(), SelectionRule::Always))
        .collect();
    if !always.iter().all(|role| selected.contains(role)) {
        return Err(SelectionRefusalCode::SelectionRequiredMissing);
    }
    let rules: Vec<_> = all
        .iter()
        .map(|role| (*role, role.selection_rule()))
        .collect();
    if rules.iter().any(|(role, rule)| {
        matches!(rule, SelectionRule::OneOf(_))
            && selected.contains(role)
            && rules.iter().any(|(other, other_rule)| {
                other != role
                    && matches!(other_rule, SelectionRule::OneOf(trigger) if matches!(rule, SelectionRule::OneOf(other_trigger) if other_trigger == trigger))
                    && selected.contains(other)
            })
    }) {
        return Err(SelectionRefusalCode::SelectionAlternativeConflict);
    }
    let unsatisfied = rules.iter().any(|(role, rule)| match rule {
        SelectionRule::When(trigger) => triggers.contains(trigger) && !selected.contains(role),
        SelectionRule::OneOf(trigger) => {
            triggers.contains(trigger)
                && !rules.iter().any(|(candidate, candidate_rule)| {
                    selected.contains(candidate)
                        && matches!(candidate_rule, SelectionRule::OneOf(other) if other == trigger)
                })
        }
        SelectionRule::Always => false,
    });
    if unsatisfied {
        return Err(SelectionRefusalCode::SelectionTriggerUnsatisfied);
    }
    let untriggered = rules.iter().any(|(role, rule)| match rule {
        SelectionRule::When(trigger) => !triggers.contains(trigger) && selected.contains(role),
        SelectionRule::OneOf(trigger) => {
            !triggers.contains(trigger)
                && rules.iter().any(|(candidate, candidate_rule)| {
                    selected.contains(candidate)
                        && matches!(candidate_rule, SelectionRule::OneOf(other) if other == trigger)
                })
        }
        SelectionRule::Always => false,
    });
    if untriggered {
        return Err(SelectionRefusalCode::SelectionUntriggeredProfile);
    }
    let division = selected.iter().find_map(|role| role.division_profile());
    Ok(AdmittedSelection {
        triggers,
        roles: selected,
        division,
    })
}

/// Admit a checked package's integer-division definition closure.
///
/// `div_rem` lists every DefinitionRef the package retains for `div`/`rem`;
/// `modulo` is the definition an explicit `mod` binding claims, if any.
#[ix_trace_rs::string_edge]
#[implements("FR-226-AC-13")]
pub fn admit_integer_division(
    div_rem: &[DefinitionReference],
    modulo: Option<&DefinitionReference>,
) -> Result<filament_checked::integer_division::AdmittedIntegerDivision, PackageRefusal> {
    match admit_integer_division_with(
        div_rem
            .iter()
            .map(|row| (row.authority.as_str(), row.identity.as_str())),
        modulo.map(|row| (row.authority.as_str(), row.identity.as_str())),
        &mut |_| Ok::<(), core::convert::Infallible>(()),
    ) {
        Ok(result) => result,
        Err(never) => match never {},
    }
}

/// Admit the original integer-division law rows without copying their text or
/// retaining a temporary profile vector. The role catalog and refusal order
/// are the same as the ordinary entrypoint. The caller is invoked before each
/// row advance, role visit and actual text comparison.
///
/// The iterator must borrow already held rows; constructing it creates no
/// allowance or admission authority. This is the original policy's primitive
/// work callback, not a caller-reported byte count or a new counter.
///
/// # Errors
/// The outer result preserves the original callback error. The inner result
/// preserves the original semantic package refusal, including an invalid row
/// that precedes the final duplicate-law refusal.
#[ix_trace_rs::string_edge]
#[implements("FR-226-AC-13")]
pub fn admit_integer_division_with<'a, E>(
    div_rem: impl IntoIterator<Item = (&'a str, &'a str)>,
    modulo: Option<(&str, &str)>,
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Result<filament_checked::integer_division::AdmittedIntegerDivision, PackageRefusal>, E>
{
    let mut rows = div_rem.into_iter();
    let mut selected = None;
    let mut multiple = false;
    loop {
        before(1)?;
        let Some(reference) = rows.next() else {
            break;
        };
        let profile = match resolve_division_with(reference, before)? {
            Ok(profile) => profile,
            Err(original) => return Ok(Err(original)),
        };
        if selected.is_some() {
            multiple = true;
        } else {
            selected = Some(profile);
        }
    }
    let Some(profile) = selected else {
        return Ok(Err(PackageRefusal::invalid_package(
            PackageCause::MissingMember,
        )));
    };
    if multiple {
        return Ok(Err(PackageRefusal::invalid_package(
            PackageCause::ConflictingDefinition,
        )));
    }
    if let Some(reference) = modulo {
        let selected = match resolve_division_with(reference, before)? {
            Ok(profile) => profile,
            Err(original) => return Ok(Err(original)),
        };
        if selected != DivisionProfile::Euclidean {
            return Ok(Err(PackageRefusal::invalid_package(
                PackageCause::IncompatibleDefinition,
            )));
        }
    }
    Ok(Ok(filament_checked::construct::admitted_integer_division(
        profile,
    )))
}

#[implements("FR-226-AC-13")]
fn resolve_division_with<E>(
    reference: (&str, &str),
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Result<DivisionProfile, PackageRefusal>, E> {
    for role in DefinitionRole::ALL {
        before(1)?;
        let Some(profile) = role.division_profile() else {
            continue;
        };
        let (authority, identity) = role.reference_parts();
        before(reference.0.len())?;
        before(authority.len())?;
        if reference.0 != authority {
            continue;
        }
        before(reference.1.len())?;
        before(identity.len())?;
        if reference.1 == identity {
            return Ok(Ok(profile));
        }
    }
    Ok(Err(PackageRefusal::invalid_package(
        PackageCause::IncompatibleDefinition,
    )))
}

fn trigger_set(codes: &[&str]) -> Result<BTreeSet<Trigger>, SelectionRefusalCode> {
    let parsed = codes
        .iter()
        .map(|code| Trigger::from_code(code))
        .collect::<Option<Vec<_>>>()
        .ok_or(SelectionRefusalCode::SelectionUnknownTrigger)?;
    let triggers: BTreeSet<_> = parsed.iter().copied().collect();
    if triggers.len() == parsed.len() {
        Ok(triggers)
    } else {
        Err(SelectionRefusalCode::SelectionDuplicateTrigger)
    }
}

/// An admitted package selection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedSelection {
    triggers: BTreeSet<Trigger>,
    roles: BTreeSet<DefinitionRole>,
    division: Option<DivisionProfile>,
}

impl AdmittedSelection {
    /// Present triggers.
    pub fn triggers(&self) -> &BTreeSet<Trigger> {
        &self.triggers
    }
    /// Selected roles.
    pub fn roles(&self) -> &BTreeSet<DefinitionRole> {
        &self.roles
    }
    /// The selected `div`/`rem` law, when `integer_div_rem` is present.
    pub fn division_profile(&self) -> Option<DivisionProfile> {
        self.division
    }
}

/// Evaluate the one member of `div`/`rem` an expression exposes (`div` is the
/// quotient, `rem` the remainder) under the admitted package law. Both members
/// are computed exactly; only the exposed `member` must lie in `domain`.
pub fn divide(
    selection: &filament_checked::integer_division::AdmittedIntegerDivision,
    member: DivisionMember,
    dividend: &Integer,
    divisor: &Integer,
    domain: &IntegerDomain,
    meter: &mut Meter,
) -> Outcome<Integer> {
    filament_exact::divide(
        selection.profile(),
        member,
        dividend,
        divisor,
        domain,
        meter,
    )
}

/// An IEEE package whose profile definition closure was admitted.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct AdmittedIeeeProfile {
    definition: DefinitionReference,
}

impl AdmittedIeeeProfile {
    /// The retained, admitted DefinitionRef.
    pub fn definition(&self) -> &DefinitionReference {
        &self.definition
    }
}

/// Admit a checked package's IEEE profile closure.
///
/// `retained` lists every DefinitionRef the package retains as IEEE policy;
/// `declarations` lists the qualified identities of user declarations. A
/// missing, repeated or mismatched profile, or a user declaration bound to a
/// reserved intrinsic identity, is `refused { code: invalid_package }`.
#[ix_trace_rs::string_edge]
pub fn admit_ieee_profile(
    retained: &[DefinitionReference],
    declarations: &[&str],
) -> Result<AdmittedIeeeProfile, PackageRefusal> {
    let expected = DefinitionRole::IeeeProfile.reference();
    if retained.iter().any(|reference| reference != &expected) {
        return Err(PackageRefusal::invalid_package(
            PackageCause::IncompatibleDefinition,
        ));
    }
    let definition = match retained {
        [] => return Err(PackageRefusal::invalid_package(PackageCause::MissingMember)),
        [definition] => definition.clone(),
        [_, _, ..] => {
            return Err(PackageRefusal::invalid_package(
                PackageCause::ConflictingDefinition,
            ))
        }
    };
    if declarations
        .iter()
        .any(|declared| ieee_intrinsic_identities().any(|reserved| reserved == *declared))
    {
        return Err(PackageRefusal::invalid_package(
            PackageCause::ConflictingDefinition,
        ));
    }
    Ok(AdmittedIeeeProfile { definition })
}
