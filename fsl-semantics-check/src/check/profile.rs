// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-110: E3 resolves a unit's header profile selections against the
//! closed typed definition roles.
//!
//! A header selects one of the closed `header_selectable_layers` roles (the
//! six layers of FSpec AD-003, including the `root` row
//! `filament.value.complete/v1`); qualification applicability is determined by
//! the typed semantic roles. A clause
//! profile resolves against its clause family's closed semantic profile
//! definition (ADR-012 §2): the
//! `ProtocolClause` family's is [`protocol_profile`] and the `TemporalTrace`
//! family's is [`TemporalProfile`]. Every other header profile reaches the
//! `Value` table.

use filament_checked::model::temporal::TemporalProfile;
use filament_exact::DivisionProfile;
use filament_semantic_value::definition::{PackageCause, PackageRefusal};
use filament_semantic_value::selection::DefinitionRef;
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::{Code, Span};
use ix_trace_rs::implements;

use crate::value::definition::{DefinitionReference, DefinitionRole};
use crate::value::layer::HeaderLayer;

/// The publishing authority of the clause families' profiles.
pub(super) const CLAUSE_PROFILE_AUTHORITY: &str = "agent-ix";

/// The protocol clause family's one profile: bounded finite global
/// choreography (FSpec FR-322 `protocol_profile`).
const PROTOCOL_PROFILE: &str = "filament.protocol.finite-global/v1";

/// The source profile that requires certified proofs by default (FSL FR-1052).
const CERTIFIED_ASSURANCE_PROFILE: &str = "filament.assurance.certified/v1";

/// A source-selectable assurance policy profile (FSL FR-1052).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AssuranceProfile {
    /// Require certified proofs unless the request explicitly opts out.
    Certified,
}

impl AssuranceProfile {
    /// The profile's definition identity.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::Certified => CERTIFIED_ASSURANCE_PROFILE,
        }
    }

    /// The assurance policy profile selected by `identity`, if supported.
    #[ix_trace_rs::string_edge]
    pub fn from_identity(identity: &str) -> Option<Self> {
        (identity == CERTIFIED_ASSURANCE_PROFILE).then_some(Self::Certified)
    }
}

/// The `protocol_profile` definition a header profile `identity` selects, if
/// it is admitted for the `ProtocolClause` family (FR-110). The one
/// place a header profile's spelling is read for that family.
#[ix_trace_rs::string_edge]
pub(crate) fn protocol_profile(identity: &str) -> Option<DefinitionReference> {
    (identity == PROTOCOL_PROFILE).then(|| DefinitionReference {
        authority: CLAUSE_PROFILE_AUTHORITY.to_owned(),
        identity: PROTOCOL_PROFILE.to_owned(),
    })
}

/// The profile a header identity selects, if it is admitted for the
/// `TemporalTrace` family (FR-110). The one place a header profile's
/// spelling is read for that family.
#[ix_trace_rs::string_edge]
pub fn temporal_profile_from_identity(identity: &str) -> Option<TemporalProfile> {
    TemporalProfile::ALL
        .into_iter()
        .find(|profile| profile.identity() == identity)
}

/// The profile's definition as a [`DefinitionReference`].
pub fn temporal_profile_definition(profile: TemporalProfile) -> DefinitionReference {
    DefinitionReference {
        authority: CLAUSE_PROFILE_AUTHORITY.to_owned(),
        identity: profile.identity().to_owned(),
    }
}

/// Why a header profile does not resolve (FR-110's table).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProfileCause {
    /// Two selected integer-division definitions disagree.
    ConflictingDefinition,
    /// The identity is not a closed semantic role: `unknown_profile`/`unsupported-selection`.
    UnsupportedSelection,
    /// The identity is a closed semantic role other than `root`:
    /// `unknown_profile`/`wrong-selection-role`.
    WrongSelectionRole,
}

/// One header profile E3 refused, retaining the supplied selection and the
/// row it was compared with.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProfileRefusal {
    /// Origin of a conflicting caller selection, when supplied externally.
    pub supplied_by: Option<String>,
    /// The profile's local alias.
    pub alias: String,
    /// The span of the selection's identity literal.
    pub identity_span: Span,
    /// The definition identity the header selected.
    pub selected: String,
    /// The role a header profile must select.
    pub required_role: DefinitionRole,
    /// The conflicting definition, or the root role used for a role refusal.
    pub root: DefinitionReference,
    /// Why it refused.
    pub cause: ProfileCause,
}

impl ProfileRefusal {
    /// The `filament.native.diagnostics/v1` code.
    pub fn code(&self) -> Code {
        match self.cause {
            ProfileCause::ConflictingDefinition => Code::InvalidPackage,
            ProfileCause::UnsupportedSelection | ProfileCause::WrongSelectionRole => {
                Code::UnknownProfile
            }
        }
    }

    /// The `filament.native.diagnostics/v1` cause tag.
    pub fn cause(&self) -> &'static str {
        match self.cause {
            ProfileCause::ConflictingDefinition => "conflicting-definition",
            ProfileCause::UnsupportedSelection => "unsupported-selection",
            ProfileCause::WrongSelectionRole => "wrong-selection-role",
        }
    }

    /// The located profile refusal with the retained selection identities.
    pub fn message(&self) -> String {
        match self.cause {
            ProfileCause::ConflictingDefinition => format!(
                "integer-division law `{}` selected by header profile `{}` conflicts with `{}` supplied by `{}`",
                self.selected,
                self.alias,
                self.root.identity,
                self.supplied_by.as_deref().unwrap_or("header profile")
            ),
            ProfileCause::UnsupportedSelection | ProfileCause::WrongSelectionRole => format!(
                "header profile `{}` selecting `{}` does not resolve: {}/{}",
                self.alias,
                self.selected,
                self.code().as_str(),
                self.cause()
            ),
        }
    }
}

/// Resolve an integer-division header identity to its exact definition role.
#[ix_trace_rs::string_edge]
pub fn integer_division_role(identity: &str) -> Option<DefinitionRole> {
    [
        DefinitionRole::IntegerDivisionEuclidean,
        DefinitionRole::IntegerDivisionFloor,
        DefinitionRole::IntegerDivisionTruncating,
    ]
    .into_iter()
    .find(|role| role.identity() == identity)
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
        let (authority, identity) = ("agent-ix", role.identity());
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

/// Compose a unit's header laws with an optional admitted caller law (FR-670).
#[ix_trace_rs::string_edge]
pub fn resolve_integer_division(
    profiles: &[AuthoredProfileSelection],
    supplied: Option<(
        filament_checked::integer_division::AdmittedIntegerDivision,
        &str,
    )>,
) -> Result<Option<filament_checked::integer_division::AdmittedIntegerDivision>, Box<ProfileRefusal>>
{
    let mut selected = supplied.map(|(law, _)| law);
    for profile in profiles {
        let Some(role) = integer_division_role(&profile.selection.identity) else {
            continue;
        };
        let refusal = |cause, other| {
            Box::new(ProfileRefusal {
                alias: profile.selection.alias.clone(),
                identity_span: profile.identity_span,
                selected: profile.selection.identity.clone(),
                required_role: role,
                root: other,
                cause,
                supplied_by: supplied.map(|(_, origin)| origin.to_owned()),
            })
        };
        if let Some(law) = selected {
            if law.profile().definition_identity() != role.identity() {
                return Err(refusal(
                    ProfileCause::ConflictingDefinition,
                    DefinitionReference {
                        authority: CLAUSE_PROFILE_AUTHORITY.to_owned(),
                        identity: law.profile().definition_identity().to_owned(),
                    },
                ));
            }
        } else {
            selected = Some(
                admit_integer_division(&[role.reference()], None)
                    .map_err(|_| refusal(ProfileCause::UnsupportedSelection, role.reference()))?,
            );
        }
    }
    Ok(selected)
}

/// Resolve each header profile by identity against the closed typed profile
/// roles of the value, model, temporal, protocol and composition families, in
/// source order
/// (FR-110). Every refusing
/// profile is returned, in source order.
///
/// An identity no layer has that `extension_of` classifies as an extension
/// definition is an extension selection (FR-110 "Extension selection"), not a
/// refusal. The selections are returned in header source order, each once.
#[implements("FR-1052-AC-17", "FR-1044-AC-20")]
pub fn resolve_profiles(
    profiles: &[AuthoredProfileSelection],
    extension_of: &dyn Fn(&str) -> Option<DefinitionRef>,
) -> Result<Vec<DefinitionRef>, fsl_foundation::NonEmptyVec<ProfileRefusal>> {
    let root = DefinitionRole::Root.reference();
    let mut extensions: Vec<DefinitionRef> = Vec::new();
    let refusals: Vec<ProfileRefusal> = profiles
        .iter()
        .filter_map(|profile| {
            let selected = profile.selection.identity.as_str();
            let cause = if HeaderLayer::from_identity(selected).is_some()
                || protocol_profile(selected).is_some()
                || crate::check::temporal_profile_from_identity(selected).is_some()
                || AssuranceProfile::from_identity(selected).is_some()
                || integer_division_role(selected).is_some()
                || selected == crate::check::GUARANTEE_POWERSET_COMPOSITION_PROFILE
            {
                return None;
            } else if let Some(extension) = extension_of(selected) {
                if !extensions.contains(&extension) {
                    extensions.push(extension);
                }
                return None;
            } else if DefinitionRole::ALL
                .into_iter()
                .any(|role| role.identity() == selected)
                || crate::value::definition::ModelRole::ALL
                    .into_iter()
                    .any(|role| role.identity() == selected)
                || crate::value::definition::TemporalRole::ALL
                    .into_iter()
                    .any(|role| role.identity() == selected)
            {
                ProfileCause::WrongSelectionRole
            } else {
                ProfileCause::UnsupportedSelection
            };
            Some(ProfileRefusal {
                supplied_by: None,
                alias: profile.selection.alias.clone(),
                identity_span: profile.identity_span,
                selected: selected.to_owned(),
                required_role: DefinitionRole::Root,
                root: root.clone(),
                cause,
            })
        })
        .collect();
    match fsl_foundation::NonEmptyVec::try_from_vec(refusals) {
        Ok(refusals) => Err(refusals),
        Err(_) => Ok(extensions),
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// FR-110: an unsupported header identity is named alongside its binding,
    /// while a known value-layer identity resolves without a refusal.
    #[trace("FR-110-AC-1", "FR-110-AC-2")]
    #[test]
    fn unsupported_header_profile_message_names_binding_and_selection() {
        let selection = |identity: &str| AuthoredProfileSelection {
            selection: filament_semantic_value::selection::ProfileSelection {
                alias: "v".to_owned(),
                identity: identity.to_owned(),
            },
            span: Span { start: 0, end: 0 },
            identity_span: Span { start: 0, end: 0 },
        };
        let unknown = selection("quire.value.complete/v1");
        let refusals = resolve_profiles(&[unknown], &|_| None)
            .expect_err("an unrecognized header profile refuses");
        let refusal = &refusals[0];
        assert_eq!(refusal.code(), Code::UnknownProfile);
        assert_eq!(refusal.cause(), "unsupported-selection");
        let message = refusal.message();
        assert!(message.contains("`v`"), "message was: {message}");
        assert!(
            message.contains("`quire.value.complete/v1`"),
            "message was: {message}"
        );

        assert!(
            resolve_profiles(&[selection("filament.value.complete/v1")], &|_| None).is_ok(),
            "a known filament profile resolves without a refusal"
        );
    }

    /// FR-110: a header profile naming the protocol clause family's profile
    /// resolves against that family's closed profile set, and selects it as the package's
    /// `protocol_profile`; a profile outside its closed set still refuses.
    #[trace("FR-092-AC-18", "TC-1021")]
    #[test]
    fn the_protocol_profile_resolves_in_the_protocol_profile_set() {
        let selection = |identity: &str| AuthoredProfileSelection {
            selection: filament_semantic_value::selection::ProfileSelection {
                alias: "p".to_owned(),
                identity: identity.to_owned(),
            },
            span: Span { start: 0, end: 0 },
            identity_span: Span { start: 0, end: 0 },
        };
        let protocol = selection("filament.protocol.finite-global/v1");
        assert_eq!(
            resolve_profiles(std::slice::from_ref(&protocol), &|_| None),
            Ok(Vec::new())
        );
        assert_eq!(
            protocol_profile(&protocol.selection.identity),
            Some(DefinitionReference {
                authority: "agent-ix".to_owned(),
                identity: "filament.protocol.finite-global/v1".to_owned(),
            })
        );
        let unknown = selection("filament.protocol.unknown/v1");
        assert_eq!(protocol_profile(&unknown.selection.identity), None);
        let refused =
            resolve_profiles(&[unknown], &|_| None).expect_err("an unknown profile refuses");
        assert_eq!(refused[0].cause, ProfileCause::UnsupportedSelection);
    }

    /// FR-326, FR-234: the five temporal profiles, the timed
    /// profile `filament.temporal.timed/v1` among them, resolve in the
    /// `TemporalTrace` family's closed profile set by identity, each as bounded or not;
    /// a near-miss identity refuses.
    #[test]
    fn the_temporal_profiles_resolve_in_the_temporal_profile_set() {
        let selection = |identity: &str| AuthoredProfileSelection {
            selection: filament_semantic_value::selection::ProfileSelection {
                alias: "t".to_owned(),
                identity: identity.to_owned(),
            },
            span: Span { start: 0, end: 0 },
            identity_span: Span { start: 0, end: 0 },
        };
        for profile in TemporalProfile::ALL {
            assert_eq!(
                crate::check::temporal_profile_from_identity(profile.identity()),
                Some(profile)
            );
            assert_eq!(
                resolve_profiles(&[selection(profile.identity())], &|_| None),
                Ok(Vec::new())
            );
            assert_eq!(
                profile.is_bounded(),
                !matches!(
                    profile,
                    TemporalProfile::InfiniteTrace | TemporalProfile::Timed
                )
            );
        }
        assert_eq!(
            crate::check::temporal_profile_from_identity("filament.temporal.timed/v1"),
            Some(TemporalProfile::Timed)
        );
        for unknown in [
            "filament.temporal.timed/v2",
            "filament.temporal.Timed/v1",
            "filament.temporal.infinite-trace/v2",
            "filament.temporal.Infinite-trace/v1",
        ] {
            assert_eq!(crate::check::temporal_profile_from_identity(unknown), None);
            let refused = resolve_profiles(&[selection(unknown)], &|_| None).expect_err("refuses");
            assert_eq!(refused[0].cause, ProfileCause::UnsupportedSelection);
        }
    }
}
