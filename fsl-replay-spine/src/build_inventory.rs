// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-661: the tables and providers admitted by this build.

use std::fmt::Write as _;

use fsl_semantics::check::capability_wire;
use fsl_semantics::library::bundle::CapabilityId;
use ix_trace_rs::implements;
use serde::ser::{SerializeMap, Serializer};
use serde::Serialize;

/// The wire format identifier of the inventory document.
pub(crate) const FORMAT: &str = "filament.build-inventory/v1";

/// The deterministic inventory of the FSL build (FSpec FR-560).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BuildInventory {
    /// The application identity and its version.
    pub(crate) application: Application,
    /// The language editions accepted by S1.
    pub editions: Vec<&'static str>,
    /// The header-selectable profile identities and direct requirements,
    /// ascending by identity.
    pub profiles: Vec<Profile>,
    /// Complete-V1 capability families and their feature identifiers.
    pub families: Vec<Family>,
    /// Every complete-V1 feature identifier in normative order: the known
    /// vocabulary, not a claim that every route implements it.
    pub features: Vec<String>,
    /// Providers linked into the supplied registry. A listing is a
    /// descriptor, not an availability claim.
    pub consumers: Vec<Consumer>,
}

/// The application named by the inventory.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Application {
    /// Stable application name.
    pub name: &'static str,
    /// The application version declared by the root FSL package.
    pub version: &'static str,
}

impl Application {
    /// FSL's one build identity. The inventory's `application` and the export
    /// `generator` (FR-1015) both read this constant.
    pub const BUILD: Self = Self {
        name: fsl_foundation::APPLICATION_NAME,
        version: fsl_foundation::APPLICATION_VERSION,
    };
}

/// One header-selectable profile.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Profile {
    /// Exact header identity.
    pub identity: &'static str,
    /// Direct profile requirements in the layer table's order.
    pub requires: Vec<&'static str>,
}

/// One normative feature family.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Family {
    /// The family identifier (for example, `SRC`).
    pub(crate) family: String,
    /// Feature identifiers owned by this family.
    pub features: Vec<String>,
}

/// One linked provider registered for the build.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Consumer {
    /// Provider backend identity.
    pub(crate) backend: String,
    /// Capability and mode pairs advertised by this provider.
    pub(crate) capabilities: Vec<Advertisement>,
}

/// One advertised capability/mode pair.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub(crate) struct Advertisement {
    /// Capability kind.
    pub(crate) kind: &'static str,
    /// Provider mode.
    pub(crate) mode: &'static str,
}

/// One of the five lists of the inventory.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InventoryList {
    /// The accepted editions.
    Editions,
    /// The header-selectable profiles.
    Profiles,
    /// The capability families.
    Families,
    /// The known feature identifiers.
    Features,
    /// The linked consumers.
    Consumers,
}

/// A list name that is none of the five.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error(
    "unknown inventory list {given:?}; expected one of {}",
    InventoryList::names()
)]
pub struct UnknownInventoryList {
    /// The value that was given.
    pub(crate) given: String,
}

impl InventoryList {
    /// The five lists in document order.
    pub const ALL: [Self; 5] = [
        Self::Editions,
        Self::Profiles,
        Self::Families,
        Self::Features,
        Self::Consumers,
    ];

    /// The five wire names, joined for a refusal message.
    fn names() -> String {
        Self::ALL.map(Self::as_wire).join(", ")
    }

    /// The list's member name in the document.
    pub(crate) const fn as_wire(self) -> &'static str {
        match self {
            Self::Editions => "editions",
            Self::Profiles => "profiles",
            Self::Families => "families",
            Self::Features => "features",
            Self::Consumers => "consumers",
        }
    }

    /// Read a list name; any value other than the five names refuses.
    #[implements("FR-661-AC-6", "FSpec-FR-560-AC-3")]
    #[ix_trace_rs::string_edge]
    pub fn from_wire(value: &str) -> Result<Self, UnknownInventoryList> {
        Self::ALL
            .into_iter()
            .find(|list| list.as_wire() == value)
            .ok_or_else(|| UnknownInventoryList {
                given: value.to_owned(),
            })
    }
}

/// The full inventory or one of its lists, written by one serializer.
#[derive(Clone, Copy, Debug)]
pub struct InventorySelection<'a> {
    inventory: &'a BuildInventory,
    list: Option<InventoryList>,
}

impl InventorySelection<'_> {
    fn includes(&self, list: InventoryList) -> bool {
        self.list.is_none_or(|selected| selected == list)
    }

    /// Serialize the selection as compact JSON bytes.
    pub fn to_bytes(&self) -> Result<Vec<u8>, serde_json::Error> {
        serde_json::to_vec(self)
    }

    /// Write the selection as text: the application line, then each selected
    /// list as a heading line followed by one line per entry, in document
    /// order.
    #[implements("FR-661-AC-5", "FSpec-FR-560-AC-1")]
    pub fn to_text(&self) -> String {
        let inventory = self.inventory;
        let mut text = format!(
            "application {} {}\n",
            inventory.application.name, inventory.application.version
        );
        if self.includes(InventoryList::Editions) {
            text.push_str("editions\n");
            for edition in &inventory.editions {
                let _ = writeln!(text, "{edition}");
            }
        }
        if self.includes(InventoryList::Profiles) {
            text.push_str("profiles\n");
            for profile in &inventory.profiles {
                let _ = write!(text, "{}", profile.identity);
                if !profile.requires.is_empty() {
                    let _ = write!(text, " requires {}", profile.requires.join(" "));
                }
                text.push('\n');
            }
        }
        if self.includes(InventoryList::Families) {
            text.push_str("families\n");
            for family in &inventory.families {
                let _ = writeln!(text, "{} {}", family.family, family.features.join(" "));
            }
        }
        if self.includes(InventoryList::Features) {
            text.push_str("features\n");
            for feature in &inventory.features {
                let _ = writeln!(text, "{feature}");
            }
        }
        if self.includes(InventoryList::Consumers) {
            text.push_str("consumers\n");
            for consumer in &inventory.consumers {
                let _ = write!(text, "{}", consumer.backend);
                for pair in &consumer.capabilities {
                    let _ = write!(text, " {}/{}", pair.kind, pair.mode);
                }
                text.push('\n');
            }
        }
        text
    }
}

impl Serialize for InventorySelection<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let inventory = self.inventory;
        let mut map = serializer.serialize_map(None)?;
        map.serialize_entry("format", FORMAT)?;
        map.serialize_entry("application", &inventory.application)?;
        if self.includes(InventoryList::Editions) {
            map.serialize_entry("editions", &inventory.editions)?;
        }
        if self.includes(InventoryList::Profiles) {
            map.serialize_entry("profiles", &inventory.profiles)?;
        }
        if self.includes(InventoryList::Families) {
            map.serialize_entry("families", &inventory.families)?;
        }
        if self.includes(InventoryList::Features) {
            map.serialize_entry("features", &inventory.features)?;
        }
        if self.includes(InventoryList::Consumers) {
            map.serialize_entry("consumers", &inventory.consumers)?;
        }
        map.end()
    }
}

impl BuildInventory {
    /// The full document.
    pub fn full(&self) -> InventorySelection<'_> {
        InventorySelection {
            inventory: self,
            list: None,
        }
    }

    /// The document restricted to one list, from the same serializer.
    pub fn select(&self, list: InventoryList) -> InventorySelection<'_> {
        InventorySelection {
            inventory: self,
            list: Some(list),
        }
    }

    /// Serialize this inventory as compact JSON bytes.
    pub fn to_bytes(&self) -> Result<Vec<u8>, serde_json::Error> {
        self.full().to_bytes()
    }

    /// Write this inventory as text.
    pub fn to_text(&self) -> String {
        self.full().to_text()
    }
}

/// Read the editions, profiles, families, features and linked providers this
/// build admits. All compiler-owned tables are read directly; no files,
/// environment variables or clocks are consulted. A provider whose origin is
/// not linked is not listed.
#[implements(
    "FR-1015-AC-8",
    "FR-661-AC-1",
    "FR-661-AC-3",
    "FR-661-AC-4",
    "FSpec-FR-560-AC-1"
)]
pub fn build_inventory(registry: &fsl_route::Registry) -> BuildInventory {
    use fsl_semantics::value::HeaderLayer;

    let families: Vec<_> = CapabilityId::complete_families()
        .into_iter()
        .map(|(family, members)| Family {
            family: family.to_owned(),
            features: members.iter().map(|id| id.as_str().to_owned()).collect(),
        })
        .collect();
    let features = families
        .iter()
        .flat_map(|family| family.features.iter().cloned())
        .collect();
    let mut profiles: Vec<_> = HeaderLayer::ALL
        .into_iter()
        .map(|layer| Profile {
            identity: layer.identity(),
            requires: layer
                .requires()
                .iter()
                .map(|required| required.identity())
                .collect(),
        })
        .collect();
    profiles.sort_by_key(|profile| profile.identity);
    let mut consumers: Vec<_> = registry
        .descriptors()
        .filter(|descriptor| descriptor.origin() == fsl_route::ProviderOrigin::Linked)
        .map(|descriptor| {
            let mut capabilities: Vec<_> = descriptor
                .advertises()
                .map(|(kind, mode)| Advertisement {
                    kind: capability_wire(kind),
                    mode: mode.to_wire(),
                })
                .collect();
            capabilities.sort_by_key(|pair| (pair.kind, pair.mode));
            Consumer {
                backend: descriptor.id().as_str().to_owned(),
                capabilities,
            }
        })
        .collect();
    consumers.sort_by(|left, right| left.backend.cmp(&right.backend));

    BuildInventory {
        application: Application::BUILD,
        editions: fsl_cst::EDITIONS.to_vec(),
        profiles,
        families,
        features,
        consumers,
    }
}

#[cfg(test)]
mod tests {
    use super::{build_inventory, Application, InventoryList};
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::BackendId;
    use fsl_route::{Candidate, ManifestMembers, ProviderOrigin, ProviderParty, Registry};
    use fsl_semantics::library::bundle::CapabilityId;
    use ix_trace_rs::trace;

    fn registry_with(origin: ProviderOrigin, backend: &str) -> Registry {
        let mut registry = Registry::new();
        let descriptor = fsl_route::descriptor_from_manifest(
            Candidate::new(BackendId::new(backend)),
            origin,
            match origin {
                ProviderOrigin::Linked => ProviderParty::FirstParty,
                ProviderOrigin::Process => ProviderParty::ThirdParty,
            },
            [(Some("value-validity"), Some("unbounded"))],
            ManifestMembers {
                domains: Some(&[DomainKind::Integer.to_wire()]),
                ..ManifestMembers::default()
            },
        )
        .expect("the descriptor is valid");
        registry
            .register(descriptor)
            .expect("the descriptor registers");
        registry
    }

    /// The lists read the compiler's own tables, `profiles` ascend by
    /// identity, and the application is the one build constant.
    #[test]
    #[trace("TC-1742", "FR-661-AC-1", "FSpec-FR-560-AC-1")]
    fn the_lists_equal_the_compiler_tables() {
        let inventory = build_inventory(&Registry::new());
        let ids: Vec<String> = CapabilityId::complete_inventory()
            .iter()
            .map(|id| id.as_str().to_owned())
            .collect();
        assert_eq!(inventory.features, ids);
        let grouped: Vec<String> = inventory
            .families
            .iter()
            .flat_map(|family| family.features.clone())
            .collect();
        assert_eq!(grouped, ids);
        assert_eq!(
            inventory
                .families
                .iter()
                .map(|family| family.family.as_str())
                .collect::<Vec<_>>(),
            CapabilityId::complete_families()
                .iter()
                .map(|(family, _)| *family)
                .collect::<Vec<_>>()
        );
        assert_eq!(inventory.editions, fsl_cst::EDITIONS);
        let identities: Vec<&str> = inventory.profiles.iter().map(|p| p.identity).collect();
        assert!(
            identities.windows(2).all(|pair| pair[0] < pair[1]),
            "{identities:?}"
        );
        let mut table: Vec<&str> = fsl_semantics::value::HeaderLayer::ALL
            .into_iter()
            .map(|layer| layer.identity())
            .collect();
        table.sort_unstable();
        assert_eq!(identities, table);
        assert_eq!(inventory.application, Application::BUILD);
        assert_eq!(inventory.application.name, "filament-spec-language");
        assert_eq!(
            inventory.application.version,
            fsl_foundation::APPLICATION_VERSION
        );
        assert!(inventory.consumers.is_empty());
    }

    /// Two calls give equal bytes; one linked provider adds one consumer and
    /// changes no other list.
    #[test]
    #[trace("TC-1742", "FR-661-AC-3", "FSpec-FR-560-AC-1")]
    fn a_linked_provider_adds_exactly_one_consumer() {
        let base = build_inventory(&Registry::new());
        assert_eq!(
            base.to_bytes().expect("writes"),
            build_inventory(&Registry::new())
                .to_bytes()
                .expect("writes")
        );
        let after = build_inventory(&registry_with(ProviderOrigin::Linked, "inventory-provider"));
        assert_eq!(after.editions, base.editions);
        assert_eq!(after.profiles, base.profiles);
        assert_eq!(after.families, base.families);
        assert_eq!(after.features, base.features);
        assert_eq!(after.consumers.len(), 1);
        assert_eq!(after.consumers[0].backend, "inventory-provider");
        assert_eq!(after.consumers[0].capabilities.len(), 1);
        assert_eq!(after.consumers[0].capabilities[0].kind, "value-validity");
        assert_eq!(after.consumers[0].capabilities[0].mode, "unbounded");
        let document: serde_json::Value =
            serde_json::from_slice(&after.to_bytes().expect("writes")).expect("json");
        assert_eq!(
            document["consumers"],
            serde_json::json!([{"backend": "inventory-provider",
                "capabilities": [{"kind": "value-validity", "mode": "unbounded"}]}])
        );
        assert_eq!(document["families"][0]["family"], "SRC");
    }

    /// A process-origin descriptor is a registration descriptor, not part of
    /// the build, so it is not listed.
    #[test]
    #[trace("TC-1742", "FR-661-AC-4")]
    fn a_process_descriptor_is_not_listed() {
        let with_process = build_inventory(&registry_with(ProviderOrigin::Process, "plugin"));
        assert_eq!(with_process, build_inventory(&Registry::new()));
    }

    /// The text form is a heading and one line per entry for each list.
    #[test]
    #[trace("TC-1742", "FR-661-AC-5", "FSpec-FR-560-AC-1")]
    fn the_text_form_lists_each_entry_under_its_heading() {
        let inventory =
            build_inventory(&registry_with(ProviderOrigin::Linked, "inventory-provider"));
        let text = inventory.to_text();
        assert_eq!(
            text,
            build_inventory(&registry_with(ProviderOrigin::Linked, "inventory-provider")).to_text()
        );
        let lines: Vec<&str> = text.lines().collect();
        assert!(lines[0].starts_with("application filament-spec-language "));
        let heading = |name: &str| lines.iter().position(|line| *line == name).expect(name);
        let positions: Vec<usize> = InventoryList::ALL
            .iter()
            .map(|list| heading(list.as_wire()))
            .collect();
        assert!(positions.windows(2).all(|pair| pair[0] < pair[1]));
        assert_eq!(lines[heading("editions") + 1], "1-draft");
        assert_eq!(
            heading("consumers") - heading("features") - 1,
            inventory.features.len()
        );
        assert_eq!(
            lines[heading("consumers") + 1],
            "inventory-provider value-validity/unbounded"
        );
        let one = inventory.select(InventoryList::Editions).to_text();
        assert!(!one.contains("profiles"), "{one}");
    }

    /// An unknown list is refused naming the value and the five names, and a
    /// selected document keeps the full document's member order.
    #[test]
    #[trace("TC-1742", "FR-661-AC-6", "FSpec-FR-560-AC-3")]
    fn an_unknown_list_is_refused_and_a_selection_shares_the_serializer() {
        let refusal = InventoryList::from_wire("widgets").expect_err("not a list");
        let message = refusal.to_string();
        for name in [
            "widgets",
            "editions",
            "profiles",
            "families",
            "features",
            "consumers",
        ] {
            assert!(message.contains(name), "{name}: {message}");
        }
        for list in InventoryList::ALL {
            assert_eq!(InventoryList::from_wire(list.as_wire()), Ok(list));
        }
        let inventory = build_inventory(&Registry::new());
        let selected = String::from_utf8(
            inventory
                .select(InventoryList::Profiles)
                .to_bytes()
                .unwrap(),
        )
        .unwrap();
        let full = String::from_utf8(inventory.to_bytes().unwrap()).unwrap();
        assert!(selected.starts_with(r#"{"format":"filament.build-inventory/v1","application":"#));
        let profiles = selected.find(r#","profiles":"#).expect("profiles");
        assert!(full.contains(&selected[profiles..selected.len() - 1]));
        assert!(!selected.contains("editions"));
    }

    /// Every feature the inventory lists resolves; an id outside it refuses.
    #[test]
    #[trace("TC-1742", "FSpec-FR-132-AC-3")]
    fn an_id_absent_from_features_refuses_and_every_listed_id_resolves() {
        let inventory = build_inventory(&Registry::new());
        for feature in &inventory.features {
            CapabilityId::complete(feature).expect("a listed feature resolves");
        }
        for feature in ["V1-SRC-016", "V1-TYPE-032", "V1-TOOL-011"] {
            assert!(inventory.features.iter().any(|listed| listed == feature));
        }
        for unknown in ["V1-SRC-999", "V1-UNKNOWN-001", "V1-SRC-X"] {
            assert!(CapabilityId::complete(unknown).is_err(), "{unknown}");
        }
    }
}
