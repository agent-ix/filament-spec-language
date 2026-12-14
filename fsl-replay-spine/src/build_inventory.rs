// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-661: the tables and providers admitted by this build.

use std::fmt::Write as _;

use fsl_semantics::check::capability_wire;
use fsl_semantics::library::bundle::CapabilityId;
use ix_trace_rs::implements;
use serde::ser::{SerializeMap, Serializer};
use serde::Serialize;

/// The wire format identifier of the inventory document.
pub const FORMAT: &str = "filament.build-inventory/v1";

/// The deterministic inventory of the FSL build (FSpec FR-560).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BuildInventory {
    /// The application identity and its version.
    pub application: Application,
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
    pub family: String,
    /// Feature identifiers owned by this family.
    pub features: Vec<String>,
}

/// One linked provider registered for the build.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Consumer {
    /// Provider backend identity.
    pub backend: String,
    /// Capability and mode pairs advertised by this provider.
    pub capabilities: Vec<Advertisement>,
}

/// One advertised capability/mode pair.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Advertisement {
    /// Capability kind.
    pub kind: &'static str,
    /// Provider mode.
    pub mode: &'static str,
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
#[error("unknown inventory list {given:?}; expected one of {}", InventoryList::NAMES)]
pub struct UnknownInventoryList {
    /// The value that was given.
    pub given: String,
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
    const NAMES: &'static str = "editions, profiles, families, features, consumers";

    /// The list's member name in the document.
    pub const fn as_wire(self) -> &'static str {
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
