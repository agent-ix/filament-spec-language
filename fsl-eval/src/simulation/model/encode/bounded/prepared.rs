// SPDX-License-Identifier: AGPL-3.0-or-later
//! Immutable native projection fragments; never a memo of states or custody.

use super::super::super::{ModelSimState, ModelSystem};

#[cfg(test)]
mod tests;
use super::*;
use ix_trace_rs::implements;

/// A native key encoder bound to one rebuilt system and explicit identity policy.
///
/// Only complete immutable declaration/layout projections are retained.
/// Every call projects its current state through the original native codec.
pub struct ModelKeyEncoder<'s, 'm> {
    system: &'s ModelSystem<'m>,
    identity: IdentityLimits,
    fragments: RefCell<Fragments>,
}

pub(super) enum OrderBytes {
    Owned(Vec<u8>),
    Prepared(Arc<CanonicalValue>),
}
impl std::ops::Deref for OrderBytes {
    type Target = [u8];
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Prepared(value) => value.as_bytes(),
        }
    }
}

impl<'s, 'a> Bounded<'s, 'a> {
    #[implements("FR-120-AC-42")]
    fn with_fragments(scope: &'s Scope<'a>, fragments: &'s RefCell<Fragments>) -> Self {
        Self {
            fragments: Some(fragments),
            ..Self::new(scope)
        }
    }

    #[implements("FR-120-AC-42")]
    pub(super) fn order_bytes(&self, node: usize) -> Result<OrderBytes, ModelKeyError> {
        if let Some(ArenaNode::Prepared(value)) = self.nodes.get(node) {
            // Its opaque native owner already certifies the exact canonical
            // bytes used by ordering. Borrow that immutable projection;
            // comparisons below still charge every examined byte.
            self.scope.poll()?;
            return Ok(OrderBytes::Prepared(Arc::clone(value)));
        }
        self.encode_node(node).map(OrderBytes::Owned)
    }
}

impl<'s, 'm> ModelKeyEncoder<'s, 'm> {
    #[implements("FR-120-AC-42")]
    pub(in super::super::super) fn new<'k>(
        system: &'s ModelSystem<'m>,
        identity: IdentityLimits,
        ctx: &impl KeyRoute<'k>,
    ) -> Result<Self, ModelKeyError> {
        Scope::admitted(identity, ctx).poll()?;
        Ok(Self {
            system,
            identity,
            fragments: RefCell::new(Fragments(Vec::new())),
        })
    }

    /// Encode the current state's original raw key under the route's bounds.
    ///
    /// # Errors
    /// The kernel stop of a storage bound or cancellation, or an identity or
    /// encoding refusal.
    #[implements("FR-120-AC-4", "FR-120-AC-42")]
    pub fn encode<'k>(
        &mut self,
        state: &ModelSimState,
        ctx: &crate::context::EvalContext<'k>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        let scope = Scope::admitted(self.identity, ctx);
        let mut sink = Bounded::with_fragments(&scope, &self.fragments);
        scope.poll()?;
        projection::project_model_state(
            &mut sink,
            &self.system.model,
            state.state(),
            self.system.typing(),
        )?;
        scope.poll()?;
        sink.finish_preordered_bytes()
    }
}

pub(super) enum FragmentKey<'a> {
    EmptyMap,
    Declaration(super::super::DeclarationRecord<'a>),
    Population(&'a DeclarationKey),
    Reference(&'a DeclarationKey, &'a str),
}

impl FragmentKey<'_> {
    fn parts(&self) -> (u8, &str, &str, Option<&str>) {
        match self {
            Self::EmptyMap => (3, "", "", None),
            Self::Declaration(value) => (0, value.package, value.node, None),
            Self::Population(value) => (1, &value.package, &value.node, None),
            Self::Reference(value, object) => (2, &value.package, &value.node, Some(object)),
        }
    }
}

struct Fragment {
    kind: u8,
    package: String,
    node: String,
    object: Option<String>,
    value: Arc<CanonicalValue>,
}

pub(super) struct Fragments(Vec<Fragment>);

impl Fragments {
    #[implements("FR-120-AC-42")]
    pub(super) fn find(
        &self,
        key: &FragmentKey<'_>,
        scope: &Scope<'_>,
    ) -> Result<Option<Arc<CanonicalValue>>, ModelKeyError> {
        let (kind, package, node, object) = key.parts();
        for entry in &self.0 {
            scope.poll()?;
            if entry.kind != kind
                || !scope.text_equal(&entry.package, package)?
                || !scope.text_equal(&entry.node, node)?
            {
                continue;
            }
            scope.poll()?;
            let same = match (entry.object.as_deref(), object) {
                (None, None) => true,
                (Some(left), Some(right)) => scope.text_equal(left, right)?,
                _ => false,
            };
            if same {
                scope.poll()?;
                return Ok(Some(Arc::clone(&entry.value)));
            }
        }
        Ok(None)
    }

    #[implements("FR-120-AC-42")]
    pub(super) fn insert(
        &mut self,
        key: FragmentKey<'_>,
        value: CanonicalValue,
    ) -> Result<Arc<CanonicalValue>, ModelKeyError> {
        let (kind, package, node, object) = key.parts();
        let package = retained_text(package)?;
        let node = retained_text(node)?;
        let object = object.map(retained_text).transpose()?;
        let value = Arc::new(value);
        self.0
            .try_reserve(1)
            .map_err(|_| EncodingRefusal::Allocation {
                requested: size_of::<Fragment>(),
            })?;
        self.0.push(Fragment {
            kind,
            package,
            node,
            object,
            value: Arc::clone(&value),
        });
        Ok(value)
    }
}

#[implements("FR-120-AC-42")]
fn retained_text(value: &str) -> Result<String, ModelKeyError> {
    let mut text = String::new();
    text.try_reserve_exact(value.len())
        .map_err(|_| EncodingRefusal::Allocation {
            requested: value.len(),
        })?;
    text.push_str(value);
    Ok(text)
}

impl Bounded<'_, '_> {
    #[implements("FR-120-AC-42")]
    fn finish_preordered_bytes(&self) -> Result<Vec<u8>, ModelKeyError> {
        let root = self
            .root
            .ok_or(ModelKeyError::Unsupported("identity root"))?;
        self.scope.canonical_preordered(|writer| {
            write_arena_using(self.scope, &self.nodes, root, writer, true)
        })
    }

    /// Prepare through the same native writer under the same bounds.
    #[implements("FR-120-AC-42")]
    fn certified(&self) -> Result<CanonicalValue, ModelKeyError> {
        let root = self
            .root
            .ok_or(ModelKeyError::Unsupported("identity root"))?;
        let bytes = self
            .scope
            .canonical(|writer| write_arena(self.scope, &self.nodes, root, writer))?;
        CanonicalValue::new(&bytes, self.scope.identity.input_bytes).map_err(|error| {
            ModelKeyError::Unsupported(match error {
                filament_canonical::CanonicalValueError::Read(_) => "canonical projection read",
                filament_canonical::CanonicalValueError::Encode(_) => "canonical projection encode",
                filament_canonical::CanonicalValueError::NotCanonical => {
                    "canonical projection validation"
                }
                _ => "canonical projection",
            })
        })
    }

    #[implements("FR-120-AC-42")]
    pub(super) fn prepared(
        &mut self,
        key: FragmentKey<'_>,
        project: impl FnOnce(&mut Bounded<'_, '_>) -> Result<(), ModelKeyError>,
    ) -> Result<bool, ModelKeyError> {
        let Some(fragments) = self.fragments else {
            return Ok(false);
        };
        let found = fragments.borrow().find(&key, self.scope)?;
        let value = match found {
            Some(value) => value,
            None => {
                // A miss stages its whole projection separately. A failed
                // construction never inserts a partial fragment or child.
                let mut nested = Bounded::new(self.scope);
                project(&mut nested)?;
                let value = nested.certified()?;
                fragments.borrow_mut().insert(key, value)?
            }
        };
        self.separator()?;
        self.charge(value.as_bytes().len())?;
        self.store(ArenaNode::Prepared(value))?;
        Ok(true)
    }
}

impl Scope<'_> {
    #[implements("FR-120-AC-42")]
    fn canonical_preordered(
        &self,
        encode: impl FnOnce(&mut Writer<'_, Output<'_, '_>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        let mut output = Output {
            scope: self,
            bytes: Vec::new(),
        };
        let mut writer = Writer::new(&mut output, Limits::new(self.identity.input_bytes));
        let result = encode(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        // Ordering is a native writer choice; these remain ordinary key
        // failures, with their original post-action cancellation precedence.
        self.encoding_result(result, false)?;
        Ok(output.bytes)
    }
}
