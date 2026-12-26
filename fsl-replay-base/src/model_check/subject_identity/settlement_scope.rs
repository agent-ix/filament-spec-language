// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete metadata for the data-only settlement scope boundary.

use core::mem::size_of;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, Integer, NodeKey, NodePathIter, Stop, StorageBudget, StorageLease};
use fsl_foundation::bound::{DomainKind, FiniteBound, ProofBound};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use serde_json::Value;

use super::{Bound, DomainKey, SubjectIdentity};

/// Why settlement metadata could not be projected.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScopeProjectionError {
    /// The caller's output owner refused another projected node.
    Policy(OutputAdmissionFailure),
    /// The allocator refused an admitted reservation of `requested` bytes.
    Allocation {
        /// The bytes the allocator refused.
        requested: usize,
    },
    /// A size could not be represented.
    Capacity {
        /// The bytes that could not be represented.
        requested: usize,
    },
    /// The kernel stopped projection under the caller's bounds or storage owner.
    Stopped(Stop),
}

type Error = ScopeProjectionError;

impl SubjectIdentity {
    /// Project this identity into concrete settlement metadata.
    ///
    /// `model-subject/v1` arrays retain every identity component and tag.
    /// Set and map rows follow their canonical ordering; universe keys and
    /// variant members retain their listed order. Exact integers use decimal
    /// strings. This is metadata, not a new native identity or native decoder.
    ///
    /// # Errors
    /// The original output owner's refusal or the requested allocation failure.
    #[implements("FR-1051-AC-43")]
    pub fn to_settlement_scope(
        &self,
        owner: &mut OutputAdmission,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Value, Error> {
        project_scope(
            &self.initial,
            &self.universes,
            &self.packages,
            BoundRows::Stored(&self.proof_bounds),
            Projection {
                owner,
                bounds,
                storage,
                held: storage.reserve(0).map_err(Error::Stopped)?,
            },
        )
    }
}

/// Write supplied canonical identity components as settlement metadata.
/// Set/map rows and proof bounds must already have their canonical order.
/// Universe member order is retained. No identity is constructed or derived.
///
/// # Errors
/// Preserves the supplied owner's denial and native allocation failure.
#[implements("FR-1051-AC-43")]
pub fn project_settlement_scope(
    initial: &BTreeSet<(String, String)>,
    universes: &BTreeMap<DeclarationKey, Vec<String>>,
    packages: &BTreeSet<String>,
    proof_bounds: &[&ProofBound],
    owner: &mut OutputAdmission,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, Error> {
    project_scope(
        initial,
        universes,
        packages,
        BoundRows::Supplied(proof_bounds),
        Projection {
            owner,
            bounds,
            storage,
            held: storage.reserve(0).map_err(Error::Stopped)?,
        },
    )
}

enum BoundRows<'a> {
    Stored(&'a [super::BoundKey]),
    Supplied(&'a [&'a ProofBound]),
}

#[implements("FR-1051-AC-43")]
fn project_scope(
    initial_rows: &BTreeSet<(String, String)>,
    universe_rows: &BTreeMap<DeclarationKey, Vec<String>>,
    package_rows: &BTreeSet<String>,
    bound_rows: BoundRows<'_>,
    mut output: Projection<'_>,
) -> Result<Value, Error> {
    let mut root = output.array(5)?;
    root.push(output.text("model-subject/v1")?);
    let mut initial = output.array(initial_rows.len())?;
    for (authority, identity) in initial_rows {
        let mut row = output.array(2)?;
        row.push(output.text(authority)?);
        row.push(output.text(identity)?);
        initial.push(Value::Array(row));
    }
    root.push(Value::Array(initial));
    let mut universes = output.array(universe_rows.len())?;
    for (key, members) in universe_rows {
        let mut row = output.array(3)?;
        row.push(output.text(&key.package)?);
        row.push(output.text(&key.node)?);
        row.push(output.strings(members)?);
        universes.push(Value::Array(row));
    }
    root.push(Value::Array(universes));
    let mut packages = output.array(package_rows.len())?;
    for package in package_rows {
        packages.push(output.text(package)?);
    }
    root.push(Value::Array(packages));
    let length = match &bound_rows {
        BoundRows::Stored(rows) => rows.len(),
        BoundRows::Supplied(rows) => rows.len(),
    };
    let mut bounds = output.array(length)?;
    match bound_rows {
        BoundRows::Stored(rows) => {
            for (domain, kind, bound) in rows {
                let bound = match bound {
                    Bound::Cardinality(n) => BoundValue::Cardinality(*n),
                    Bound::IntegerRange(a, b) => BoundValue::IntegerRange(a, b),
                    Bound::Depth(n) => BoundValue::Depth(*n),
                    Bound::Variants(members) => BoundValue::Variants(members),
                };
                bounds.push(output.bound_row(domain, *kind, bound)?);
            }
        }
        BoundRows::Supplied(rows) => {
            for bound in rows {
                let value = match bound.bound() {
                    FiniteBound::Cardinality { maximum } => BoundValue::Cardinality(*maximum),
                    FiniteBound::IntegerRange(range) => {
                        BoundValue::IntegerRange(range.lower(), range.upper())
                    }
                    FiniteBound::Depth { maximum } => BoundValue::Depth(maximum.get()),
                    FiniteBound::Variants { members } => BoundValue::Variants(members),
                };
                bounds.push(output.bound_row(bound.domain(), bound.kind(), value)?);
            }
        }
    }
    root.push(Value::Array(bounds));
    Ok(Value::Array(root))
}

enum BoundValue<'a> {
    Cardinality(u64),
    IntegerRange(&'a Integer, &'a Integer),
    Depth(u64),
    Variants(&'a [String]),
}

/// All retained values and traversal storage debit the caller's owner before
/// reservation. Structural capacity overflow remains distinct from admission.
struct Projection<'a> {
    owner: &'a mut OutputAdmission,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    held: StorageLease,
}

impl Projection<'_> {
    #[implements("FR-1051-AC-43")]
    fn reserve<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Result<(), Error> {
        self.bounds.poll().map_err(Error::Stopped)?;
        if values.capacity().saturating_sub(values.len()) >= additional {
            return Ok(());
        }
        let requested = values
            .len()
            .checked_add(additional)
            .and_then(|length| length.checked_mul(size_of::<T>()))
            .ok_or(Error::Capacity {
                requested: usize::MAX,
            })?;
        self.reserve_storage(requested)?;
        values
            .try_reserve_exact(additional)
            .map_err(|_| Error::Allocation { requested })
    }

    #[implements("FR-1051-AC-43")]
    fn array(&mut self, length: usize) -> Result<Vec<Value>, Error> {
        self.owner.admit_projected_nodes(1).map_err(Error::Policy)?;
        let mut values = Vec::new();
        self.reserve(&mut values, length)?;
        Ok(values)
    }

    #[implements("FR-1051-AC-43")]
    fn text(&mut self, text: &str) -> Result<Value, Error> {
        self.bounds.poll().map_err(Error::Stopped)?;
        self.owner.admit_projected_nodes(1).map_err(Error::Policy)?;
        self.reserve_storage(text.len())?;
        let mut owned = String::new();
        owned
            .try_reserve_exact(text.len())
            .map_err(|_| Error::Allocation {
                requested: text.len(),
            })?;
        owned.push_str(text);
        Ok(Value::String(owned))
    }

    #[implements("FR-1051-AC-43")]
    fn unsigned(&mut self, value: u64) -> Result<Value, Error> {
        // Twenty digits hold every u64 without an intermediate allocation.
        let mut bytes = [0_u8; 20];
        let mut at = bytes.len();
        let mut remaining = value;
        loop {
            at -= 1;
            bytes[at] = b'0' + (remaining % 10) as u8;
            remaining /= 10;
            if remaining == 0 {
                break;
            }
        }
        self.text(std::str::from_utf8(&bytes[at..]).expect("decimal digits are UTF-8"))
    }

    fn reserve_storage(&mut self, requested: usize) -> Result<(), Error> {
        let requested = self
            .held
            .bytes()
            .checked_add(filament_exact::length_amount(requested))
            .ok_or(Error::Capacity {
                requested: usize::MAX,
            })?;
        self.held.resize(requested).map_err(Error::Stopped)
    }

    #[implements("FR-1051-AC-43")]
    fn strings(&mut self, members: &[String]) -> Result<Value, Error> {
        let mut values = self.array(members.len())?;
        for member in members {
            values.push(self.text(member)?);
        }
        Ok(Value::Array(values))
    }

    #[implements("FR-1051-AC-43")]
    fn integer(&mut self, integer: &Integer) -> Result<Value, Error> {
        let decimal = integer
            .to_decimal_text(self.bounds, self.storage)
            .map_err(Error::Stopped)?;
        self.text(decimal.as_str())
    }

    #[implements("FR-1051-AC-43")]
    fn bound_row(
        &mut self,
        domain: &DomainKey,
        kind: Option<DomainKind>,
        bound: BoundValue<'_>,
    ) -> Result<Value, Error> {
        let mut row = self.array(3)?;
        row.push(self.domain(domain)?);
        row.push(match kind {
            Some(kind) => self.text(kind.to_wire())?,
            None => Value::Null,
        });
        row.push(self.bound(bound)?);
        Ok(Value::Array(row))
    }

    #[implements("FR-1051-AC-43")]
    fn bound(&mut self, bound: BoundValue<'_>) -> Result<Value, Error> {
        let mut values = self.array(if matches!(bound, BoundValue::IntegerRange(..)) {
            3
        } else {
            2
        })?;
        match bound {
            BoundValue::Cardinality(maximum) => {
                values.push(self.text("cardinality")?);
                values.push(self.unsigned(maximum)?);
            }
            BoundValue::IntegerRange(lower, upper) => {
                values.push(self.text("integer-range")?);
                values.push(self.integer(lower)?);
                values.push(self.integer(upper)?);
            }
            BoundValue::Depth(maximum) => {
                values.push(self.text("depth")?);
                values.push(self.unsigned(maximum)?);
            }
            BoundValue::Variants(members) => {
                values.push(self.text("variants")?);
                values.push(self.strings(members)?);
            }
        }
        Ok(Value::Array(values))
    }

    #[implements("FR-1051-AC-43")]
    fn domain(&mut self, domain: &DomainKey) -> Result<Value, Error> {
        let mut values = self.array(3)?;
        match domain {
            DomainKey::Node { node, path } => {
                values.push(self.text("node")?);
                values.push(self.node(node)?);
                let mut entries = self.array(path.len())?;
                for entry in path {
                    entries.push(self.unsigned(u64::from(*entry))?);
                }
                values.push(Value::Array(entries));
            }
            DomainKey::Population {
                member_type,
                ordinal,
            } => {
                values.push(self.text("population")?);
                values.push(self.node(member_type)?);
                values.push(self.unsigned(u64::from(*ordinal))?);
            }
        }
        Ok(Value::Array(values))
    }

    #[implements("FR-1051-AC-43")]
    fn node(&mut self, node: &NodeKey) -> Result<Value, Error> {
        let mut sink = NodeProjection {
            output: self,
            frames: Vec::new(),
            root: None,
        };
        project_node_key(node, &mut sink)?;
        Ok(sink
            .root
            .expect("a node projection emits one complete root"))
    }
}

/// The existing structural node projector supplies every node component.
/// Objects become tagged-by-position arrays, distinct from text path members.
struct NodeProjection<'p, 'o> {
    output: &'p mut Projection<'o>,
    frames: Vec<Vec<Value>>,
    root: Option<Value>,
}

impl NodeProjection<'_, '_> {
    #[implements("FR-1051-AC-43")]
    fn push(&mut self, value: Value) -> Result<(), Error> {
        if let Some(frame) = self.frames.last_mut() {
            self.output.reserve(frame, 1)?;
            frame.push(value);
        } else {
            self.root = Some(value);
        }
        Ok(())
    }
}

impl NodeIdentitySink for NodeProjection<'_, '_> {
    type Error = Error;
    #[implements("FR-1051-AC-43")]
    fn visit(&mut self) -> Result<(), Error> {
        self.output.bounds.poll().map_err(Error::Stopped)
    }
    #[implements("FR-1051-AC-43")]
    fn begin_object(&mut self) -> Result<(), Error> {
        self.begin_array()
    }
    fn name(&mut self, _name: &'static str) -> Result<(), Error> {
        Ok(())
    }
    #[implements("FR-1051-AC-43")]
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Error> {
        let value = self.output.unsigned(ordinal)?;
        self.push(value)
    }
    #[implements("FR-1051-AC-43")]
    fn text(&mut self, text: &str) -> Result<(), Error> {
        let value = self.output.text(text)?;
        self.push(value)
    }
    #[implements("FR-1051-AC-43")]
    fn begin_array(&mut self) -> Result<(), Error> {
        self.output
            .owner
            .admit_projected_nodes(1)
            .map_err(Error::Policy)?;
        self.output.reserve(&mut self.frames, 1)?;
        self.frames.push(Vec::new());
        Ok(())
    }
    #[implements("FR-1051-AC-43")]
    fn end_array(&mut self) -> Result<(), Error> {
        let frame = self
            .frames
            .pop()
            .expect("the native projector balances arrays");
        self.push(Value::Array(frame))
    }
    #[implements("FR-1051-AC-43")]
    fn end_object(&mut self) -> Result<(), Error> {
        self.end_array()
    }
    #[implements("FR-1051-AC-43")]
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Error> {
        self.output.reserve(stack, 1)?;
        stack.push(path);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::BoundKey;
    use super::*;
    use crate::test_support::{fixture_bounds, fixture_storage};
    use filament_checked::key::DeclarationKey;
    use filament_exact::PathSegment;
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;

    fn owner() -> OutputAdmission {
        OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 1_000_000,
        })
    }

    fn node(package: &str, path: &str, ordinal: u64) -> NodeKey {
        crate::test_support::fixture_key(package, vec![PathSegment::Text(path.to_owned())], ordinal)
    }

    fn big(text: &str) -> Integer {
        crate::test_support::fixture_integer(text)
    }

    fn copy_bound(bound: &Bound) -> Bound {
        match bound {
            Bound::Cardinality(maximum) => Bound::Cardinality(*maximum),
            Bound::Depth(maximum) => Bound::Depth(*maximum),
            Bound::Variants(members) => Bound::Variants(members.clone()),
            Bound::IntegerRange(low, high) => Bound::IntegerRange(
                low.checked_copy(fixture_bounds(), fixture_storage())
                    .unwrap(),
                high.checked_copy(fixture_bounds(), fixture_storage())
                    .unwrap(),
            ),
        }
    }

    fn copy_key(key: &BoundKey) -> BoundKey {
        (key.0.clone(), key.1, copy_bound(&key.2))
    }

    /// An independent copy of `identity`.
    fn duplicate(identity: &SubjectIdentity) -> SubjectIdentity {
        SubjectIdentity {
            initial: identity.initial.clone(),
            universes: identity.universes.clone(),
            packages: identity.packages.clone(),
            proof_bounds: identity.proof_bounds.iter().map(copy_key).collect(),
        }
    }

    /// Insert `key` keeping the proof bounds sorted and deduplicated.
    fn add_bound(identity: &mut SubjectIdentity, key: BoundKey) {
        identity.proof_bounds.push(key);
        identity.proof_bounds.sort();
        identity.proof_bounds.dedup();
    }

    fn domain() -> DomainKey {
        DomainKey::Node {
            node: node("p", "N", 7),
            path: vec![1, 2],
        }
    }

    fn scope(identity: &SubjectIdentity) -> Value {
        identity
            .to_settlement_scope(&mut owner(), fixture_bounds(), fixture_storage())
            .unwrap()
    }

    #[test]
    #[trace("FR-336-AC-6", "FR-1051-AC-43")]
    fn supplied_scope_rows_share_the_stored_identity_encoder_for_every_bound() {
        let low = || big("-184467440737095516160000000001");
        let high = || big("184467440737095516160000000001");
        let bounds = [
            (
                Some(DomainKind::Population),
                FiniteBound::Cardinality { maximum: u64::MAX },
                Bound::Cardinality(u64::MAX),
            ),
            (
                Some(DomainKind::Recursive),
                FiniteBound::Depth {
                    maximum: std::num::NonZeroU64::new(u64::MAX).unwrap(),
                },
                Bound::Depth(u64::MAX),
            ),
            (
                Some(DomainKind::Integer),
                FiniteBound::IntegerRange(
                    filament_exact::IntegerInterval::construct(
                        low(),
                        high(),
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .unwrap(),
                ),
                Bound::IntegerRange(low(), high()),
            ),
            (
                None,
                FiniteBound::Variants {
                    members: vec!["b".into(), "a".into()],
                },
                Bound::Variants(vec!["b".into(), "a".into()]),
            ),
        ];
        let mut output = owner();
        for (kind, native, stored) in bounds {
            let identity = SubjectIdentity {
                initial: BTreeSet::from([("a".into(), "i".into())]),
                universes: BTreeMap::from([(
                    DeclarationKey {
                        package: "p".into(),
                        node: "N".into(),
                    },
                    vec!["b".into(), "a".into()],
                )]),
                packages: BTreeSet::from(["p".into()]),
                proof_bounds: vec![(domain(), kind, stored)],
            };
            let supplied = [ProofBound::new(domain(), kind, native).unwrap()];
            assert_eq!(
                identity
                    .to_settlement_scope(&mut output, fixture_bounds(), fixture_storage())
                    .unwrap(),
                project_settlement_scope(
                    &identity.initial,
                    &identity.universes,
                    &identity.packages,
                    &supplied.iter().collect::<Vec<_>>(),
                    &mut output,
                    fixture_bounds(),
                    fixture_storage()
                )
                .unwrap()
            );
        }
    }

    #[test]
    #[trace("FR-1051-AC-43", "FSpec-FR-331-AC-87")]
    fn supplied_scope_rows_keep_the_invocations_projected_node_denial() {
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 3 });
        output.admit_projected_nodes(3).unwrap();
        assert!(matches!(
            project_settlement_scope(
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &[],
                &mut output,
                fixture_bounds(),
                fixture_storage()
            ),
            Err(Error::Policy(OutputAdmissionFailure::ProjectedNodes {
                limit: 3,
                consumed: 3,
                requested: 1
            }))
        ));
    }

    #[trace("FR-336-AC-6", "FR-1051-AC-43")]
    #[test]
    fn scope_metadata_preserves_each_identity_component_and_exact_bound() {
        let empty = SubjectIdentity::default();
        let baseline = scope(&empty);
        let mut variants = Vec::new();
        let mut identity = SubjectIdentity::default();
        identity
            .initial
            .insert(("authority".into(), "identity".into()));
        variants.push(identity);
        let mut identity = SubjectIdentity::default();
        identity.universes.insert(
            DeclarationKey {
                package: "p".into(),
                node: "N".into(),
            },
            vec!["a".into(), "b".into()],
        );
        variants.push(identity);
        let mut identity = SubjectIdentity::default();
        identity.packages.insert("domain-package".into());
        variants.push(identity);
        let huge = || big("184467440737095516160000000000000000001");
        let negative = || big("-184467440737095516160000000000000000001");
        for bound in [
            Bound::Cardinality(u64::MAX),
            Bound::Depth(u64::MAX),
            Bound::Variants(vec!["a".into(), "b".into()]),
            Bound::IntegerRange(negative(), huge()),
        ] {
            let mut identity = SubjectIdentity::default();
            add_bound(&mut identity, (domain(), None, bound));
            variants.push(identity);
        }
        let projected: Vec<_> = variants.iter().map(scope).collect();
        for (at, value) in projected.iter().enumerate() {
            assert_ne!(value, &baseline, "component {at}");
            for other in &projected[..at] {
                assert_ne!(value, other);
            }
            let bytes = serde_json::to_vec(value).unwrap();
            assert_eq!(serde_json::from_slice::<Value>(&bytes).unwrap(), *value);
        }
        assert!(projected
            .last()
            .unwrap()
            .to_string()
            .contains("184467440737095516160000000000000000001"));
        let mut identified = duplicate(variants.last().unwrap());
        let original = scope(&identified);
        identified.proof_bounds.clear();
        add_bound(
            &mut identified,
            (
                domain(),
                Some(DomainKind::Integer),
                Bound::IntegerRange(negative(), huge()),
            ),
        );
        assert_ne!(
            scope(&identified),
            original,
            "None and Some domain kinds differ"
        );
        let mut population = duplicate(&identified);
        let (_, kind, bound) = population.proof_bounds.remove(0);
        add_bound(
            &mut population,
            (
                DomainKey::Population {
                    member_type: node("p", "N", 7),
                    ordinal: 1,
                },
                kind,
                bound,
            ),
        );
        assert_ne!(
            scope(&population),
            scope(&identified),
            "domain variants differ"
        );
    }

    #[trace("FR-336-AC-6", "FR-1051-AC-43")]
    #[test]
    fn scope_metadata_keeps_set_order_irrelevant_and_list_order_significant() {
        let mut first = SubjectIdentity::default();
        first
            .initial
            .extend([("b".into(), "2".into()), ("a".into(), "1".into())]);
        first.packages.extend(["z".into(), "a".into()]);
        first.universes.insert(
            DeclarationKey {
                package: "p".into(),
                node: "X".into(),
            },
            vec!["x".into()],
        );
        first.universes.insert(
            DeclarationKey {
                package: "q".into(),
                node: "Y".into(),
            },
            vec!["y".into()],
        );
        let population_bound = || {
            (
                DomainKey::Population {
                    member_type: node("p", "M", 9),
                    ordinal: 4,
                },
                Some(DomainKind::Population),
                Bound::Cardinality(7),
            )
        };
        add_bound(&mut first, (domain(), None, Bound::Cardinality(3)));
        add_bound(&mut first, population_bound());
        let mut other = SubjectIdentity::default();
        other.initial.extend(first.initial.iter().rev().cloned());
        other.packages.extend(first.packages.iter().rev().cloned());
        other.universes.extend(
            first
                .universes
                .iter()
                .rev()
                .map(|(key, values)| (key.clone(), values.clone())),
        );
        add_bound(&mut other, population_bound());
        add_bound(&mut other, (domain(), None, Bound::Cardinality(3)));
        assert_eq!(scope(&first), scope(&other));
        let key = DeclarationKey {
            package: "p".into(),
            node: "N".into(),
        };
        first
            .universes
            .insert(key.clone(), vec!["a".into(), "b".into()]);
        other.universes.insert(key, vec!["b".into(), "a".into()]);
        assert_ne!(scope(&first), scope(&other));
        first.universes.clear();
        other.universes.clear();
        add_bound(
            &mut first,
            (
                domain(),
                None,
                Bound::Variants(vec!["a".into(), "b".into()]),
            ),
        );
        add_bound(
            &mut other,
            (
                domain(),
                None,
                Bound::Variants(vec!["b".into(), "a".into()]),
            ),
        );
        assert_ne!(scope(&first), scope(&other));
    }

    #[trace("FR-336-AC-6", "FR-1051-AC-43")]
    #[test]
    fn scope_metadata_distinguishes_owned_subfields_and_structural_node_tags() {
        let mut base = SubjectIdentity::default();
        base.initial.insert(("source".into(), "state".into()));
        base.universes.insert(
            DeclarationKey {
                package: "p".into(),
                node: "N".into(),
            },
            vec!["a".into(), "b".into()],
        );
        base.packages.insert("domain".into());
        add_bound(&mut base, (domain(), None, Bound::Cardinality(3)));
        let expected = scope(&base);
        let mut changed = Vec::new();
        for initial in [("other", "state"), ("source", "other")] {
            let mut value = duplicate(&base);
            value.initial.clear();
            value.initial.insert((initial.0.into(), initial.1.into()));
            changed.push(value);
        }
        for key in [
            DeclarationKey {
                package: "other".into(),
                node: "N".into(),
            },
            DeclarationKey {
                package: "p".into(),
                node: "other".into(),
            },
        ] {
            let mut value = duplicate(&base);
            value.universes.clear();
            value.universes.insert(key, vec!["a".into(), "b".into()]);
            changed.push(value);
        }
        let mut value = duplicate(&base);
        value.packages.clear();
        value.packages.insert("other".into());
        changed.push(value);
        let nested =
            crate::test_support::fixture_key("p", vec![PathSegment::Node(node("p", "N", 7))], 7);
        for domain in [
            DomainKey::Node {
                node: node("other", "N", 7),
                path: vec![1, 2],
            },
            DomainKey::Node {
                node: node("p", "other", 7),
                path: vec![1, 2],
            },
            DomainKey::Node {
                node: node("p", "N", 8),
                path: vec![1, 2],
            },
            DomainKey::Node {
                node: node("p", "N", 7),
                path: vec![1, 3],
            },
            DomainKey::Node {
                node: nested,
                path: vec![1, 2],
            },
            DomainKey::Population {
                member_type: node("p", "N", 7),
                ordinal: 2,
            },
            DomainKey::Population {
                member_type: node("p", "N", 7),
                ordinal: 3,
            },
        ] {
            let mut value = duplicate(&base);
            value.proof_bounds.clear();
            add_bound(&mut value, (domain, None, Bound::Cardinality(3)));
            changed.push(value);
        }
        for kind in [
            DomainKind::Collection,
            DomainKind::Population,
            DomainKind::Integer,
            DomainKind::Recursive,
            DomainKind::Loop,
            DomainKind::InfiniteTrace,
            DomainKind::Quantity,
        ] {
            let mut value = duplicate(&base);
            value.proof_bounds.clear();
            add_bound(&mut value, (domain(), Some(kind), Bound::Cardinality(3)));
            changed.push(value);
        }
        let projections: Vec<_> = changed.iter().map(scope).collect();
        for (at, value) in projections.iter().enumerate() {
            assert_ne!(value, &expected, "subfield {at}");
            for previous in &projections[..at] {
                assert_ne!(value, previous, "subfield {at}");
            }
            let wire = serde_json::to_vec(value).unwrap();
            assert_eq!(serde_json::from_slice::<Value>(&wire).unwrap(), *value);
        }
    }

    #[trace("FR-1051-AC-43")]
    #[test]
    fn scope_metadata_debits_the_original_owner_and_preserves_its_denial() {
        let identity = SubjectIdentity::default();
        let mut measured = owner();
        identity
            .to_settlement_scope(&mut measured, fixture_bounds(), fixture_storage())
            .unwrap();
        let required = measured.projected_nodes();
        let mut exact = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: required + 17,
        });
        exact.admit_projected_nodes(17).unwrap();
        assert_eq!(
            identity
                .to_settlement_scope(&mut exact, fixture_bounds(), fixture_storage())
                .unwrap(),
            scope(&identity)
        );
        assert_eq!(exact.projected_nodes(), required + 17);
        let mut short = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: required + 16,
        });
        short.admit_projected_nodes(17).unwrap();
        assert!(
            matches!(identity.to_settlement_scope(&mut short, fixture_bounds(), fixture_storage()), Err(Error::Policy(OutputAdmissionFailure::ProjectedNodes { limit, .. })) if limit == required + 16)
        );
        let storage = StorageBudget::new(filament_exact::StorageClass::Builder, 0);
        assert!(matches!(
            identity.to_settlement_scope(&mut owner(), fixture_bounds(), &storage),
            Err(Error::Stopped(Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
            )))
        ));
    }
}
