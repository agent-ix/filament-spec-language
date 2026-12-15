// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete metadata for the data-only settlement scope boundary.

use core::mem::size_of;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use filament_exact::{
    Integer, IntegerDecimalBudget, IntegerDecimalBudgetError, IntegerDecimalError, NodeKey,
    NodePathIter, Reservation, ReservationDenied, ValueFundingError,
};
use fsl_foundation::bound::{DomainKind, FiniteBound, ProofBound};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use serde_json::Value;

use super::{Bound, DomainKey, SubjectIdentity};

type Error = ValueFundingError<OutputAdmissionFailure>;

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
    pub fn to_settlement_scope(&self, owner: &mut OutputAdmission) -> Result<Value, Error> {
        project_scope(
            &self.initial,
            &self.universes,
            &self.packages,
            BoundRows::Stored(&self.proof_bounds),
            owner,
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
) -> Result<Value, Error> {
    project_scope(
        initial,
        universes,
        packages,
        BoundRows::Supplied(proof_bounds),
        owner,
    )
}

enum BoundRows<'a> {
    Stored(&'a BTreeSet<super::BoundKey>),
    Supplied(&'a [&'a ProofBound]),
}

#[implements("FR-1051-AC-43")]
fn project_scope(
    initial_rows: &BTreeSet<(String, String)>,
    universe_rows: &BTreeMap<DeclarationKey, Vec<String>>,
    package_rows: &BTreeSet<String>,
    bound_rows: BoundRows<'_>,
    owner: &mut OutputAdmission,
) -> Result<Value, Error> {
    let mut output = Projection { owner };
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
}

impl Projection<'_> {
    #[implements("FR-1051-AC-43")]
    fn reserve<T>(&mut self, values: &mut Vec<T>, additional: usize) -> Result<(), Error> {
        self.owner.admit_work(1).map_err(Error::Policy)?;
        let requested = values
            .len()
            .checked_add(additional)
            .and_then(|length| length.checked_mul(size_of::<T>()))
            .ok_or(Error::Capacity {
                requested: usize::MAX,
            })?;
        self.owner
            .admit_output_materialization(requested)
            .map_err(Error::Policy)?;
        values
            .try_reserve_exact(additional)
            .map_err(|_| Error::Allocation { requested })
    }

    #[implements("FR-1051-AC-43")]
    fn array(&mut self, length: usize) -> Result<Vec<Value>, Error> {
        let mut values = Vec::new();
        self.reserve(&mut values, length)?;
        Ok(values)
    }

    #[implements("FR-1051-AC-43")]
    fn text(&mut self, text: &str) -> Result<Value, Error> {
        self.owner
            .admit_work(u64::try_from(text.len()).unwrap_or(u64::MAX))
            .map_err(Error::Policy)?;
        self.owner
            .admit_output_materialization(text.len())
            .map_err(Error::Policy)?;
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
        self.owner.admit_work(20).map_err(Error::Policy)?;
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
        let mut budget = DecimalBudget {
            owner: self.owner,
            failure: None,
        };
        integer
            .try_to_decimal_string_with_budget(usize::MAX, &mut budget)
            .map(Value::String)
            .map_err(|error| match error {
                IntegerDecimalBudgetError::Denied => Error::Policy(
                    budget
                        .failure
                        .expect("the concrete budget retains every denial"),
                ),
                IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation {
                    requested,
                }) => Error::Allocation { requested },
                IntegerDecimalBudgetError::Decimal(IntegerDecimalError::ByteLimit {
                    required,
                    ..
                }) => Error::Capacity {
                    requested: required,
                },
                IntegerDecimalBudgetError::Decimal(IntegerDecimalError::OutputSizeOverflow) => {
                    Error::Capacity {
                        requested: usize::MAX,
                    }
                }
            })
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

/// A concrete owner adapter retains the native policy failure while the
/// integer library uses its existing reservation-denied marker.
struct DecimalBudget<'a> {
    owner: &'a mut OutputAdmission,
    failure: Option<OutputAdmissionFailure>,
}

impl Reservation for DecimalBudget<'_> {
    #[implements("FR-1051-AC-43")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.owner
            .admit_output_materialization(bytes)
            .map_err(|failure| {
                self.failure = Some(failure);
                ReservationDenied
            })
    }
}

impl IntegerDecimalBudget for DecimalBudget<'_> {
    #[implements("FR-1051-AC-43")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.owner.admit_work(units).map_err(|failure| {
            self.failure = Some(failure);
            ReservationDenied
        })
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
        self.output.owner.admit_work(1).map_err(Error::Policy)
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
    use super::*;
    use filament_checked::key::DeclarationKey;
    use filament_exact::PathSegment;
    use fsl_foundation::bound::DomainKind;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use ix_trace_rs::trace;

    fn owner() -> OutputAdmission {
        OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 1_000_000,
        })
    }

    fn node(package: &str, path: &str, ordinal: u64) -> NodeKey {
        NodeKey::new(package, vec![PathSegment::Text(path.to_owned())], ordinal).unwrap()
    }

    fn domain() -> DomainKey {
        DomainKey::Node {
            node: node("p", "N", 7),
            path: vec![1, 2],
        }
    }

    fn scope(identity: &SubjectIdentity) -> Value {
        identity.to_settlement_scope(&mut owner()).unwrap()
    }

    #[test]
    #[trace("FR-336-AC-6", "FR-1051-AC-43")]
    fn supplied_scope_rows_share_the_stored_identity_encoder_for_every_bound() {
        let low: Integer = "-184467440737095516160000000001".parse().unwrap();
        let high: Integer = "184467440737095516160000000001".parse().unwrap();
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
                    filament_exact::IntegerInterval::new(low.clone(), high.clone()).unwrap(),
                ),
                Bound::IntegerRange(low, high),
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
                proof_bounds: BTreeSet::from([(domain(), kind, stored)]),
            };
            let supplied = [ProofBound::new(domain(), kind, native).unwrap()];
            assert_eq!(
                identity.to_settlement_scope(&mut output).unwrap(),
                project_settlement_scope(
                    &identity.initial,
                    &identity.universes,
                    &identity.packages,
                    &supplied.iter().collect::<Vec<_>>(),
                    &mut output
                )
                .unwrap()
            );
        }
    }

    #[test]
    #[trace("FR-1051-AC-43", "FSpec-FR-331-AC-87")]
    fn supplied_scope_rows_keep_the_invocations_prior_work_denial() {
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 3,
            output_bytes: 4096,
        });
        output.admit_work(3).unwrap();
        assert!(matches!(
            project_settlement_scope(
                &BTreeSet::new(),
                &BTreeMap::new(),
                &BTreeSet::new(),
                &[],
                &mut output
            ),
            Err(Error::Policy(OutputAdmissionFailure::Work {
                limit: 3,
                consumed: 3,
                requested: 1
            }))
        ));
    }

    #[trace("FR-336-AC-6", "FR-1051-AC-42", "FR-1051-AC-43")]
    #[test]
    fn scope_metadata_preserves_each_identity_component_and_exact_bound() {
        let empty = SubjectIdentity::default();
        let baseline = scope(&empty);
        let mut variants = Vec::new();
        let mut identity = empty.clone();
        identity
            .initial
            .insert(("authority".into(), "identity".into()));
        variants.push(identity);
        let mut identity = empty.clone();
        identity.universes.insert(
            DeclarationKey {
                package: "p".into(),
                node: "N".into(),
            },
            vec!["a".into(), "b".into()],
        );
        variants.push(identity);
        let mut identity = empty.clone();
        identity.packages.insert("domain-package".into());
        variants.push(identity);
        let huge: Integer = "184467440737095516160000000000000000001".parse().unwrap();
        let negative: Integer = "-184467440737095516160000000000000000001".parse().unwrap();
        for bound in [
            Bound::Cardinality(u64::MAX),
            Bound::Depth(u64::MAX),
            Bound::Variants(vec!["a".into(), "b".into()]),
            Bound::IntegerRange(negative.clone(), huge.clone()),
        ] {
            let mut identity = empty.clone();
            identity.proof_bounds.insert((domain(), None, bound));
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
        let mut identified = variants.last().unwrap().clone();
        let original = scope(&identified);
        identified.proof_bounds.clear();
        identified.proof_bounds.insert((
            domain(),
            Some(DomainKind::Integer),
            Bound::IntegerRange(negative, huge),
        ));
        assert_ne!(
            scope(&identified),
            original,
            "None and Some domain kinds differ"
        );
        let mut population = identified.clone();
        let (_, kind, bound) = population.proof_bounds.pop_first().unwrap();
        population.proof_bounds.insert((
            DomainKey::Population {
                member_type: node("p", "N", 7),
                ordinal: 1,
            },
            kind,
            bound,
        ));
        assert_ne!(
            scope(&population),
            scope(&identified),
            "domain variants differ"
        );
    }

    #[trace("FR-336-AC-6", "FR-1051-AC-42", "FR-1051-AC-43")]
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
        first.proof_bounds.extend([
            (domain(), None, Bound::Cardinality(3)),
            (
                DomainKey::Population {
                    member_type: node("p", "M", 9),
                    ordinal: 4,
                },
                Some(DomainKind::Population),
                Bound::Cardinality(7),
            ),
        ]);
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
        other
            .proof_bounds
            .extend(first.proof_bounds.iter().rev().cloned());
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
        first.proof_bounds.insert((
            domain(),
            None,
            Bound::Variants(vec!["a".into(), "b".into()]),
        ));
        other.proof_bounds.insert((
            domain(),
            None,
            Bound::Variants(vec!["b".into(), "a".into()]),
        ));
        assert_ne!(scope(&first), scope(&other));
    }

    #[trace("FR-336-AC-6", "FR-1051-AC-42", "FR-1051-AC-43")]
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
        base.proof_bounds
            .insert((domain(), None, Bound::Cardinality(3)));
        let expected = scope(&base);
        let mut changed = Vec::new();
        for initial in [("other", "state"), ("source", "other")] {
            let mut value = base.clone();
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
            let mut value = base.clone();
            value.universes.clear();
            value.universes.insert(key, vec!["a".into(), "b".into()]);
            changed.push(value);
        }
        let mut value = base.clone();
        value.packages.clear();
        value.packages.insert("other".into());
        changed.push(value);
        let nested = NodeKey::new("p", vec![PathSegment::Node(node("p", "N", 7))], 7).unwrap();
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
            let mut value = base.clone();
            value.proof_bounds.clear();
            value
                .proof_bounds
                .insert((domain, None, Bound::Cardinality(3)));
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
            let mut value = base.clone();
            value.proof_bounds.clear();
            value
                .proof_bounds
                .insert((domain(), Some(kind), Bound::Cardinality(3)));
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

    #[trace("FR-1051-AC-42", "FR-1051-AC-43")]
    #[test]
    fn scope_metadata_debits_the_original_owner_and_preserves_its_denial() {
        let identity = SubjectIdentity::default();
        let mut measured = owner();
        identity.to_settlement_scope(&mut measured).unwrap();
        let required = measured.output_bytes();
        let mut exact = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: required + 17,
        });
        exact.admit_output_materialization(17).unwrap();
        assert_eq!(
            identity.to_settlement_scope(&mut exact).unwrap(),
            scope(&identity)
        );
        assert_eq!(exact.output_bytes(), required + 17);
        let mut short = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: required + 16,
        });
        short.admit_output_materialization(17).unwrap();
        assert!(
            matches!(identity.to_settlement_scope(&mut short), Err(Error::Policy(OutputAdmissionFailure::OutputBytes { limit, .. })) if limit == required + 16)
        );
        let mut stopped = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        assert!(matches!(
            identity.to_settlement_scope(&mut stopped),
            Err(Error::Policy(OutputAdmissionFailure::Work {
                limit: 0,
                consumed: 0,
                requested: 1
            }))
        ));
    }
}
