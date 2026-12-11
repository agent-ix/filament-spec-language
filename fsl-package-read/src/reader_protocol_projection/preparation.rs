#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original caller admission for the native reader's transient preparation.

// One shared original native-ID comparison bridge, also used by WireGraph's
// paid slot index. No raw-ID comparator or allowance is recreated here.
use ix_trace_rs::implements;

pub(crate) use crate::wire_id::compare_node_ids_with as compare_node_ids;

pub(super) mod body;
pub(super) mod caller;
pub(super) mod equality;
pub(super) mod node_map;
pub(super) mod protocol_rows;
pub(super) mod rational;
pub(super) mod text;
mod type_copy;
pub(super) mod unit_copy;
pub use type_copy::admit_exact_type_copy;

use crate::wire_id::WireGraphPreparationError;
use filament_exact::IntegerDecimalBudget;

/// Storage/identity operations of the original root-context location walk.
/// This selects the existing ordinary contract or borrows its actual caller.
struct LocationAdmission<'a> {
    caller: Option<&'a mut dyn IntegerDecimalBudget>,
    provision: Option<&'a dyn caller::ReaderProvision>,
}

impl LocationAdmission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: usize) -> Result<(), WireGraphPreparationError> {
        if let Some(provision) = self.provision {
            provision
                .work(units)
                .map_err(|_| WireGraphPreparationError::Denied)?;
        }
        if let Some(caller) = &mut self.caller {
            caller
                .work(u64::try_from(units).map_err(|_| WireGraphPreparationError::SizeOverflow)?)
                .map_err(|_| WireGraphPreparationError::Denied)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, bytes: usize) -> Result<(), WireGraphPreparationError> {
        if let Some(provision) = self.provision {
            provision
                .storage(bytes)
                .map_err(|_| WireGraphPreparationError::Denied)?;
        }
        if let Some(caller) = &mut self.caller {
            caller
                .reserve(bytes)
                .map_err(|_| WireGraphPreparationError::Denied)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), WireGraphPreparationError> {
        self.work(1)?;
        self.storage(std::mem::size_of::<T>())?;
        if self.caller.is_some() || self.provision.is_some() {
            values.try_reserve_exact(1)?;
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn owner_copy(&mut self, owner: &super::Origin) -> Result<(), WireGraphPreparationError> {
        let text = match owner {
            super::Origin::Body { function, .. } | super::Origin::Measure { function, .. } => {
                Some(function)
            }
            super::Origin::TypeDeclaration { name } => Some(name),
            super::Origin::StateClause { clause, .. } => Some(clause),
            super::Origin::ModelOperationClause { operation, .. } => Some(operation),
            super::Origin::Expression | super::Origin::ProtocolAttempt { .. } => None,
        };
        if let Some(text) = text {
            self.work(text.len())?;
            self.storage(text.len())?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn copy(
        &mut self,
        location: &super::Location,
    ) -> Result<super::Location, WireGraphPreparationError> {
        self.work(1)?;
        // The containing projected node or admitted worklist slot owns the
        // inline location header. Only its actual String copy and shallow
        // parent-chain reference are new payload/reference ownership here.
        self.owner_copy(&location.origin)?;
        if location.depth() != 0 {
            self.storage(8)?;
        }
        Ok(location.clone())
    }
    #[implements("FR-226-AC-13")]
    fn child(
        &mut self,
        location: &super::Location,
        child: usize,
    ) -> Result<super::Location, WireGraphPreparationError> {
        self.charge_child(location)?;
        Ok(location.child(child))
    }
    /// What [`Self::child`] charges for one child of `location`. A caller that
    /// shares an already built, equal child calls this alone: the step is
    /// charged as before although no new link is retained.
    #[implements("FR-226-AC-13")]
    fn charge_child(
        &mut self,
        location: &super::Location,
    ) -> Result<(), WireGraphPreparationError> {
        self.work(1)?;
        // One native Link payload, its output Arc reference and (when present)
        // its parent-chain reference, per step, built or shared.
        self.storage(256)?;
        self.storage(8)?;
        if location.depth() != 0 {
            self.storage(8)?;
        }
        self.owner_copy(&location.origin)?;
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn locate_existing(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
) {
    locate_using(
        projection,
        root,
        owner,
        &mut LocationAdmission {
            caller: None,
            provision: None,
        },
    )
    .expect("the original location walk has no admission refusal");
}

#[implements("FR-226-AC-13")]
#[cfg(test)]
pub(super) fn locate_with(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
    caller: &mut dyn IntegerDecimalBudget,
) -> Result<(), WireGraphPreparationError> {
    locate_using(
        projection,
        root,
        owner,
        &mut LocationAdmission {
            caller: Some(caller),
            provision: None,
        },
    )
}

#[implements("FR-226-AC-13")]
pub(super) fn locate_with_provision(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
    provision: &dyn caller::ReaderProvision,
) -> Result<(), super::BuildError> {
    locate_using(
        projection,
        root,
        owner,
        &mut LocationAdmission {
            caller: None,
            provision: Some(provision),
        },
    )
    .map_err(|original| {
        provision.fail(original.into());
        super::BuildError::Preparation
    })
}

/// Preserve original first-position/coercion policy while borrowing child
/// indices instead of cloning their list. The caller already owns `owner` and
/// moves its original text into the root; no new source position is invented.
#[implements("FR-226-AC-13")]
fn locate_using(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
    admission: &mut LocationAdmission<'_>,
) -> Result<(), WireGraphPreparationError> {
    let mut pending = Vec::new();
    admission.push(&mut pending, (root, super::Location::root(owner)))?;
    while let Some((index, location)) = pending.pop() {
        admission.work(1)?;
        let Some(node) = projection.nodes.get_mut(index) else {
            continue;
        };
        if node.location.is_some() {
            continue;
        }
        let coerced = matches!(node.kind, super::NodeKind::Coerce(..));
        node.location = Some(admission.copy(&location)?);
        if coerced {
            // Keep the original forward push order for implicit coercions.
            for &child in &node.children {
                let location = admission.copy(&location)?;
                admission.push(&mut pending, (child, location))?;
            }
        } else {
            for (position, &child) in node.children.iter().enumerate().rev() {
                let location = admission.child(&location, position)?;
                admission.push(&mut pending, (child, location))?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod location_tests {
    use super::*;
    use filament_exact::{
        Charge, ChargePoint, Integer, Reservation, ReservationDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use ix_trace_rs::trace;

    struct Caller<'a> {
        owner: &'a DiagnosticBudget,
        stopped: Option<BudgetStop>,
    }
    impl Caller<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            result.map_err(|original| {
                if self.stopped.is_none() {
                    self.stopped = Some(original);
                }
                ReservationDenied
            })
        }
    }
    impl Reservation for Caller<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture request fits")),
            )
        }
    }
    impl IntegerDecimalBudget for Caller<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
            )
        }
    }

    /// QSL-4361: consecutive body rows share one parent chain, so locating a
    /// body twice as deep allocates about twice as much, not four times.
    #[trace("FR-531-AC-41")]
    #[test]
    fn body_locations_of_a_deeper_chain_allocate_linearly() {
        let allocations = |depth: usize| {
            let source = format!(
                "function f using v(x: Integer): Integer pure {{ x{} }}\n",
                " + 1".repeat(depth)
            );
            let (_, checked) = crate::emit::tests::package_from_text(&source);
            let emission = crate::emit::emit(
                &checked,
                &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
            )
            .unwrap();
            let admitted = match filament_contract_model::read_checked_package(
                emission.package().bytes(),
                crate::V2ReadLimits::fixture().for_ir(),
                emission.evidence(),
            ) {
                filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => {
                    package
                }
                other => panic!("emitted function is admitted: {other:?}"),
            };
            let mut input_budget =
                filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
            let identities =
                crate::read::identity_rows::identity_rows(&emission, &admitted, &mut input_budget)
                    .unwrap();
            let package = crate::BarePackage::new(&admitted)
                .with_supply(
                    crate::BareSupply {
                        identities: &identities,
                        equality: None,
                    },
                    &mut input_budget,
                )
                .unwrap();
            let mut projection = package.project_function("f").unwrap().expect("body");
            for node in &mut projection.nodes {
                node.location = None;
            }
            let mut result = None;
            let info = allocation_counter::measure(|| {
                result = Some(projection.locate_function_bodies(&admitted));
            });
            result.expect("measured").expect("the captured rows locate");
            // A left-nested chain: the checker's paths are the root and each
            // first operand below it.
            let mut paths: Vec<_> = projection
                .nodes
                .iter()
                .filter(|node| node.term.is_some())
                .map(|node| node.location.as_ref().expect("located term").path())
                .collect();
            paths.sort();
            let expected: Vec<_> = (0..depth).map(|steps| vec![0; steps]).collect();
            assert_eq!(paths, expected);
            info.count_total
        };
        let (shallow, deep) = (allocations(100), allocations(200));
        assert!(
            deep < 3 * shallow,
            "{shallow} allocations at depth 100, {deep} at depth 200"
        );
    }

    #[trace("FR-940-AC-39", "FR-226-AC-13")]
    #[test]
    fn paid_root_walk_keeps_real_captured_body_paths_and_occurrences_at_exact_bounds() {
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { (x + 1) * (x - 2) }\n",
        );
        let emission = crate::emit::emit(
            &checked,
            &crate::EmitRequest::new(crate::checked::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic emitted function is admitted: {other:?}"),
        };
        // Fixture input preparation has its original explicit native join
        // budget. The following component grant measures only the root walk;
        // this is not a claim that whole package preparation is diagnostic-paid.
        let mut input_budget =
            filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
        let identities =
            crate::read::identity_rows::identity_rows(&emission, &admitted, &mut input_budget)
                .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &mut input_budget,
            )
            .unwrap();
        let run = |retained, work| {
            let mut projection = package
                .project_function("f")
                .unwrap()
                .expect("actual native function body");
            let selected = projection
                .selected_function()
                .expect("actual selected function");
            let owner = selected
                .body_location
                .expect("native captured root")
                .origin
                .clone();
            // These locations/occurrences were obtained by the original IR
            // body-location cursor, independently of this root-location walk.
            let expected: Vec<_> = projection
                .nodes
                .iter()
                .enumerate()
                .filter(|(_, node)| node.term.is_some())
                .map(|(index, node)| {
                    (
                        index,
                        node.location.clone().expect("native application location"),
                        node.occurrence.clone(),
                    )
                })
                .collect();
            assert_eq!(expected.len(), 3);
            let mut captured_paths: Vec<_> = expected
                .iter()
                .map(|(_, location, _)| location.path())
                .collect();
            captured_paths.sort();
            assert_eq!(captured_paths, [vec![], vec![0], vec![1]]);
            for node in &mut projection.nodes {
                node.location = None;
            }
            let cancel = filament_exact::Cancel::new();
            let _counting = cancel.count_charges();
            let budget = DiagnosticBudget::new(
                retained,
                ScalarLimits {
                    integer_bits: 64,
                    decimal_digits: 64,
                    scale_expansion: 64,
                    text_input_bytes: 1_000_000,
                    text_scalars: 1_000_000,
                    normalized_scalars: 1_000_000,
                    unit_edges: 1_000_000,
                    value_occurrences: 1_000_000,
                    work_units: work,
                    result_units: 1_000_000,
                    projection_bytes: 1_000_000,
                },
                &cancel,
            );
            let mut caller = Caller {
                owner: &budget,
                stopped: None,
            };
            let result = projection.locate_under_with(owner, &mut caller);
            if result.is_ok() {
                for (index, location, occurrence) in expected {
                    assert_eq!(projection.nodes[index].location.as_ref(), Some(&location));
                    assert_eq!(
                        projection.nodes[index].occurrence, occurrence,
                        "no new source occurrence is invented"
                    );
                }
            }
            assert_eq!(cancel.charges(), 0);
            (result, budget.usage(), caller.stopped)
        };
        let (result, measured, stopped) = run(1_000_000, 1_000_000);
        result.expect("native captured paths agree");
        assert!(stopped.is_none());
        assert!(measured.retained_bytes > 0);
        assert!(measured.work_units > 0);
        for retained in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, used, stopped) = run(retained, 1_000_000);
            if retained < measured.retained_bytes {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Limit(original)) = stopped else {
                    panic!("original retained-byte stop");
                };
                assert_eq!(
                    original.setting(),
                    fsl_foundation::Setting::AnalysisRetainedBytes
                );
                assert_eq!(original.configured_bound(), retained);
                assert!(used.retained_bytes <= retained);
            } else {
                result.expect("the exact bound reproduces original paths/occurrences");
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let (result, used, stopped) = run(1_000_000, work);
            if work < measured.work_units {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native work stop");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, work);
                assert!(used.work_units <= work);
            } else {
                result.expect("the exact bound reproduces original paths/occurrences");
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
    }
}

#[cfg(test)]
mod rational_tests;
