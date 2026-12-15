// SPDX-License-Identifier: AGPL-3.0-or-later
//! Strict package rows are fixture setup. The comparison controls fund
//! the lookup alone, independently of whole-frontier preparation.

use super::{resolve_package, CallFailure, InputRefusal};
use crate::simulation::sampled::world::{coin, World};
use crate::value::{native_frame_keys_equal, ProjectedClause};
use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, Integer, NodeKey};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::DiagnosticFrameError;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use fsl_semantics::check::SCALAR_LIMITS_UNLIMITED;
use ix_trace_rs::trace;

fn projected(names: [&str; 2]) -> Vec<ProjectedClause> {
    let mut model = coin();
    model.body = format!(
        "pre {} using v on M::Coin::flip {{ self.up }}\n\
         pre {} using v on M::Coin::flip {{ self.up }}\n\
         pre Other using v on M::Coin::flip {{ not self.up }}\n",
        names[0], names[1]
    );
    let world = World::new(&model);
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new(world.package.checked().package_name()).unwrap(),
        world.packages(),
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("strict package with two claims on one structural node");
    let mut budget = V2ReadLimits::fixture().native_join_budget();
    let identities = fsl_package::identity_rows(&read.emission(), read.admitted(), &mut budget)
        .expect("original identity rows");
    let equality = fsl_package::equality_witness(&read.emission(), read.admitted(), &mut budget)
        .expect("original equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .expect("admitted owner");
    let rows: Vec<_> = bare
        .state_clause_declarations()
        .expect("claim rows")
        .into_iter()
        .map(|declaration| {
            let clause = bare
                .project_state_clause(&declaration.identity, &declaration.name)
                .expect("original projection");
            ProjectedClause {
                declaration,
                clause,
            }
        })
        .collect();
    assert_eq!(rows.len(), 3);
    assert_eq!(rows[0].declaration.name, names[0]);
    assert_eq!(rows[1].declaration.name, names[1]);
    assert_eq!(rows[0].declaration.identity, rows[1].declaration.identity);
    assert_ne!(rows[0].declaration.claim, rows[1].declaration.claim);
    assert_ne!(rows[0].declaration.identity, rows[2].declaration.identity);
    rows
}

#[trace("FR-226-AC-16")]
#[test]
fn prepared_names_select_the_original_row_in_either_declaration_order() {
    for names in [["First", "Second"], ["Second", "First"]] {
        let rows = projected(names);
        let key = &rows[0].declaration.identity;
        for row in &rows[..2] {
            let selected =
                resolve_package(&rows, &row.declaration.name, |id| Ok(id == key), |_| Ok(()))
                    .expect("both declarations remain selectable");
            assert!(std::ptr::eq(selected, row));
        }
        assert!(matches!(
            resolve_package(&rows, "Other", |id| Ok(id == key), |_| Ok(())),
            Err(CallFailure::Fault(fault)) if fault.stage() == "FR-226"
                && fault.invariant() == "a-native-clause-borrows-its-original-prepared-name"
        ));
        assert!(matches!(
            resolve_package(
                &rows[..2],
                names[0],
                |id| Ok(id == &rows[2].declaration.identity),
                |_| Ok(())
            ),
            Err(CallFailure::Input(InputRefusal::ObservationsMismatch))
        ));
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn prepared_name_alias_preserves_the_next_comparison_stop() {
    let rows = projected(["First", "Second"]);
    let target = &rows[1];
    let selected = target.declaration.name.as_str();
    let run = |cancel_after_first: bool, work_units| {
        let owner = DiagnosticBudget::new(
            1_000_000,
            filament_exact::ScalarLimits {
                work_units,
                ..SCALAR_LIMITS_UNLIMITED
            },
            &Cancel::new(),
        );
        let mut keys = 0;
        let mut names = 0;
        let result = resolve_package(
            &rows,
            selected,
            |key: &NodeKey| {
                keys += 1;
                native_frame_keys_equal(key, &target.declaration.identity, &owner).map_err(
                    |original| match original {
                        DiagnosticFrameError::Budget(BudgetStop::Cancelled(cause)) => {
                            CallFailure::Cancelled(cause)
                        }
                        other => panic!("unexpected key comparison failure {other:?}"),
                    },
                )
            },
            |name| {
                names += 1;
                owner
                    .charge(
                        Charge::new(ChargePoint::GraphEdge)
                            .work(Integer::from(selected.len() + name.len() + 1)),
                    )
                    .expect("name work fits");
                if cancel_after_first && names == 1 {
                    assert_eq!(name, "First");
                    owner.cancel(CancelCause::Deadline);
                }
                Ok(())
            },
        );
        assert_eq!(keys, 2);
        if cancel_after_first {
            assert_eq!(names, 1);
            assert!(matches!(
                result,
                Err(CallFailure::Cancelled(CancelCause::Deadline))
            ));
        } else {
            assert_eq!(names, 2);
            assert!(std::ptr::eq(result.expect("funded second row"), target));
        }
        owner.usage().work_units
    };
    let full = run(false, 1_000_000_000);
    assert_eq!(run(false, full), full);
    let prefix = run(true, full);
    assert!(0 < prefix && prefix < full);
}
