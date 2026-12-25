// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lend the model invocation's existing bounds and storage owner to the slot
//! builder. Index lookup and builder admission borrow it for one operation at
//! a time.

use super::*;
use filament_contract_model::NativeJoinLocus;

#[implements("FR-940-AC-85")]
pub(crate) fn with_input<T>(
    context: &RefCell<&mut InputPreparation<'_>>,
    locus: NativeJoinLocus,
    project: impl FnOnce(&dyn ReaderProvision) -> Result<T, BareProtocolPreparationError>,
) -> Result<T, BareProtocolPreparationError> {
    let (bounds, storage) = {
        let context = context.borrow();
        (context.bounds(), context.storage_owner())
    };
    let caller = PreparationCaller {
        preparation: RefCell::new(InputPreparation::new(bounds, storage, locus)),
        failure: RefCell::new(None),
        nodes: NodeOrders::default(),
    };
    preparation_finish(&caller, project(&caller))
}
