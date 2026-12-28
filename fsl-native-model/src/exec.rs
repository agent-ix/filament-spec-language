// SPDX-License-Identifier: AGPL-3.0-or-later
//! Confined executable-memory boundary for packed native model entries.

use std::sync::Mutex;

use cranelift_jit::JITModule;
use cranelift_module::FuncId;

/// One finalized packed-kernel module. Raw function-address casts and calls
/// for the native model provider live here, preserving ADR-035's boundary.
pub(crate) struct PackedModule {
    module: Mutex<Option<JITModule>>,
    functions: Vec<FuncId>,
    state_bytes: usize,
    local_slots: Vec<usize>,
}

impl PackedModule {
    /// Keep finalized executable memory and its function IDs together.
    pub(crate) fn new(
        module: JITModule,
        functions: Vec<FuncId>,
        state_bytes: usize,
        local_slots: Vec<usize>,
    ) -> Self {
        Self {
            module: Mutex::new(Some(module)),
            functions,
            state_bytes,
            local_slots,
        }
    }

    pub(crate) fn contains(&self, index: usize) -> bool {
        index < self.functions.len()
    }

    /// Call a finalized packed clause entry while its code remains alive.
    pub(crate) fn call_clause(
        &self,
        index: usize,
        pre: &[u8],
        post: &[u8],
        locals: &[u128],
        receiver: u64,
    ) -> Option<u128> {
        if pre.len() < self.state_bytes
            || post.len() < self.state_bytes
            || locals.len() < *self.local_slots.get(index)?
        {
            return None;
        }
        let guard = self.module.lock().ok()?;
        let module = guard.as_ref()?;
        let function = *self.functions.get(index)?;
        let address = module.get_finalized_function(function);
        // SAFETY: the entry is declared with the packed-clause ABI below;
        // the lock keeps executable memory alive through the call.
        let entry = unsafe {
            std::mem::transmute::<
                *const u8,
                unsafe extern "C" fn(*const u8, *const u8, *const u128, u64, *mut u128),
            >(address)
        };
        let mut result = 0;
        // SAFETY: the slices and result storage satisfy the ABI for the duration of the call.
        unsafe {
            entry(
                pre.as_ptr(),
                post.as_ptr(),
                locals.as_ptr(),
                receiver,
                &mut result,
            )
        };
        Some(result)
    }

    /// Call a finalized packed frame entry while its code remains alive.
    pub(crate) fn call_frame(
        &self,
        index: usize,
        pre: &[u8],
        post: &mut [u8],
        locals: &[u128],
        receiver: u64,
    ) -> Option<u64> {
        if pre.len() < self.state_bytes
            || post.len() < self.state_bytes
            || locals.len() < *self.local_slots.get(index)?
        {
            return None;
        }
        let guard = self.module.lock().ok()?;
        let module = guard.as_ref()?;
        let function = *self.functions.get(index)?;
        let address = module.get_finalized_function(function);
        // SAFETY: the entry is declared with the packed-frame ABI below;
        // the lock keeps executable memory alive through the call.
        let entry = unsafe {
            std::mem::transmute::<
                *const u8,
                unsafe extern "C" fn(*const u8, *mut u8, *const u128, u64) -> u64,
            >(address)
        };
        // SAFETY: these slices satisfy the declared ABI and live for the call.
        Some(unsafe { entry(pre.as_ptr(), post.as_mut_ptr(), locals.as_ptr(), receiver) })
    }
}

impl Drop for PackedModule {
    fn drop(&mut self) {
        if let Ok(module) = self.module.get_mut() {
            if let Some(module) = module.take() {
                // SAFETY: exclusive access prevents concurrent calls; the
                // private owner cannot invoke entries after this drop.
                unsafe { module.free_memory() };
            }
        }
    }
}
