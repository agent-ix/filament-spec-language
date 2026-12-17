// SPDX-License-Identifier: AGPL-3.0-or-later
//! Internal access to the shared refusal vocabulary and producer fault helper.

pub(crate) use fsl_engine_kernel::model_check::refusal::fault;
pub(crate) use fsl_replay_base::model_check::refusal::{
    HyperRefusal, LivenessRefusal, ModelCheckRefusal,
};
