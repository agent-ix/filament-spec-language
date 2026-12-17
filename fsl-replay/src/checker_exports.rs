// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-only exports at the facade root. Importing a function from this
//! surface does not grant producer code permission to call it.
pub use fsl_replay_certificate_check::certificate::task_product::task_product_matches_checked_task_set;
pub use fsl_replay_certificate_check::model_check::replay::with_native_protocol_prefix;
pub use fsl_replay_certificate_check::refinement::read_package_refinement;
