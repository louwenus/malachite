// Formal contract module for the Malachite API relied on by Formalith.
//
// This module is trusted: every specification in `contracts.rs` is assumed
// (proof-by-trust).  It is not part of the Cargo workspace and is not compiled
// by `cargo check` / `cargo test`; see `README.md` and the repository-root
// `CONTRACTS.md`.
#![verus::trusted]

pub mod model;
pub mod contracts;
