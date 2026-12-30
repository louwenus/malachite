# Verus contracts for Formalith's Malachite API surface

This directory contains **trusted, proof-by-trust** Verus specifications for
the public Malachite types and operations that Formalith uses. No mathematical
claim here is proved; the contracts are interface assumptions intended to make
the dependency boundary explicit and to support a later proof effort.

## Files

- `model.rs` — mathematical model: `RatSpec`, exact `Z`/`Q` arithmetic,
  floor/ceil/rounding, divisibility, roots, logs, powers, significant bits,
  and the representation maps `val_nat`, `val_int`, `val_rat`.
- `contracts.rs` — `assume_specification` declarations grouped by type
  (`Natural`, `Integer`, `Rational`), plus the shared trait/operator rules.
- `mod.rs` — module wiring; marks the module tree `#![verus::trusted]`.

## Status and trust boundary

- Every declaration in `contracts.rs` is an **assumed specification**, not a
  proof. `CONTRACTS.md` is the governing document and the feasibility report.
- `model.rs` uses uninterpreted `axiom fn`s for syntax/float/iterator values
  (`parse_nat_base`, `parse_sci_rat`, `f64_exact_rational`, `prime_factors_u64`,
  etc.); their intended mathematical semantics are documented next to them and
  in `CONTRACTS.md`. `rational_val_canonical` assumes the canonical-form
  invariant of every `Rational` value.
- The directory is intentionally **outside the Cargo workspace members**, and
  there is no `Cargo.toml` here, so `cargo check`, `cargo test`, and clippy are
  unaffected. To verify a future proof crate with Verus, include `mod model;`
  and `mod contracts;` in a crate depending on this Malachite tree and `vstd`,
  and make the trusted boundary explicit (or run with `--no-cheating` so the
  assumptions are auditable). The declarations are written against the Malachite **0.15.0 release**
  (tag `v0.15.0`, commit `b4080af7`) API; the trait method paths and lifetime
  forms may need adjustment to match a concrete Verus driver version.
- All by-value, by-reference, and `*Assign` implementations of an operation
  share the same mathematical contract. Representative implementations are
  declared in `contracts.rs`; `CONTRACTS.md` lists the covered families.

## Running Verus (not currently possible in this environment)

`verus` is not installed here. Once available, the intended check is a separate
Verus-enabled crate that imports this directory plus the Malachite crates. The
`verus!` syntax in these files is specification-only and has not yet been
compiled against a Verus driver; this is part of the feasibility work in
`CONTRACTS.md`.
