# Formal contracts for Formalith's use of Malachite 0.15.0

Status: **proof-by-trust only, specification module now type-checks.**
This branch adds assumed Verus specifications, not proofs. No theorem here is
claimed to be proved, and Verus is not run by the normal build. The module has
been compiled against our Verus fork (trait-contract support): `cargo verus
focus` reports `verification results:: 8 verified, 0 errors` for the model
helper/termination functions; the `assume_specification` contracts themselves
remain assumed (not `--no-cheating`). See `verus/README.md` for the command and
the small set of declarations commented out due to current Verus limits
(generic blanket-impl methods, a provided trait method, and iterator types
with private const generics).

## Scope and provenance

- Target release: **Malachite 0.15.0**, tag `v0.15.0` (commit
  `b4080af79470d2f7f4935f740366cf62b0b705a6`; release date 2026-11-20 in
  `CHANGELOG.md`). This matches the crates.io release that Formalith is
  upgrading to (`malachite = "0.15"`, features `naturals_and_integers` and
  `rationals`, default-features false).
- Branch: `feat/verus-contracts-0.15`, based directly on tag `v0.15.0`. The
  older `feat/verus-contracts` (0.15.0 stub) and `feat/verus-contracts-0.9`
  branches are retained; the 0.9 branch was not modified.
- The contracts live in `verus/` **outside the Cargo workspace** (no
  `Cargo.toml` there), so `cargo check`, tests, clippy and fmt are unaffected:
  - `verus/model.rs`: mathematical ghost model (`RatSpec`, exact Z/Q
    arithmetic, floor/ceil/rounding, divisibility, roots, logs, powers,
    significant bits, representation maps `val_nat`, `val_int`, `val_rat`,
    `val_limb`, `val_signed_limb`).
  - `verus/contracts.rs`: trusted `assume_specification` declarations for the
    relied-upon 0.15.0 public API.
  - `verus/mod.rs`: `#![verus::trusted]` module wiring.
  - `verus/README.md`: how a future Verus build imports this trusted module.

## Contract model (assumed, not proved)

- `Natural` denotes `val_nat: nat`; `Integer` denotes `val_int: int`; `Rational`
  denotes the canonical `RatSpec { num: int, den: int }` (`den > 0`, reduced,
  `gcd(|num|,den) == 1`, zero is `0/1`). In 0.15.0 `Rational` is stored as
  `sign: bool`, nonnegative `numerator: Natural`, positive `denominator:
  Natural` (`malachite-q/src/rational/mod.rs:27-31`); `numerator_ref` is the
  magnitude `|num|`.
- Constants zero/one/two/negative-one have their mathematical values; `Clone`,
  `Default`, `Hash`, equality/ordering and standard formatting preserve or
  compare values; `Display` is canonical decimal or reduced `a/b`; mixed
  primitive-integer comparisons embed the primitive into Z/Q.
- Every operation contract states the mathematical result and domain/panic
  conditions (nonzero divisor/denominator, `Exact` rounding requires exactness,
  nonzero root exponent, nonnegative sqrt, etc.); `Option`/`Err` cases are
  explicit. Uninterpreted model functions (`parse_nat_base`, `parse_sci_rat`,
  `is_f64_rounding_of`, `f64_exact_rational`, `prime_factors_u64`,
  `primes_below_u64`) stand for documented parser/float/factorization
  semantics.
- `Limb`/`SignedLimb` are the platform helpers (u64/i64 default, u32/i32 under
  `32_bit_limbs`); `const_from*` constructors are covered through `val_limb`
  and `val_signed_limb`.

## 0.15.0 API relied on by Formalith (inventory)

Every listed operation is covered in `verus/contracts.rs` (representative
by-value impls; all by-reference/`*Assign` variants share the same
postcondition; generic primitive-width families are documented as such).

### Trait module layout in 0.15.0

- `malachite::base::num::arithmetic::traits`: ring operations, rounding,
  shifts, roots, powers, `DivMod`/`DivRound`/`DivExact`, `Abs`, `UnsignedAbs`,
  `Sign`, `Parity`, `Pow`, `PowerOf2`, `IsPowerOf2`, `Reciprocal`, `Floor`,
  `Ceiling`, `CheckedSqrt`, `FloorSqrt`, `CheckedRoot`, `FloorRoot`.
- `malachite::base::num::number_theory::traits`: `Gcd`, `Lcm`, `ExtendedGcd`,
  `Factorial`, `DoubleFactorial`, `BinomialCoefficient`.
- `malachite::base::num::modular::traits`: `Mod`, `ModPow`, `ModInverse`,
  `DivisibleBy`.
- `malachite::base::num::exponential::traits`: `FloorLogBase2`,
  `CeilingLogBase2`.
- `malachite::base::num::logic::traits`: `SignificantBits`.
- `malachite::base::num::conversion::traits`: `FromStringBase`,
  `FromSciString`, `RoundingFrom`, `ExactFrom`.
- `malachite::base::num::factorization::traits`: `Factor`, `Primes`.
- `malachite::rational::rational::number_theory::traits`:
  `SimplestRationalInInterval` (in 0.15.0 the trait lives at
  `malachite-q/src/rational/number_theory/traits.rs:24`; the old `arithmetic`
  module path is only a one-release re-export and is not used in these
  contracts).

### Types, constants, conversions and parsing

- `Natural`, `Integer`, `Rational`; constants `ZERO`, `ONE`, `TWO`,
  `NEGATIVE_ONE`; `Clone`/`Default`/`Hash`/`Eq`/`Ord`/`Display`.
- Constructors: `Natural::const_from(Limb)`, `Integer::const_from_unsigned/
  signed`, `Rational::const_from_unsigned/signed`, `Integer::from_sign_and_abs`
  and `_ref`, `Rational::from_naturals`, `from_unsigneds<T>`, `from_signeds<T>`,
  `from_sign_and_naturals` (all reduce, panic on zero denominator; generic `T`
  instantiations share the u64/i64 representative contracts).
- `From`/`TryFrom`/`ExactFrom`: exact embeddings from natural/integer/primitive
  /bool values; `Natural::try_from(Integer/Rational)` succeeds iff nonnegative
  integer; `Integer::try_from(Rational)` iff denominator 1; primitive integer
  `TryFrom` succeeds iff the value is an integer in range; `ExactFrom` requires
  in range; `Rational::try_from(f64)` is the exact finite binary value (Err for
  NaN/∞).
- `Natural::from_string_base(base, s)`: 0.15.0 accepts base **2..=62**
  (`malachite-nz/src/natural/conversion/string/from_string.rs:194,224`);
  optional single leading `+` (a second sign is invalid); nonempty digits over
  `0-9a-zA-Z`; for bases <= 36 letter case is ignored (`A-Z`/`a-z` = 10..=35);
  for bases 37..=62 `A-Z` are 10..=35 and `a-z` are 36..=61; digit < base;
  leading zeros allowed; `None` for invalid syntax. Formalith's based-literal
  parser only invokes bases 2/8/16 (`based_digits`), so this widening does not
  change Formalith behavior.
- `Rational::from_sci_string(s)` (default `FromSciStringOptions` base 10;
  options accept base 2..=36): optional sign, digits with optional point,
  optional `e`/`E` base-10 exponent; literal value (`"0.1" = 1/10`); `None` on
  invalid syntax (`malachite-q/src/rational/conversion/string/from_sci_string.rs:20-99`).

### `Natural` operations

`+ - * / %`, `pow(u64)`, `power_of_2(u64)`, `gcd`, `lcm`, `sign`, `even`/`odd`,
`significant_bits`, `trailing_zeros`, `is_power_of_2`, `Shl/Shr`, `div_mod`,
`div_round`, `div_exact`, `divisible_by`, `mod_pow`, `mod_inverse`,
`checked_sqrt`, `floor_sqrt`, `checked_root(u64)`, `floor_root(u64)`,
`floor_log_base_2`, `ceiling_log_base_2`, `factorial`, `double_factorial`,
`binomial_coefficient`, `from_string_base`.

- Subtraction panics if `x < y`; `/`, `%`, `div_mod` use floor quotient and
  nonnegative remainder (`x = qy + r`, `0 <= r < y`). `divisible_by`: zero is
  divisible by every Natural including zero; a nonzero Natural is never
  divisible by zero (`malachite-nz/src/natural/modular/divisible_by.rs:477-478`).
- `div_exact` requires a nonzero divisor and exact divisibility; it may panic
  or return a meaningless result otherwise (`natural/arithmetic/div_exact.rs:2017-2022`;
  the contract carries the exactness precondition rather than claiming
  totality). `div_mod` panics on a zero divisor (`natural/arithmetic/div_mod.rs:2346`).
  **Behavior change vs 0.11-era/0.9:** dividing zero by zero now panics; in
  older versions an equal-operands fast path made `Natural`/`Integer` `div_mod`,
  `div_rem` and `div_exact` return quotient 1 for 0/0 (`CHANGELOG.md:3884-3886`,
  under 0.11.0). The contracts require `b != 0`, matching 0.15.0.
- `div_round` returns `(q, Ordering(q vs x/y))`: `Floor`/`Down = floor`,
  `Ceiling`/`Up = ceil`, `Nearest` ties-to-even, `Exact` panics unless exact.
- `mod_pow(x,e,m)` requires `x < m` (panics otherwise;
  `natural/modular/mod_pow.rs:813,928`) and returns `x^e mod m` in `[0,m)`.
  `mod_inverse(x,m)` requires `0 < x < m` (panics if x=0 or x>=m;
  `natural/modular/mod_inverse.rs:41,55-56`) and returns `Some(y)` with
  `y < m`, `x y ≡ 1 (mod m)` iff `gcd(x,m)=1`, else `None`.
- Roots: `checked_sqrt`/`checked_root` return `Some(r)` iff a perfect
  square/power; `floor_sqrt`/`floor_root` return the largest `r` with
  `r^k <= x`; root exponent 0 panics. Logs require positive input and return
  `u64`; `significant_bits(0)=0`, otherwise `floor(log2 n)+1`;
  `trailing_zeros(0)=None`, else `v_2(n)`.
- `factorial(0)=1`, `double_factorial(0)=double_factorial(1)=1`,
  `binomial_coefficient(n,k)=0` for `k>n`, standard binomial otherwise; huge
  `min(k,n-k)` not fitting in a limb panics.

### `Integer` operations

Constructors/conversions above; `+ - * / %`, unary `-`, `abs`, `unsigned_abs`,
`pow(u64)`, `power_of_2(u64)`, `sign`, `even`/`odd`, `is_power_of_2` (0.15
addition), `significant_bits`, `div_mod`, `div_round`, `div_exact`,
`divisible_by`, `mod_op`, `gcd` (0.15 addition, output `Natural`), `extended_gcd`,
`checked_sqrt`, `floor_sqrt`, `checked_root(u64)`, `floor_root(u64)`.

- `/` truncates toward zero; `%` has the dividend's sign; `div_mod` and
  `mod_op` use floor quotient and remainder of the divisor's sign (`|r| < |y|`).
  `divisible_by` is existence of an integer quotient including `0 | 0`;
  `div_exact` requires exact divisibility and panics on a zero divisor
  (`integer/arithmetic/div_exact.rs:36`).
- `Gcd` for `Integer` is new in 0.15: output is `Natural` and equals
  `gcd(|x|,|y|)` (`malachite-nz/src/integer/number_theory/gcd.rs:13-34`).
  `ExtendedGcd` returns `(g: Natural, x: Integer, y: Integer)` with
  `g >= 0`, `a*x + b*y = g`, and documented cofactor normalization;
  `0,0 -> (0,0,0)`.
- Roots: `checked_sqrt`/`floor_sqrt` require nonnegative input; `checked_root`
  and `floor_root` allow negative radicands for odd exponents and panic for
  even roots of negatives (`integer/arithmetic/root.rs:18,30,273`); negative
  odd floor root is the mathematical floor.
- Shifts: `>> k` floor-divides by `2^k`; `<< k` multiplies by `2^k`.

### `Rational` operations

- Constructors above; accessors `numerator_ref`, `denominator_ref`,
  `numerator_and_denominator_ref`, `to_numerator`, `into_numerator`,
  `to_denominator`, `into_denominator`, `to_numerator_and_denominator`,
  `into_numerator_and_denominator` (pair forms return `(Natural, Natural)` =
  `(|num|, den)`).
- Exact Q arithmetic `+ - * /`, `neg`, `pow(u64)` and `pow(i64)` (0.15 exposes
  negative-exponent `Pow<i64>`, panicking for base 0 with negative exponent;
  Formalith uses positive `u64` exponents), `abs`, `reciprocal` (panics at 0),
  `power_of_2(u64/i64)`; canonical results.
- Comparisons (`Ord`, mixed primitive ints), `sign`, `significant_bits`,
  `is_power_of_2`, `floor_log_base_2`/`ceiling_log_base_2` (panic for <=0,
  `i64` output), `floor`/`ceiling` (`Integer` output), `checked_sqrt` /
  `checked_root` (`u64`/`i64`; negative sqrt and even roots of negatives panic;
  `i64` negative exponent is reciprocal root, zero base with negative exponent
  panics).
- `RoundingFrom<&Rational> for Integer`: mode rounding with ties-to-even for
  `Nearest`, ordering compares result to input; `Exact` panics if non-integer.
  `RoundingFrom<&Rational> for f64`: IEEE-754 binary64 rounding under mode plus
  ordering; `Exact` panics if not representable.
- `SimplestRationalInInterval` (0.15 source `malachite-q/src/rational/number_theory/traits.rs:24`,
  impl `simplest_rational_in_interval.rs:255`): open requires `x < y`, closed
  requires `x <= y` (panics otherwise); result is the unique rational in the
  interval minimizing denominator, then `|numerator|`, then positive before
  negative. The 0.15 implementation is faster (half-GCD) with the same
  documented semantics.
- `Gcd`/`ExtendedGcd` for `Rational` are new in 0.15: canonical gcd
  `gcd(p,r)/lcm(q,s)`; `ExtendedGcd` returns `(g: Rational, x, y: Integer)` with
  `g >= 0` and `a*x + b*y = g`, with `(0,0) -> (0,0,0)`
  (`malachite-q/src/rational/number_theory/gcd.rs:24`,
  `extended_gcd.rs:24`). `Lcm` is implemented for `Natural` only, not `Integer`
  or `Rational`; there is no `Rational` `DivRound` (Q division is exact).
- `Sum` of rationals is exact Q sum (empty iterator = 0).

### Primitive helper iterators

- `u64::factor()` (`Factor` trait, `malachite-base/src/num/factorization/factor.rs:1008`):
  requires `n != 0` (panics for 0); yields `(p, e)` of type `(u64, u8)` in
  ascending prime order, `p` prime, `e >= 1`, product `p^e = n`; `1` yields
  empty. Formalith converts small `Natural`s via `u64::try_from`
  (`field/commons/primes.rs:94-95`) and does not use `Natural::factor`.
- `u64::primes_less_than(&n)` / `primes_less_than_or_equal_to(&n)` (`Primes`
  trait, macro impl `malachite-base/src/num/factorization/primes.rs:297`):
  yield primes in increasing order below / at most `n`.
- `integer_increasing_inclusive_range(a, b)` (`Integer` exhaustive iterator):
  yields `a, a+1, ..., b`.

## Differences from 0.9.2 (and behavior changes to note)

- **Trait modules split in 0.15.0** (`CHANGELOG.md` 0.15.0 lines 18-44): the
  old `num::arithmetic::traits` paths for `Gcd`, `Lcm`, `ExtendedGcd`,
  `Factorial`, `DoubleFactorial`, `BinomialCoefficient` moved to
  `num::number_theory::traits`; `Mod`, `ModPow`, `ModInverse`, `DivisibleBy` to
  `num::modular::traits`; `FloorLogBase2`/`CeilingLogBase2` to
  `num::exponential::traits`; implementations moved to
  `natural::{modular,number_theory,exponential}`, `integer::{modular,number_theory}`,
  and `rational::{modular,number_theory,exponential,factorization}`.
  0.15.0 keeps one-release re-exports from `arithmetic::traits`; the next
  release removes them (the in-progress fork `Unreleased` changelog confirms).
  The contracts use the new paths.
- **`SimplestRationalInInterval`** moved from
  `malachite_q::rational::arithmetic::traits` (0.9.2) to
  `malachite_q::rational::number_theory::traits`; through the umbrella crate
  this is `malachite::rational::rational::number_theory::traits`.
- **New 0.15 APIs used/adopted in contracts:** `Gcd for Integer` (output
  `Natural`), `Gcd` and `ExtendedGcd` for `Rational`, `IsPowerOf2 for Integer`,
  and `Pow<i64>` for `Rational`. 0.9.2 lacked `Gcd` for `Integer`/`Rational`
  and `Rational::ExtendedGcd`; 0.9.2 contracts were updated accordingly.
- **Parsing:** `Natural::from_string_base` base range widened from 2..=36
  (0.9.2) to 2..=62 (0.15.0), with distinct uppercase/lowercase digits for
  bases 37..=62 (`natural/conversion/string/from_string.rs:185-225`).
  `Rational::from_sci_string` base options remain 2..=36, default base 10.
  Formalith's parser uses only base 2/8/16 for based literals.
- **Division 0/0:** 0.15 panics for zero divisors in `div_mod`, `div_rem`,
  `div_exact` (including 0/0), fixing the older equal-operands fast path that
  returned quotient 1 (`CHANGELOG.md:3884-3886`, under 0.11.0). Our contracts
  state `b != 0`; `divisible_by(0,0)` remains true per 0.15 docs.
- **Toolchain/deps:** 0.15 requires Rust 1.100 or later (workspace
  `rust-version = "1.100.0"`; 0.9.2 required 1.90), edition 2024; `wide` is
  1.7.1 and `bytemuck` 1.16 is a direct x86 dependency in `malachite-nz`
  (`malachite-nz/Cargo.toml:28,37-40`). 0.15 adds AVX2 FFT `unsafe`; 0.9.2 had
  no AVX2 FFT and only optional PyO3 `unsafe`.

## Feasibility of proving the 0.15.0 contracts with Verus

### Concrete code blockers (0.15.0 checkout)

1. **Representation invariants remain en/debug-only.** `Natural` is
   `pub struct Natural(pub(crate) InnerNatural);` (`malachite-nz/src/natural/mod.rs:40`)
   with `Small(Limb) | Large(Vec<Limb>)` (`:45`); `is_valid` is gated by
   `test_build` (`:94`). `Integer { sign: bool, abs: Natural }`
   (`integer/mod.rs:24-27`), `is_valid` only `test_build` (`:40`). `Rational`
   is `malachite-q/src/rational/mod.rs:27-31` (`sign`, `numerator`,
   `denominator`), `is_valid` only `test_build` (`:56`). Arithmetic constructs
   these directly after GCD arguments without a release check, e.g.
   `Add for Rational` `Self { ... }` at
   `malachite-q/src/rational/arithmetic/add.rs:61,75,81`. Fields are
   `pub(crate)`; invariants must be proved inside each crate (or a verified
   mirror).
2. **Scale and limb algorithms.** 0.15.0 is roughly 1.15M lines of Rust
   (base: 1,624 files/333,552 lines; nz: 2,790/666,430; q: 1,029/154,101).
   Relied-on files include GMP/FLINT-derived limb arithmetic (multiplication
   with FFT/Toom-Cook, division/remainder, half-GCD, roots, modular arithmetic)
   plus `natural/number_theory/factorial.rs` (844 lines), binomial (758),
   integer `extended_gcd.rs` (278), `rational/number_theory/simplest_rational_in_interval.rs`
   (559), `primitive_float_from_rational.rs` (437), `from_sci_string.rs` (288),
   base `factor.rs` (1,147) and `primes.rs` (525). Proving loop invariants,
   limb bounds, termination and mathematics is a large multi-stage effort.
3. **AVX2/SIMD unsafe path (new since 0.14).** `malachite-nz` has 22 `unsafe`
   occurrences in `natural/arithmetic/mul/fft/avx2.rs`, `fft/mod.rs`, and the
   optional PyO3 conversion modules (`integer/conversion/pyo3.rs`,
   `natural/conversion/pyo3.rs`). Examples: `unsafe impl bytemuck::Zeroable/
   Pod` at `fft/avx2.rs:48-49`, `unsafe { _mm256_add_pd(...) }` at `:182`.
   `build.rs:14,20-29` emits the `fft_avx2` cfg on x86 with `std` and without
   AVX2/FMA; `wide = 1.7.1` and `bytemuck = 1.16` back these kernels. By
   contrast `malachite-base`/`malachite-q`/`malachite` have
   `#![forbid(unsafe_code)]` (`malachite-base/src/lib.rs:99`,
   `malachite-q/src/lib.rs:73`, `malachite/src/lib.rs:59`). A verified build
   must either disable/restrict the AVX2 path (and verify the baseline FFT) or
   prove the raw-intrinsic and `bytemuck` cast layer; 0.9.2's default path had
   no AVX2 unsafe.
4. **Feature/platform and external dependency burden.** `32_bit_limbs` selects
   `Limb`/`SignedLimb` (`malachite-nz/src/platform_32.rs:23,26`,
   `platform_64.rs:23,26`); thresholds select algorithms. Dependencies include
   `hashbrown`, `itertools`, `ryu`, `libm` in base, `itertools`/`libm` in q,
   and `itertools`/`libm`/`wide`/`bytemuck` in nz; optional
   PyO3/`serde`/`rug`/`num` are feature-gated. External crates and `alloc`/`Vec`
   slices/short-vector aliasing need trusted specs or a Verus memory model.
5. **Trait/macro multiplicity and module churn.** Many macro-generated impls
   (primitive conversions, comparisons, shifts; blanket `ExactFrom` over
   `TryFrom`, trait at `malachite-base/src/num/conversion/traits.rs:169` and
   blanket impl at `:181`), plus value/reference/assign
   variants. 0.15's module split moves implementation modules and traits;
   trait specs/lifetimes must align with the 0.15 paths. No Verus annotations
   or CI exist in this repository.
6. **Preconditions must be carried by callers.** `Natural::mod_pow` requires
   `self < m` (`natural/modular/mod_pow.rs:813,928`); `mod_inverse` panics for
   `self = 0` or `self >= m` (`natural/modular/mod_inverse.rs:41,55-56`);
   `div_exact` has only a may-panic precondition
   (`integer/arithmetic/div_exact.rs:36`, `natural/arithmetic/div_exact.rs:2041-2042`);
   `div_mod` panics on zero divisors (`natural/arithmetic/div_mod.rs:2346`);
   `Natural::from_string_base` panics outside base 2..=62
   (`natural/conversion/string/from_string.rs:224`); `Rational::from_*` panic
   on zero denominator; `simplest_rational_*` panic on reversed endpoints;
   roots/sqrt/logs have their sign/exponent preconditions. Callers (including
   Formalith) must establish these; they are not checked in release for
   `div_exact`.
7. **Hard mathematics.** GCD/extended GCD (including new Rational variants),
   modular exponentiation/inverse, exact roots/logs, continued-fraction
   `simplest_rational_in_interval`, scientific-string parsing with huge
   exponents, exact binary64 rounding, and `u64` factorization/primes remain
   substantial proof projects even with Natural arithmetic assumed. Parsing and
   factorization can remain documented trusted specs longer.

### Toolchain/build blockers

- Verus is not installed here (`which verus` empty); the contract files have
  not been compiled against a Verus driver. 0.15.0 requires Rust 1.100.0
  (workspace `Cargo.toml:9-10`), while the local toolchain is
  rustc/cargo 1.103.0-nightly; compatibility of a chosen Verus frontend with
  this release/toolchain must be validated. `verus!` annotations would be
  intrusive and the repo has none.

### Recommended route

1. Keep these contracts as the trusted 0.15.0 interface ledger; use Verus
   `--no-cheating` with a trusted module once the toolchain is validated.
2. Prove the high-level wrapper/invariant layer first inside the crates over a
   small trusted set of limb primitives (`limbs_cmp/add/sub/mul/div_mod/gcd`
   over limb sequences or a small canonical value): representation invariants,
   canonical Rational construction/accessors, ordering, floor/ceil/rounding to
   Integer, `From`/`TryFrom` conversions, Rational arithmetic formulas, and
   `Natural` root checks. Disable optional PyO3 and restrict to the baseline
   (non-AVX2) multiplication/FFT configuration.
3. Then prove number-theory/formatting layers (`Gcd`/`ExtendedGcd`,
   modular pow/inverse, `simplest_rational_*`, string parsing, Rational→f64
   rounding) with real number-theory/continued-fraction/IEEE-754 libraries, or
   keep them as trusted specs backed by the existing differential oracles.
4. Address the limb arithmetic and AVX2/FFT paths last, separately; give
   `wide`/SIMD ops explicit trusted specs or exclude them from the verified
   build and prove the baseline path against the same limb-sequence model.
   `u64` factorization/primes is a separate proof effort (keep trusted
   initially). Keep all assumptions confined to the audited trusted module.

## Verification performed on this branch

- No production Malachite code was modified; only `CONTRACTS.md` and `verus/`
  were added atop tag `v0.15.0`.
- Running `cargo check -p malachite --no-default-features --features
  std,naturals_and_integers,rationals` and `cargo fmt --all --check` on this
  branch is recorded in the branch report; Verus was unavailable, so no
  verification claim is made.
