// Mathematical model for the Malachite contracts used by Formalith.
//
// This file is NOT compiled by Cargo. It is Verus specification code (assuming
// `use vstd::prelude::*;` and the `verus!` macro from a Verus-enabled build).
// All functions here are specification functions: they describe mathematical
// values, not the limb representation. The representation relation is given by
// the three uninterpreted `*_val` functions together with the canonical-form
// axiom for `Rational`.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_mod_bound;
use malachite::{Integer, Natural, Rational};
use malachite::base::rounding_modes::RoundingMode;
use malachite::platform::{Limb, SignedLimb};
use core::cmp::Ordering;

verus! {

/// Absolute value on mathematical integers.
pub open spec fn abs_int(x: int) -> int {
    if x < 0 { -x } else { x }
}

/// Absolute value of an i64 as a mathematical int (without overflow).
pub open spec fn abs_i64_int(x: i64) -> int {
    let v = x as int;
    if v < 0 { -v } else { v }
}

/// Mathematical GCD of two naturals.
pub open spec fn gcd_nat(a: nat, b: nat) -> nat
    decreases b
{
    decreases_by(gcd_nat_decreases);
    if b == 0 { a } else { gcd_nat(b, (a % b) as nat) }
}

#[verifier::decreases_by]
proof fn gcd_nat_decreases(a: nat, b: nat) {
    if b != 0 {
        lemma_mod_bound(a as int, b as int);
        assert(((a % b) as nat) < b);
    }
}

/// Mathematical GCD of two integers, always non-negative.
pub open spec fn gcd_int(a: int, b: int) -> nat {
    gcd_nat(abs_int(a) as nat, abs_int(b) as nat)
}

/// Mathematical LCM of two naturals; `lcm(0, x) = lcm(x, 0) = 0`.
pub open spec fn lcm_nat(a: nat, b: nat) -> nat {
    if a == 0 || b == 0 { 0 } else { a / gcd_nat(a, b) * b }
}

/// Mathematical exponentiation on naturals.
pub open spec fn nat_pow(base: nat, exp: nat) -> nat
    decreases exp
{
    if exp == 0 { 1 } else { base * nat_pow(base, (exp - 1) as nat) }
}

/// Mathematical exponentiation on integers.
pub open spec fn int_pow(base: int, exp: nat) -> int
    decreases exp
{
    if exp == 0 { 1 } else { base * int_pow(base, (exp - 1) as nat) }
}

/// A mathematical rational in canonical form: denominator positive, fraction reduced,
/// and zero represented as 0/1.
pub struct RatSpec {
    pub num: int,
    pub den: int,
}

pub open spec fn rat_well_formed(q: RatSpec) -> bool {
    q.den > 0
        && gcd_int(q.num, q.den) == 1
        && (q.num != 0 || q.den == 1)
}

/// Normalizes a fraction `n/d` (with `d != 0`) to the canonical `RatSpec`.
pub open spec fn rat_normalize(n: int, d: int) -> RatSpec
{
    let dn = if d < 0 { -d } else { d };
    let nn = if d < 0 { -n } else { n };
    let g = gcd_int(nn, dn) as int;
    if nn == 0 {
        RatSpec { num: 0, den: 1 }
    } else {
        RatSpec { num: nn / g, den: dn / g }
    }
}

pub open spec fn rat_of_nat(n: nat) -> RatSpec {
    rat_normalize(n as int, 1)
}

pub open spec fn rat_of_int(i: int) -> RatSpec {
    rat_normalize(i, 1)
}

pub open spec fn cmp_int(a: int, b: int) -> Ordering {
    if a < b { Ordering::Less } else if a > b { Ordering::Greater } else { Ordering::Equal }
}

/// Compare an integer result `q` with the exact quotient `a/b` (`b != 0`).
pub open spec fn cmp_int_div(q: int, a: int, b: int) -> Ordering
{
    if b > 0 { cmp_int(q * b, a) } else { cmp_int(a, q * b) }
}

pub open spec fn rat_add(a: RatSpec, b: RatSpec) -> RatSpec {
    rat_normalize(a.num * b.den + b.num * a.den, a.den * b.den)
}

pub open spec fn rat_sub(a: RatSpec, b: RatSpec) -> RatSpec {
    rat_normalize(a.num * b.den - b.num * a.den, a.den * b.den)
}

pub open spec fn rat_neg(a: RatSpec) -> RatSpec {
    rat_normalize(-a.num, a.den)
}

pub open spec fn rat_mul(a: RatSpec, b: RatSpec) -> RatSpec {
    rat_normalize(a.num * b.num, a.den * b.den)
}

pub open spec fn rat_div(a: RatSpec, b: RatSpec) -> RatSpec
{
    rat_normalize(a.num * b.den, a.den * b.num)
}

pub open spec fn rat_abs(a: RatSpec) -> RatSpec {
    if a.num < 0 { rat_neg(a) } else { rat_normalize(a.num, a.den) }
}

pub open spec fn rat_recip(a: RatSpec) -> RatSpec
{
    rat_normalize(a.den, a.num)
}

pub open spec fn rat_pow(a: RatSpec, exp: nat) -> RatSpec {
    rat_normalize(int_pow(a.num, exp), int_pow(a.den, exp))
}

/// Integer-exponent rational power (0.15 `Pow<i64>`): negative exponents require nonzero base.
pub open spec fn rat_pow_i64(a: RatSpec, exp: int) -> RatSpec
{
    if exp >= 0 {
        rat_pow(a, exp as nat)
    } else {
        rat_pow(rat_recip(a), (-exp) as nat)
    }
}

/// Ordering of two rationals over Q.
pub open spec fn rat_cmp(a: RatSpec, b: RatSpec) -> Ordering {
    let lhs = a.num * b.den;
    let rhs = b.num * a.den;
    if lhs < rhs { Ordering::Less } else if lhs > rhs { Ordering::Greater } else { Ordering::Equal }
}

pub open spec fn rat_lt(a: RatSpec, b: RatSpec) -> bool { a.num * b.den < b.num * a.den }
pub open spec fn rat_le(a: RatSpec, b: RatSpec) -> bool { a.num * b.den <= b.num * a.den }

/// Integer quotient rounded toward negative infinity, for `b > 0`.
pub open spec fn floor_div_pos(a: int, b: nat) -> int
{
    if a >= 0 {
        ((a as nat) / b) as int
    } else {
        let q = ((-a) as nat) / b;
        let r = ((-a) as nat) % b;
        if r == 0 { -(q as int) } else { -((q + 1) as int) }
    }
}

/// Remainder associated with `floor_div_pos`; always in `[0, b)`.
pub open spec fn mod_floor(a: int, b: nat) -> int
{
    a - (b as int) * floor_div_pos(a, b)
}

/// Ceiling of `a / b`, for `b > 0`.
pub open spec fn ceil_div_pos(a: int, b: nat) -> int
{
    -floor_div_pos(-a, b)
}

/// Floor quotient for arbitrary nonzero `b` (sign is that of `b` reversed).
pub open spec fn floor_div_int(a: int, b: int) -> int
{
    if b > 0 {
        floor_div_pos(a, b as nat)
    } else {
        -ceil_div_pos(a, abs_int(b) as nat)
    }
}

/// Floored remainder for arbitrary nonzero `b`; has the sign of `b`.
pub open spec fn mod_floor_int(a: int, b: int) -> int
{
    a - b * floor_div_int(a, b)
}

/// Truncated (toward zero) quotient for arbitrary nonzero `b`.
pub open spec fn trunc_div_int(a: int, b: int) -> int
{
    let d = abs_int(b) as nat;
    let q = (abs_int(a) as nat) / d;
    if (a < 0) == (b < 0) { q as int } else { -(q as int) }
}

/// Remainder corresponding to `trunc_div_int`; has the sign of `a`.
pub open spec fn rem_trunc_int(a: int, b: int) -> int
{
    a - b * trunc_div_int(a, b)
}

pub open spec fn rat_floor(q: RatSpec) -> int
{
    floor_div_pos(q.num, q.den as nat)
}

pub open spec fn rat_ceil(q: RatSpec) -> int
{
    ceil_div_pos(q.num, q.den as nat)
}

/// Rounding of a rational to an integer under a Malachite rounding mode.
/// Nearest ties go to an even integer, matching Malachite's `DivRound`.
pub open spec fn round_rat_to_int(q: RatSpec, rm: RoundingMode) -> int
{
    let f = rat_floor(q);
    let r = q.num - f * q.den;
    match rm {
        RoundingMode::Floor => f,
        RoundingMode::Ceiling => rat_ceil(q),
        RoundingMode::Down => if q.num >= 0 { f } else { rat_ceil(q) },
        RoundingMode::Up => if q.num >= 0 { rat_ceil(q) } else { f },
        RoundingMode::Nearest => {
            if 2 * r < q.den {
                f
            } else if 2 * r > q.den {
                f + 1
            } else if f % 2 == 0 {
                f
            } else {
                f + 1
            }
        }
        RoundingMode::Exact => {
            if mod_floor(q.num, q.den as nat) == 0 { f } else { f }
        }
    }
}

/// `a` is divisible by `b` in Z; Malachite defines `0` divisible by `0`.
pub open spec fn divisible_int(a: int, b: int) -> bool {
    if b == 0 { a == 0 } else { exists|k: int| a == #[trigger] (b * k) }
}

/// Uniqueness/existence predicate for `floor_log_base_2` of a positive natural.
pub open spec fn is_floor_log2_nat(n: nat, k: nat) -> bool {
    n > 0
        && nat_pow(2, k) <= n
        && n < nat_pow(2, k + 1)
}

/// Predicate for `ceiling_log_base_2` of a positive natural.
pub open spec fn is_ceil_log2_nat(n: nat, k: nat) -> bool {
    n > 0
        && (if n == 1 { k == 0 } else { k >= 1 && nat_pow(2, (k - 1) as nat) < n && n <= nat_pow(2, k) })
}

/// Number of trailing zero bits of a positive natural.
pub open spec fn is_trailing_zeros_nat(n: nat, k: nat) -> bool {
    n > 0 && exists|odd_part: nat|
        n == #[trigger] (nat_pow(2, k) * odd_part) && odd_part % 2 == 1
}

/// The exact rational `2^k`, including negative `k`.
pub open spec fn two_pow_rat(k: int) -> RatSpec {
    if k >= 0 {
        RatSpec { num: nat_pow(2, k as nat) as int, den: 1 }
    } else {
        RatSpec { num: 1, den: nat_pow(2, (-k) as nat) as int }
    }
}

/// Predicate for `floor_log_base_2` of a positive rational.
pub open spec fn is_floor_log2_rat(q: RatSpec, k: int) -> bool {
    q.num > 0
        && rat_le(two_pow_rat(k), q)
        && rat_lt(q, two_pow_rat(k + 1))
}

/// Predicate for `ceiling_log_base_2` of a positive rational.
pub open spec fn is_ceil_log2_rat(q: RatSpec, k: int) -> bool {
    q.num > 0
        && rat_le(q, two_pow_rat(k))
        && rat_lt(two_pow_rat(k - 1), q)
}

/// Natural is a non-negative integer power of two (1 is `2^0`; 0 is not).
pub open spec fn is_power_of_2_nat(n: nat) -> bool {
    n > 0 && exists|k: nat| n == #[trigger] nat_pow(2, k)
}

/// Rational is an integer power of two (positive, including 1 and fractions).
pub open spec fn is_power_of_2_rat(q: RatSpec) -> bool {
    q.num > 0 && (
        (q.den == 1 && is_power_of_2_nat(q.num as nat))
        || (q.num == 1 && is_power_of_2_nat(q.den as nat))
    )
}

/// Perfect square in N; 0 is a square.
pub open spec fn is_square_nat(n: nat) -> bool {
    exists|r: nat| #[trigger] (r * r) == n
}

/// Perfect `k`-th power in N (with `k >= 1`).
pub open spec fn is_root_nat(n: nat, k: nat, r: nat) -> bool
{
    nat_pow(r, k) == n
}

pub open spec fn is_floor_root_nat(n: nat, k: nat, r: nat) -> bool
{
    nat_pow(r, k) <= n && (!exists|s: nat| s > r && #[trigger] nat_pow(s, k) <= n)
}

/// Perfect `k`-th power in Z (for negative base, `k` must be odd).
pub open spec fn is_root_int(x: int, k: nat, r: int) -> bool
{
    x == int_pow(r, k)
}

pub open spec fn is_floor_root_int(x: int, k: nat, r: int) -> bool
{
    if x >= 0 {
        r >= 0 && is_floor_root_nat(x as nat, k, r as nat)
    } else {
        // Negative radicands are accepted only for odd k; floor of the real
        // root is the unique integer r with r^k <= x < (r+1)^k.
        k % 2 == 1 && r < 0 && int_pow(r, k) <= x && x < int_pow(r + 1, k)
    }
}

/// Mathematical factorial, double factorial, and binomial coefficient.
pub open spec fn factorial_nat(n: nat) -> nat
    decreases n
{
    if n == 0 { 1 } else { n * factorial_nat((n - 1) as nat) }
}

pub open spec fn double_factorial_nat(n: nat) -> nat
    decreases n
{
    if n <= 1 { 1 } else { n * double_factorial_nat((n - 2) as nat) }
}

/// Binomial coefficient; `0` when `k > n`.
pub open spec fn binom_nat(n: nat, k: nat) -> nat
    decreases n
{
    if k > n {
        0
    } else if k == 0 || k == n {
        1
    } else {
        binom_nat((n - 1) as nat, (k - 1) as nat) + binom_nat((n - 1) as nat, k)
    }
}

/// Number of significant bits of a natural: 0 for 0, otherwise
/// `floor(log2(n)) + 1`.
pub open spec fn significant_bits_nat(n: nat) -> nat
    decreases n
{
    if n == 0 { 0 } else { 1 + significant_bits_nat(n / 2) }
}

/// Rational simplicity order used by `SimplestRationalInInterval`:
/// smaller denominator, then smaller absolute numerator, then positive before negative.
pub open spec fn rat_simpler(a: RatSpec, b: RatSpec) -> bool {
    a.den < b.den
        || (a.den == b.den && abs_int(a.num) < abs_int(b.num))
        || (a.den == b.den && abs_int(a.num) == abs_int(b.num) && a.num >= 0 && b.num < 0)
}

// ---------------------------------------------------------------------------
// Representation map. These are opaque: the contracts state how each public
// operation relates the mathematical values, without exposing limbs.
// ---------------------------------------------------------------------------

pub uninterp spec fn val_nat(n: Natural) -> nat;
pub uninterp spec fn val_int(i: Integer) -> int;
pub uninterp spec fn val_rat(q: Rational) -> RatSpec;

/// Mathematical values of the platform-wide limb types (`Limb` is u64 or u32;
/// `SignedLimb` is i64 or i32, selected by the `32_bit_limbs` feature).
pub uninterp spec fn val_limb(x: Limb) -> nat;
pub uninterp spec fn val_signed_limb(x: SignedLimb) -> int;

/// Every `Rational` is canonical: reduced, positive denominator, zero is 0/1.
pub proof fn rational_val_canonical(q: Rational)
    ensures rat_well_formed(val_rat(q))
{
    assume(rat_well_formed(val_rat(q)));
}

/// Relation to the primitive integer domain used by conversions/parsing.
pub open spec fn int_of_signed(x: int, min: int, max: int) -> bool {
    min <= x && x <= max
}

// ---------------------------------------------------------------------------
// Abstract models for algorithms whose syntax is documented in the crate
// docs/CONTRACTS.md. They are uninterpreted on purpose: these are trusted
// proof-by-trust interface contracts, not proofs about the algorithms.
// ---------------------------------------------------------------------------

/// Mathematical value of a string parsed in a base, `None` if invalid.
/// Grammar (Malachite 0.15.0 `Natural::from_string_base`): base in 2..=62;
/// optional single leading `+` (a second sign is invalid), nonempty digit
/// string over `0-9`, `a-z`, `A-Z`; for bases <= 36 letter case is ignored
/// (`A-Z`/`a-z` denote 10..=35); for bases 37..=62 `A-Z` are 10..=35 and `a-z`
/// are 36..=61; every digit must be smaller than the base; leading zeros
/// allowed; no other characters.
pub uninterp spec fn parse_nat_base(base: u8, s: &str) -> Option<nat>;

/// Mathematical value of a scientific-notation string as used by
/// `Rational::from_sci_string` (0.15.0): default base 10 (options allow base
/// 2..=36), optional sign, digits with optional point, optional `e`/`E`
/// exponent (exponent itself is base 10). `None` if the syntax is invalid.
pub uninterp spec fn parse_sci_rat(s: &str) -> Option<RatSpec>;

/// Correct IEEE-754 binary64 rounding of a rational under `rm`.
pub uninterp spec fn is_f64_rounding_of(x: RatSpec, f: f64, rm: RoundingMode) -> bool;

/// The ordering of an `f64` against a rational (after rounding).
pub uninterp spec fn f64_ordering_of(f: f64, x: RatSpec) -> Ordering;

/// Exact mathematical value of a finite `f64` (a dyadic rational).
pub uninterp spec fn f64_exact_rational(f: f64) -> RatSpec;

/// Whether a primitive float is finite (not NaN/infinity).
pub uninterp spec fn f64_is_finite(f: f64) -> bool;

/// Prime-factorization model for `u64::factor` (0.15.0 yields `(u64, u8)`):
/// sequence of (prime, exponent) pairs in increasing prime order for input
/// `n >= 1`; `0` is rejected (panics).
pub uninterp spec fn prime_factors_u64(n: u64) -> Seq<(u64, u8)>;

/// Sequence of primes below (or up to) a bound for `u64::primes_less_than*`.
pub uninterp spec fn primes_below_u64(bound: u64, inclusive: bool) -> Seq<u64>;

} // verus!
