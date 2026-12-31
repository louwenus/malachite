// Trusted Verus specifications for the Malachite public API relied on by
// Formalith.  These are *assumed* specifications (proof-by-trust): nothing in
// this file is proven.  See CONTRACTS.md for scope, semantic notes, and the
// feasibility assessment for replacing assumptions with proofs.
//
// The file is deliberately outside the Cargo workspace and is not built by
// cargo.  It is intended to be included in a Verus crate (with `malachite` and
// `vstd` as dependencies) under a trusted module:
//
//     #[verus::trusted] mod model;
//     #[verus::trusted] mod contracts;
//
// Values are related to the mathematical model in model.rs by val_nat,
// val_int, and val_rat.  All by-value/by-reference/assign variants of an
// operation share the same mathematical postcondition; representative impls
// are declared explicitly and the variant table is in CONTRACTS.md.

use vstd::prelude::*;
use malachite::{Integer, Natural, Rational};
use malachite::base::rounding_modes::RoundingMode;
use malachite::integer::exhaustive::integer_increasing_inclusive_range;
use malachite::platform::{Limb, SignedLimb};
use malachite::rational::rational::number_theory::traits::SimplestRationalInInterval;
use core::cmp::Ordering;

use crate::model::*;

// External Malachite types used by the specifications.  They are opaque bodies;
// their mathematical values are related through `model.rs` (val_nat / val_int / val_rat).
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExNatural(Natural);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInteger(Integer);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRational(Rational);

#[verifier::external_type_specification]
pub struct ExRoundingMode(RoundingMode);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExNaturalFromIntegerError(
    malachite::integer::conversion::natural_from_integer::NaturalFromIntegerError,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExNaturalFromRationalError(
    malachite::rational::rational::conversion::natural_from_rational::NaturalFromRationalError,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIntegerFromRationalError(
    malachite::rational::rational::conversion::integer_from_rational::IntegerFromRationalError,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRationalFromPrimitiveFloatError(
    malachite::rational::rational::conversion::from_primitive_float::RationalFromPrimitiveFloatError,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUnsignedFromNaturalError(
    malachite::natural::conversion::primitive_int_from_natural::UnsignedFromNaturalError,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUnsignedFromIntegerError(
    malachite::integer::conversion::primitive_int_from_integer::UnsignedFromIntegerError,
);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUnsignedFromRationalError(
    malachite::rational::rational::conversion::primitive_int_from_rational::UnsignedFromRationalError,
);


#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIntegerIncreasingRange(malachite::integer::exhaustive::IntegerIncreasingRange);

verus! {

// ===========================================================================
// Basic constants and type contracts
// ===========================================================================
//
// Natural:     val_nat(Natural::ZERO) == 0, ONE == 1, TWO == 2
// Integer:     val_int(Integer::ZERO) == 0, ONE == 1, TWO == 2,
//              NEGATIVE_ONE == -1
// Rational:    val_rat(Rational::ZERO) == rat_of_int(0),
//              val_rat(Rational::ONE) == rat_of_int(1),
//              val_rat(Rational::TWO) == rat_of_int(2),
//              val_rat(Rational::NEGATIVE_ONE) == rat_of_int(-1)
//
// For every Rational q, rat_well_formed(val_rat(q)) holds (rational_val_canonical
// in model.rs).  Clone preserves the value; Default produces zero; Hash/Eq are
// consistent with value equality; Display prints the canonical decimal integer
// or the reduced fraction "a/b" with "-" on the numerator and no leading zeros
// (a denominator of 1 is omitted).  Ord/PartialOrd order by the mathematical
// value; PartialEq/PartialOrd with primitive integers use the canonical
// embedding of the primitive into the corresponding mathematical value.

// ===========================================================================
// Natural
// ===========================================================================

// Constants, constructors, and conversions
pub assume_specification [<Natural as malachite::base::num::conversion::traits::FromStringBase>::from_string_base]
    (base: u8, s: &str) -> (res: Option<Natural>)
    requires 2 <= base <= 62,
    ensures match res {
        Some(n) => parse_nat_base(base, s) == Some(val_nat(n)),
        None => parse_nat_base(base, s) == Option::<nat>::None,
    };

pub assume_specification [<Natural as core::convert::From<u64>>::from](x: u64) -> (res: Natural)
    ensures val_nat(res) == x as nat;

pub assume_specification [<Natural as core::convert::From<u32>>::from](x: u32) -> (res: Natural)
    ensures val_nat(res) == x as nat;

pub assume_specification [<Natural as core::convert::From<usize>>::from](x: usize) -> (res: Natural)
    ensures val_nat(res) == x as nat;

pub assume_specification [<Natural as core::convert::From<u8>>::from](x: u8) -> (res: Natural)
    ensures val_nat(res) == x as nat;

pub assume_specification [Natural::const_from](x: Limb) -> (res: Natural)
    ensures val_nat(res) == val_limb(x);

// Contract family: From<u8/u16/u32/u64/u128/usize> and From<&Natural> are exact
// embeddings; From<&Natural> clones the value.  There is no total From<Integer>
// for Natural: only TryFrom (below).

pub assume_specification [<Natural as core::convert::TryFrom<Integer>>::try_from](x: Integer)
    -> (res: Result<Natural, <Natural as core::convert::TryFrom<Integer>>::Error>)
    ensures match res {
        Ok(n) => val_int(x) >= 0 && val_nat(n) == val_int(x) as nat,
        Err(_) => val_int(x) < 0,
    };

pub assume_specification [<Natural as core::convert::TryFrom<&Integer>>::try_from](x: &Integer)
    -> (res: Result<Natural, <Natural as core::convert::TryFrom<&Integer>>::Error>)
    ensures match res {
        Ok(n) => val_int(*x) >= 0 && val_nat(n) == val_int(*x) as nat,
        Err(_) => val_int(*x) < 0,
    };

pub assume_specification [<Natural as core::convert::TryFrom<Rational>>::try_from](x: Rational)
    -> (res: Result<Natural, <Natural as core::convert::TryFrom<Rational>>::Error>)
    ensures match res {
        Ok(n) => val_rat(x).num >= 0 && val_rat(x).den == 1
            && val_nat(n) == val_rat(x).num as nat,
        Err(_) => !(val_rat(x).num >= 0 && val_rat(x).den == 1),
    };

pub assume_specification<'a> [<Natural as core::convert::TryFrom<&'a Rational>>::try_from](x: &Rational)
    -> (res: Result<Natural, <Natural as core::convert::TryFrom<&'a Rational>>::Error>)
    ensures match res {
        Ok(n) => val_rat(*x).num >= 0 && val_rat(*x).den == 1
            && val_nat(n) == val_rat(*x).num as nat,
        Err(_) => !(val_rat(*x).num >= 0 && val_rat(*x).den == 1),
    };

// Arithmetic operators (value/reference/assign forms share postconditions)
pub assume_specification [<Natural as core::ops::Add<Natural>>::add](a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(res) == val_nat(a) + val_nat(b);

pub assume_specification [<Natural as core::ops::Sub<Natural>>::sub](a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(a) >= val_nat(b) ==> val_nat(res) == val_nat(a) - val_nat(b);

pub assume_specification [<Natural as core::ops::Mul<Natural>>::mul](a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(res) == val_nat(a) * val_nat(b);

pub assume_specification [<Natural as core::ops::Div<Natural>>::div](a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(b) != 0 ==> val_nat(res) == floor_div_pos(val_nat(a) as int, val_nat(b)) as nat;

pub assume_specification [<Natural as core::ops::Rem<Natural>>::rem](a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(b) != 0 ==> val_nat(res) == mod_floor(val_nat(a) as int, val_nat(b)) as nat;

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::Pow<u64>>::pow]
    (a: Natural, e: u64) -> (res: Natural)
    ensures val_nat(res) == nat_pow(val_nat(a), e as nat);

pub assume_specification [<Natural as core::ops::Shl<u64>>::shl](a: Natural, bits: u64) -> (res: Natural)
    ensures val_nat(res) == val_nat(a) * nat_pow(2, bits as nat);

pub assume_specification [<Natural as core::ops::Shr<u64>>::shr](a: Natural, bits: u64) -> (res: Natural)
    ensures val_nat(res) == val_nat(a) / nat_pow(2, bits as nat);

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::PowerOf2<u64>>::power_of_2]
    (e: u64) -> (res: Natural)
    ensures val_nat(res) == nat_pow(2, e as nat);

pub assume_specification [<Natural as malachite::base::num::number_theory::traits::Gcd<Natural>>::gcd]
    (a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(res) == gcd_nat(val_nat(a), val_nat(b));

pub assume_specification [<Natural as malachite::base::num::number_theory::traits::Lcm<Natural>>::lcm]
    (a: Natural, b: Natural) -> (res: Natural)
    ensures val_nat(res) == lcm_nat(val_nat(a), val_nat(b));

// DivMod: floor quotient and nonnegative remainder
pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::DivMod<Natural>>::div_mod]
    (a: Natural, b: Natural) -> (res: (Natural, Natural))
    requires val_nat(b) != 0,
    ensures val_nat(res.0) == floor_div_pos(val_nat(a) as int, val_nat(b)) as nat
        && val_nat(res.1) == mod_floor(val_nat(a) as int, val_nat(b)) as nat;

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::DivRound<Natural>>::div_round]
    (a: Natural, b: Natural, rm: RoundingMode) -> (res: (Natural, Ordering))
    requires val_nat(b) != 0,
            rm == RoundingMode::Exact ==> divisible_int(val_nat(a) as int, val_nat(b) as int),
    ensures val_nat(res.0) == round_rat_to_int(
            rat_div(rat_of_nat(val_nat(a)), rat_of_nat(val_nat(b))), rm) as nat
        && res.1 == cmp_int_div(val_nat(res.0) as int, val_nat(a) as int, val_nat(b) as int);

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::DivExact<Natural>>::div_exact]
    (a: Natural, b: Natural) -> (res: Natural)
    requires val_nat(b) != 0 && divisible_int(val_nat(a) as int, val_nat(b) as int),
    ensures val_nat(res) == val_nat(a) / val_nat(b);

pub assume_specification [<Natural as malachite::base::num::modular::traits::DivisibleBy<Natural>>::divisible_by]
    (a: Natural, b: Natural) -> (res: bool)
    ensures res == divisible_int(val_nat(a) as int, val_nat(b) as int);

pub assume_specification [<Natural as malachite::base::num::modular::traits::ModPow<Natural, Natural>>::mod_pow]
    (a: Natural, e: Natural, m: Natural) -> (res: Natural)
    requires val_nat(a) < val_nat(m),
    ensures val_nat(res) == nat_pow(val_nat(a), val_nat(e)) % val_nat(m);

pub assume_specification [<Natural as malachite::base::num::modular::traits::ModInverse>::mod_inverse]
    (a: Natural, m: Natural) -> (res: Option<Natural>)
    requires 0 < val_nat(a) && val_nat(a) < val_nat(m),
    ensures match res {
        Some(y) => val_nat(y) < val_nat(m)
            && (val_nat(a) * val_nat(y)) % val_nat(m) == 1,
        None => gcd_nat(val_nat(a), val_nat(m)) != 1,
    };

// Roots, logarithms, and bit-level helpers
pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::CheckedSqrt>::checked_sqrt]
    (a: Natural) -> (res: Option<Natural>)
    ensures match res {
        Some(r) => is_square_nat(val_nat(a)) && val_nat(r) * val_nat(r) == val_nat(a),
        None => !is_square_nat(val_nat(a)),
    };

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::FloorSqrt>::floor_sqrt]
    (a: Natural) -> (res: Natural)
    ensures is_floor_root_nat(val_nat(a), 2, val_nat(res));

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::CheckedRoot<u64>>::checked_root]
    (a: Natural, exp: u64) -> (res: Option<Natural>)
    requires exp >= 1,
    ensures match res {
        Some(r) => is_root_nat(val_nat(a), exp as nat, val_nat(r)),
        None => !exists|r: nat| #[trigger] is_root_nat(val_nat(a), exp as nat, r),
    };

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::FloorRoot<u64>>::floor_root]
    (a: Natural, exp: u64) -> (res: Natural)
    requires exp >= 1,
    ensures is_floor_root_nat(val_nat(a), exp as nat, val_nat(res));

pub assume_specification [<&Natural as malachite::base::num::exponential::traits::FloorLogBase2>::floor_log_base_2]
    (a: &Natural) -> (res: u64)
    requires val_nat(*a) > 0,
    ensures is_floor_log2_nat(val_nat(*a), res as nat);

pub assume_specification [<&Natural as malachite::base::num::exponential::traits::CeilingLogBase2>::ceiling_log_base_2]
    (a: &Natural) -> (res: u64)
    requires val_nat(*a) > 0,
    ensures is_ceil_log2_nat(val_nat(*a), res as nat);

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::IsPowerOf2>::is_power_of_2]
    (a: &Natural) -> (res: bool)
    ensures res == is_power_of_2_nat(val_nat(*a));

pub assume_specification [Natural::trailing_zeros](a: &Natural) -> (res: Option<u64>)
    ensures match res {
        Some(k) => is_trailing_zeros_nat(val_nat(*a), k as nat),
        None => val_nat(*a) == 0,
    };

// Number-theoretic combinators
pub assume_specification [<Natural as malachite::base::num::number_theory::traits::Factorial>::factorial]
    (n: u64) -> (res: Natural)
    ensures val_nat(res) == factorial_nat(n as nat);

pub assume_specification [<Natural as malachite::base::num::number_theory::traits::DoubleFactorial>::double_factorial]
    (n: u64) -> (res: Natural)
    ensures val_nat(res) == double_factorial_nat(n as nat);

pub assume_specification [<Natural as malachite::base::num::number_theory::traits::BinomialCoefficient<Natural>>::binomial_coefficient]
    (n: Natural, k: Natural) -> (res: Natural)
    ensures val_nat(res) == binom_nat(val_nat(n), val_nat(k));

// Bit/sign/abs helpers
pub assume_specification [<&Natural as malachite::base::num::logic::traits::SignificantBits>::significant_bits]
    (a: &Natural) -> (res: u64)
    ensures res == significant_bits_nat(val_nat(*a));

pub assume_specification [<Natural as malachite::base::num::arithmetic::traits::Sign>::sign]
    (a: &Natural) -> (res: Ordering)
    ensures res == (if val_nat(*a) == 0 { Ordering::Equal } else { Ordering::Greater });

pub assume_specification [<&Natural as malachite::base::num::arithmetic::traits::Parity>::even]
    (a: &Natural) -> (res: bool)
    ensures res == (exists|k: nat| val_nat(*a) == #[trigger] (2 * k));

pub assume_specification [<&Natural as malachite::base::num::arithmetic::traits::Parity>::odd]
    (a: &Natural) -> (res: bool)
    ensures res == (val_nat(*a) % 2 == 1);

pub assume_specification [<Natural as core::fmt::Display>::fmt](a: &Natural, f: &mut core::fmt::Formatter<'_>)
    -> (res: core::fmt::Result);

// ===========================================================================
// Integer
// ===========================================================================

// Constructors and conversions
pub assume_specification [Integer::from_sign_and_abs](sign: bool, abs: Natural) -> (res: Integer)
    ensures val_int(res) == (if sign { val_nat(abs) as int } else { -(val_nat(abs) as int) });

pub assume_specification [Integer::from_sign_and_abs_ref](sign: bool, abs: &Natural) -> (res: Integer)
    ensures val_int(res) == (if sign { val_nat(*abs) as int } else { -(val_nat(*abs) as int) });

pub assume_specification [Integer::const_from_unsigned](x: Limb) -> (res: Integer)
    ensures val_int(res) == val_limb(x) as int;

pub assume_specification [Integer::const_from_signed](x: SignedLimb) -> (res: Integer)
    ensures val_int(res) == val_signed_limb(x);

pub assume_specification [<Integer as core::convert::From<Natural>>::from](n: Natural) -> (res: Integer)
    ensures val_int(res) == val_nat(n) as int;

pub assume_specification [<Integer as core::convert::From<&Natural>>::from](n: &Natural) -> (res: Integer)
    ensures val_int(res) == val_nat(*n) as int;

pub assume_specification [<Integer as core::convert::From<u64>>::from](n: u64) -> (res: Integer)
    ensures val_int(res) == n as int;

pub assume_specification [<Integer as core::convert::From<i64>>::from](n: i64) -> (res: Integer)
    ensures val_int(res) == n as int;

pub assume_specification [<Integer as core::convert::From<i32>>::from](n: i32) -> (res: Integer)
    ensures val_int(res) == n as int;

pub assume_specification [<Integer as core::convert::From<usize>>::from](n: usize) -> (res: Integer)
    ensures val_int(res) == n as int;

pub assume_specification [<Integer as core::convert::From<i8>>::from](n: i8) -> (res: Integer)
    ensures val_int(res) == n as int;

pub assume_specification [<Integer as core::convert::From<bool>>::from](b: bool) -> (res: Integer)
    ensures val_int(res) == (if b { 1int } else { 0int });

pub assume_specification [<&Integer as malachite::base::num::logic::traits::SignificantBits>::significant_bits]
    (a: &Integer) -> (res: u64)
    ensures res == significant_bits_nat(abs_int(val_int(*a)) as nat);

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::Sign>::sign]
    (a: &Integer) -> (res: Ordering)
    ensures res == cmp_int(val_int(*a), 0);

pub assume_specification [<&Integer as malachite::base::num::arithmetic::traits::Parity>::even]
    (a: &Integer) -> (res: bool)
    ensures res == (exists|k: int| val_int(*a) == #[trigger] (2 * k));

pub assume_specification [<&Integer as malachite::base::num::arithmetic::traits::Parity>::odd]
    (a: &Integer) -> (res: bool)
    ensures res == (val_int(*a) % 2 != 0);

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::Abs>::abs]
    (a: Integer) -> (res: Integer)
    ensures val_int(res) == abs_int(val_int(a));

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::UnsignedAbs>::unsigned_abs]
    (a: Integer) -> (res: Natural)
    ensures val_nat(res) == abs_int(val_int(a)) as nat;

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::IsPowerOf2>::is_power_of_2]
    (a: &Integer) -> (res: bool)
    ensures res == (val_int(*a) > 0 && is_power_of_2_nat(val_int(*a) as nat));

pub assume_specification [<Integer as core::fmt::Display>::fmt](a: &Integer, f: &mut core::fmt::Formatter<'_>)
    -> (res: core::fmt::Result);

// Arithmetic operators
pub assume_specification [<Integer as core::ops::Add<Integer>>::add](a: Integer, b: Integer) -> (res: Integer)
    ensures val_int(res) == val_int(a) + val_int(b);

pub assume_specification [<Integer as core::ops::Sub<Integer>>::sub](a: Integer, b: Integer) -> (res: Integer)
    ensures val_int(res) == val_int(a) - val_int(b);

pub assume_specification [<Integer as core::ops::Mul<Integer>>::mul](a: Integer, b: Integer) -> (res: Integer)
    ensures val_int(res) == val_int(a) * val_int(b);

pub assume_specification [<Integer as core::ops::Neg>::neg](a: Integer) -> (res: Integer)
    ensures val_int(res) == -val_int(a);

pub assume_specification [<Integer as core::ops::Div<Integer>>::div](a: Integer, b: Integer) -> (res: Integer)
    ensures val_int(b) != 0 ==> val_int(res) == trunc_div_int(val_int(a), val_int(b));

pub assume_specification [<Integer as core::ops::Rem<Integer>>::rem](a: Integer, b: Integer) -> (res: Integer)
    ensures val_int(b) != 0 ==> val_int(res) == rem_trunc_int(val_int(a), val_int(b));

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::Pow<u64>>::pow]
    (a: Integer, e: u64) -> (res: Integer)
    ensures val_int(res) == int_pow(val_int(a), e as nat);

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::PowerOf2<u64>>::power_of_2]
    (e: u64) -> (res: Integer)
    ensures val_int(res) == nat_pow(2, e as nat) as int;

// Division and modular arithmetic
pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::DivMod<Integer>>::div_mod]
    (a: Integer, b: Integer) -> (res: (Integer, Integer))
    requires val_int(b) != 0,
    ensures val_int(res.0) == floor_div_int(val_int(a), val_int(b))
        && val_int(res.1) == mod_floor_int(val_int(a), val_int(b));

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::DivRound<Integer>>::div_round]
    (a: Integer, b: Integer, rm: RoundingMode) -> (res: (Integer, Ordering))
    requires val_int(b) != 0,
            rm == RoundingMode::Exact ==> divisible_int(val_int(a), val_int(b)),
    ensures val_int(res.0) == round_rat_to_int(
            rat_div(rat_of_int(val_int(a)), rat_of_int(val_int(b))), rm)
        && res.1 == cmp_int_div(val_int(res.0), val_int(a), val_int(b));

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::DivExact<Integer>>::div_exact]
    (a: Integer, b: Integer) -> (res: Integer)
    requires val_int(b) != 0 && divisible_int(val_int(a), val_int(b)),
    ensures val_int(res) == val_int(a) / val_int(b);

pub assume_specification [<Integer as malachite::base::num::modular::traits::DivisibleBy<Integer>>::divisible_by]
    (a: Integer, b: Integer) -> (res: bool)
    ensures res == divisible_int(val_int(a), val_int(b));

pub assume_specification [<Integer as malachite::base::num::modular::traits::Mod<Integer>>::mod_op]
    (a: Integer, b: Integer) -> (res: Integer)
    requires val_int(b) != 0,
    ensures val_int(res) == mod_floor_int(val_int(a), val_int(b));

pub assume_specification [<Integer as malachite::base::num::number_theory::traits::Gcd<Integer>>::gcd]
    (a: Integer, b: Integer) -> (res: Natural)
    ensures val_nat(res) == gcd_int(val_int(a), val_int(b));

pub assume_specification<'a, 'b> [<&'b Integer as malachite::base::num::number_theory::traits::ExtendedGcd<&'a Integer>>::extended_gcd]
    (a: &'b Integer, b: &Integer) -> (res: (Natural, Integer, Integer))
    ensures val_nat(res.0) == gcd_int(val_int(*a), val_int(*b))
        && val_int(*a) * val_int(res.1) + val_int(*b) * val_int(res.2) == val_nat(res.0) as int
        && val_nat(res.0) >= 0;

// Roots (sqrt requires nonnegative; nth roots allow negative radicands when exp is odd)
pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::CheckedSqrt>::checked_sqrt]
    (a: Integer) -> (res: Option<Integer>)
    requires val_int(a) >= 0,
    ensures match res {
        Some(r) => val_int(r) >= 0 && is_square_nat(val_int(a) as nat)
            && val_int(r) * val_int(r) == val_int(a),
        None => !is_square_nat(val_int(a) as nat),
    };

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::FloorSqrt>::floor_sqrt]
    (a: Integer) -> (res: Integer)
    requires val_int(a) >= 0,
    ensures is_floor_root_int(val_int(a), 2, val_int(res));

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::CheckedRoot<u64>>::checked_root]
    (a: Integer, exp: u64) -> (res: Option<Integer>)
    requires exp >= 1 && (exp % 2 == 1 || val_int(a) >= 0),
    ensures match res {
        Some(r) => is_root_int(val_int(a), exp as nat, val_int(r)),
        None => !exists|r: int| #[trigger] is_root_int(val_int(a), exp as nat, r),
    };

pub assume_specification [<Integer as malachite::base::num::arithmetic::traits::FloorRoot<u64>>::floor_root]
    (a: Integer, exp: u64) -> (res: Integer)
    requires exp >= 1 && (exp % 2 == 1 || val_int(a) >= 0),
    ensures is_floor_root_int(val_int(a), exp as nat, val_int(res));

// ===========================================================================
// Rational
// ===========================================================================

// Constructors and exact conversions
pub assume_specification [Rational::from_naturals](numerator: Natural, denominator: Natural) -> (res: Rational)
    requires val_nat(denominator) != 0,
    ensures val_rat(res) == rat_normalize(val_nat(numerator) as int, val_nat(denominator) as int);

pub assume_specification [Rational::const_from_unsigned](x: Limb) -> (res: Rational)
    ensures val_rat(res) == rat_of_nat(val_limb(x));

pub assume_specification [Rational::const_from_signed](x: SignedLimb) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(val_signed_limb(x));

// pub assume_specification [Rational::from_unsigneds::<u64>](numerator: u64, denominator: u64) -> (res: Rational)
//     requires denominator != 0,
//     ensures val_rat(res) == rat_normalize(numerator as int, denominator as int);

// pub assume_specification [Rational::from_signeds::<i64>](numerator: i64, denominator: i64) -> (res: Rational)
//     requires denominator != 0,
//     ensures val_rat(res) == rat_normalize(numerator as int, denominator as int);

pub assume_specification [Rational::from_sign_and_naturals](sign: bool, numerator: Natural, denominator: Natural)
    -> (res: Rational)
    requires val_nat(denominator) != 0,
    ensures val_rat(res) == rat_normalize(
        (if sign || val_nat(numerator) == 0 { 1 } else { -1 }) * (val_nat(numerator) as int),
        val_nat(denominator) as int);

pub assume_specification [<Rational as core::convert::From<Natural>>::from](n: Natural) -> (res: Rational)
    ensures val_rat(res) == rat_of_nat(val_nat(n));

pub assume_specification<'a> [<Rational as core::convert::From<&'a Natural>>::from](n: &Natural) -> (res: Rational)
    ensures val_rat(res) == rat_of_nat(val_nat(*n));

pub assume_specification [<Rational as core::convert::From<Integer>>::from](n: Integer) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(val_int(n));

pub assume_specification<'a> [<Rational as core::convert::From<&'a Integer>>::from](n: &Integer) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(val_int(*n));

pub assume_specification [<Rational as core::convert::From<u64>>::from](n: u64) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(n as int);

pub assume_specification [<Rational as core::convert::From<i64>>::from](n: i64) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(n as int);

pub assume_specification [<Rational as core::convert::From<i32>>::from](n: i32) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(n as int);

pub assume_specification [<Rational as core::convert::From<usize>>::from](n: usize) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(n as int);

pub assume_specification [<Rational as core::convert::From<i8>>::from](n: i8) -> (res: Rational)
    ensures val_rat(res) == rat_of_int(n as int);

// Accessors: numerator_ref is the nonnegative magnitude (sign is separate),
// denominator_ref is the positive reduced denominator.
pub assume_specification [Rational::numerator_ref](q: &Rational) -> (res: &Natural)
    ensures val_nat(*res) == abs_int(val_rat(*q).num) as nat;

pub assume_specification [Rational::denominator_ref](q: &Rational) -> (res: &Natural)
    ensures val_nat(*res) == val_rat(*q).den as nat;

pub assume_specification [Rational::numerator_and_denominator_ref](q: &Rational)
    -> (res: (&Natural, &Natural))
    ensures val_nat(*res.0) == abs_int(val_rat(*q).num) as nat
        && val_nat(*res.1) == val_rat(*q).den as nat;

pub assume_specification [Rational::to_denominator](q: &Rational) -> (res: Natural)
    ensures val_nat(res) == val_rat(*q).den as nat;

pub assume_specification [Rational::into_denominator](q: Rational) -> (res: Natural)
    ensures val_nat(res) == val_rat(q).den as nat;

pub assume_specification [Rational::to_numerator](q: &Rational) -> (res: Natural)
    ensures val_nat(res) == abs_int(val_rat(*q).num) as nat;

pub assume_specification [Rational::into_numerator](q: Rational) -> (res: Natural)
    ensures val_nat(res) == abs_int(val_rat(q).num) as nat;

pub assume_specification [Rational::to_numerator_and_denominator](q: &Rational)
    -> (res: (Natural, Natural))
    ensures val_nat(res.0) == abs_int(val_rat(*q).num) as nat
        && val_nat(res.1) == val_rat(*q).den as nat;

pub assume_specification [Rational::into_numerator_and_denominator](q: Rational)
    -> (res: (Natural, Natural))
    ensures val_nat(res.0) == abs_int(val_rat(q).num) as nat
        && val_nat(res.1) == val_rat(q).den as nat;

pub assume_specification [<Rational as core::fmt::Display>::fmt](a: &Rational, f: &mut core::fmt::Formatter<'_>)
    -> (res: core::fmt::Result);

// Arithmetic: exact Q arithmetic, canonical result
pub assume_specification [<Rational as core::ops::Add<Rational>>::add](a: Rational, b: Rational) -> (res: Rational)
    ensures val_rat(res) == rat_add(val_rat(a), val_rat(b));

pub assume_specification [<Rational as core::ops::Sub<Rational>>::sub](a: Rational, b: Rational) -> (res: Rational)
    ensures val_rat(res) == rat_sub(val_rat(a), val_rat(b));

pub assume_specification [<Rational as core::ops::Mul<Rational>>::mul](a: Rational, b: Rational) -> (res: Rational)
    ensures val_rat(res) == rat_mul(val_rat(a), val_rat(b));

pub assume_specification [<Rational as core::ops::Div<Rational>>::div](a: Rational, b: Rational) -> (res: Rational)
    ensures val_rat(b).num != 0 ==> val_rat(res) == rat_div(val_rat(a), val_rat(b));

pub assume_specification [<Rational as core::ops::Neg>::neg](a: Rational) -> (res: Rational)
    ensures val_rat(res) == rat_neg(val_rat(a));

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Pow<u64>>::pow]
    (a: Rational, e: u64) -> (res: Rational)
    ensures val_rat(res) == rat_pow(val_rat(a), e as nat);

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Pow<i64>>::pow]
    (a: Rational, e: i64) -> (res: Rational)
    requires e >= 0 || val_rat(a).num != 0,
    ensures val_rat(res) == rat_pow_i64(val_rat(a), e as int);

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::PowerOf2<u64>>::power_of_2]
    (e: u64) -> (res: Rational)
    ensures val_rat(res) == two_pow_rat(e as int);

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::PowerOf2<i64>>::power_of_2]
    (e: i64) -> (res: Rational)
    ensures val_rat(res) == two_pow_rat(e as int);

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Abs>::abs]
    (a: Rational) -> (res: Rational)
    ensures val_rat(res) == rat_abs(val_rat(a));

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Reciprocal>::reciprocal]
    (a: Rational) -> (res: Rational)
    requires val_rat(a).num != 0,
    ensures val_rat(res) == rat_recip(val_rat(a));

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Sign>::sign]
    (a: &Rational) -> (res: Ordering)
    ensures res == cmp_int(val_rat(*a).num, 0);

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Floor>::floor]
    (a: Rational) -> (res: Integer)
    ensures val_int(res) == rat_floor(val_rat(a));

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::Ceiling>::ceiling]
    (a: Rational) -> (res: Integer)
    ensures val_int(res) == rat_ceil(val_rat(a));

// Rational has no DivRound impl (division in Q is exact).  Iterator Sum:
// `impl Sum for Rational` and `Sum<&Rational>` return the exact Q-sum of the
// items; the empty iterator has sum Rational::ZERO (see CONTRACTS.md).

// Rational GCD and extended GCD (added in 0.15: gcd(p/q, r/s) = gcd(p,r)/lcm(q,s), canonical;
// extended GCD returns integer Bézout cofactors and g >= 0).
pub assume_specification [<Rational as malachite::base::num::number_theory::traits::Gcd<Rational>>::gcd]
    (a: Rational, b: Rational) -> (res: Rational)
    ensures val_rat(res) == rat_normalize(
        gcd_int(val_rat(a).num, val_rat(b).num) as int,
        lcm_nat(val_rat(a).den as nat, val_rat(b).den as nat) as int);

pub assume_specification [<Rational as malachite::base::num::number_theory::traits::ExtendedGcd<Rational>>::extended_gcd]
    (a: Rational, b: Rational) -> (res: (Rational, Integer, Integer))
    ensures val_rat(res.0) == rat_normalize(
            gcd_int(val_rat(a).num, val_rat(b).num) as int,
            lcm_nat(val_rat(a).den as nat, val_rat(b).den as nat) as int)
        && rat_add(
            rat_mul(val_rat(a), rat_of_int(val_int(res.1))),
            rat_mul(val_rat(b), rat_of_int(val_int(res.2))),
        ) == val_rat(res.0);

// Number theory / powers of two / logarithms / significant bits
pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::IsPowerOf2>::is_power_of_2]
    (a: &Rational) -> (res: bool)
    ensures res == is_power_of_2_rat(val_rat(*a));

pub assume_specification [<&Rational as malachite::base::num::exponential::traits::FloorLogBase2>::floor_log_base_2]
    (a: &Rational) -> (res: i64)
    requires val_rat(*a).num > 0,
    ensures is_floor_log2_rat(val_rat(*a), res as int);

pub assume_specification [<&Rational as malachite::base::num::exponential::traits::CeilingLogBase2>::ceiling_log_base_2]
    (a: &Rational) -> (res: i64)
    requires val_rat(*a).num > 0,
    ensures is_ceil_log2_rat(val_rat(*a), res as int);

pub assume_specification [<&Rational as malachite::base::num::logic::traits::SignificantBits>::significant_bits]
    (a: &Rational) -> (res: u64)
    ensures res == significant_bits_nat(abs_int(val_rat(*a).num) as nat)
        + significant_bits_nat(val_rat(*a).den as nat);

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::CheckedSqrt>::checked_sqrt]
    (a: Rational) -> (res: Option<Rational>)
    requires val_rat(a).num >= 0,
    ensures match res {
        Some(r) => val_rat(r).num >= 0 && rat_mul(val_rat(r), val_rat(r)) == val_rat(a),
        None => !exists|r: RatSpec| r.num >= 0 && #[trigger] rat_mul(r, r) == val_rat(a),
    };

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::CheckedRoot<u64>>::checked_root]
    (a: Rational, exp: u64) -> (res: Option<Rational>)
    requires exp >= 1 && (exp % 2 == 0 ==> val_rat(a).num >= 0),
    ensures match res {
        Some(r) => rat_pow(val_rat(r), exp as nat) == val_rat(a),
        None => !exists|r: RatSpec| #[trigger] rat_pow(r, exp as nat) == val_rat(a),
    };

pub assume_specification [<Rational as malachite::base::num::arithmetic::traits::CheckedRoot<i64>>::checked_root]
    (a: Rational, exp: i64) -> (res: Option<Rational>)
    requires exp != 0
        && (exp < 0 ==> val_rat(a).num != 0)
        && (abs_i64_int(exp) % 2 == 0 ==> val_rat(a).num >= 0),
    ensures match res {
        Some(r) => if exp > 0 {
                rat_pow(val_rat(r), exp as nat) == val_rat(a)
            } else {
                rat_pow(val_rat(r), abs_i64_int(exp) as nat) == rat_recip(val_rat(a))
            },
        None => !exists|r: RatSpec| if exp > 0 {
                #[trigger] rat_pow(r, exp as nat) == val_rat(a)
            } else {
                #[trigger] rat_pow(r, abs_i64_int(exp) as nat) == rat_recip(val_rat(a))
            },
    };

// Simplest rational in an interval.  The closed variant is defined on x <= y
// and the open variant on x < y; the result is the unique simplest rational
// in the interval under rat_simpler (smallest denominator, then smallest
// absolute numerator, then positive before negative).
pub assume_specification [<Rational as SimplestRationalInInterval>::simplest_rational_in_open_interval]
    (x: &Rational, y: &Rational) -> (res: Rational)
    requires rat_lt(val_rat(*x), val_rat(*y)),
    ensures rat_lt(val_rat(*x), val_rat(res)) && rat_lt(val_rat(res), val_rat(*y))
        && forall|z: RatSpec| rat_lt(val_rat(*x), z) && rat_lt(z, val_rat(*y))
            ==> !rat_simpler(z, val_rat(res));

pub assume_specification [<Rational as SimplestRationalInInterval>::simplest_rational_in_closed_interval]
    (x: &Rational, y: &Rational) -> (res: Rational)
    requires rat_le(val_rat(*x), val_rat(*y)),
    ensures rat_le(val_rat(*x), val_rat(res)) && rat_le(val_rat(res), val_rat(*y))
        && forall|z: RatSpec| rat_le(val_rat(*x), z) && rat_le(z, val_rat(*y))
            ==> !rat_simpler(z, val_rat(res));

// Rounding conversions and parsing
// pub assume_specification [<Rational as malachite::base::num::conversion::traits::FromSciString>::from_sci_string]
//     (s: &str) -> (res: Option<Rational>)
//     ensures match res {
//         Some(q) => parse_sci_rat(s) == Some(val_rat(q)),
//         None => parse_sci_rat(s) == Option::<RatSpec>::None,
//     };

pub assume_specification<'a> [<Integer as malachite::base::num::conversion::traits::RoundingFrom<&'a Rational>>::rounding_from]
    (x: &Rational, rm: RoundingMode) -> (res: (Integer, Ordering))
    requires rm == RoundingMode::Exact ==> val_rat(*x).den == 1,
    ensures val_int(res.0) == round_rat_to_int(val_rat(*x), rm)
        && res.1 == rat_cmp(rat_of_int(val_int(res.0)), val_rat(*x));

pub assume_specification<'a> [<f64 as malachite::base::num::conversion::traits::RoundingFrom<&'a Rational>>::rounding_from]
    (x: &Rational, rm: RoundingMode) -> (res: (f64, Ordering))
    requires rm == RoundingMode::Exact ==> exists|f: f64|
        f64_is_finite(f) && is_f64_rounding_of(val_rat(*x), f, rm),
    ensures is_f64_rounding_of(val_rat(*x), res.0, rm)
        && res.1 == f64_ordering_of(res.0, val_rat(*x));

pub assume_specification [<Rational as core::convert::TryFrom<f64>>::try_from](x: f64)
    -> (res: Result<Rational, <Rational as core::convert::TryFrom<f64>>::Error>)
    ensures match res {
        Ok(q) => f64_is_finite(x) && val_rat(q) == f64_exact_rational(x),
        Err(_) => !f64_is_finite(x),
    };

pub assume_specification [<Integer as core::convert::TryFrom<Rational>>::try_from](x: Rational)
    -> (res: Result<Integer, <Integer as core::convert::TryFrom<Rational>>::Error>)
    ensures match res {
        Ok(i) => val_rat(x).den == 1 && val_int(i) == val_rat(x).num,
        Err(_) => val_rat(x).den != 1,
    };

pub assume_specification<'a> [<Integer as core::convert::TryFrom<&'a Rational>>::try_from](x: &Rational)
    -> (res: Result<Integer, <Integer as core::convert::TryFrom<&'a Rational>>::Error>)
    ensures match res {
        Ok(i) => val_rat(*x).den == 1 && val_int(i) == val_rat(*x).num,
        Err(_) => val_rat(*x).den != 1,
    };

// Primitive integer conversions (TryFrom/ExactFrom).  Family contract:
// For every primitive integer type T with mathematical range [T::MIN, T::MAX],
// T::try_from(&Natural/&Integer/&Rational) (and by value) returns Ok(v) iff the
// source is an integer in range, with v equal to that integer; otherwise Err.
// T::exact_from(...) requires the value to be in range and panics otherwise;
// in range it returns the same v.  Example representative:
pub assume_specification<'a> [<u64 as core::convert::TryFrom<&'a Natural>>::try_from](x: &Natural)
    -> (res: Result<u64, <u64 as core::convert::TryFrom<&'a Natural>>::Error>)
    ensures match res {
        Ok(v) => val_nat(*x) <= u64::MAX as nat && v == val_nat(*x) as u64,
        Err(_) => val_nat(*x) > u64::MAX as nat,
    };

pub assume_specification<'a> [<u64 as core::convert::TryFrom<&'a Integer>>::try_from](x: &Integer)
    -> (res: Result<u64, <u64 as core::convert::TryFrom<&'a Integer>>::Error>)
    ensures match res {
        Ok(v) => 0 <= val_int(*x) && val_int(*x) <= u64::MAX as int && v == val_int(*x) as u64,
        Err(_) => !(0 <= val_int(*x) && val_int(*x) <= u64::MAX as int),
    };

// pub assume_specification [<u64 as malachite::base::num::conversion::traits::ExactFrom<&Integer>>::exact_from]
//     (x: &Integer) -> (res: u64)
//     requires 0 <= val_int(*x) && val_int(*x) <= u64::MAX as int,
//     ensures res == val_int(*x) as u64;

pub assume_specification<'a> [<u64 as core::convert::TryFrom<&'a Rational>>::try_from](x: &Rational)
    -> (res: Result<u64, malachite::rational::rational::conversion::primitive_int_from_rational::UnsignedFromRationalError>)
    ensures match res {
        Ok(v) => val_rat(*x).den == 1 && 0 <= val_rat(*x).num
            && val_rat(*x).num <= u64::MAX as int && v == val_rat(*x).num as u64,
        Err(_) => !(val_rat(*x).den == 1 && 0 <= val_rat(*x).num
            && val_rat(*x).num <= u64::MAX as int),
    };

// ===========================================================================
// Ordering and equality (value forms; all reference forms identical)
// ===========================================================================
pub assume_specification [<Natural as core::cmp::Ord>::cmp](a: &Natural, b: &Natural) -> (res: Ordering)
    ensures res == cmp_int(val_nat(*a) as int, val_nat(*b) as int);

pub assume_specification [<Integer as core::cmp::Ord>::cmp](a: &Integer, b: &Integer) -> (res: Ordering)
    ensures res == cmp_int(val_int(*a), val_int(*b));

pub assume_specification [<Rational as core::cmp::Ord>::cmp](a: &Rational, b: &Rational) -> (res: Ordering)
    ensures res == rat_cmp(val_rat(*a), val_rat(*b));

pub assume_specification [<Rational as core::cmp::PartialEq<Rational>>::eq](a: &Rational, b: &Rational) -> (res: bool)
    ensures res == (rat_cmp(val_rat(*a), val_rat(*b)) == Ordering::Equal);

pub assume_specification [<Integer as core::cmp::PartialEq<Integer>>::eq](a: &Integer, b: &Integer) -> (res: bool)
    ensures res == (val_int(*a) == val_int(*b));

pub assume_specification [<Natural as core::cmp::PartialEq<Natural>>::eq](a: &Natural, b: &Natural) -> (res: bool)
    ensures res == (val_nat(*a) == val_nat(*b));

// Family: PartialEq/PartialOrd<PrimitiveInt> for Natural/Integer/Rational
// (and the reverse direction) embed the primitive integer into Z/Q and compare
// mathematical values.  Representative:
pub assume_specification [<Rational as core::cmp::PartialEq<u32>>::eq](a: &Rational, b: &u32) -> (res: bool)
    ensures res == (rat_cmp(val_rat(*a), rat_of_int(*b as int)) == Ordering::Equal);

pub assume_specification [<Rational as core::cmp::PartialOrd<i32>>::partial_cmp](a: &Rational, b: &i32)
    -> (res: Option<Ordering>)
    ensures res == Some(rat_cmp(val_rat(*a), rat_of_int(*b as int)));

pub assume_specification [<Rational as core::cmp::PartialOrd<Natural>>::partial_cmp](a: &Rational, b: &Natural)
    -> (res: Option<Ordering>)
    ensures res == Some(rat_cmp(val_rat(*a), rat_of_nat(val_nat(*b))));

// ===========================================================================
// Primitive helper iterators and factorization relied on by Formalith
// ===========================================================================
// u64::primes_less_than(&n) / u64::primes_less_than_or_equal_to(&n):
//   yields the primes in strictly increasing order, below / at most n.
//   (primes_less_than(0), primes_less_than(1), primes_less_than(2) are empty.)
// u64::factor():
//   requires self != 0 (panics for 0);
//   yields the prime factorization in ascending prime order, each p prime,
//   each exponent e >= 1, product p^e == self; self == 1 yields no pairs.
// Malachite also provides Natural::factor / Natural::primes_* (not used by
// Formalith; Formalith uses the u64 implementations on values converted with
// u64::try_from).
// Iterator-level contracts (result is an iterator whose iteration order and
// elements are specified; the trusted interface records the mathematical
// sequence rather than an iterator object):
// - <u64 as Factor>::factor(&n), requires n != 0: yields prime_factors_u64(*n)
//   in ascending prime order; result iterates (p, e) with p prime, e >= 1,
//   product p^e == n; n == 1 yields the empty iterator.
// - <u64 as Primes>::primes_less_than(&n): yields primes_below_u64(*n, false)
//   in strictly increasing order.
// - <u64 as Primes>::primes_less_than_or_equal_to(&n): yields
//   primes_below_u64(*n, true) in strictly increasing order.
// - integer_increasing_inclusive_range(start, end): yields start, start+1, ...,
//   end in increasing order (Formalith uses start <= end; see the crate docs
//   for the boundary behavior if start > end).

// NOTE: Verus cannot currently match this target's return type: the `Factor::FACTORS`
// associated type resolves to `Factors<u64, FactorsU64::{constant#0}>`, where the
// const parameter comes from the private `MAX_FACTORS_IN_U64` alias, and Verus rejects
// both the projection and a literal `15` as the exact signature.  The intended contract
// remains: requires *n != 0; result yields `prime_factors_u64(*n)` (see CONTRACTS.md).
//// pub assume_specification [<u64 as malachite::base::num::factorization::traits::Factor>::factor](n: &u64)
//     -> (res: _)
//     requires *n != 0;
// NOTE: Verus cannot refer to the iterator return type `PrimesLessThanIterator` here
// without a mismatched generic external type specification; intended contract in CONTRACTS.md.
// pub assume_specification [<u64 as malachite::base::num::factorization::traits::Primes>::primes_less_than]
//     (n: &u64) -> (res: malachite::base::num::factorization::primes::PrimesLessThanIterator<u64>);
// NOTE: Verus cannot refer to the iterator return type `PrimesLessThanIterator` here
// without a mismatched generic external type specification; intended contract in CONTRACTS.md.
// pub assume_specification [<u64 as malachite::base::num::factorization::traits::Primes>::primes_less_than_or_equal_to]
//     (n: &u64) -> (res: malachite::base::num::factorization::primes::PrimesLessThanIterator<u64>);
pub assume_specification [integer_increasing_inclusive_range](a: Integer, b: Integer)
    -> (res: malachite::integer::exhaustive::IntegerIncreasingRange);

} // verus!
