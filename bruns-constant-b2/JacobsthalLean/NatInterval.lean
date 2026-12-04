

/-
# Unsigned Fixed-Point Interval Arithmetic (`S = 10^18`)

Pure Lean 4 Core (`Init` only; zero external dependencies, zero floats).
Every `NIV` value `⟨lo, hi⟩` represents the non-negative real interval
`[lo / S, hi / S]` at scale `S = 10^18`, using arbitrary-precision natural numbers.

Checked operations return `Option NIV`. Mathematical soundness of the basic
operations and checked square root is proved in `JacobsthalFormal.IntervalSoundness`.
Logarithm, exponential, and real-power enclosure soundness remain unproved.
Runtime guards check:
- `lo <= hi`,
- subtraction never underflows `Nat` (`b.hi <= a.lo`),
- division never divides by zero (`b.lo > 0`),
- `sqrt` witnesses satisfy `sLo^2 <= lo * S` and `hi * S <= sHi^2`,
- Taylor (`expPos`) and `artanh` (`lnGe1`) stay inside their numerically checked
  convergence domains with explicit outward-rounded remainder pads.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace JacobsthalLean

/-- Fixed-point scale `S = 10^18`. -/
def ivScale : Nat := 1000000000000000000

/-- Closed non-negative interval `[lo / ivScale, hi / ivScale]`. -/
structure NIV where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq, Inhabited

namespace NIV

def mkChecked (lo hi : Nat) : Option NIV :=
  if lo <= hi then some ⟨lo, hi⟩ else none

def ofNat (n : Nat) : NIV :=
  ⟨ivScale * n, ivScale * n⟩

def frac (num den : Nat) : Option NIV :=
  if den == 0 then none
  else mkChecked ((ivScale * num) / den) ((ivScale * num + den - 1) / den)

def add (a b : NIV) : NIV :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def subChecked (a b : NIV) : Option NIV :=
  if b.hi <= a.lo then
    mkChecked (a.lo - b.hi) (a.hi - b.lo)
  else
    none

def mul (a b : NIV) : NIV :=
  ⟨(a.lo * b.lo) / ivScale, (ivScale + a.hi * b.hi - 1) / ivScale⟩

def divChecked (a b : NIV) : Option NIV :=
  if b.lo == 0 then none
  else mkChecked ((ivScale * a.lo) / b.hi) ((ivScale * a.hi + b.lo - 1) / b.lo)

def artanhLoop (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) : Option NIV :=
  match fuel with
  | 0 => some ser
  | fuel' + 1 =>
    let nextPwr := mul pwr w2
    match divChecked nextPwr (ofNat (2 * k + 1)) with
    | none => none
    | some term => artanhLoop w2 (k + 1) fuel' nextPwr (add ser term)

/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem frac_eq_original (num den : Nat) :
    frac num den = (
  if den == 0 then none
  else mkChecked ((num * ivScale) / den) ((num * ivScale + den - 1) / den)
    ) := by
  simp only [frac, Nat.mul_comm, Nat.add_comm]

/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem mul_eq_original (a b : NIV) :
    mul a b = (
  ⟨(a.lo * b.lo) / ivScale, (a.hi * b.hi + ivScale - 1) / ivScale⟩
    ) := by
  simp only [mul, Nat.mul_comm, Nat.add_comm]

/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem divChecked_eq_original (a b : NIV) :
    divChecked a b = (
  if b.lo == 0 then none
  else mkChecked ((a.lo * ivScale) / b.hi) ((a.hi * ivScale + b.lo - 1) / b.lo)
    ) := by
  simp only [divChecked, Nat.mul_comm, Nat.add_comm]

end NIV

end JacobsthalLean
