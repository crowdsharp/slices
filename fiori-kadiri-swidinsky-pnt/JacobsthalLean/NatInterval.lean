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

/-- The Lean 4.19 multiplication-order workaround preserves the original evaluator. -/
theorem ofNat_eq_original (n : Nat) :
    ofNat n = (⟨n * ivScale, n * ivScale⟩ : NIV) :=
  congrArg (fun t => (⟨t, t⟩ : NIV)) (Nat.mul_comm ivScale n)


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

def minIv (a b : NIV) : NIV :=
  ⟨if a.lo <= b.lo then a.lo else b.lo,
   if a.hi <= b.hi then a.hi else b.hi⟩

private def bitLengthAux (n fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if n == 0 then acc
    else bitLengthAux (n / 2) fuel' (acc + 1)

private def newtonSqrtAux (n x steps : Nat) : Nat :=
  match steps with
  | 0 => x
  | steps' + 1 =>
    if x == 0 then 0
    else
      let nx := (x + n / x) / 2
      if x <= nx then x else newtonSqrtAux n nx steps'

/-- Candidate integer floor square root using a 512-bit candidate-size budget.
    Correctness of accepted outputs is enforced by `sqrtChecked` witnesses. -/
def isqrtFloorCand (n : Nat) : Nat :=
  if n == 0 then 0
  else
    let bits := bitLengthAux n 512 0
    let x0 := Nat.shiftLeft 1 ((bits + 1) / 2)
    newtonSqrtAux n x0 (bits + 1)

/-- Outward-rounded square root with explicit runtime witness verification:
    `sLo * sLo <= a.lo * S` and `a.hi * S <= sHi * sHi`. -/
def sqrtChecked (a : NIV) : Option NIV :=
  let targetLo := ivScale * a.lo
  let targetHi := ivScale * a.hi
  let sLo := isqrtFloorCand targetLo
  let sHi0 := isqrtFloorCand targetHi
  let sHi := if sHi0 * sHi0 < targetHi then sHi0 + 1 else sHi0
  if (sLo * sLo <= targetLo) && (targetHi <= sHi * sHi) && (sLo <= sHi) then
    some ⟨sLo, sHi⟩
  else
    none

def expTaylorLoop (u : NIV) (k fuel : Nat) (term tot : NIV) : Option NIV :=
  match fuel with
  | 0 => some tot
  | fuel' + 1 =>
    match divChecked (mul term u) (ofNat k) with
    | none => none
    | some nextTerm => expTaylorLoop u (k + 1) fuel' nextTerm (add tot nextTerm)

def squareN (v : NIV) (steps : Nat) : NIV :=
  match steps with
  | 0 => v
  | steps' + 1 => squareN (mul v v) steps'

/-- Outward-rounded `exp(x)` for `x = xScaled / ivScale >= 0` (`x / 2048 < 0.05`).
    For `0 <= u < 1/20`, the 16-term Taylor tail `sum_{k>=17} u^k / k!` is
    non-negative and `< (1/20)^17 / 17! * (20/19) < 3e-37 << 10^-18`, so
    `[tot.lo, tot.hi + 2]` strictly encloses `exp(u)` prior to 11 squarings. -/
def expPosScalar (xScaled : Nat) : Option NIV :=
  let uLo := xScaled / 2048
  let uHi := (xScaled + 2047) / 2048
  if !(uHi < ivScale / 20) then none
  else
    let u : NIV := ⟨uLo, uHi⟩
    match expTaylorLoop u 1 16 (ofNat 1) (ofNat 1) with
    | none => none
    | some tot =>
      let padded : NIV := ⟨tot.lo, tot.hi + 2⟩
      some (squareN padded 11)

def expPos (a : NIV) : Option NIV :=
  match expPosScalar a.lo, expPosScalar a.hi with
  | some eLo, some eHi => mkChecked eLo.lo eHi.hi
  | _, _ => none

def expNeg (a : NIV) : Option NIV :=
  match expPos a with
  | none => none
  | some ep => divChecked (ofNat 1) ep

def sqrtIterN (cur : NIV) (steps : Nat) : Option NIV :=
  match steps with
  | 0 => some cur
  | steps' + 1 =>
    match sqrtChecked cur with
    | none => none
    | some nxt => sqrtIterN nxt steps'

-- Keep the interval operations abstract while proving the recursion equations.
private def artanhLoopWith (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV) (w2 : NIV) :
    Nat → Nat → NIV → NIV → Option NIV
  | 0, _, _, ser => some ser
  | fuel + 1, k, pwr, ser =>
    let nextPwr := mul pwr w2
    (divide nextPwr (natIv (2 * k + 1))).bind fun term =>
      artanhLoopWith mul divide natIv add w2 fuel (k + 1) nextPwr (add ser term)

def artanhLoop (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) : Option NIV :=
  artanhLoopWith mul divChecked ofNat add w2 fuel k pwr ser

private theorem artanhLoopWith_succ (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV) (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) :
    artanhLoopWith mul divide natIv add w2 (fuel + 1) k pwr ser =
      (divide (mul pwr w2) (natIv (2 * k + 1))).bind (fun term =>
        artanhLoopWith mul divide natIv add w2 fuel (k + 1) (mul pwr w2) (add ser term)) := rfl

theorem artanhLoop_zero (w2 pwr ser : NIV) (k : Nat) : artanhLoop w2 k 0 pwr ser = some ser := rfl

theorem artanhLoop_succ (w2 pwr ser : NIV) (k fuel : Nat) :
    artanhLoop w2 k (fuel + 1) pwr ser =
      (divChecked (mul pwr w2) (ofNat (2 * k + 1))).bind (fun term =>
        artanhLoop w2 (k + 1) fuel (mul pwr w2) (add ser term)) :=
  artanhLoopWith_succ mul divChecked ofNat add w2 k fuel pwr ser

def lnGe1Scalar (yScaled : Nat) : Option NIV :=
  if yScaled < ivScale then none
  else if yScaled == ivScale then some ⟨0, 0⟩
  else
    match sqrtIterN ⟨yScaled, yScaled⟩ 11 with
    | none => none
    | some cur =>
      match subChecked cur (ofNat 1) with
      | none => none
      | some num =>
        match divChecked num (add cur (ofNat 1)) with
        | none => none
        | some w =>
          if !(w.hi < ivScale / 50) then none
          else
            let w2 := mul w w
            match artanhLoop w2 1 9 w w with
            | none => none
            | some ser =>
              let twoSer : NIV := ⟨2 * ser.lo, 2 * ser.hi + 2⟩
              some (mul (ofNat 2048) twoSer)

def lnGe1 (a : NIV) : Option NIV :=
  if a.lo < ivScale then none
  else
    match lnGe1Scalar a.lo, lnGe1Scalar a.hi with
    | some lLo, some lHi => mkChecked lLo.lo lHi.hi
    | _, _ => none

def powGe1 (base exp : NIV) : Option NIV :=
  match lnGe1 base with
  | none => none
  | some lb => expPos (mul exp lb)

/-- Self-test: `1 in ln(exp(1))` with enclosure width `< 10^-12`. -/
def checkIntervalSelfTest : Bool :=
  match expPos (ofNat 1) with
  | none => false
  | some e1 =>
    match lnGe1 e1 with
    | none => false
    | some lne1 =>
      (lne1.lo <= ivScale) && (ivScale <= lne1.hi) &&
      (lne1.hi - lne1.lo < 1000000)

/-- Regression coverage for the largest V2.6 schedule cutoff. This is a finite
    arithmetic check, not a proof of logarithm/exponential enclosure soundness. -/
def checkV26Range : Bool :=
  match lnGe1 (ofNat (10^20)), frac 41 20 with
  | some lg, some e =>
    match powGe1 (ofNat (10^20)) e with
    | some power => (46 * ivScale ≤ lg.lo) && (lg.hi ≤ 47 * ivScale) &&
      (10^40 * ivScale ≤ power.lo) && (power.hi ≤ 10^42 * ivScale)
    | none => false
  | _, _ => false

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


/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem sqrtChecked_eq_original (a : NIV) :
    sqrtChecked a = (
  let targetLo := a.lo * ivScale
  let targetHi := a.hi * ivScale
  let sLo := isqrtFloorCand targetLo
  let sHi0 := isqrtFloorCand targetHi
  let sHi := if sHi0 * sHi0 < targetHi then sHi0 + 1 else sHi0
  if (sLo * sLo <= targetLo) && (targetHi <= sHi * sHi) && (sLo <= sHi) then
    some ⟨sLo, sHi⟩
  else
    none
    ) := by
  simp only [sqrtChecked, Nat.mul_comm, Nat.add_comm]

end NIV

theorem interval_self_test_passed : NIV.checkIntervalSelfTest = true := by decide +kernel

theorem interval_v26_range_test_passed : NIV.checkV26Range = true := by decide +kernel

end JacobsthalLean
