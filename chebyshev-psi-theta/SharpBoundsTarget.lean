import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

/- The prime-power certificate and tail decomposition are adapted from the CrowdSharp v4.36.0 chebyshev-psi-theta slice at f15e625. -/

section
/-! Natural prime-power separation and its real-endpoint form, extracted from
EulerCellRH. The real functions use Mathlib's von Mangoldt function and prime predicate. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

namespace PrimePowerSeparation

/-- Standalone prime sum, connected definitionally to `primeThetaNat` by the bridge module. -/
def theta (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)

/-- Standalone prime-power sum, with the same endpoints as `primePsiNat`. -/
def psi (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n+1), ArithmeticFunction.vonMangoldt d

/-- The finite set of prime bases and positive exponents below an integer endpoint. -/
def powers (n : ℕ) : Finset (Σ _p : ℕ, ℕ) :=
  ((Finset.range (n+1)).filter Nat.Prime).sigma fun p => Finset.range (Nat.log p n)

/-- Exact reindexing by the unique prime base and exponent; no prime powers are discarded. -/
theorem psi_eq_prime_logs (n : ℕ) :
    psi n = ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n : ℝ)*Real.log (p:ℝ) := by
  classical
  have he : (∑ a ∈ powers n, ArithmeticFunction.vonMangoldt (a.1^(a.2+1))) =
      ∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d := by
    apply Finset.sum_bij (fun a _ => a.1^(a.2+1))
    · intro a ha
      obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hpn,hp⟩ := Finset.mem_filter.mp hp
      have hk' : a.2+1 ≤ Nat.log a.1 n := by have := Finset.mem_range.mp hk; omega
      have hle := Nat.pow_le_of_le_log (by have := Finset.mem_range.mp hpn; have := hp.two_le; omega : n≠0) hk'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp.isPrimePow.pow (by omega)⟩
    · intro a ha b hb hab
      have hpa := (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).1).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      obtain ⟨hp,hk⟩ := hpa.pow_inj hpb hab
      cases a
      cases b
      simp_all
    · intro d hd
      obtain ⟨hdn,hd⟩ := Finset.mem_filter.mp hd
      obtain ⟨p,k,hp,hk,hpow⟩ := (isPrimePow_nat_iff d).mp hd
      have hdn' : d≤n := by have := Finset.mem_range.mp hdn; omega
      have hkle : k≤Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (hpow ▸ hdn')
      have hpn : p≤n := by
        calc
          p=p^1 := by simp
          _≤p^k := Nat.pow_le_pow_right hp.one_lt.le hk
          _≤n := hpow ▸ hdn'
      refine ⟨⟨p,k-1⟩,?_,?_⟩
      · apply Finset.mem_sigma.mpr
        dsimp only
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,
          Finset.mem_range.mpr (by omega)⟩
      · simpa [Nat.sub_add_cancel hk] using hpow
    · intro a ha
      rfl
  have hfilter : (∑ d ∈ (Finset.range (n+1)).filter IsPrimePow, ArithmeticFunction.vonMangoldt d)=psi n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    intro h
    exact hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [hfilter] at he
  rw [← he]
  unfold powers
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime hp']

/-- Higher powers have bases at most the integer square root. -/
theorem psi_sub_theta (n : ℕ) :
    psi n-theta n = ∑ p ∈ (Finset.range (Nat.sqrt n+1)).filter Nat.Prime,
      ((Nat.log p n-1 : ℕ):ℝ)*Real.log (p:ℝ) := by
  classical
  rw [psi_eq_prime_logs,theta,← Finset.sum_sub_distrib]
  have hpoint : ∀ p ∈ (Finset.range (n+1)).filter Nat.Prime,
      (Nat.log p n:ℝ)*Real.log (p:ℝ)-Real.log (p:ℝ)=
        ((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) := by
    intro p hp
    have hpn : p≤n := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
    have hp' := (Finset.mem_filter.mp hp).2
    have hk : 1≤Nat.log p n := Nat.le_log_of_pow_le hp'.one_lt (by simpa using hpn)
    rw [Nat.cast_sub hk,Nat.cast_one]
    ring
  simp_rw [Finset.sum_congr rfl hpoint]
  symm
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp,hprime⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; have := Nat.sqrt_le_self n; omega),hprime⟩
  · intro p hp hsmall
    have hp' := (Finset.mem_filter.mp hp).2
    have hnot : ¬p≤Nat.sqrt n := by
      intro h
      exact hsmall (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp'⟩)
    have hnp : n<p^2 := by simpa only [Nat.le_sqrt',not_le] using hnot
    have hlog : Nat.log p n<2 := Nat.log_lt_of_lt_pow
      (by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; have := hp'.two_le; omega) hnp
    have hz : Nat.log p n-1=0 := by omega
    simp [hz]

/-- Every prime base contributes at most one full logarithmic endpoint. -/
theorem prime_log_multiplicity_le {n p : ℕ} (hn : 1≤n) (hp : p.Prime) :
    (Nat.log p n:ℝ)*Real.log (p:ℝ) ≤ Real.log (n:ℝ) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpow := Nat.pow_log_le_self p (by omega : n≠0)
  have h := Real.log_le_log (by positivity : (0:ℝ)<(p:ℝ)^(Nat.log p n))
    (show (p:ℝ)^(Nat.log p n)≤(n:ℝ) by exact_mod_cast hpow)
  simpa only [Real.log_pow] using h

end PrimePowerSeparation

def mangoldtSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n

def primeThetaSummatory (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)

theorem mangoldtSummatory_eq_primePowerPsi (x : ℝ) :
    mangoldtSummatory x = PrimePowerSeparation.psi ⌊x⌋₊ := rfl

theorem primeThetaSummatory_eq_primePowerTheta (x : ℝ) :
    primeThetaSummatory x = PrimePowerSeparation.theta ⌊x⌋₊ := rfl

theorem mangoldt_primeTheta_gap_nonneg (x : ℝ) :
    0 ≤ mangoldtSummatory x-primeThetaSummatory x := by
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  apply Finset.sum_nonneg
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))

/-- No higher prime power occurs strictly below 4. -/
theorem mangoldt_primeTheta_gap_zero_below_four {x : ℝ} (hx : x < 4) :
    mangoldtSummatory x-primeThetaSummatory x = 0 := by
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpr,hp⟩ := Finset.mem_filter.mp hp
  have hp2 := hp.two_le
  have hps : p ≤ Nat.sqrt ⌊x⌋₊ := by have h := Finset.mem_range.mp hpr; omega
  have hsq := Nat.sqrt_le' ⌊x⌋₊
  have hfloor : ⌊x⌋₊ < 4 := (Nat.floor_lt' (by norm_num)).mpr hx
  nlinarith

/-- Chebyshev's theta function at a natural endpoint. -/
def primeThetaNat (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)

theorem primeThetaNat_eq_log_primorial (n : ℕ) :
    primeThetaNat n=Real.log (_root_.primorial n:ℝ) := by
  unfold primeThetaNat _root_.primorial
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- An unconditional linear Chebyshev estimate, derived from the proved
_root_.primorial inequality and valid at every natural endpoint. -/
theorem primeThetaNat_le (n : ℕ) : primeThetaNat n ≤ (n:ℝ)*Real.log 4 := by
  rw [primeThetaNat_eq_log_primorial]
  have hp : (0:ℝ) < _root_.primorial n := by exact_mod_cast _root_.primorial_pos n
  have hb : (_root_.primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast _root_.primorial_le_four_pow n
  exact (Real.log_le_log hp hb).trans_eq (Real.log_pow 4 n)

end
end JacobsthalFormal
end

section
/-! Fixed-point logarithm certificates from EulerCellRH. The evaluator uses
integer intervals and the soundness proof encloses the Mathlib real logarithm. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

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

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

def logSmallRatio (a : NIV) : Option NIV := do
  if a.lo < ivScale ∨ 32 * ivScale < 25 * a.hi then none else do
  let num ← NIV.subChecked a (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add a (NIV.ofNat 1))
  let ser ← NIV.artanhLoop (NIV.mul w w) 1 9 w w
  pure ⟨2 * ser.lo, 2 * ser.hi + 1⟩


def sharpLogFiveFourths : NIV := ⟨223143551314209748, 223143551314209769⟩
def sharpLogThirtyTwoTwentyFifths : NIV := ⟨246860077931525790, 246860077931525811⟩
def sharpLogEightFifths : NIV := NIV.add sharpLogFiveFourths sharpLogThirtyTwoTwentyFifths
def sharpLogTwo : NIV := NIV.add sharpLogEightFifths sharpLogFiveFourths

def findLog2Shift (n : Nat) : Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e => if n ≤ 2 * (2 ^ e) then e else findLog2Shift n fuel (e + 1)

def sharpLogPosNat (n : ℕ) : Option NIV := do
  let e := findLog2Shift n 24 0
  let p2 := 2 ^ e
  if n < p2 ∨ 2 * p2 < n then none else
  if 4 * n ≤ 5 * p2 then do
    let r ← NIV.frac n p2
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) lr)
  else if 5 * n ≤ 8 * p2 then do
    let r ← NIV.frac (4 * n) (5 * p2)
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) sharpLogFiveFourths) lr)
  else do
    let r ← NIV.frac (5 * n) (8 * p2)
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) sharpLogEightFifths) lr)

set_option maxHeartbeats 3200000 in
theorem sharpLogFiveFourths_checked :
    (NIV.frac 5 4 >>= logSmallRatio) = some sharpLogFiveFourths := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem sharpLogThirtyTwoTwentyFifths_checked :
    (NIV.frac 32 25 >>= logSmallRatio) = some sharpLogThirtyTwoTwentyFifths := by decide +kernel

noncomputable section

/-- Mathematical meaning of the existing executable fixed-point intervals. -/
def Encloses (a : NIV) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * (ivScale : ℝ) ∧ x * (ivScale : ℝ) ≤ (a.hi : ℝ)

theorem scale_pos : (0 : ℝ) < ivScale := by norm_num [ivScale]

theorem Encloses.nonneg {a : NIV} {x : ℝ} (h : Encloses a x) : 0 ≤ x := by
  have hl : (0 : ℝ) ≤ a.lo := Nat.cast_nonneg _
  have hp := scale_pos
  dsimp [Encloses] at h
  nlinarith

theorem Encloses.ordered {a : NIV} {x : ℝ} (h : Encloses a x) : a.lo ≤ a.hi := by
  have hh := h.1.trans h.2
  exact_mod_cast hh

theorem mkChecked_values {lo hi : ℕ} {c : NIV} (h : NIV.mkChecked lo hi = some c) :
    c.lo = lo ∧ c.hi = hi := by
  unfold NIV.mkChecked at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · contradiction

theorem floor_ceil_scaled (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) * d ≤ n ∧
      (n : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · have hr := Nat.mod_lt (n + d - 1) hd
    have he : (n + d - 1) / d * d + (n + d - 1) % d = n + d - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (n + d - 1) d
    have hh : n ≤ (n + d - 1) / d * d := by omega
    exact_mod_cast hh

theorem encloses_ofNat (n : ℕ) : Encloses (NIV.ofNat n) n := by
  simp [Encloses, NIV.ofNat, mul_comm]

theorem encloses_add {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.add a b) (x + y) := by
  dsimp [Encloses, NIV.add] at *
  push_cast
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem encloses_mul {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.mul a b) (x * y) := by
  rw [NIV.mul_eq_original]
  have hp := scale_pos
  have hn : 0 < ivScale := by decide
  have hlo := (floor_ceil_scaled (a.lo * b.lo) ivScale hn).1
  have hhi := (floor_ceil_scaled (a.hi * b.hi) ivScale hn).2
  have hxylo := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b.lo)
    (mul_nonneg ha.nonneg hp.le)
  have hxyhi := mul_le_mul ha.2 hb.2 (mul_nonneg hb.nonneg hp.le) (Nat.cast_nonneg a.hi)
  push_cast at hlo hhi
  constructor
  · change (((a.lo * b.lo) / ivScale : ℕ) : ℝ) ≤ (x * y) * ivScale
    nlinarith
  · change (x * y) * ivScale ≤ (((a.hi * b.hi + ivScale - 1) / ivScale : ℕ) : ℝ)
    nlinarith

theorem encloses_sub {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.subChecked a b = some c) : Encloses c (x - y) := by
  unfold NIV.subChecked at hc
  split at hc
  next hguard =>
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hguard2 : b.lo ≤ a.hi := le_trans hb.ordered (le_trans hguard ha.ordered)
    constructor
    · rw [hlo, Nat.cast_sub hguard]
      nlinarith [ha.1, hb.2]
    · rw [hhi, Nat.cast_sub hguard2]
      nlinarith [ha.2, hb.1]
  next => contradiction

theorem encloses_div {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.divChecked a b = some c) : Encloses c (x / y) := by
  rw [NIV.divChecked_eq_original] at hc
  split at hc
  next => contradiction
  next hguard =>
    have hb0 : 0 < b.lo := Nat.pos_of_ne_zero (by simpa using hguard)
    have hbh : 0 < b.hi := lt_of_lt_of_le hb0 hb.ordered
    have hy : 0 < y := by
      have hlo : (0 : ℝ) < b.lo := by exact_mod_cast hb0
      have hp := scale_pos
      nlinarith [hb.1]
    obtain ⟨hcl, hch⟩ := mkChecked_values hc
    have hlo := (floor_ceil_scaled (a.lo * ivScale) b.hi hbh).1
    have hhi := (floor_ceil_scaled (a.hi * ivScale) b.lo hb0).2
    have hmullo := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg c.lo)
    have hmulhi := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg c.hi)
    push_cast at hlo hhi
    rw [← hcl] at hlo
    rw [← hch] at hhi
    have hp := scale_pos
    have hxl : (c.lo : ℝ) * y ≤ x * ivScale := by nlinarith [ha.1]
    have hxh : x * ivScale ≤ (c.hi : ℝ) * y := by nlinarith [ha.2]
    constructor
    · change (c.lo : ℝ) ≤ x / y * ivScale
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hy).mpr hxl
    · change x / y * ivScale ≤ (c.hi : ℝ)
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hy).mpr hxh

theorem encloses_frac {n d : ℕ} {c : NIV} (hc : NIV.frac n d = some c) :
    Encloses c ((n : ℝ) / d) := by
  rw [NIV.frac_eq_original] at hc
  split at hc
  next => contradiction
  next hd =>
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by simpa using hd)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hb := floor_ceil_scaled (n * ivScale) d hd0
    push_cast at hb
    constructor
    · change (c.lo : ℝ) ≤ (n : ℝ) / d * ivScale
      rw [hlo, div_mul_eq_mul_div]
      exact (le_div_iff₀ hdR).mpr hb.1
    · change (n : ℝ) / d * ivScale ≤ (c.hi : ℝ)
      rw [hhi, div_mul_eq_mul_div]
      exact (div_le_iff₀ hdR).mpr hb.2

def oddLogSum (w : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w^(2*i+1)/(2*i+1)

/-- Exact cancellation of the even powers in the two degree-20 log polynomials. -/
theorem log_polynomial_difference (w : ℝ) :
    (∑ i ∈ Finset.range 20, w^(i+1)/(i+1)) -
    (∑ i ∈ Finset.range 20, (-w)^(i+1)/(i+1)) = 2*oddLogSum w 10 := by
  norm_num [oddLogSum, Finset.sum_range_succ]
  ring

theorem log_from_ratio {y : ℝ} (hy : 1 ≤ y) :
    Real.log (1+(y-1)/(y+1))-Real.log (1-(y-1)/(y+1)) = Real.log y := by
  have hy0 : 0 < y := by linarith
  have hd : y+1 ≠ 0 := by linarith
  have hm : 1-(y-1)/(y+1) ≠ 0 := by
    rw [show 1-(y-1)/(y+1) = 2/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (by norm_num) hd
  have hp : 1+(y-1)/(y+1) ≠ 0 := by
    rw [show 1+(y-1)/(y+1) = (2*y)/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hy0.ne') hd
  rw [← Real.log_div hp hm]
  congr 1
  field_simp
  ring

theorem oddLogSum_succ (w : ℝ) (k : ℕ) :
    oddLogSum w (k+1) = oddLogSum w k + w^(2*k+1)/(2*k+1) :=
  Finset.sum_range_succ _ _

theorem encloses_artanhLoop {w2 pwr ser c : NIV} {w : ℝ} {k : ℕ}
    (hw2 : Encloses w2 (w*w)) (hp : Encloses pwr (w^(2*k+1)))
    (hs : Encloses ser (oddLogSum w (k+1))) (fuel : ℕ)
    (hc : NIV.artanhLoop w2 (k+1) fuel pwr ser = some c) :
    Encloses c (oddLogSum w (k+fuel+1)) := by
  induction fuel generalizing k pwr ser c with
  | zero =>
    have hsc : ser = c := Option.some.inj
      ((NIV.artanhLoop_zero w2 pwr ser (k+1)).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (NIV.artanhLoop_succ w2 pwr ser (k+1) fuel).symm.trans hc
    have hpnext : Encloses (NIV.mul pwr w2) (w^(2*(k+1)+1)) := by
      have he : w^(2*k+1)*(w*w) = w^(2*(k+1)+1) := by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        ring
      rw [← he]
      exact encloses_mul hp hw2
    cases ht : NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*(k+1)+1)) with
    | none => simp only [ht, Option.bind_none, reduceCtorEq] at hstep
    | some term =>
      have hterm := encloses_div hpnext (encloses_ofNat (2*(k+1)+1)) ht
      have hsum : Encloses (NIV.add ser term) (oddLogSum w (k+1+1)) := by
        rw [oddLogSum_succ]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using encloses_add hs hterm
      have hcnext : NIV.artanhLoop w2 (k+1+1) fuel (NIV.mul pwr w2) (NIV.add ser term) = some c := by
        simpa only [ht, Option.bind_some] using hstep
      have h := ih hpnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem oddLogSum_bounds_eighth {w : ℝ} (hw : 0 ≤ w) (hw8 : w ≤ 1/8) :
    2 * oddLogSum w 10 ≤ Real.log (1 + w) - Real.log (1 - w) ∧
      Real.log (1 + w) - Real.log (1 - w) ≤ 2 * oddLogSum w 10 + 1 / (ivScale : ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i + 1) / (i + 1) - (-w)^(i + 1) / (i + 1))
      (Real.log (1 + w) - Real.log (1 - w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i + 1) / (i + 1) - (-w)^(i + 1) / (i + 1) := by
    have hp : (-w)^(i + 1) ≤ w^(i + 1) := by
      calc
        (-w)^(i + 1) ≤ |(-w)^(i + 1)| := le_abs_self _
        _ = w^(i + 1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2 * w^21 / (1 - w) ≤ 1 / (ivScale : ℝ) := by
    calc
      2 * w^21 / (1 - w) ≤ 2 * (1/8 : ℝ)^21 / (1 - 1/8) := by gcongr
      _ ≤ 1 / (ivScale : ℝ) := by norm_num [ivScale]
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2 * (w^21 / (1 - w)) ≤ 1 / (ivScale : ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he, hp', hn', hr']

theorem encloses_logSmallRatio {a out : NIV} {y : ℝ} (ha : Encloses a y)
    (he : logSmallRatio a = some out) : Encloses out (Real.log y) := by
  unfold logSmallRatio at he
  split at he
  next => contradiction
  next h =>
    have hlo : ivScale ≤ a.lo := by omega
    have hhi : 25 * a.hi ≤ 32 * ivScale := by omega
    have hy : 1 ≤ y ∧ 25 * y ≤ 32 := by
      have hl : (ivScale : ℝ) ≤ a.lo := by exact_mod_cast hlo
      have hh : 25 * (a.hi : ℝ) ≤ 32 * (ivScale : ℝ) := by exact_mod_cast hhi
      have hS := scale_pos
      constructor <;> nlinarith [ha.1, ha.2]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨num, hn, w, hw, ser, hs, ho⟩ := he
    cases Option.some.inj ho
    have hn' := encloses_sub ha (show Encloses (NIV.ofNat 1) (1 : ℝ) by simpa using encloses_ofNat 1) hn
    have hd' := encloses_add ha (show Encloses (NIV.ofNat 1) (1 : ℝ) by simpa using encloses_ofNat 1)
    have hw' := encloses_div hn' hd' hw
    have hp : Encloses w (((y - 1) / (y + 1))^(2 * 0 + 1)) := by simpa using hw'
    have hz : Encloses w (oddLogSum ((y - 1) / (y + 1)) (0 + 1)) := by simpa [oddLogSum] using hw'
    have hser := encloses_artanhLoop (encloses_mul hw' hw') hp hz 9 hs
    have hw8 : (y - 1) / (y + 1) ≤ 1 / 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hb := oddLogSum_bounds_eighth hw'.nonneg hw8
    rw [log_from_ratio hy.1] at hb
    have hS := scale_pos
    have hpad : (1 / (ivScale : ℝ)) * (ivScale : ℝ) = 1 := by field_simp [hS.ne']
    dsimp [Encloses] at hser ⊢
    push_cast
    constructor <;> nlinarith [hser.1, hser.2, hb.1, hb.2, hpad]

theorem sharpLogFiveFourths_sound : Encloses sharpLogFiveFourths (Real.log (5 / 4 : ℝ)) := by
  have hc := sharpLogFiveFourths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogThirtyTwoTwentyFifths_sound :
    Encloses sharpLogThirtyTwoTwentyFifths (Real.log (32 / 25 : ℝ)) := by
  have hc := sharpLogThirtyTwoTwentyFifths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogEightFifths_sound : Encloses sharpLogEightFifths (Real.log (8 / 5 : ℝ)) := by
  have h := encloses_add sharpLogFiveFourths_sound sharpLogThirtyTwoTwentyFifths_sound
  have hl : Real.log (5 / 4 : ℝ) + Real.log (32 / 25 : ℝ) = Real.log (8 / 5 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [hl] at h

theorem sharpLogTwo_sound : Encloses sharpLogTwo (Real.log 2) := by
  have h := encloses_add sharpLogEightFifths_sound sharpLogFiveFourths_sound
  have hl : Real.log (8 / 5 : ℝ) + Real.log (5 / 4 : ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [hl] at h

theorem encloses_sharpLogPosNat {n : ℕ} {out : NIV}
    (he : sharpLogPosNat n = some out) : Encloses out (Real.log (n : ℝ)) := by
  unfold sharpLogPosNat at he
  dsimp only at he
  let e := findLog2Shift n 24 0
  let p2 := 2 ^ e
  change (if n < p2 ∨ 2 * p2 < n then none else _) = some out at he
  split at he
  next => contradiction
  next hbd =>
    have hp2_pos : 0 < p2 := Nat.pos_of_ne_zero (by positivity)
    have hn_lo : p2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp2_pos hn_lo)
    have hp2R_pos : (0 : ℝ) < p2 := by exact_mod_cast hp2_pos
    have hp2_cast : (p2 : ℝ) = (2 : ℝ) ^ e := by dsimp [p2]; push_cast; rfl
    have hbase : Encloses (NIV.mul (NIV.ofNat e) sharpLogTwo) ((e : ℝ) * Real.log 2) :=
      encloses_mul (encloses_ofNat e) sharpLogTwo_sound
    have hlog_p2 : Real.log (p2 : ℝ) = (e : ℝ) * Real.log 2 := by
      rw [hp2_cast, Real.log_pow]
    split at he
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨r, hr, lr, hlr, ho⟩ := he
      cases Option.some.inj ho
      have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
      have htot := encloses_add hbase hlr'
      have hid : (e : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (p2 : ℝ)) = Real.log (n : ℝ) := by
        rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (div_pos hn_pos hp2R_pos).ne',
          mul_div_cancel₀ _ hp2R_pos.ne']
      rwa [hid] at htot
    · split at he
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨r, hr, lr, hlr, ho⟩ := he
        cases Option.some.inj ho
        have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
        have htot := encloses_add (encloses_add hbase sharpLogFiveFourths_sound) hlr'
        push_cast at hlr' htot
        have hid : (e : ℝ) * Real.log 2 + Real.log (5 / 4 : ℝ) +
            Real.log (4 * (n : ℝ) / (5 * (p2 : ℝ))) = Real.log (n : ℝ) := by
          rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (by norm_num : (5 / 4 : ℝ) ≠ 0),
            ← Real.log_mul (mul_ne_zero hp2R_pos.ne' (by norm_num))
              (div_pos (by positivity) (by positivity)).ne']
          congr 1
          field_simp [hp2R_pos.ne'] <;> ring
        rw [hp2_cast] at hid
        rwa [hid] at htot
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨r, hr, lr, hlr, ho⟩ := he
        cases Option.some.inj ho
        have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
        have htot := encloses_add (encloses_add hbase sharpLogEightFifths_sound) hlr'
        push_cast at hlr' htot
        have hid : (e : ℝ) * Real.log 2 + Real.log (8 / 5 : ℝ) +
            Real.log (5 * (n : ℝ) / (8 * (p2 : ℝ))) = Real.log (n : ℝ) := by
          rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (by norm_num : (8 / 5 : ℝ) ≠ 0),
            ← Real.log_mul (mul_ne_zero hp2R_pos.ne' (by norm_num))
              (div_pos (by positivity) (by positivity)).ne']
          congr 1
          field_simp [hp2R_pos.ne'] <;> ring
        rw [hp2_cast] at hid
        rwa [hid] at htot

end
end JacobsthalFormal
end

section
/-! The finite interval proof and its certified prime-log table from EulerCellRH. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace JacobsthalFormal.V5Transfer.PrimeGap
open scoped BigOperators
noncomputable section

def LogRowsValid (rows : List (ℕ×ℕ)) : Prop :=
  rows.all (fun r=>decide (2≤r.1) && (sharpLogPosNat r.1).any (fun v=>decide (v.hi≤r.2)))=true

instance (rows : List (ℕ×ℕ)) : Decidable (LogRowsValid rows) := by
  unfold LogRowsValid
  infer_instance

theorem log_rows_sound {rows : List (ℕ×ℕ)} (h : LogRowsValid rows) :
    ∀ r∈rows,2≤r.1 ∧ Real.log (r.1:ℝ)*10^18≤(r.2:ℝ) := by
  intro r hr
  have hc := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  refine ⟨hc.1,?_⟩
  cases he : sharpLogPosNat r.1 with
  | none => simp [he] at hc
  | some v =>
    have hv : v.hi≤r.2 := by simpa [he] using hc.2
    have hvR : (v.hi:ℝ)≤(r.2:ℝ) := by exact_mod_cast hv
    have hh := (encloses_sharpLogPosNat he).2
    change Real.log (r.1:ℝ)*1000000000000000000≤(v.hi:ℝ) at hh
    norm_num only [show (10:ℝ)^18=1000000000000000000 by norm_num]
    exact hh.trans hvR

def upperAt (rows : List (ℕ×ℕ)) (b : ℕ) : ℕ :=
  (rows.map (fun r=>(Nat.log r.1 b-1)*r.2)).sum

theorem gap_upper_at {rows : List (ℕ×ℕ)}
    (hv : LogRowsValid rows) (hnodup : (rows.map Prod.fst).Nodup)
    (hcover : ∀ p:ℕ,p≤4096 → p.Prime → p∈rows.map Prod.fst)
    {n b : ℕ} (hn : n≤16777216) (hnb : n≤b) :
    (PrimePowerSeparation.psi n-PrimePowerSeparation.theta n)*10^18≤(upperAt rows b:ℝ) := by
  have hlog := log_rows_sound hv
  have hsqrt : Nat.sqrt n≤4096 := by
    have hh := Nat.sqrt_le' n
    nlinarith
  have hsubset : (Finset.range (Nat.sqrt n+1)).filter Nat.Prime ⊆ (rows.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hp
    have hr' := Finset.mem_range.mp hr
    exact List.mem_toFinset.mpr (hcover p (by omega) hp)
  have hsum : PrimePowerSeparation.psi n-PrimePowerSeparation.theta n ≤
      (rows.map (fun r=>((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))).sum := by
    rw [PrimePowerSeparation.psi_sub_theta]
    calc
      _ ≤ ∑ p ∈ (rows.map Prod.fst).toFinset,((Nat.log p n-1:ℕ):ℝ)*Real.log (p:ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro p hp _
        obtain ⟨r,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        have h2 := (hlog r hr).1
        subst p
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (show 1≤r.1 by omega)))
      _ = _ := by rw [List.sum_toFinset _ hnodup];simp only [List.map_map,Function.comp_def]
  have hterm (r : ℕ×ℕ) (hr : r∈rows) :
      (((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))*10^18≤(((Nat.log r.1 b-1)*r.2:ℕ):ℝ) := by
    have hc : ((Nat.log r.1 n-1:ℕ):ℝ)≤((Nat.log r.1 b-1:ℕ):ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right (Nat.log_mono_right hnb) 1
    have h1 := mul_le_mul_of_nonneg_left (hlog r hr).2 (Nat.cast_nonneg (Nat.log r.1 n-1))
    have h2 := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg r.2 : (0:ℝ)≤r.2)
    push_cast
    calc
      _ = ((Nat.log r.1 n-1:ℕ):ℝ)*(Real.log (r.1:ℝ)*10^18) := by ring
      _ ≤ ((Nat.log r.1 n-1:ℕ):ℝ)*(r.2:ℝ) := h1
      _ ≤ _ := h2
  have aux (qs : List (ℕ×ℕ)) (hq : ∀ r∈qs,
      (((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))*10^18≤(((Nat.log r.1 b-1)*r.2:ℕ):ℝ)) :
      (qs.map (fun r=>((Nat.log r.1 n-1:ℕ):ℝ)*Real.log (r.1:ℝ))).sum*10^18≤(upperAt qs b:ℝ) := by
    induction qs with
    | nil => simp [upperAt]
    | cons r qs ih =>
      have ht := hq r List.mem_cons_self
      have hs := ih (fun q hq'=>hq q (List.mem_cons_of_mem _ hq'))
      simpa only [upperAt,List.map_cons,List.sum_cons,add_mul,Nat.cast_add] using add_le_add ht hs
  exact (mul_le_mul_of_nonneg_right hsum (by norm_num)).trans (aux rows hterm)

end

def cellsEnd : ℕ → List (ℕ×ℕ) → ℕ
  | start, [] => start
  | _, (_,b)::cs => cellsEnd (b+1) cs

set_option maxHeartbeats 3200000

def logRows_0 : List (ℕ×ℕ) := [(2,693147180559945349), (3,1098612288668109757), (5,1609437912434100467), (7,1945910149055313425), (11,2397895272798370691), (13,2564949357461536898), (17,2833213344056216255), (19,2944438979166440629), (23,3135494215929149874), (29,3367295829986474227), (31,3433987204485146443), (37,3610917912644224652), (41,3713572066704308031), (43,3761200115693562649), (47,3850147601710058809), (53,3970291913552122076), (59,4077537443905719688), (61,4110873864173311484), (67,4204692619390966311), (71,4262679877041315673), (73,4290459441148391381), (79,4369447852467021743), (83,4418840607796598188), (89,4488636369732140106), (97,4574710978503383086), (101,4615120516841259712), (103,4634728988229636051), (107,4672828834461906453), (109,4691347882229143979), (113,4727387818712340845), (127,4844187086458591551), (131,4875197323201151838), (137,4919980925828125208), (139,4934473933130692050), (149,5003946305945459430), (151,5017279836814924618), (157,5056245805348308344), (163,5093750200806762641), (167,5117993812416755413), (173,5153291594497779255), (179,5187385805840755301), (181,5198497031265826051), (191,5252273428046630177), (193,5262690188904885855), (197,5283203728737988811), (199,5293304824724492699), (211,5351858133476066816), (223,5407171771460119080), (227,5424950017481402992), (229,5433722003554239964), (233,5451038453565700884), (239,5476463551931510982), (241,5484796933490655312), (251,5525452939131784200), (257,5549076084895220135), (263,5572154032177764881), (269,5594711379601839435), (271,5602118820879701231), (277,5624017506187338831), (281,5638354669333746095), (283,5645446897643237955), (293,5680172609017067635), (307,5726847747587197485), (311,5739792912179234465), (313,5746203190540153543), (317,5758901773877280943), (331,5802118375377063246), (337,5820082930352362068), (347,5849324779946859538), (349,5855071922202427508), (353,5866468056933297110), (359,5883322388488279216), (367,5905361848054570614), (373,5921578419643815884), (379,5937536205082426694), (383,5948034989180646332), (389,5963579343618446636), (397,5983936280687190754), (401,5993961427306569530), (409,6013715156042802088), (419,6037870919922138091), (421,6042632833682381777), (431,6066108090103748147), (433,6070737728002490203), (439,6084499413075171709), (443,6093569770045135997), (449,6107022887742254651), (457,6124683390894205059), (461,6133398042996648877), (463,6137727054086234431), (467,6146329257668897667), (479,6171700597410915589), (487,6188264123082590149), (491,6196444127794520935), (499,6212606095751519023), (503,6220590170099739561), (509,6232448016550523097), (521,6255750041753367292), (523,6259581464064923276), (541,6293419278846481892), (547,6304448802421981578), (557,6322565239927284394), (563,6333279628139690754), (569,6343880434126331290), (571,6347389209656010586), (577,6357842266508099934), (587,6375024819828096818), (593,6385194398997725820), (599,6395261598115449718), (601,6398594934535207950), (607,6408528791059498632), (613,6418364935936211768), (617,6424869023905388180), (619,6428105272684596474), (631,6447305862541213528), (641,6463029456920670425), (643,6466144724237619775), (647,6472346294500900953), (653,6481577129276431449), (659,6490723534502507605), (661,6493753839851686671), (673,6511745329644728189), (677,6517671272912275377), (683,6526494859570790447), (691,6538139823767670281), (701,6552507887034590475), (709,6563855526532127881), (719,6577861357721047073), (727,6588926477533519749), (733,6597145701886651877), (739,6605297920948202157), (743,6610696044717759545), (751,6621405651764135125), (757,6629363253437449159), (761,6634633357861686221), (769,6645090969505644353), (773,6650279048587422343), (787,6668228248417403607), (797,6680854678790215423), (809,6695798917058492071), (811,6698268054115413305)]
theorem validLogs_0 : LogRowsValid logRows_0 := by decide +kernel

def logRows_1 : List (ℕ×ℕ) := [(821,6710523109452428622), (823,6712956200677070212), (827,6717804695023691714), (829,6720220155135295374), (839,6732210706467206576), (853,6748759547491679518), (857,6753437918597780190), (859,6755768921984255770), (863,6760414691083428344), (877,6776506992372183436), (881,6781057625936179906), (883,6783325200603960410), (887,6787844982309579888), (907,6810142450115137000), (911,6814542897259958718), (919,6823286122355687448), (929,6834108738813838914), (937,6842683282238422584), (941,6846943139585380032), (947,6853299093186078640), (953,6859614903654202508), (967,6874198495453294718), (971,6878326468291325306), (977,6884486652042783136), (983,6890609120147166946), (991,6898714534329988386), (997,6904750769961838728), (1009,6916715020353609350), (1013,6920671504248683776), (1019,6926577033222725208), (1021,6928537818164665946), (1031,6938284484016960339), (1033,6940222469119638961), (1039,6946013991099227807), (1049,6955592608396297589), (1051,6957497370876951537), (1061,6966967138613983545), (1063,6968850378341948341), (1069,6974478911025045639), (1087,6991176887121209853), (1091,6994849985833071229), (1093,6996681488176538973), (1097,7000334460275230659), (1103,7005789019253502879), (1109,7011213987350367447), (1117,7018401799069201121), (1123,7023758954738443591), (1129,7029087564149662427), (1151,7048386408721883055), (1153,7050122520269059435), (1163,7058758152518664837), (1171,7065613363597717749), (1181,7074116816197362715), (1187,7079184394609668445), (1193,7084226422097916523), (1201,7090909822079983947), (1213,7100851908944050539), (1217,7104144092987527579), (1223,7109062135687172763), (1229,7113956109566035233), (1231,7115582126184453917), (1237,7120444372392488309), (1249,7130098510125578085), (1259,7138073034044347575), (1277,7152268856032539697), (1279,7153833801578843099), (1283,7156956364615636856), (1289,7161622002939187814), (1291,7163172390846642926), (1297,7167809184316444308), (1301,7170888478512505700), (1303,7172424577124845546), (1307,7175489713624222372), (1319,7184629152717315024), (1321,7186144304522325744), (1327,7190676034332207934), (1361,7215975002651466500), (1367,7220373836723949986), (1373,7224753405767971472), (1381,7230563153409292542), (1399,7243512974665481600), (1409,7250635511898680640), (1423,7260522598089852792), (1427,7263329617476836838), (1429,7264730177929867830), (1433,7267525427828172274), (1439,7271703706887368240), (1447,7277247726631484286), (1451,7280008252884188270), (1453,7281385663570283324), (1459,7285506548522786070), (1471,7293697720601437940), (1481,7300472814267799206), (1483,7301822342137932516), (1487,7304515946460155494), (1489,7305860032684009406), (1493,7308542797539190808), (1499,7312553498102598126), (1511,7320526962272739990), (1523,7328437352895162232), (1531,7333676395657684176), (1543,7341483852363161264), (1549,7345364840416869050), (1553,7347943823148687488), (1559,7351799869057776942), (1567,7356918242356021248), (1571,7359467638255621578), (1579,7364547014255642512), (1583,7367077059881012570), (1597,7375882148215012856), (1601,7378383712996715108), (1607,7382124365737513008), (1609,7383368146992383630), (1613,7385851078125209280), (1619,7389563953677635550), (1621,7390798521735676524), (1627,7394493107219038218), (1637,7400620577371135324), (1657,7412764017426563351), (1663,7416378479192928115), (1667,7418780882750794441), (1669,7419979923661835515), (1693,7434257382133135753), (1697,7436617265234226753), (1699,7437795121671932463), (1709,7443663683115591327), (1721,7450660796211539855), (1723,7451822236527930063), (1733,7457609289715606519), (1741,7462214939768189479), (1747,7465655310134057003), (1753,7469083884921234933), (1759,7472500744737558607), (1777,7482681828154651767), (1783,7486052617863140845), (1787,7488293515159428477), (1789,7489412083508719601), (1801,7496097345175956517), (1811,7501634457883413815), (1823,7508238774678663475), (1831,7512617544674511147)]
theorem validLogs_1 : LogRowsValid logRows_1 := by decide +kernel

def logRows_2 : List (ℕ×ℕ) := [(1847,7521317980199240399), (1861,7528869256642251195), (1867,7532088143541723049), (1871,7534228326274090053), (1873,7535296702444088947), (1877,7537430036586509255), (1879,7538494999413465753), (1889,7543802867501509991), (1901,7550135342488429597), (1907,7553286605600419501), (1913,7556427969440253311), (1931,7565793282428514879), (1933,7566828479208331329), (1949,7575071699507561245), (1951,7576097340623111645), (1973,7587310506022615783), (1979,7590346945602566163), (1987,7594381242551817285), (1993,7597396320212795151), (1997,7599401333415815651), (1999,7600402334500400499), (2003,7602401335665818687), (2011,7606387389772652483), (2017,7609366537954212205), (2027,7614312146452000471), (2029,7615298339825815177), (2039,7620214770574455607), (2053,7627057417018934024), (2063,7631916513071252276), (2069,7634820677745543482), (2081,7640603826393634876), (2083,7641564441260972446), (2087,7643482907077201202), (2089,7644440761556566238), (2099,7649216319820633438), (2111,7654917047848321062), (2113,7655864017616057152), (2129,7663407664893479922), (2131,7664346632098617592), (2137,7667158255319148072), (2141,7669028288589683246), (2143,7669961995473577470), (2153,7674617497364363480), (2161,7678326356506886424), (2179,7686621334944620326), (2203,7697575346802343574), (2207,7699389406256736852), (2213,7702104340051050110), (2221,7705712823894427894), (2237,7712890961490130058), (2239,7713784616598755274), (2243,7715569534520208768), (2251,7719129840906732690), (2267,7726212650507529444), (2269,7727094484779842176), (2273,7728855823852543654), (2281,7732369222284388480), (2287,7734996194022781588), (2293,7737616282857904890), (2297,7739359202689098702), (2309,7744569809354495806), (2311,7745435610274381174), (2333,7754910272021430418), (2339,7757478766584179476), (2341,7758333467490911218), (2347,7760893195851023962), (2351,7762596048540069958), (2357,7765144902936131562), (2371,7771067086065405926), (2377,7773594467360194372), (2381,7775275846486863228), (2383,7776115477098742572), (2389,7778630147325809984), (2393,7780303087908373770), (2399,7782807262839695018), (2411,7787796878181171498), (2417,7790282380703483460), (2423,7792761720816526180), (2437,7798523053625206672), (2441,7800163070392960518), (2447,7802618063442672108), (2459,7807510042216193012), (2467,7810758116529357146), (2473,7813187267521416654), (2477,7814803429489360004), (2503,7825245291431774662), (2521,7832410927187920272), (2531,7836369760545124500), (2539,7839525581704678882), (2543,7841099765422120086), (2549,7843456404376115890), (2551,7844240718141811842), (2557,7846589975291187066), (2579,7855157005881345245), (2591,7859799180562110435), (2593,7860570785538664853), (2609,7866722285136728897), (2617,7869783902530146323), (2621,7871311203323406807), (2633,7875879159496309867), (2647,7881182202227101733), (2657,7884952945759813971), (2659,7885705391243020279), (2663,7887208585813932693), (2671,7890208213109961333), (2677,7892452043520352973), (2683,7894690850425624603), (2687,7896180608615491689), (2689,7896924656268865133), (2693,7898411092811599373), (2699,7900636613018005117), (2707,7903596289614301647), (2711,7905072849498665987), (2713,7905810312658932209), (2719,7908019444632471177), (2729,7911690520708338937), (2731,7912423121473705475), (2741,7916078096302786253), (2749,7918992488165246175), (2753,7920446505142607781), (2767,7925518979786926371), (2777,7929126487306800011), (2789,7933438387627489417), (2791,7934155233536322635), (2797,7936302693201960189), (2801,7937731775260108989), (2803,7938445551164788743), (2819,7944137491114113013), (2833,7949091499830517015), (2837,7950502434808851809), (2843,7952615111651000245), (2851,7955425088912672457), (2857,7957527402230773535), (2861,7958926493050110721), (2879,7965198290612176337), (2887,7967973179662935559), (2897,7971430997769350863), (2903,7973499964024630355), (2909,7975564658495202095), (2917,7978310969867721879), (2927,7981733286691886311)]
theorem validLogs_2 : LogRowsValid logRows_2 := by decide +kernel

def logRows_3 : List (ℕ×ℕ) := [(2939,7985824666418917813), (2953,7990576881743923131), (2957,7991930519852477677), (2963,7993957547573565701), (2969,7995980474763760263), (2971,7996653875462608105), (2999,8006034178749009549), (3001,8006700845440367577), (3011,8010027528481734293), (3019,8012680929706839263), (3023,8014004994779458517), (3037,8018625465045749229), (3041,8019941687677365107), (3049,8022568946988255239), (3061,8026496938945412967), (3067,8028455164114251995), (3079,8032360147924500835), (3083,8033658427886150821), (3089,8035602692918582167), (3109,8042056410058754273), (3119,8045267716607803721), (3121,8045908742270779893), (3137,8051022208190678607), (3163,8059276223305649301), (3167,8060540046538640257), (3169,8061171359690921205), (3181,8064950891749144573), (3187,8066835314417336875), (3191,8068089626278243971), (3203,8071843149609158605), (3209,8073714641109857333), (3217,8076204527239026809), (3221,8077447149331199287), (3229,8079927770758275673), (3251,8086717920303905803), (3253,8087332926473351915), (3257,8088561805276233951), (3259,8089175678837562003), (3271,8092851027538384371), (3299,8101374671228581902), (3301,8101980731853193492), (3307,8103796712981793262), (3313,8105609402299896340), (3319,8107418811719975090), (3323,8108623268354594758), (3329,8110427237575025420), (3331,8111027838193680130), (3343,8114623886420099088), (3347,8115819701211327088), (3359,8119398589612293222), (3361,8119993827725106140), (3371,8122964715234061204), (3373,8123557835061650722), (3389,8128290171607051816), (3391,8128880142125639092), (3407,8133587417660967042), (3413,8135346948906707518), (3433,8141189793457692536), (3449,8145839612936841386), (3457,8148156439921625010), (3461,8149312843635344730), (3463,8149890544402422438), (3467,8151044945685023910), (3469,8151621646969750184), (3491,8157943507105036510), (3499,8160232492367688506), (3511,8163656176168432718), (3517,8165363632473982930), (3527,8168202930236052472), (3529,8168769823675270544), (3533,8169902647359145694), (3539,8171599480345463856), (3541,8172164452111904208), (3547,8173857454773622308), (3557,8176672771948455676), (3559,8177234885510193152), (3571,8180600947594448920), (3581,8183397369998433178), (3583,8183955717304954288), (3593,8186742787113519208), (3607,8190631680903539470), (3613,8192293731147640696), (3617,8193400231952098422), (3623,8195057690895077706), (3631,8197263371414336260), (3637,8198914444986989510), (3643,8200562797008564270), (3659,8204945165019207286), (3671,8208219383496834768), (3673,8208764045819667788), (3677,8209852481301272480), (3691,8213652703029999046), (3697,8215276958936632390), (3701,8216358332386156452), (3709,8218517577489591278), (3719,8221210093925070516), (3727,8223358899479258888), (3733,8224967478914584316), (3739,8226573474977114196), (3761,8232440158470336866), (3767,8234034207692041544), (3769,8234564993267135906), (3779,8237214703349489442), (3793,8240912541688899410), (3797,8241966560231802798), (3803,8243545507928260134), (3821,8248267447446900426), (3823,8248790733696413270), (3833,8251403065380555566), (3847,8255048902752295598), (3851,8256088133814909364), (3853,8256607344626158062), (3863,8259199362666281780), (3877,8262816937670929604), (3881,8263848131368906782), (3889,8265907334155747760), (3907,8270525095055071058), (3911,8271548374755514594), (3917,8273081333665831780), (3919,8273591798199631934), (3923,8274611946209553040), (3929,8276140219558460238), (3931,8276649125421860796), (3943,8279697133877627650), (3947,8280711075662847588), (3967,8285765420514330612), (3989,8291295851905407100), (4001,8294299608857235502), (4003,8294799358992574092), (4007,8295798110636145030), (4013,8297294370266917198), (4019,8298788394449201582), (4021,8299285906897274492), (4027,8300776960851454636), (4049,8306225216032161594), (4051,8306719043202691032), (4057,8308199063206447708), (4073,8312135107648413054), (4079,8313607139317558926), (4091,8316544717929399040), (4093,8317033476492403476)]
theorem validLogs_3 : LogRowsValid logRows_3 := by decide +kernel

end JacobsthalFormal.V5Transfer.PrimeGap

namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
theorem valid_append {ps qs : List (ℕ×ℕ)} (hp : LogRowsValid ps) (hq : LogRowsValid qs) :
    LogRowsValid (ps++qs) := by
  simpa only [LogRowsValid,List.all_append,Bool.and_eq_true] using And.intro hp hq

def logRows : List (ℕ×ℕ) := logRows_0++logRows_1++logRows_2++logRows_3

theorem validLogs : LogRowsValid logRows := by
  exact valid_append (ps:=logRows_0) (qs:=logRows_1++logRows_2++logRows_3) validLogs_0
    (valid_append (ps:=logRows_1) (qs:=logRows_2++logRows_3) validLogs_1
      (valid_append (ps:=logRows_2) (qs:=logRows_3) validLogs_2 validLogs_3))

theorem logRows_sorted : List.IsChain (fun a b : ℕ=>a<b) (logRows.map Prod.fst) := by decide +kernel

theorem logRows_nodup : (logRows.map Prod.fst).Nodup :=
  (List.isChain_iff_pairwise.mp logRows_sorted).nodup

def PrimeBlockChecked (j : ℕ) : Prop :=
  (List.range' (64*j) 64).all (fun p=>
    decide (p≤1) || (List.range' 2 63).any (fun q=>decide (q<p) && (p%q==0)) ||
      (logRows.map Prod.fst).contains p)=true

instance (j : ℕ) : Decidable (PrimeBlockChecked j) := by
  unfold PrimeBlockChecked
  infer_instance

theorem primeBlock_00 : PrimeBlockChecked 0 := by decide +kernel
theorem primeBlock_01 : PrimeBlockChecked 1 := by decide +kernel
theorem primeBlock_02 : PrimeBlockChecked 2 := by decide +kernel
theorem primeBlock_03 : PrimeBlockChecked 3 := by decide +kernel
theorem primeBlock_04 : PrimeBlockChecked 4 := by decide +kernel
theorem primeBlock_05 : PrimeBlockChecked 5 := by decide +kernel
theorem primeBlock_06 : PrimeBlockChecked 6 := by decide +kernel
theorem primeBlock_07 : PrimeBlockChecked 7 := by decide +kernel
theorem primeBlock_08 : PrimeBlockChecked 8 := by decide +kernel
theorem primeBlock_09 : PrimeBlockChecked 9 := by decide +kernel
theorem primeBlock_10 : PrimeBlockChecked 10 := by decide +kernel
theorem primeBlock_11 : PrimeBlockChecked 11 := by decide +kernel
theorem primeBlock_12 : PrimeBlockChecked 12 := by decide +kernel
theorem primeBlock_13 : PrimeBlockChecked 13 := by decide +kernel
theorem primeBlock_14 : PrimeBlockChecked 14 := by decide +kernel
theorem primeBlock_15 : PrimeBlockChecked 15 := by decide +kernel
theorem primeBlock_16 : PrimeBlockChecked 16 := by decide +kernel
theorem primeBlock_17 : PrimeBlockChecked 17 := by decide +kernel
theorem primeBlock_18 : PrimeBlockChecked 18 := by decide +kernel
theorem primeBlock_19 : PrimeBlockChecked 19 := by decide +kernel
theorem primeBlock_20 : PrimeBlockChecked 20 := by decide +kernel
theorem primeBlock_21 : PrimeBlockChecked 21 := by decide +kernel
theorem primeBlock_22 : PrimeBlockChecked 22 := by decide +kernel
theorem primeBlock_23 : PrimeBlockChecked 23 := by decide +kernel
theorem primeBlock_24 : PrimeBlockChecked 24 := by decide +kernel
theorem primeBlock_25 : PrimeBlockChecked 25 := by decide +kernel
theorem primeBlock_26 : PrimeBlockChecked 26 := by decide +kernel
theorem primeBlock_27 : PrimeBlockChecked 27 := by decide +kernel
theorem primeBlock_28 : PrimeBlockChecked 28 := by decide +kernel
theorem primeBlock_29 : PrimeBlockChecked 29 := by decide +kernel
theorem primeBlock_30 : PrimeBlockChecked 30 := by decide +kernel
theorem primeBlock_31 : PrimeBlockChecked 31 := by decide +kernel
theorem primeBlock_32 : PrimeBlockChecked 32 := by decide +kernel
theorem primeBlock_33 : PrimeBlockChecked 33 := by decide +kernel
theorem primeBlock_34 : PrimeBlockChecked 34 := by decide +kernel
theorem primeBlock_35 : PrimeBlockChecked 35 := by decide +kernel
theorem primeBlock_36 : PrimeBlockChecked 36 := by decide +kernel
theorem primeBlock_37 : PrimeBlockChecked 37 := by decide +kernel
theorem primeBlock_38 : PrimeBlockChecked 38 := by decide +kernel
theorem primeBlock_39 : PrimeBlockChecked 39 := by decide +kernel
theorem primeBlock_40 : PrimeBlockChecked 40 := by decide +kernel
theorem primeBlock_41 : PrimeBlockChecked 41 := by decide +kernel
theorem primeBlock_42 : PrimeBlockChecked 42 := by decide +kernel
theorem primeBlock_43 : PrimeBlockChecked 43 := by decide +kernel
theorem primeBlock_44 : PrimeBlockChecked 44 := by decide +kernel
theorem primeBlock_45 : PrimeBlockChecked 45 := by decide +kernel
theorem primeBlock_46 : PrimeBlockChecked 46 := by decide +kernel
theorem primeBlock_47 : PrimeBlockChecked 47 := by decide +kernel
theorem primeBlock_48 : PrimeBlockChecked 48 := by decide +kernel
theorem primeBlock_49 : PrimeBlockChecked 49 := by decide +kernel
theorem primeBlock_50 : PrimeBlockChecked 50 := by decide +kernel
theorem primeBlock_51 : PrimeBlockChecked 51 := by decide +kernel
theorem primeBlock_52 : PrimeBlockChecked 52 := by decide +kernel
theorem primeBlock_53 : PrimeBlockChecked 53 := by decide +kernel
theorem primeBlock_54 : PrimeBlockChecked 54 := by decide +kernel
theorem primeBlock_55 : PrimeBlockChecked 55 := by decide +kernel
theorem primeBlock_56 : PrimeBlockChecked 56 := by decide +kernel
theorem primeBlock_57 : PrimeBlockChecked 57 := by decide +kernel
theorem primeBlock_58 : PrimeBlockChecked 58 := by decide +kernel
theorem primeBlock_59 : PrimeBlockChecked 59 := by decide +kernel
theorem primeBlock_60 : PrimeBlockChecked 60 := by decide +kernel
theorem primeBlock_61 : PrimeBlockChecked 61 := by decide +kernel
theorem primeBlock_62 : PrimeBlockChecked 62 := by decide +kernel
theorem primeBlock_63 : PrimeBlockChecked 63 := by decide +kernel

theorem primeBlocks : ∀ j : Fin 64, PrimeBlockChecked j.val := by
  intro j
  fin_cases j
  · exact primeBlock_00
  · exact primeBlock_01
  · exact primeBlock_02
  · exact primeBlock_03
  · exact primeBlock_04
  · exact primeBlock_05
  · exact primeBlock_06
  · exact primeBlock_07
  · exact primeBlock_08
  · exact primeBlock_09
  · exact primeBlock_10
  · exact primeBlock_11
  · exact primeBlock_12
  · exact primeBlock_13
  · exact primeBlock_14
  · exact primeBlock_15
  · exact primeBlock_16
  · exact primeBlock_17
  · exact primeBlock_18
  · exact primeBlock_19
  · exact primeBlock_20
  · exact primeBlock_21
  · exact primeBlock_22
  · exact primeBlock_23
  · exact primeBlock_24
  · exact primeBlock_25
  · exact primeBlock_26
  · exact primeBlock_27
  · exact primeBlock_28
  · exact primeBlock_29
  · exact primeBlock_30
  · exact primeBlock_31
  · exact primeBlock_32
  · exact primeBlock_33
  · exact primeBlock_34
  · exact primeBlock_35
  · exact primeBlock_36
  · exact primeBlock_37
  · exact primeBlock_38
  · exact primeBlock_39
  · exact primeBlock_40
  · exact primeBlock_41
  · exact primeBlock_42
  · exact primeBlock_43
  · exact primeBlock_44
  · exact primeBlock_45
  · exact primeBlock_46
  · exact primeBlock_47
  · exact primeBlock_48
  · exact primeBlock_49
  · exact primeBlock_50
  · exact primeBlock_51
  · exact primeBlock_52
  · exact primeBlock_53
  · exact primeBlock_54
  · exact primeBlock_55
  · exact primeBlock_56
  · exact primeBlock_57
  · exact primeBlock_58
  · exact primeBlock_59
  · exact primeBlock_60
  · exact primeBlock_61
  · exact primeBlock_62
  · exact primeBlock_63

theorem logRows_cover (p : ℕ) (hp : p≤4096) (hprime : p.Prime) : p∈logRows.map Prod.fst := by
  have hlt : p<4096 := by
    by_contra h
    have he : p=4096 := by omega
    subst p
    norm_num at hprime
  have hj : p/64<64 := by omega
  have hk : p%64<64 := Nat.mod_lt _ (by norm_num)
  have hc := primeBlocks ⟨p/64,hj⟩
  have hm : p∈List.range' (64*(p/64)) 64 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp hc p hm
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff] at h
  rcases h with (hsmall | ⟨q,hq,hqlt,hmod⟩) | hmem
  · have := hprime.two_le
    omega
  · have hq2 := (List.mem_range'_1.mp hq).1
    have hd := hprime.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod)
    omega
  · exact hmem


def fastLog (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1,n => if p≤n ∧ 1<p then fastLog p fuel (n/p)+1 else 0

theorem fastLog_eq {p fuel n : ℕ} (h : Nat.log p n≤fuel) : fastLog p fuel n=Nat.log p n := by
  induction fuel generalizing n with
  | zero => simp only [fastLog];omega
  | succ fuel ih =>
    rw [fastLog]
    split_ifs with hc
    · have he := Nat.log_of_one_lt_of_le hc.2 hc.1
      have hh : Nat.log p (n/p)≤fuel := by omega
      rw [ih hh]
      exact he.symm
    · have hz : Nat.log p n=0 := Nat.log_eq_zero_iff.mpr (by omega)
      exact hz.symm

theorem log_le_24 {p n : ℕ} (hp : 2≤p) (hn : n≤16777216) : Nat.log p n≤24 := by
  by_cases hz : n=0
  · simp [hz]
  have hh : n<p^25 := by
    have hpw := Nat.pow_le_pow_left hp 25
    norm_num at hpw
    omega
  have h := Nat.log_lt_of_lt_pow hz hh
  omega

def upperFast (rows : List (ℕ×ℕ)) (b : ℕ) : ℕ :=
  (rows.map (fun r=>(fastLog r.1 24 b-1)*r.2)).sum

theorem upperFast_eq {rows : List (ℕ×ℕ)} (hv : LogRowsValid rows) {b : ℕ}
    (hb : b≤16777216) : upperFast rows b=upperAt rows b := by
  unfold upperFast upperAt
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [fastLog_eq (log_le_24 (log_rows_sound hv r hr).1 hb)]

end JacobsthalFormal.V8Transfer.PrimeGap
end

section
/-! The original V8 export and its large-endpoint estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
open scoped BigOperators
noncomputable section

def powerCut (n k : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.range (Nat.sqrt n+1)).filter Nat.Prime).filter (fun p=>k≤Nat.log p n),Real.log (p:ℝ)

theorem theta_linear_log_four {u : ℝ} (hu : 0≤u) : primeThetaSummatory u≤u*Real.log 4 := by
  have h := primeThetaNat_le ⌊u⌋₊
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hu) (Real.log_nonneg (by norm_num)))

theorem powerCut_root_upper {n k : ℕ} (hn : 1≤n) (hk : 0<k) {x : ℝ}
    (hnx : (n:ℝ)≤x) : powerCut n k≤primeThetaSummatory (x^((k:ℝ)⁻¹)) := by
  have hx : 0<x := by
    have hnr : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  unfold powerCut primeThetaSummatory
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hklog⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hprime⟩ := Finset.mem_filter.mp hp
    have hpow : p^k≤n := Nat.pow_le_of_le_log (by omega) hklog
    have hpowR : (p:ℝ)^k≤x := (show (p:ℝ)^k≤(n:ℝ) by exact_mod_cast hpow).trans hnx
    have hr := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(p:ℝ)^k) hpowR
      (by positivity : (0:ℝ)≤(k:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) (by omega : k≠0)] at hr
    have hf : p≤⌊x^((k:ℝ)⁻¹)⌋₊ := (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩
  · intro p hp _
    have hprime := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)


end
end JacobsthalFormal.V8Transfer.PrimeGap
end


namespace CascadeChebyshev

open ArithmeticFunction
open JacobsthalFormal.V5Transfer.PrimeGap JacobsthalFormal.V8Transfer.PrimeGap

private theorem psi_nat_eq_range (n : ℕ) :
    Chebyshev.psi n = ∑ d ∈ Finset.range (n + 1), vonMangoldt d := by
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  congr 1
  ext d
  simp [Nat.lt_succ_iff]

private theorem factorial_log (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Finset.range (n+1), ((n/d : ℕ) : ℝ) * vonMangoldt d := by
  calc
    _ = ∑ i ∈ Finset.range n, ∑ d ∈ (i+1).divisors, vonMangoldt d := by
      rw [← Real.sum_log_add_one_eq_log_factorial]
      simp only [vonMangoldt_sum, Nat.cast_add, Nat.cast_one]
    _ = ∑ i ∈ Finset.range n, ∑ d ∈ Finset.range (n+1),
        if d ∣ i+1 then vonMangoldt d else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      have hin := Finset.mem_range.mp hi
      constructor
      · intro h
        have hd := Nat.le_of_dvd (show 0 < i+1 by omega) h.1
        exact ⟨by omega, h.1⟩
      · intro h
        exact ⟨h.2, by omega⟩
    _ = ∑ d ∈ Finset.range (n+1), ∑ i ∈ Finset.range n,
        if d ∣ i+1 then vonMangoldt d else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, Nat.card_multiples]
      simp only [nsmul_eq_mul]

private theorem factorial_log_extended {n N : ℕ} (hn : n ≤ N) :
    Real.log (n.factorial : ℝ) =
      ∑ d ∈ Finset.range (N+1), ((n/d : ℕ) : ℝ) * vonMangoldt d := by
  rw [factorial_log]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro d hd hdn
  have hnd : n < d := by simp only [Finset.mem_range] at hdn; omega
  rw [Nat.div_eq_of_lt hnd]
  simp

private noncomputable def factorialRatio (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) + Real.log ((n/30 : ℕ).factorial : ℝ) -
    Real.log ((n/2 : ℕ).factorial : ℝ) - Real.log ((n/3 : ℕ).factorial : ℝ) -
    Real.log ((n/5 : ℕ).factorial : ℝ)

private def floorWeight (u : ℕ) : ℤ :=
  (u : ℤ) + (u/30 : ℕ) - (u/2 : ℕ) - (u/3 : ℕ) - (u/5 : ℕ)

private theorem floorWeight_nonneg (u : ℕ) : 0 ≤ floorWeight u := by
  have hr : u % 30 < 30 := Nat.mod_lt u (by decide)
  have he : u = 30 * (u / 30) + u % 30 := by omega
  generalize u / 30 = q at he
  generalize u % 30 = r at he hr
  rw [he]
  unfold floorWeight
  interval_cases r <;> omega

private theorem floorWeight_one {u : ℕ} (hl : 1 ≤ u) (hu : u < 6) :
    floorWeight u = 1 := by interval_cases u <;> decide

private theorem factorialRatio_eq_sum (n : ℕ) :
    factorialRatio n =
      ∑ d ∈ Finset.range (n + 1), (floorWeight (n/d) : ℝ) * vonMangoldt d := by
  unfold factorialRatio
  rw [factorial_log,
    factorial_log_extended (N := n) (Nat.div_le_self n 30),
    factorial_log_extended (N := n) (Nat.div_le_self n 2),
    factorial_log_extended (N := n) (Nat.div_le_self n 3),
    factorial_log_extended (N := n) (Nat.div_le_self n 5)]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [floorWeight, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  simp only [Nat.div_div_eq_div_mul, Nat.mul_comm]
  ring

private theorem psi_step (n : ℕ) :
    Chebyshev.psi n ≤ Chebyshev.psi ((n/6 : ℕ) : ℝ) + factorialRatio n := by
  rw [psi_nat_eq_range, psi_nat_eq_range, factorialRatio_eq_sum]
  have he : (∑ d ∈ Finset.range (n/6 + 1), vonMangoldt d) =
      ∑ d ∈ Finset.range (n+1), if d ≤ n/6 then vonMangoldt d else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext d
    have hd := Nat.div_le_self n 6
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hnon : 0 ≤ (floorWeight (n/d) : ℝ) := by exact_mod_cast floorWeight_nonneg (n/d)
  by_cases h : d ≤ n/6
  · rw [if_pos h]
    linarith only [mul_nonneg hnon (vonMangoldt_nonneg (n := d))]
  · rw [if_neg h, zero_add]
    have hd0 : 0 < d := by omega
    have hd' := Finset.mem_range.mp hd
    have hlo : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd0).mpr (by simp; omega)
    have hhi : n/d < 6 := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
    rw [floorWeight_one hlo hhi, Int.cast_one, one_mul]

private theorem logFactorial_upper {x : ℝ} (hx : 1 ≤ x) :
    Real.log (⌊x⌋₊.factorial : ℝ) ≤ x * Real.log x - x + Real.log x + 1 := by
  simpa only [Real.sum_log_eq_log_factorial] using Real.sum_log_le hx

private theorem logFactorial_lower {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ Real.log (⌊x⌋₊.factorial : ℝ) := by
  simpa only [Real.sum_log_eq_log_factorial] using Real.le_sum_log hx

private theorem factorialRatio_upper {n : ℕ} (hn : 4096 ≤ n) :
    factorialRatio n ≤ (28 / 25 : ℝ) * n - (28 / 25 : ℝ) * (n / 6 : ℕ) := by
  have hnR : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  let x : ℝ := n
  change 4096 ≤ x at hnR
  have hx : 0 < x := by linarith
  have hlog : Real.log x ≤ x / 450 := by
    have h4096 : Real.log (4096 : ℝ) ≤ 8.328 := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    have h := Real.log_le_sub_one_of_pos (show 0 < x / 4096 by positivity)
    rw [Real.log_div hx.ne' (by norm_num)] at h
    linarith
  have hu := logFactorial_upper (x := x) (by linarith)
  have h30 := logFactorial_upper (x := x/30) (by linarith)
  have h2 := logFactorial_lower (x := x/2) (by linarith)
  have h3 := logFactorial_lower (x := x/3) (by linarith)
  have h5 := logFactorial_lower (x := x/5) (by linarith)
  have hf {k : ℕ} : ⌊x / (k : ℝ)⌋₊ = n/k := by simp [x, Nat.floor_div_natCast]
  rw [show ⌊x⌋₊ = n by simp [x]] at hu
  rw [show ⌊x / 30⌋₊ = n/30 from hf (k := 30), Real.log_div hx.ne' (by norm_num)] at h30
  rw [show ⌊x / 2⌋₊ = n/2 from hf (k := 2), Real.log_div hx.ne' (by norm_num)] at h2
  rw [show ⌊x / 3⌋₊ = n/3 from hf (k := 3), Real.log_div hx.ne' (by norm_num)] at h3
  rw [show ⌊x / 5⌋₊ = n/5 from hf (k := 5), Real.log_div hx.ne' (by norm_num)] at h5
  have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hA : (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30 ≤ 0.922 := by
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have hdiv6 : ((n / 6 : ℕ) : ℝ) ≤ x / 6 := by
    rw [← hf (k := 6)]
    exact Nat.floor_le (by positivity)
  unfold factorialRatio
  rw [hlog30] at h30
  have hprod := mul_le_mul_of_nonneg_right hA hx.le
  change _ ≤ (28/25 : ℝ) * x - (28/25 : ℝ) * ((n/6 : ℕ) : ℝ)
  have hl2 : 0 ≤ Real.log (2 : ℝ) := by positivity
  have hl3 : 0 ≤ Real.log (3 : ℝ) := by positivity
  have hl5 : 0 ≤ Real.log (5 : ℝ) := by positivity
  nlinarith only [hu, h30, h2, h3, h5, hprod, hlog, hdiv6, hnR, hl2, hl3, hl5]

private def psiUpperFast (b : ℕ) : ℕ :=
  (logRows.map fun r => fastLog r.1 24 b * r.2).sum

private theorem psi_le_upperFast {n b : ℕ} (hn : n ≤ 4096) (hb : b ≤ 4096) (hnb : n ≤ b) :
    Chebyshev.psi n * 10^18 ≤ (psiUpperFast b : ℝ) := by
  have hlogs := log_rows_sound validLogs
  have hsubset : n.primesLE ⊆ (logRows.map Prod.fst).toFinset := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    exact List.mem_toFinset.mpr (logRows_cover p (hp'.1.trans hn) hp'.2)
  have hsum : Chebyshev.psi n ≤
      (logRows.map fun r => (Nat.log r.1 n : ℝ) * Real.log (r.1 : ℝ)).sum := by
    rw [Chebyshev.psi_eq_sum_mul_log_prime]
    calc
      _ ≤ ∑ p ∈ (logRows.map Prod.fst).toFinset, (Nat.log p n : ℝ) * Real.log (p : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro p hp _
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have := (hlogs r hr).1; exact_mod_cast (show 1 ≤ r.1 by omega)))
      _ = _ := by rw [List.sum_toFinset _ logRows_nodup]; simp only [List.map_map, Function.comp_def]
  have hterm (r : ℕ × ℕ) (hr : r ∈ logRows) :
      ((Nat.log r.1 n : ℝ) * Real.log (r.1 : ℝ)) * 10^18 ≤
        ((fastLog r.1 24 b * r.2 : ℕ) : ℝ) := by
    have hmono : (Nat.log r.1 n : ℝ) ≤ (Nat.log r.1 b : ℝ) := by
      exact_mod_cast Nat.log_mono_right hnb
    rw [fastLog_eq (log_le_24 (hlogs r hr).1 (by omega))]
    push_cast
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hlogs r hr).2 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _))
  have aux (qs : List (ℕ × ℕ)) (hq : ∀ r ∈ qs,
      ((Nat.log r.1 n : ℝ) * Real.log (r.1 : ℝ)) * 10^18 ≤
        ((fastLog r.1 24 b * r.2 : ℕ) : ℝ)) :
      (qs.map fun r => (Nat.log r.1 n : ℝ) * Real.log (r.1 : ℝ)).sum * 10^18 ≤
        ((qs.map fun r => fastLog r.1 24 b * r.2).sum : ℝ) := by
    induction qs with
    | nil => simp
    | cons r qs ih =>
      simpa only [List.map_cons, List.sum_cons, add_mul, Nat.cast_add] using
        add_le_add (hq r List.mem_cons_self)
          (ih (fun q hq' => hq q (List.mem_cons_of_mem _ hq')))
  exact (mul_le_mul_of_nonneg_right hsum (by norm_num)).trans (aux logRows hterm)

private def PsiCellsValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (a,b) :: cs =>
      a = start ∧ a ≤ b ∧ b ≤ 4096 ∧ 25 * psiUpperFast b ≤ 28 * a * 10^18 ∧
        PsiCellsValid (b+1) cs

private theorem psiCells_cover {cs : List (ℕ × ℕ)} {start n : ℕ}
    (hc : PsiCellsValid start cs) (hl : start ≤ n) (hu : n < cellsEnd start cs) :
    ∃ a b : ℕ, a ≤ n ∧ n ≤ b ∧ b ≤ 4096 ∧ 25 * psiUpperFast b ≤ 28 * a * 10^18 := by
  induction cs generalizing start with
  | nil => simp only [cellsEnd] at hu; omega
  | cons c cs ih =>
    obtain ⟨a,b⟩ := c
    obtain ⟨he, hab, hb, hnum, ht⟩ := hc
    by_cases hnb : n ≤ b
    · exact ⟨a,b,by omega,hnb,hb,hnum⟩
    · exact ih ht (by omega) hu

private theorem pc0 :
    25 * psiUpperFast 3 ≤ 28 * 2 * 10 ^ 18 := by decide +kernel

private theorem pc1 :
    25 * psiUpperFast 6 ≤ 28 * 4 * 10 ^ 18 := by decide +kernel

private theorem pc2 :
    25 * psiUpperFast 10 ≤ 28 * 7 * 10 ^ 18 := by decide +kernel

private theorem pc3 :
    25 * psiUpperFast 12 ≤ 28 * 11 * 10 ^ 18 := by decide +kernel

private theorem pc4 :
    25 * psiUpperFast 16 ≤ 28 * 13 * 10 ^ 18 := by decide +kernel

private theorem pc5 :
    25 * psiUpperFast 18 ≤ 28 * 17 * 10 ^ 18 := by decide +kernel

private theorem pc6 :
    25 * psiUpperFast 22 ≤ 28 * 19 * 10 ^ 18 := by decide +kernel

private theorem pc7 :
    25 * psiUpperFast 28 ≤ 28 * 23 * 10 ^ 18 := by decide +kernel

private theorem pc8 :
    25 * psiUpperFast 31 ≤ 28 * 29 * 10 ^ 18 := by decide +kernel

private theorem pc9 :
    25 * psiUpperFast 36 ≤ 28 * 32 * 10 ^ 18 := by decide +kernel

private theorem pc10 :
    25 * psiUpperFast 42 ≤ 28 * 37 * 10 ^ 18 := by decide +kernel

private theorem pc11 :
    25 * psiUpperFast 48 ≤ 28 * 43 * 10 ^ 18 := by decide +kernel

private theorem pc12 :
    25 * psiUpperFast 58 ≤ 28 * 49 * 10 ^ 18 := by decide +kernel

private theorem pc13 :
    25 * psiUpperFast 66 ≤ 28 * 59 * 10 ^ 18 := by decide +kernel

private theorem pc14 :
    25 * psiUpperFast 72 ≤ 28 * 67 * 10 ^ 18 := by decide +kernel

private theorem pc15 :
    25 * psiUpperFast 82 ≤ 28 * 73 * 10 ^ 18 := by decide +kernel

private theorem pc16 :
    25 * psiUpperFast 96 ≤ 28 * 83 * 10 ^ 18 := by decide +kernel

private theorem pc17 :
    25 * psiUpperFast 108 ≤ 28 * 97 * 10 ^ 18 := by decide +kernel

private theorem pc18 :
    25 * psiUpperFast 126 ≤ 28 * 109 * 10 ^ 18 := by decide +kernel

private theorem pc19 :
    25 * psiUpperFast 148 ≤ 28 * 127 * 10 ^ 18 := by decide +kernel

private theorem pc20 :
    25 * psiUpperFast 166 ≤ 28 * 149 * 10 ^ 18 := by decide +kernel

private theorem pc21 :
    25 * psiUpperFast 190 ≤ 28 * 167 * 10 ^ 18 := by decide +kernel

private theorem pc22 :
    25 * psiUpperFast 222 ≤ 28 * 191 * 10 ^ 18 := by decide +kernel

private theorem pc23 :
    25 * psiUpperFast 250 ≤ 28 * 223 * 10 ^ 18 := by decide +kernel

private theorem pc24 :
    25 * psiUpperFast 280 ≤ 28 * 251 * 10 ^ 18 := by decide +kernel

private theorem pc25 :
    25 * psiUpperFast 312 ≤ 28 * 281 * 10 ^ 18 := by decide +kernel

private theorem pc26 :
    25 * psiUpperFast 352 ≤ 28 * 313 * 10 ^ 18 := by decide +kernel

private theorem pc27 :
    25 * psiUpperFast 396 ≤ 28 * 353 * 10 ^ 18 := by decide +kernel

private theorem pc28 :
    25 * psiUpperFast 442 ≤ 28 * 397 * 10 ^ 18 := by decide +kernel

private theorem pc29 :
    25 * psiUpperFast 498 ≤ 28 * 443 * 10 ^ 18 := by decide +kernel

private theorem pc30 :
    25 * psiUpperFast 568 ≤ 28 * 499 * 10 ^ 18 := by decide +kernel

private theorem pc31 :
    25 * psiUpperFast 640 ≤ 28 * 569 * 10 ^ 18 := by decide +kernel

private theorem pc32 :
    25 * psiUpperFast 718 ≤ 28 * 641 * 10 ^ 18 := by decide +kernel

private theorem pc33 :
    25 * psiUpperFast 810 ≤ 28 * 719 * 10 ^ 18 := by decide +kernel

private theorem pc34 :
    25 * psiUpperFast 910 ≤ 28 * 811 * 10 ^ 18 := by decide +kernel

private theorem pc35 :
    25 * psiUpperFast 1020 ≤ 28 * 911 * 10 ^ 18 := by decide +kernel

private theorem pc36 :
    25 * psiUpperFast 1128 ≤ 28 * 1021 * 10 ^ 18 := by decide +kernel

private theorem pc37 :
    25 * psiUpperFast 1278 ≤ 28 * 1129 * 10 ^ 18 := by decide +kernel

private theorem pc38 :
    25 * psiUpperFast 1446 ≤ 28 * 1279 * 10 ^ 18 := by decide +kernel

private theorem pc39 :
    25 * psiUpperFast 1612 ≤ 28 * 1447 * 10 ^ 18 := by decide +kernel

private theorem pc40 :
    25 * psiUpperFast 1800 ≤ 28 * 1613 * 10 ^ 18 := by decide +kernel

private theorem pc41 :
    25 * psiUpperFast 2016 ≤ 28 * 1801 * 10 ^ 18 := by decide +kernel

private theorem pc42 :
    25 * psiUpperFast 2268 ≤ 28 * 2017 * 10 ^ 18 := by decide +kernel

private theorem pc43 :
    25 * psiUpperFast 2548 ≤ 28 * 2269 * 10 ^ 18 := by decide +kernel

private theorem pc44 :
    25 * psiUpperFast 2836 ≤ 28 * 2549 * 10 ^ 18 := by decide +kernel

private theorem pc45 :
    25 * psiUpperFast 3190 ≤ 28 * 2837 * 10 ^ 18 := by decide +kernel

private theorem pc46 :
    25 * psiUpperFast 3580 ≤ 28 * 3191 * 10 ^ 18 := by decide +kernel

private theorem pc47 :
    25 * psiUpperFast 4006 ≤ 28 * 3581 * 10 ^ 18 := by decide +kernel

private theorem pc48 :
    25 * psiUpperFast 4095 ≤ 28 * 4007 * 10 ^ 18 := by decide +kernel

private def psiCells : List (ℕ × ℕ) :=
  [(2, 3),
   (4, 6),
   (7, 10),
   (11, 12),
   (13, 16),
   (17, 18),
   (19, 22),
   (23, 28),
   (29, 31),
   (32, 36),
   (37, 42),
   (43, 48),
   (49, 58),
   (59, 66),
   (67, 72),
   (73, 82),
   (83, 96),
   (97, 108),
   (109, 126),
   (127, 148),
   (149, 166),
   (167, 190),
   (191, 222),
   (223, 250),
   (251, 280),
   (281, 312),
   (313, 352),
   (353, 396),
   (397, 442),
   (443, 498),
   (499, 568),
   (569, 640),
   (641, 718),
   (719, 810),
   (811, 910),
   (911, 1020),
   (1021, 1128),
   (1129, 1278),
   (1279, 1446),
   (1447, 1612),
   (1613, 1800),
   (1801, 2016),
   (2017, 2268),
   (2269, 2548),
   (2549, 2836),
   (2837, 3190),
   (3191, 3580),
   (3581, 4006),
   (4007, 4095)]

private theorem psiCells_valid : PsiCellsValid 2 psiCells := by
  refine ⟨rfl, by decide, by decide, pc0, ?_⟩
  refine ⟨rfl, by decide, by decide, pc1, ?_⟩
  refine ⟨rfl, by decide, by decide, pc2, ?_⟩
  refine ⟨rfl, by decide, by decide, pc3, ?_⟩
  refine ⟨rfl, by decide, by decide, pc4, ?_⟩
  refine ⟨rfl, by decide, by decide, pc5, ?_⟩
  refine ⟨rfl, by decide, by decide, pc6, ?_⟩
  refine ⟨rfl, by decide, by decide, pc7, ?_⟩
  refine ⟨rfl, by decide, by decide, pc8, ?_⟩
  refine ⟨rfl, by decide, by decide, pc9, ?_⟩
  refine ⟨rfl, by decide, by decide, pc10, ?_⟩
  refine ⟨rfl, by decide, by decide, pc11, ?_⟩
  refine ⟨rfl, by decide, by decide, pc12, ?_⟩
  refine ⟨rfl, by decide, by decide, pc13, ?_⟩
  refine ⟨rfl, by decide, by decide, pc14, ?_⟩
  refine ⟨rfl, by decide, by decide, pc15, ?_⟩
  refine ⟨rfl, by decide, by decide, pc16, ?_⟩
  refine ⟨rfl, by decide, by decide, pc17, ?_⟩
  refine ⟨rfl, by decide, by decide, pc18, ?_⟩
  refine ⟨rfl, by decide, by decide, pc19, ?_⟩
  refine ⟨rfl, by decide, by decide, pc20, ?_⟩
  refine ⟨rfl, by decide, by decide, pc21, ?_⟩
  refine ⟨rfl, by decide, by decide, pc22, ?_⟩
  refine ⟨rfl, by decide, by decide, pc23, ?_⟩
  refine ⟨rfl, by decide, by decide, pc24, ?_⟩
  refine ⟨rfl, by decide, by decide, pc25, ?_⟩
  refine ⟨rfl, by decide, by decide, pc26, ?_⟩
  refine ⟨rfl, by decide, by decide, pc27, ?_⟩
  refine ⟨rfl, by decide, by decide, pc28, ?_⟩
  refine ⟨rfl, by decide, by decide, pc29, ?_⟩
  refine ⟨rfl, by decide, by decide, pc30, ?_⟩
  refine ⟨rfl, by decide, by decide, pc31, ?_⟩
  refine ⟨rfl, by decide, by decide, pc32, ?_⟩
  refine ⟨rfl, by decide, by decide, pc33, ?_⟩
  refine ⟨rfl, by decide, by decide, pc34, ?_⟩
  refine ⟨rfl, by decide, by decide, pc35, ?_⟩
  refine ⟨rfl, by decide, by decide, pc36, ?_⟩
  refine ⟨rfl, by decide, by decide, pc37, ?_⟩
  refine ⟨rfl, by decide, by decide, pc38, ?_⟩
  refine ⟨rfl, by decide, by decide, pc39, ?_⟩
  refine ⟨rfl, by decide, by decide, pc40, ?_⟩
  refine ⟨rfl, by decide, by decide, pc41, ?_⟩
  refine ⟨rfl, by decide, by decide, pc42, ?_⟩
  refine ⟨rfl, by decide, by decide, pc43, ?_⟩
  refine ⟨rfl, by decide, by decide, pc44, ?_⟩
  refine ⟨rfl, by decide, by decide, pc45, ?_⟩
  refine ⟨rfl, by decide, by decide, pc46, ?_⟩
  refine ⟨rfl, by decide, by decide, pc47, ?_⟩
  refine ⟨rfl, by decide, by decide, pc48, ?_⟩
  trivial

private theorem psiCells_end : cellsEnd 2 psiCells = 4096 := by decide +kernel

private theorem psi_nat_small {n : ℕ} (hn : n < 4096) :
    Chebyshev.psi n ≤ (28/25 : ℝ) * n := by
  by_cases hsmall : n < 2
  · have hR : (n : ℝ) < 2 := by exact_mod_cast hsmall
    rw [Chebyshev.psi_eq_zero_of_lt_two hR]
    positivity
  obtain ⟨a,b,ha,hn',hb,hnum⟩ := psiCells_cover psiCells_valid (show 2 ≤ n by omega)
    (by rwa [psiCells_end])
  have hc := psi_le_upperFast (show n ≤ 4096 by omega) hb hn'
  have hR : (25 : ℝ) * psiUpperFast b ≤ 28 * (a : ℝ) * 10^18 := by exact_mod_cast hnum
  have haR : (a : ℝ) ≤ n := by exact_mod_cast ha
  linarith only [hc,hR,haR]

theorem psi_nat_upper (n : ℕ) : Chebyshev.psi n ≤ (28/25 : ℝ) * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 4096
    · exact psi_nat_small hn
    have hlarge : 4096 ≤ n := by omega
    have hsmall := ih (n/6) (Nat.div_lt_self (by omega) (by decide : 1 < 6))
    have hfact := factorialRatio_upper hlarge
    have hstep := psi_step n
    linarith only [hsmall,hfact,hstep]

theorem psi_linear {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x ≤ (28/25 : ℝ) * x := by
  rw [Chebyshev.psi_eq_psi_coe_floor]
  exact (psi_nat_upper _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))

end CascadeChebyshev

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SprintChebyshev

/-- The sum of Mathlib's von Mangoldt function up to the real endpoint. -/
noncomputable abbrev psi : ℝ → ℝ := JacobsthalFormal.mangoldtSummatory

/-- The sum of natural prime logarithms up to the real endpoint. -/
noncomputable abbrev theta : ℝ → ℝ := JacobsthalFormal.primeThetaSummatory

open JacobsthalFormal
open JacobsthalFormal.V5Transfer.PrimeGap JacobsthalFormal.V8Transfer.PrimeGap
open scoped BigOperators

private def GapCellsValid : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | start, (a, b) :: cs =>
      a = start ∧ a ≤ b ∧ 1000000000000 ^ 2 * (upperAt logRows b) ^ 2 < 1426193289214 ^ 2 * a * 10 ^ 36 ∧
        GapCellsValid (b + 1) cs

private theorem gapCells_cover {cs : List (ℕ × ℕ)} {start n : ℕ}
    (hc : GapCellsValid start cs) (hl : start ≤ n) (hu : n < cellsEnd start cs) :
    ∃ a b : ℕ, a ≤ n ∧ n ≤ b ∧ 1000000000000 ^ 2 * (upperAt logRows b) ^ 2 < 1426193289214 ^ 2 * a * 10 ^ 36 := by
  induction cs generalizing start with
  | nil => simp only [cellsEnd] at hu; omega
  | cons c cs ih =>
    obtain ⟨a, b⟩ := c
    obtain ⟨he, hab, hb, ht⟩ := hc
    by_cases hnb : n ≤ b
    · exact ⟨a, b, by omega, hnb, hb⟩
    · exact ih ht (by omega) hu

private theorem gapCell0 :
    1000000000000 ^ 2 * (upperAt logRows 15) ^ 2 < 1426193289214 ^ 2 * 4 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 15) validLogs (by decide)]
  decide +kernel

private theorem gapCell1 :
    1000000000000 ^ 2 * (upperAt logRows 26) ^ 2 < 1426193289214 ^ 2 * 16 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 26) validLogs (by decide)]
  decide +kernel

private theorem gapCell2 :
    1000000000000 ^ 2 * (upperAt logRows 48) ^ 2 < 1426193289214 ^ 2 * 27 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 48) validLogs (by decide)]
  decide +kernel

private theorem gapCell3 :
    1000000000000 ^ 2 * (upperAt logRows 80) ^ 2 < 1426193289214 ^ 2 * 49 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 80) validLogs (by decide)]
  decide +kernel

private theorem gapCell4 :
    1000000000000 ^ 2 * (upperAt logRows 124) ^ 2 < 1426193289214 ^ 2 * 81 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 124) validLogs (by decide)]
  decide +kernel

private theorem gapCell5 :
    1000000000000 ^ 2 * (upperAt logRows 168) ^ 2 < 1426193289214 ^ 2 * 125 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 168) validLogs (by decide)]
  decide +kernel

private theorem gapCell6 :
    1000000000000 ^ 2 * (upperAt logRows 242) ^ 2 < 1426193289214 ^ 2 * 169 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 242) validLogs (by decide)]
  decide +kernel

private theorem gapCell7 :
    1000000000000 ^ 2 * (upperAt logRows 342) ^ 2 < 1426193289214 ^ 2 * 243 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 342) validLogs (by decide)]
  decide +kernel

private theorem gapCell8 :
    1000000000000 ^ 2 * (upperAt logRows 360) ^ 2 < 1426193289214 ^ 2 * 343 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 360) validLogs (by decide)]
  decide +kernel

private theorem gapCell9 :
    1000000000000 ^ 2 * (upperAt logRows 511) ^ 2 < 1426193289214 ^ 2 * 361 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 511) validLogs (by decide)]
  decide +kernel

private theorem gapCell10 :
    1000000000000 ^ 2 * (upperAt logRows 624) ^ 2 < 1426193289214 ^ 2 * 512 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 624) validLogs (by decide)]
  decide +kernel

private theorem gapCell11 :
    1000000000000 ^ 2 * (upperAt logRows 840) ^ 2 < 1426193289214 ^ 2 * 625 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 840) validLogs (by decide)]
  decide +kernel

private theorem gapCell12 :
    1000000000000 ^ 2 * (upperAt logRows 1330) ^ 2 < 1426193289214 ^ 2 * 841 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 1330) validLogs (by decide)]
  decide +kernel

private theorem gapCell13 :
    1000000000000 ^ 2 * (upperAt logRows 1848) ^ 2 < 1426193289214 ^ 2 * 1331 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 1848) validLogs (by decide)]
  decide +kernel

private theorem gapCell14 :
    1000000000000 ^ 2 * (upperAt logRows 2208) ^ 2 < 1426193289214 ^ 2 * 1849 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 2208) validLogs (by decide)]
  decide +kernel

private theorem gapCell15 :
    1000000000000 ^ 2 * (upperAt logRows 2808) ^ 2 < 1426193289214 ^ 2 * 2209 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 2808) validLogs (by decide)]
  decide +kernel

private theorem gapCell16 :
    1000000000000 ^ 2 * (upperAt logRows 3720) ^ 2 < 1426193289214 ^ 2 * 2809 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 3720) validLogs (by decide)]
  decide +kernel

private theorem gapCell17 :
    1000000000000 ^ 2 * (upperAt logRows 5040) ^ 2 < 1426193289214 ^ 2 * 3721 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 5040) validLogs (by decide)]
  decide +kernel

private theorem gapCell18 :
    1000000000000 ^ 2 * (upperAt logRows 6858) ^ 2 < 1426193289214 ^ 2 * 5041 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 6858) validLogs (by decide)]
  decide +kernel

private theorem gapCell19 :
    1000000000000 ^ 2 * (upperAt logRows 10200) ^ 2 < 1426193289214 ^ 2 * 6859 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 10200) validLogs (by decide)]
  decide +kernel

private theorem gapCell20 :
    1000000000000 ^ 2 * (upperAt logRows 14640) ^ 2 < 1426193289214 ^ 2 * 10201 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 14640) validLogs (by decide)]
  decide +kernel

private theorem gapCell21 :
    1000000000000 ^ 2 * (upperAt logRows 22200) ^ 2 < 1426193289214 ^ 2 * 14641 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 22200) validLogs (by decide)]
  decide +kernel

private theorem gapCell22 :
    1000000000000 ^ 2 * (upperAt logRows 32040) ^ 2 < 1426193289214 ^ 2 * 22201 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 32040) validLogs (by decide)]
  decide +kernel

private theorem gapCell23 :
    1000000000000 ^ 2 * (upperAt logRows 50652) ^ 2 < 1426193289214 ^ 2 * 32041 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 50652) validLogs (by decide)]
  decide +kernel

private theorem gapCell24 :
    1000000000000 ^ 2 * (upperAt logRows 76728) ^ 2 < 1426193289214 ^ 2 * 50653 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 76728) validLogs (by decide)]
  decide +kernel

private theorem gapCell25 :
    1000000000000 ^ 2 * (upperAt logRows 120408) ^ 2 < 1426193289214 ^ 2 * 76729 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 120408) validLogs (by decide)]
  decide +kernel

private theorem gapCell26 :
    1000000000000 ^ 2 * (upperAt logRows 187488) ^ 2 < 1426193289214 ^ 2 * 120409 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 187488) validLogs (by decide)]
  decide +kernel

private theorem gapCell27 :
    1000000000000 ^ 2 * (upperAt logRows 310248) ^ 2 < 1426193289214 ^ 2 * 187489 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 310248) validLogs (by decide)]
  decide +kernel

private theorem gapCell28 :
    1000000000000 ^ 2 * (upperAt logRows 493038) ^ 2 < 1426193289214 ^ 2 * 310249 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 493038) validLogs (by decide)]
  decide +kernel

private theorem gapCell29 :
    1000000000000 ^ 2 * (upperAt logRows 822648) ^ 2 < 1426193289214 ^ 2 * 493039 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 822648) validLogs (by decide)]
  decide +kernel

private theorem gapCell30 :
    1000000000000 ^ 2 * (upperAt logRows 1371240) ^ 2 < 1426193289214 ^ 2 * 822649 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 1371240) validLogs (by decide)]
  decide +kernel

private theorem gapCell31 :
    1000000000000 ^ 2 * (upperAt logRows 2343960) ^ 2 < 1426193289214 ^ 2 * 1371241 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 2343960) validLogs (by decide)]
  decide +kernel

private theorem gapCell32 :
    1000000000000 ^ 2 * (upperAt logRows 4068288) ^ 2 < 1426193289214 ^ 2 * 2343961 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 4068288) validLogs (by decide)]
  decide +kernel

private theorem gapCell33 :
    1000000000000 ^ 2 * (upperAt logRows 7198488) ^ 2 < 1426193289214 ^ 2 * 4068289 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 7198488) validLogs (by decide)]
  decide +kernel

private theorem gapCell34 :
    1000000000000 ^ 2 * (upperAt logRows 12823560) ^ 2 < 1426193289214 ^ 2 * 7198489 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 12823560) validLogs (by decide)]
  decide +kernel

private theorem gapCell35 :
    1000000000000 ^ 2 * (upperAt logRows 16777216) ^ 2 < 1426193289214 ^ 2 * 12823561 * 10 ^ 36 := by
  rw [← upperFast_eq (b := 16777216) validLogs (by decide)]
  decide +kernel

private def gapCells : List (ℕ × ℕ) :=
  [(4, 15),
   (16, 26),
   (27, 48),
   (49, 80),
   (81, 124),
   (125, 168),
   (169, 242),
   (243, 342),
   (343, 360),
   (361, 511),
   (512, 624),
   (625, 840),
   (841, 1330),
   (1331, 1848),
   (1849, 2208),
   (2209, 2808),
   (2809, 3720),
   (3721, 5040),
   (5041, 6858),
   (6859, 10200),
   (10201, 14640),
   (14641, 22200),
   (22201, 32040),
   (32041, 50652),
   (50653, 76728),
   (76729, 120408),
   (120409, 187488),
   (187489, 310248),
   (310249, 493038),
   (493039, 822648),
   (822649, 1371240),
   (1371241, 2343960),
   (2343961, 4068288),
   (4068289, 7198488),
   (7198489, 12823560),
   (12823561, 16777216)]

private theorem gapCells_valid : GapCellsValid 4 gapCells := by
  refine ⟨rfl, by decide, gapCell0, ?_⟩
  refine ⟨rfl, by decide, gapCell1, ?_⟩
  refine ⟨rfl, by decide, gapCell2, ?_⟩
  refine ⟨rfl, by decide, gapCell3, ?_⟩
  refine ⟨rfl, by decide, gapCell4, ?_⟩
  refine ⟨rfl, by decide, gapCell5, ?_⟩
  refine ⟨rfl, by decide, gapCell6, ?_⟩
  refine ⟨rfl, by decide, gapCell7, ?_⟩
  refine ⟨rfl, by decide, gapCell8, ?_⟩
  refine ⟨rfl, by decide, gapCell9, ?_⟩
  refine ⟨rfl, by decide, gapCell10, ?_⟩
  refine ⟨rfl, by decide, gapCell11, ?_⟩
  refine ⟨rfl, by decide, gapCell12, ?_⟩
  refine ⟨rfl, by decide, gapCell13, ?_⟩
  refine ⟨rfl, by decide, gapCell14, ?_⟩
  refine ⟨rfl, by decide, gapCell15, ?_⟩
  refine ⟨rfl, by decide, gapCell16, ?_⟩
  refine ⟨rfl, by decide, gapCell17, ?_⟩
  refine ⟨rfl, by decide, gapCell18, ?_⟩
  refine ⟨rfl, by decide, gapCell19, ?_⟩
  refine ⟨rfl, by decide, gapCell20, ?_⟩
  refine ⟨rfl, by decide, gapCell21, ?_⟩
  refine ⟨rfl, by decide, gapCell22, ?_⟩
  refine ⟨rfl, by decide, gapCell23, ?_⟩
  refine ⟨rfl, by decide, gapCell24, ?_⟩
  refine ⟨rfl, by decide, gapCell25, ?_⟩
  refine ⟨rfl, by decide, gapCell26, ?_⟩
  refine ⟨rfl, by decide, gapCell27, ?_⟩
  refine ⟨rfl, by decide, gapCell28, ?_⟩
  refine ⟨rfl, by decide, gapCell29, ?_⟩
  refine ⟨rfl, by decide, gapCell30, ?_⟩
  refine ⟨rfl, by decide, gapCell31, ?_⟩
  refine ⟨rfl, by decide, gapCell32, ?_⟩
  refine ⟨rfl, by decide, gapCell33, ?_⟩
  refine ⟨rfl, by decide, gapCell34, ?_⟩
  refine ⟨rfl, by decide, gapCell35, ?_⟩
  trivial

private theorem gapCells_end : cellsEnd 4 gapCells = 16777217 := by decide +kernel

/-- Each interval uses the certified upper log sum at its right endpoint. -/
private theorem finiteGap {x : ℝ} (hx : 0 < x) (hxmax : x ≤ 16777216) :
    psi x - theta x < (1426193289214 / 1000000000000 : ℝ) * Real.sqrt x := by
  by_cases hs : x < 4
  · change mangoldtSummatory x - primeThetaSummatory x < _
    rw [mangoldt_primeTheta_gap_zero_below_four hs]
    positivity
  have hn : ⌊x⌋₊ ≤ 16777216 := Nat.floor_le_of_le (by exact hxmax)
  have h4 : 4 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx.le).mpr (by simpa using le_of_not_gt hs)
  obtain ⟨a, b, ha, hb, hsq⟩ := gapCells_cover gapCells_valid h4 (by rw [gapCells_end]; omega)
  have h := gap_upper_at validLogs logRows_nodup logRows_cover hn hb
  rw [← mangoldtSummatory_eq_primePowerPsi, ← primeThetaSummatory_eq_primePowerTheta] at h
  have hsqR : (1000000000000 : ℝ) ^ 2 * (upperAt logRows b : ℝ) ^ 2 < 1426193289214 ^ 2 * (a : ℝ) * 10 ^ 36 := by
    exact_mod_cast hsq
  have haR : (a : ℝ) ≤ x := (show (a : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast ha).trans
    (Nat.floor_le hx.le)
  change mangoldtSummatory x - primeThetaSummatory x < _
  by_contra! hnot
  have hup : 1426193289214 * Real.sqrt x * 10 ^ 18 ≤ 1000000000000 * (upperAt logRows b : ℝ) := by
    linarith only [h, hnot]
  have hsq' := mul_self_le_mul_self
    (by positivity : 0 ≤ 1426193289214 * Real.sqrt x * (10 : ℝ) ^ 18) hup
  nlinarith only [hsqR, hsq', haR, Real.sq_sqrt hx.le]

private theorem countCuts (l : ℕ) :
    (∑ k ∈ Finset.Icc 2 20, if k ≤ l then (1 : ℝ) else 0) = ((min 20 l - 1 : ℕ) : ℝ) := by
  have hfilter : (Finset.Icc 2 20).filter (fun k : ℕ => k ≤ l) = Finset.Icc 2 (min 20 l) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff, and_assoc]
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  congr 1

/-- Count the powers with exponents 2 through 20 separately. The remaining
number of powers of a prime is at most `log x / log 2 - 20`. -/
private theorem gap_le_extendedCuts {x : ℝ} (hx : 1 ≤ x) :
    mangoldtSummatory x - primeThetaSummatory x ≤
      (∑ k ∈ Finset.Icc 2 20, powerCut ⌊x⌋₊ k) +
        (Real.log x / Real.log 2 - 20) * powerCut ⌊x⌋₊ 21 := by
  have hx0 : 0 ≤ x := by linarith
  have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log
    (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega)) (Nat.floor_le hx0)
  let t := Real.log x / Real.log 2
  let P := (Finset.range (Nat.sqrt ⌊x⌋₊ + 1)).filter Nat.Prime
  have hterm (p : ℕ) (hp : p ∈ P) :
      ((Nat.log p ⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤
      (∑ k ∈ Finset.Icc 2 20, if k ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0) +
        (t - 20) * (if 21 ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0) := by
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have h2p : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hm := PrimePowerSeparation.prime_log_multiplicity_le hn hp'
    have hlogp : (Nat.log p ⌊x⌋₊ : ℝ) ≤ t := by
      apply (le_div_iff₀ hl2).mpr
      exact (mul_le_mul_of_nonneg_left h2p (Nat.cast_nonneg _)).trans (hm.trans hln)
    have hweights (l : ℕ) (hl : (l : ℝ) ≤ t) : ((l - 1 : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.Icc 2 20, if k ≤ l then (1 : ℝ) else 0) +
          (if 21 ≤ l then t - 20 else 0) := by
      rw [countCuts]
      by_cases h : 21 ≤ l
      · rw [if_pos h, min_eq_left (by omega : 20 ≤ l), Nat.cast_sub (by omega : 1 ≤ l)]
        norm_num
        linarith only [hl]
      · simp [h, min_eq_right (by omega : l ≤ 20)]
    simpa only [add_mul, Finset.sum_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero] using
      mul_le_mul_of_nonneg_right (hweights _ hlogp) hlp
  rw [mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
    PrimePowerSeparation.psi_sub_theta]
  change (∑ p ∈ P, ((Nat.log p ⌊x⌋₊ - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ _
  apply (Finset.sum_le_sum hterm).trans_eq
  change P.sum (fun p => (Finset.Icc (2 : ℕ) 20).sum (fun k =>
      if k ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0) +
      (t - 20) * (if 21 ≤ Nat.log p ⌊x⌋₊ then Real.log (p : ℝ) else 0)) =
    (Finset.Icc (2 : ℕ) 20).sum (fun k =>
      (P.filter (fun p => k ≤ Nat.log p ⌊x⌋₊)).sum (fun p => Real.log (p : ℝ))) +
      (t - 20) * (P.filter (fun p => 21 ≤ Nat.log p ⌊x⌋₊)).sum (fun p => Real.log (p : ℝ))
  simp only [Finset.sum_filter, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem rootAnchorBound {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (ht : 1 ≤ (2 : ℝ) ^ (12 * (k - 2)) * c ^ k) :
    Real.exp ((2 * (k : ℝ)⁻¹ - 1) * (12 * Real.log 2)) ≤ c := by
  by_contra! h
  have hpow := pow_lt_pow_left₀ (n := k) h hc (by omega : k ≠ 0)
  rw [← Real.exp_nat_mul] at hpow
  have he : (k : ℝ) * ((2 * (k : ℝ)⁻¹ - 1) * (12 * Real.log 2)) =
      -Real.log ((2 : ℝ) ^ (12 * (k - 2))) := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_sub hk]
    norm_num only [Nat.cast_ofNat]
    field_simp [hk0]
    ring
  rw [he, Real.exp_neg, Real.exp_log (by positivity)] at hpow
  exact (not_lt_of_ge ((inv_le_iff_one_le_mul₀' (by positivity)).mpr ht)) hpow

private theorem shiftedLinearExpTail {w w₀ b a : ℝ} (hb : b ≤ w₀) (hw : w₀ ≤ w)
    (ha : 1 ≤ a * (w₀ - b)) :
    (w - b) * Real.exp (-a * w) ≤ (w₀ - b) * Real.exp (-a * w₀) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * (w - w₀))) (sub_nonneg.mpr hb)
  have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hw)
  have h : w - b ≤ (w₀ - b) * Real.exp (a * (w - w₀)) := by
    nlinarith only [he, hh]
  calc
    _ ≤ ((w₀ - b) * Real.exp (a * (w - w₀))) * Real.exp (-a * w) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 1; ring

private theorem theta_linear_cascade (u : ℝ) (hu : 0 ≤ u) :
    primeThetaSummatory u ≤ (28/25 : ℝ) * u := by
  have hr (n : ℕ) : Finset.range (n+1) = Finset.Icc 0 n := by
    ext y
    simp [Nat.lt_succ_iff]
  unfold primeThetaSummatory
  rw [hr, ← Chebyshev.theta_eq_sum_Icc]
  exact (Chebyshev.theta_le_psi u).trans (CascadeChebyshev.psi_linear hu)

private theorem largeGap {x : ℝ} (hx : (4096 : ℝ) ^ 2 < x) :
    psi x - theta x < (1426193289214 / 1000000000000 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  let z := Real.sqrt x
  let w := Real.log z
  let w₀ : ℝ := 12 * Real.log 2
  let w₁ : ℝ := (20 / 2) * Real.log 2
  let t := Real.log x / Real.log 2 - 20
  let q (k : ℝ) := Real.exp ((2 * k⁻¹ - 1) * w)
  have hz : 4096 < z := (Real.lt_sqrt (by norm_num)).mpr hx
  have hz0 : 0 < z := by linarith
  have hw : w₀ ≤ w := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4096) hz.le
    rw [show (4096 : ℝ) = 2^12 by norm_num, Real.log_pow] at h
    exact h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxe : Real.log x = 2 * w := by dsimp [w, z]; rw [Real.log_sqrt hx0.le]; ring
  have hze : z = Real.exp w := (Real.exp_log hz0).symm
  have hroot (k : ℝ) : x ^ (k⁻¹) = z * q k := by
    dsimp [q]
    rw [Real.rpow_def_of_pos hx0, hxe, hze, ← Real.exp_add]
    congr 1
    ring
  have ht : t = (2 / Real.log 2) * (w - w₁) := by
    dsimp [t, w₁]
    rw [hxe]
    field_simp [hl2.ne'] <;> ring
  have hshift : w₁ ≤ w₀ := by dsimp [w₁, w₀]; linarith only [hl2]
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hshift.trans hw))
  have cutBound (k : ℕ) (hk : 2 ≤ k) :
      powerCut ⌊x⌋₊ k ≤ ((28/25 : ℝ) * z) * q k := by
    have hn : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr (by norm_num; linarith)
    have h := (powerCut_root_upper hn (by omega : 0 < k) (Nat.floor_le hx0.le)).trans
      (theta_linear_cascade _ (Real.rpow_nonneg hx0.le _))
    rw [hroot] at h
    exact h.trans_eq (by ring)
  have hsum := Finset.sum_le_sum (s := Finset.Icc 2 20)
    (fun k hk => cutBound k (Finset.mem_Icc.mp hk).1)
  rw [← Finset.mul_sum] at hsum
  have htail := mul_le_mul_of_nonneg_left (cutBound 21 (by decide)) ht0
  have hq (k : ℕ) (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
      (htest : 1 ≤ (2 : ℝ) ^ (12 * (k - 2)) * c ^ k) : q k ≤ c := by
    have hcoef : 2 * (k : ℝ)⁻¹ - 1 ≤ 0 := by
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hpos : (0 : ℝ) < k := by linarith
      have hi := (div_le_iff₀ hpos).mpr (show (2 : ℝ) ≤ 1 * k by simpa using hkR)
      simpa only [div_eq_mul_inv, sub_nonpos] using hi
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw hcoef)).trans
      (rootAnchorBound hk hc htest)
  have h2 : q 2 = 1 := by norm_num [q]
  have h3 := hq 3 (by decide) (show 0 ≤ (62500 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h4 := hq 4 (by decide) (show 0 ≤ (15625 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h5 := hq 5 (by decide) (show 0 ≤ (6802 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h6 := hq 6 (by decide) (show 0 ≤ (3907 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h7 := hq 7 (by decide) (show 0 ≤ (2629 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h8 := hq 8 (by decide) (show 0 ≤ (1954 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h9 := hq 9 (by decide) (show 0 ≤ (1551 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h10 := hq 10 (by decide) (show 0 ≤ (1289 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h11 := hq 11 (by decide) (show 0 ≤ (1108 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h12 := hq 12 (by decide) (show 0 ≤ (977 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h13 := hq 13 (by decide) (show 0 ≤ (878 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h14 := hq 14 (by decide) (show 0 ≤ (802 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h15 := hq 15 (by decide) (show 0 ≤ (741 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h16 := hq 16 (by decide) (show 0 ≤ (691 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h17 := hq 17 (by decide) (show 0 ≤ (650 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h18 := hq 18 (by decide) (show 0 ≤ (616 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h19 := hq 19 (by decide) (show 0 ≤ (586 / 1000000 : ℝ) by norm_num) (by norm_num)
  have h20 := hq 20 (by decide) (show 0 ≤ (561 / 1000000 : ℝ) by norm_num) (by norm_num)
  have hqsum : (∑ k ∈ Finset.Icc (2 : ℕ) 20, q (k : ℝ)) ≤ 1 + 103867 / 1000000 := by
    rw [show Finset.Icc 2 20 =
      ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} : Finset ℕ) by decide]
    norm_num [Finset.sum_insert]
    linarith only [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  have hweighted : t * q 21 ≤ 2160 / 1000000 := by
    have h := shiftedLinearExpTail (a := 19/21) hshift hw (by
      dsimp [w₀, w₁]; linarith only [Real.log_two_gt_d9])
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / Real.log 2 by positivity)
    have hq21 : q 21 = Real.exp (-(19/21 : ℝ) * w) := by dsimp [q]; congr 1; ring
    have ha := rootAnchorBound (k := 21) (by decide)
      (show 0 ≤ (540 / 1000000 : ℝ) by norm_num) (by norm_num)
    change Real.exp ((2 * (21 : ℝ)⁻¹ - 1) * w₀) ≤ _ at ha
    rw [show (2 * (21 : ℝ)⁻¹ - 1) * w₀ = -(19/21 : ℝ) * w₀ by ring] at ha
    have hv : (2 / Real.log 2) * (w₀ - w₁) = 4 := by
      dsimp [w₀, w₁]; field_simp [hl2.ne']; ring
    rw [ht, hq21]
    calc
      _ = (2 / Real.log 2) * ((w - w₁) * Real.exp (-(19/21 : ℝ) * w)) := by ring
      _ ≤ _ := hm
      _ = 4 * Real.exp (-(19/21 : ℝ) * w₀) := by rw [← mul_assoc, hv]
      _ ≤ _ := by linarith
  have hcombined := mul_le_mul_of_nonneg_left (add_le_add hqsum hweighted)
    (show 0 ≤ (28/25 : ℝ) * z by positivity)
  have hgap := gap_le_extendedCuts (show 1 ≤ x by linarith)
  have hc : (28/25 : ℝ) * (1 + 103867 / 1000000 + 2160 / 1000000) < 1426193289214 / 1000000000000 := by norm_num
  change mangoldtSummatory x - primeThetaSummatory x < (1426193289214 / 1000000000000 : ℝ) * z
  change mangoldtSummatory x - primeThetaSummatory x ≤
    (∑ k ∈ Finset.Icc (2 : ℕ) 20, powerCut ⌊x⌋₊ k) + t * powerCut ⌊x⌋₊ 21 at hgap
  norm_num only [Nat.cast_ofNat] at htail hsum
  calc
    _ ≤ ((28/25 : ℝ) * z) * (∑ k ∈ Finset.Icc (2 : ℕ) 20, q (k : ℝ)) +
        t * (((28/25 : ℝ) * z) * q 21) := hgap.trans (add_le_add hsum htail)
    _ = ((28/25 : ℝ) * z) * ((∑ k ∈ Finset.Icc (2 : ℕ) 20, q (k : ℝ)) + t * q 21) := by ring
    _ ≤ ((28/25 : ℝ) * z) * (1 + 103867 / 1000000 + 2160 / 1000000) := hcombined
    _ < _ := by convert mul_lt_mul_of_pos_right hc hz0 using 1 <;> ring

end SprintChebyshev

theorem chebyshev_psi_theta_bound {x : ℝ} (hx : 0 < x) :
    0 ≤ SprintChebyshev.psi x - SprintChebyshev.theta x ∧
      SprintChebyshev.psi x - SprintChebyshev.theta x < (1426193289214 / 1000000000000 : ℝ) * Real.sqrt x := by
  refine ⟨JacobsthalFormal.mangoldt_primeTheta_gap_nonneg x, ?_⟩
  by_cases h : x ≤ 16777216
  · exact SprintChebyshev.finiteGap hx h
  · apply SprintChebyshev.largeGap
    norm_num
    exact lt_of_not_ge h


namespace SharpBounds.ChebyshevPsiTheta

noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)

def HasChebyshevGapCoeff (C : ℚ) : Prop :=
  0 < C ∧
  ∀ x : ℝ, 0 < x →
    0 ≤ chebyshevPsi x - chebyshevTheta x ∧
    chebyshevPsi x - chebyshevTheta x < (C : ℝ) * Real.sqrt x

end SharpBounds.ChebyshevPsiTheta

private theorem sumRange_eq_sumIcc (n : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) :
    (∑ i ∈ Finset.range (n + 1), f i) = ∑ i ∈ Finset.Icc 1 n, f i := by
  symm
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · intro i hi hnot
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hi0 : i = 0 := by
      by_contra h0
      exact hnot (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
    simpa [hi0] using hf


theorem SharpBounds.target_bound : SharpBounds.ChebyshevPsiTheta.HasChebyshevGapCoeff (1426193289214 / 1000000000000 : ℚ) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  have h := chebyshev_psi_theta_bound hx
  unfold SprintChebyshev.psi SprintChebyshev.theta JacobsthalFormal.mangoldtSummatory
    JacobsthalFormal.primeThetaSummatory at h
  unfold SharpBounds.ChebyshevPsiTheta.chebyshevPsi SharpBounds.ChebyshevPsiTheta.chebyshevTheta
  simp only [Finset.sum_filter] at h ⊢
  rw [sumRange_eq_sumIcc ⌊x⌋₊ _ (by simp), sumRange_eq_sumIcc ⌊x⌋₊ _ (by simp)] at h
  norm_num at h ⊢
  exact h

namespace SharpBounds.ChebyshevPsiTheta

theorem target_bound : HasChebyshevGapCoeff ((713096644607 : ℚ) / 500000000000) := by
  rw [show ((713096644607 : ℚ) / 500000000000) = (1426193289214 / 1000000000000 : ℚ) by norm_num]
  exact SharpBounds.target_bound

end SharpBounds.ChebyshevPsiTheta

set_option pp.fullNames true in
#print axioms SharpBounds.ChebyshevPsiTheta.target_bound
end

namespace SharpBounds.ChebyshevPsiTheta

open JacobsthalFormal

private theorem certified_log_lower (p a : ℕ)
    (hc : (sharpLogPosNat p).any (fun v => decide (a ≤ v.lo)) = true) :
    (a : ℝ) ≤ Real.log (p : ℝ) * 10^18 := by
  cases h : sharpLogPosNat p with
  | none => simp [h] at hc
  | some v =>
    have ha : a ≤ v.lo := by simpa [h] using hc
    have haR : (a : ℝ) ≤ v.lo := by exact_mod_cast ha
    have hb := (encloses_sharpLogPosNat h).1
    change (v.lo : ℝ) ≤ Real.log (p : ℝ) * 1000000000000000000 at hb
    calc
      _ ≤ _ := haR.trans hb
      _ = _ := by norm_num

/-- The smaller twelve-decimal coefficient fails at x = 361. -/
theorem coefficient_below_peak_fails :
    ¬ HasChebyshevGapCoeff (1426193289213 / 1000000000000 : ℚ) := by
  intro ht
  have h := (ht.2 361 (by norm_num)).2
  have hs : Real.sqrt (361 : ℝ) = 19 := by
    rw [show (361 : ℝ) = 19 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hg : chebyshevPsi 361 - chebyshevTheta 361 =
      7 * Real.log 2 + 4 * Real.log 3 + 2 * Real.log 5 + 2 * Real.log 7 +
        Real.log 11 + Real.log 13 + Real.log 17 + Real.log 19 := by
    have hbridge : chebyshevPsi 361 - chebyshevTheta 361 =
        mangoldtSummatory 361 - primeThetaSummatory 361 := by
      unfold chebyshevPsi chebyshevTheta mangoldtSummatory primeThetaSummatory
      simp only [Finset.sum_filter]
      rw [sumRange_eq_sumIcc _ _ (by simp), sumRange_eq_sumIcc _ _ (by simp)]
    rw [hbridge, mangoldtSummatory_eq_primePowerPsi, primeThetaSummatory_eq_primePowerTheta,
      PrimePowerSeparation.psi_sub_theta, show ⌊(361 : ℝ)⌋₊ = 361 by norm_num]
    rw [show (Finset.range (Nat.sqrt 361 + 1)).filter Nat.Prime =
      ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) by decide +kernel]
    norm_num [Finset.sum_insert,
      show Nat.log 2 361 = 8 by decide, show Nat.log 3 361 = 5 by decide,
      show Nat.log 5 361 = 3 by decide, show Nat.log 7 361 = 3 by decide,
      show Nat.log 11 361 = 2 by decide, show Nat.log 13 361 = 2 by decide,
      show Nat.log 17 361 = 2 by decide, show Nat.log 19 361 = 2 by decide]
    <;> ring
  have hl2 := certified_log_lower 2 693147180559845349 (by decide +kernel)
  have hl3 := certified_log_lower 3 1098612288668009757 (by decide +kernel)
  have hl5 := certified_log_lower 5 1609437912434000467 (by decide +kernel)
  have hl7 := certified_log_lower 7 1945910149055213425 (by decide +kernel)
  have hl11 := certified_log_lower 11 2397895272798270691 (by decide +kernel)
  have hl13 := certified_log_lower 13 2564949357461436898 (by decide +kernel)
  have hl17 := certified_log_lower 17 2833213344056116255 (by decide +kernel)
  have hl19 := certified_log_lower 19 2944438979166340629 (by decide +kernel)
  rw [hs, hg] at h
  norm_num at h hl2 hl3 hl5 hl7 hl11 hl13 hl17 hl19
  linarith only [h, hl2, hl3, hl5, hl7, hl11, hl13, hl17, hl19]

end SharpBounds.ChebyshevPsiTheta
