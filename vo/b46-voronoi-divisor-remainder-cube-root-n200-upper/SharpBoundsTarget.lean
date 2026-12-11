/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b46-voronoi-divisor-remainder-cube-root-n200-upper/ (or sharded slices/vo/b46-voronoi-divisor-remainder-cube-root-n200-upper/; exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- From the CrowdSharp Euler–Mascheroni enclosure, ChebyshevLogCertificate.lean.
section

/-! Fixed-point logarithm certificates from EulerCellRH. The evaluator uses
integer intervals and the soundness proof encloses the Mathlib real logarithm. -/
set_option autoImplicit false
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

-- From the CrowdSharp Euler–Mascheroni enclosure, GammaHarmonicCertificate.lean.
section

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

def harmonicAccEval (start : ℕ) : ℕ → NIV → Option NIV
  | 0, v => some v
  | count+1, v => do
    let f ← NIV.frac 1 (start+1)
    harmonicAccEval (start+1) count (NIV.add v f)

noncomputable section

theorem encloses_harmonicAccEval {start count : ℕ} {v out : NIV}
    (hv : Encloses v (harmonic start : ℝ))
    (hev : harmonicAccEval start count v = some out) :
    Encloses out (harmonic (start + count) : ℝ) := by
  induction count generalizing start v with
  | zero =>
    simp only [harmonicAccEval, Option.some.injEq] at hev
    subst out
    simpa using hv
  | succ count ih =>
    simp only [harmonicAccEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hev
    rcases hev with ⟨f, hf, he⟩
    have hnext : Encloses (NIV.add v f) (harmonic (start + 1) : ℝ) := by
      have h := encloses_add hv (encloses_frac hf)
      rw [harmonic_succ]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one, one_div] using h
    have h := ih hnext he
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

def eulerMidSeq (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n - 1 / (2 * n)

end
end JacobsthalFormal
end

-- From the CrowdSharp Euler–Mascheroni enclosure, JacobsthalFormal/EulerGammaCertificatesV233.lean.
section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace JacobsthalFormal
open JacobsthalLean

theorem gammaH8192_step0_checked : harmonicAccEval 0 1024 ⟨0, 0⟩ = some ⟨7509175672278133358, 7509175672278134352⟩ := by decide +kernel

theorem gammaH8192_step1_checked : harmonicAccEval 1024 1024 ⟨7509175672278133358, 7509175672278134352⟩ = some ⟨8202078771817715825, 8202078771817717838⟩ := by decide +kernel

theorem gammaH8192_step2_checked : harmonicAccEval 2048 1024 ⟨8202078771817715825, 8202078771817717838⟩ = some ⟨8607462510755443169, 8607462510755446204⟩ := by decide +kernel

theorem gammaH8192_step3_checked : harmonicAccEval 3072 1024 ⟨8607462510755443169, 8607462510755446204⟩ = some ⟨8895103896966320877, 8895103896966324932⟩ := by decide +kernel

theorem gammaH8192_step4_checked : harmonicAccEval 4096 1024 ⟨8895103896966320877, 8895103896966324932⟩ = some ⟨9118223036006169456, 9118223036006174533⟩ := by decide +kernel

theorem gammaH8192_step5_checked : harmonicAccEval 5120 1024 ⟨9118223036006169456, 9118223036006174533⟩ = some ⟨9300528317729791852, 9300528317729797953⟩ := by decide +kernel

theorem gammaH8192_step6_checked : harmonicAccEval 6144 1024 ⟨9300528317729791852, 9300528317729797953⟩ = some ⟨9454667372398686358, 9454667372398693481⟩ := by decide +kernel

theorem gammaH8192_step7_checked : harmonicAccEval 7168 1024 ⟨9454667372398686358, 9454667372398693481⟩ = some ⟨9588190046095304421, 9588190046095312566⟩ := by decide +kernel

def gammaH8192Iv : NIV := ⟨9588190046095304421, 9588190046095312566⟩
def gammaMid8192Iv : NIV := ⟨577215663659764884, 577215663659773848⟩

def gammaMid8192Eval : Option NIV := do
  let l ← sharpLogPosNat 8192
  let s ← NIV.subChecked gammaH8192Iv l
  let f ← NIV.frac 1 16384
  NIV.subChecked s f

theorem gammaMid8192_checked : gammaMid8192Eval = some gammaMid8192Iv := by decide +kernel

end JacobsthalFormal
end

-- From the CrowdSharp Euler–Mascheroni enclosure, BrunTitchmarsh/AcceleratedGamma.lean.
section

/-! Adapted from Oppermann Pass 17, GammaEnclosure.lean.
Accelerated harmonic bounds for the Euler--Mascheroni constant.
The correction terms and their validity are proved, not assumed. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def gammaStep (t : ℝ) : ℝ :=
  t/2+(1/2)*(t/(1+t))+(1/12)*(t/(1+t))^2-t^2/12
noncomputable def gammaErrorUpper (t : ℝ) : ℝ := Real.log (1+t)-gammaStep t
noncomputable def gammaErrorLower (t : ℝ) : ℝ :=
  (t^4-(t/(1+t))^4)/120-gammaErrorUpper t

theorem gammaErrorUpper_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gammaErrorUpper (t^4/(6*(1+t)^3)) t := by
  have hn : 1+t ≠ 0 := by positivity
  have hi := hasDerivAt_id t
  have ha := hi.const_add 1
  have hr := hi.div ha hn
  have hs := (((hi.div_const 2).add (hr.const_mul (1/2))).add
    ((hr.pow 2).const_mul (1/12))).sub ((hi.pow 2).div_const 12)
  convert (ha.log hn).sub hs using 1
  · funext x
    rfl
  · simp only [id_eq, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
    norm_num
    field_simp [hn] <;> ring

theorem gammaErrorLower_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt gammaErrorLower (t^6*(t^2+5*t+5)/(30*(1+t)^5)) t := by
  have hn : 1+t ≠ 0 := by positivity
  have hi := hasDerivAt_id t
  have hr := hi.div (hi.const_add 1) hn
  convert (((hi.pow 4).sub (hr.pow 4)).div_const 120).sub (gammaErrorUpper_deriv ht) using 1
  · funext x
    rfl
  · simp only [id_eq, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply]
    norm_num
    field_simp [hn] <;> ring

theorem gammaErrorUpper_pos {t : ℝ} (ht : 0 < t) : 0 < gammaErrorUpper t := by
  have hmono : StrictMonoOn gammaErrorUpper (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x hx
      exact (gammaErrorUpper_deriv hx).continuousAt.continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by simpa using hx
      rw [(gammaErrorUpper_deriv hxpos.le).deriv]
      positivity
  have h := hmono (by simp) ht.le ht
  simpa [gammaErrorUpper, gammaStep] using h

theorem gammaErrorLower_pos {t : ℝ} (ht : 0 < t) : 0 < gammaErrorLower t := by
  have hmono : StrictMonoOn gammaErrorLower (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x hx
      exact (gammaErrorLower_deriv hx).continuousAt.continuousWithinAt
    · intro x hx
      have hxpos : 0 < x := by simpa using hx
      rw [(gammaErrorLower_deriv hxpos.le).deriv]
      positivity
  have h := hmono (by simp) ht.le ht
  simpa [gammaErrorLower, gammaErrorUpper, gammaStep] using h

noncomputable def gammaUpper (n : ℕ) : ℝ :=
  (harmonic n : ℝ)-Real.log n-(1/2)*(n : ℝ)⁻¹+(1/12)*((n : ℝ)⁻¹)^2
noncomputable def gammaLower (n : ℕ) : ℝ :=
  gammaUpper n-(1/120)*((n : ℝ)⁻¹)^4

theorem gammaUpper_step {n : ℕ} (hn : 0 < n) : gammaUpper (n+1) < gammaUpper n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have h := gammaErrorUpper_pos (inv_pos.mpr hnR)
  have he : Real.log (1+(n : ℝ)⁻¹) = Real.log ((n : ℝ)+1)-Real.log n := by
    rw [← Real.log_div hp hnR.ne']
    congr 1
    field_simp
  dsimp [gammaErrorUpper, gammaStep] at h
  rw [he] at h
  unfold gammaUpper
  rw [harmonic_succ]
  push_cast
  have hrat : (n : ℝ)⁻¹/(1+(n : ℝ)⁻¹) = ((n : ℝ)+1)⁻¹ := by field_simp
  rw [hrat] at h
  nlinarith

theorem gammaLower_step {n : ℕ} (hn : 0 < n) : gammaLower n < gammaLower (n+1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (n : ℝ)+1 ≠ 0 := by positivity
  have h := gammaErrorLower_pos (inv_pos.mpr hnR)
  have he : Real.log (1+(n : ℝ)⁻¹) = Real.log ((n : ℝ)+1)-Real.log n := by
    rw [← Real.log_div hp hnR.ne']
    congr 1
    field_simp
  dsimp [gammaErrorLower, gammaErrorUpper, gammaStep] at h
  rw [he] at h
  unfold gammaLower gammaUpper
  rw [harmonic_succ]
  push_cast
  have hrat : (n : ℝ)⁻¹/(1+(n : ℝ)⁻¹) = ((n : ℝ)+1)⁻¹ := by field_simp
  rw [hrat] at h
  nlinarith

theorem gammaUpper_tendsto : Tendsto gammaUpper atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_harmonic_sub_log.sub (hi.const_mul (1/2))).add
    ((hi.pow 2).const_mul (1/12))
  convert h using 1 <;> first | rfl | (funext t; rfl) | norm_num

theorem gammaLower_tendsto : Tendsto gammaLower atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  convert gammaUpper_tendsto.sub ((hi.pow 4).const_mul (1/120)) using 1 <;> first | rfl | (funext t; rfl) | norm_num

theorem gamma_accelerated_squeeze (n : ℕ) :
    gammaLower (n+1) ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ gammaUpper (n+1) := by
  have hm : StrictMono (fun n : ℕ => gammaLower (n+1)) :=
    strictMono_nat_of_lt_succ (fun n => gammaLower_step (Nat.succ_pos n))
  have ha : StrictAnti (fun n : ℕ => gammaUpper (n+1)) :=
    strictAnti_nat_of_succ_lt (fun n => gammaUpper_step (Nat.succ_pos n))
  exact ⟨hm.monotone.ge_of_tendsto (gammaLower_tendsto.comp (tendsto_add_atTop_nat 1)) n,
    ha.antitone.le_of_tendsto (gammaUpper_tendsto.comp (tendsto_add_atTop_nat 1)) n⟩

theorem euler_gamma_enclosure :
    (57721565/10^8 : ℝ) < Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant < 57721568/10^8 := by
  have h := gamma_accelerated_squeeze 31
  have hlog : Real.log (32 : ℝ) = 5*Real.log 2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    norm_num
  norm_num [gammaLower, gammaUpper, harmonic, Finset.sum_range_succ] at h
  rw [hlog] at h
  have h2 := Real.log_two_near_10
  obtain ⟨ha,hb⟩ := abs_le.mp h2
  constructor <;> linarith

end BrunTitchmarsh
end

-- From the CrowdSharp Euler–Mascheroni enclosure, BrunTitchmarsh/EulerGamma47.lean.
section

namespace BrunTitchmarsh
open JacobsthalFormal JacobsthalLean
set_option Elab.async false
set_option maxHeartbeats 3200000

theorem gammaH8192_sound47 : Encloses gammaH8192Iv (harmonic 8192 : ℝ) := by
  have h0 : Encloses (NIV.ofNat 0) (harmonic 0 : ℝ) := by simpa using encloses_ofNat 0
  have h1 := encloses_harmonicAccEval (start := 0) (count := 1024) h0 gammaH8192_step0_checked
  have h2 := encloses_harmonicAccEval (start := 1024) (count := 1024) h1 gammaH8192_step1_checked
  have h3 := encloses_harmonicAccEval (start := 2048) (count := 1024) h2 gammaH8192_step2_checked
  have h4 := encloses_harmonicAccEval (start := 3072) (count := 1024) h3 gammaH8192_step3_checked
  have h5 := encloses_harmonicAccEval (start := 4096) (count := 1024) h4 gammaH8192_step4_checked
  have h6 := encloses_harmonicAccEval (start := 5120) (count := 1024) h5 gammaH8192_step5_checked
  have h7 := encloses_harmonicAccEval (start := 6144) (count := 1024) h6 gammaH8192_step6_checked
  have h8 := encloses_harmonicAccEval (start := 7168) (count := 1024) h7 gammaH8192_step7_checked
  exact h8

theorem gammaMid8192_encloses47 : Encloses gammaMid8192Iv (eulerMidSeq 8192) := by
  have hc := gammaMid8192_checked
  unfold gammaMid8192Eval at hc
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨l, hl, s, hs, f, hf, ho⟩ := hc
  have hmid := encloses_sub (encloses_sub gammaH8192_sound47 (encloses_sharpLogPosNat hl) hs)
    (encloses_frac hf) ho
  simpa only [eulerMidSeq, Nat.cast_one, Nat.cast_ofNat,
    show (2 : ℝ)*8192=16384 by norm_num] using hmid

theorem euler_gamma_bounds47 :
    (577215664901523/1000000000000000 : ℝ) < Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant < (577215664901538/1000000000000000 : ℝ) := by
  have hm := gammaMid8192_encloses47
  have hg := gamma_accelerated_squeeze 8191
  change gammaLower 8192 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ gammaUpper 8192 at hg
  dsimp only [Encloses,gammaMid8192Iv,eulerMidSeq] at hm
  dsimp only [gammaLower,gammaUpper] at hg
  generalize (harmonic 8192 : ℝ)=H at hm hg
  norm_num [ivScale] at hm hg
  constructor <;> linarith [hm.1,hm.2,hg.1,hg.2]

end BrunTitchmarsh
end

namespace SharpBounds

/-- Normalized Voronoï Divisor Remainder max_{1≤N≤200} |∑_{n=1}^N d(n) − N(log N + 2γ − 1)| / N^{1/3} ≤ C (`max_{1 <= N <= 200} |D(N) - N*(log N + 2*gamma - 1)| / N^(1/3) <= C  (5/2 -> sharp 1.8184225...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N ∈ Finset.Icc 1 200, |(((Finset.Icc 1 N).sum (fun n => (Nat.divisors n).card) : ℕ) : ℝ) - (N : ℝ) * (Real.log (N : ℝ) + 2 * Real.eulerMascheroniConstant - 1)| / ((N : ℝ) ^ ((1 : ℝ) / 3)) ≤ C

end SharpBounds

namespace SharpBounds
open JacobsthalLean JacobsthalFormal

private def total (n : ℕ) := ((List.range' 1 n).map (fun d => n / d)).sum

private theorem floor_total (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, k.divisors.card) = total n := by
  have hI : Finset.Ioc 0 n = Finset.Icc 1 n := by ext; simp; omega
  have hsum : (∑ d ∈ Finset.Icc 1 n, n / d) = total n := by
    rw [Nat.Icc_eq_range']
    simp [total]
  simpa only [hI, ArithmeticFunction.sigma_zero_apply, hsum] using
    ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div n

-- Distances from both ends of the logarithm enclosure, in units of 10⁻¹⁸.
private def upperGap (n d : ℕ) (v : NIV) : ℤ :=
  (d + (n : ℤ)) * 10^18 - n * ((v.lo : ℤ) + 2 * 577215664901523000)

private def lowerGap (n d : ℕ) (v : NIV) : ℤ :=
  n * ((v.hi : ℤ) + 2 * 577215664901538000) - (d + (n : ℤ)) * 10^18

private def check (n : ℕ) : Bool :=
  match sharpLogPosNat n with
  | none => false
  | some v =>
    let limit : ℤ := n * 1818422548319000000 ^ 3
    decide (upperGap n (total n) v ^ 3 ≤ limit ∧ lowerGap n (total n) v ^ 3 ≤ limit)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
private theorem checks : (List.range 200).all (fun i => check (i+1)) = true := by
  decide +kernel

theorem target_bound : target_pred (1.818422548319) := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast h1
  have hc := List.all_eq_true.mp checks (n-1) (List.mem_range.mpr (by omega))
  simp only [show n - 1 + 1 = n by omega] at hc
  unfold check at hc
  cases hv : sharpLogPosNat n with
  | none => simp [hv] at hc
  | some v =>
    simp only [hv, decide_eq_true_eq] at hc
    let r : ℝ := (n : ℝ) ^ ((1:ℝ)/3)
    have hr : r ^ 3 = (n : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_mul_natCast hn'.le]
      norm_num
    have hr0 : 0 < r := Real.rpow_pos_of_pos hn' _
    have odd3 : Odd (3:ℕ) := by decide
    have cubebound (z : ℤ) (hz : z ^ 3 ≤ (n : ℤ) * 1818422548319000000 ^ 3) :
        (z : ℝ) ≤ 1818422548319000000 * r := by
      apply odd3.pow_le_pow.mp
      rw [mul_pow, hr, mul_comm]
      exact_mod_cast hz
    have hu := cubebound _ hc.1
    have hl := cubebound _ hc.2
    unfold upperGap at hu
    unfold lowerGap at hl
    push_cast at hu hl
    obtain ⟨hlo,hhi⟩ := encloses_sharpLogPosNat hv
    norm_num [ivScale] at hlo hhi
    obtain ⟨hglo,hghi⟩ := BrunTitchmarsh.euler_gamma_bounds47
    apply (div_le_iff₀ hr0).mpr
    rw [floor_total]
    change |(total n : ℝ) - n * (Real.log n + 2 * Real.eulerMascheroniConstant - 1)| ≤ _ * r
    apply abs_le.mpr
    constructor
    · linarith [mul_le_mul_of_nonneg_left hhi hn'.le,
        mul_le_mul_of_nonneg_left hghi.le hn'.le]
    · linarith [mul_le_mul_of_nonneg_left hlo hn'.le,
        mul_le_mul_of_nonneg_left hglo.le hn'.le]

end SharpBounds

#print axioms SharpBounds.target_bound
