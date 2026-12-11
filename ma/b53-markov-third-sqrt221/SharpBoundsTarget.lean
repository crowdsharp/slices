module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b53-markov-third-sqrt221/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Lagrange Constant of `(9+√221)/10`:
    for every `ε > 0`, there exists `Q0` such that for all `q ≥ Q0` and `p : ℤ`,
    `1 / ((C + ε) * q²) ≤ |((9 + Real.sqrt 221) / 10) - p / q|`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ Q0 : ℕ, ∀ (p : ℤ) (q : ℕ),
    Q0 ≤ q → 1 / ((C + ε) * (q : ℝ) ^ 2) ≤ |((9 + Real.sqrt 221) / 10) - (p : ℝ) / (q : ℝ)|

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1486607 / 500000) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro ε hε
  let C : ℝ := 1486607/500000
  have hc : 0 < C := by norm_num [C]
  obtain ⟨N,hN⟩ := exists_nat_ge (1 + 1/(C*ε))
  refine ⟨N,?_⟩
  intro p q hq
  let s := Real.sqrt 221
  let x := (9+s)/10
  let y := (9-s)/10
  let r := (p:ℝ)/(q:ℝ)
  let I : ℤ := 5*p^2-9*p*(q:ℤ)-7*(q:ℤ)^2
  change 1/((C+ε)*(q:ℝ)^2) ≤ |x-r|
  have hs : s^2 = 221 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsirr : Irrational s := by dsimp only [s]; norm_num
  have ix : Irrational x := by
    simpa only [Nat.cast_ofNat,x] using (hsirr.natCast_add 9).div_natCast (show (10:ℕ) ≠ 0 by decide)
  have iy : Irrational y := by
    simpa only [Nat.cast_ofNat,y] using (hsirr.natCast_sub 9).div_natCast (show (10:ℕ) ≠ 0 by decide)
  have hqr : (N:ℝ) ≤ q := by exact_mod_cast hq
  have hce : 0 < C*ε := mul_pos hc hε
  have hnq : (1:ℝ) ≤ q := by
    have hd := div_nonneg (show (0:ℝ) ≤ 1 by norm_num) hce.le
    linarith only [hN,hqr,hd]
  have hq0 : (0:ℝ) < q := by linarith only [hnq]
  have hq2 : (0:ℝ) < (q:ℝ)^2 := sq_pos_of_pos hq0
  have hD : 0 < (C+ε)*(q:ℝ)^2 := mul_pos (add_pos hc hε) hq2
  have hB : 1 / ((C+ε)*(q:ℝ)^2) ≤ ε := by
    apply (div_le_iff₀ hD).mpr
    have hqq : 1/(C*ε) ≤ (q:ℝ)^2 := by nlinarith only [hN,hqr,hnq,sq_nonneg ((q:ℝ)-1)]
    have he := (div_le_iff₀ hce).mp hqq
    nlinarith only [he, mul_nonneg (sq_nonneg (q:ℝ)) (sq_nonneg ε)]
  have hf : 5 * ((r-x)*(r-y)) = 5*r^2-9*r-7 := by
    dsimp only [x,y]
    nlinarith only [hs]
  have hI : (I:ℝ) = (q:ℝ)^2 * (5 * ((r-x)*(r-y))) := by
    rw [hf]
    dsimp only [I,r]
    push_cast
    field_simp [hq0.ne'] <;> ring
  have hnx : x ≠ r := by simpa only [Int.cast_natCast,r] using ix.ne_rational p (q:ℤ)
  have hny : y ≠ r := by simpa only [Int.cast_natCast,r] using iy.ne_rational p (q:ℤ)
  have hI0 : I ≠ 0 := by
    intro h
    have hz : (I:ℝ) = 0 := by exact_mod_cast h
    rw [hI] at hz
    exact (mul_ne_zero hq2.ne' (mul_ne_zero (by norm_num) (mul_ne_zero (sub_ne_zero.mpr hnx.symm)
      (sub_ne_zero.mpr hny.symm)))) hz
  have hd : (2*5*p-9*(q:ℤ))^2-221*(q:ℤ)^2 = (4*5)*I := by
    dsimp only [I]
    ring
  have hmod13 : (((2*5*p-9*(q:ℤ):ℤ) : ZMod 13)^2) = (20:ZMod 13) * (I : ZMod 13) := by
    have h := congrArg (fun t : ℤ => (t : ZMod 13)) hd
    have hz : (221 : ZMod 13) = 0 := by decide
    push_cast at h
    change (2*5*(p:ZMod 13)-9*((q:ℤ):ZMod 13))^2 -
      (221:ZMod 13) *((q:ℤ):ZMod 13)^2 = (4*5)*(I:ZMod 13) at h
    rw [hz,zero_mul,sub_zero] at h
    simpa only [show (2*5:ZMod 13) = 10 by rfl, show (4*5:ZMod 13) = 20 by rfl,
      Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using h
  have hmod17 : (((2*5*p-9*(q:ℤ):ℤ) : ZMod 17)^2) = (20:ZMod 17) * (I : ZMod 17) := by
    have h := congrArg (fun t : ℤ => (t : ZMod 17)) hd
    have hz : (221 : ZMod 17) = 0 := by decide
    push_cast at h
    change (2*5*(p:ZMod 17)-9*((q:ℤ):ZMod 17))^2 -
      (221:ZMod 17) *((q:ℤ):ZMod 17)^2 = (4*5)*(I:ZMod 17) at h
    rw [hz,zero_mul,sub_zero] at h
    simpa only [show (2*5:ZMod 17) = 10 by rfl, show (4*5:ZMod 17) = 20 by rfl,
      Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using h
  have hmin : (5:ℤ) ≤ |I| := by
    by_contra! hsmall
    obtain ⟨hL,hR⟩ := abs_lt.mp hsmall
    have hcases : I = -4 ∨ I = -3 ∨ I = -2 ∨ I = -1 ∨ I = 1 ∨ I = 2 ∨ I = 3 ∨ I = 4 := by omega
    rcases hcases with he | he | he | he | he | he | he | he
    · have hno : ∀ v : ZMod 13, v^2 ≠ (20:ZMod 13) * ((-4:ℤ): ZMod 13) := by decide
      exact hno _ (by rw [he] at hmod13; exact hmod13)
    · have hno : ∀ v : ZMod 13, v^2 ≠ (20:ZMod 13) * ((-3:ℤ): ZMod 13) := by decide
      exact hno _ (by rw [he] at hmod13; exact hmod13)
    · have hno : ∀ v : ZMod 17, v^2 ≠ (20:ZMod 17) * ((-2:ℤ): ZMod 17) := by decide
      exact hno _ (by rw [he] at hmod17; exact hmod17)
    · have hno : ∀ v : ZMod 13, v^2 ≠ (20:ZMod 13) * ((-1:ℤ): ZMod 13) := by decide
      exact hno _ (by rw [he] at hmod13; exact hmod13)
    · have hno : ∀ v : ZMod 13, v^2 ≠ (20:ZMod 13) * ((1:ℤ): ZMod 13) := by decide
      exact hno _ (by rw [he] at hmod13; exact hmod13)
    · have hno : ∀ v : ZMod 17, v^2 ≠ (20:ZMod 17) * ((2:ℤ): ZMod 17) := by decide
      exact hno _ (by rw [he] at hmod17; exact hmod17)
    · have hno : ∀ v : ZMod 13, v^2 ≠ (20:ZMod 13) * ((3:ℤ): ZMod 13) := by decide
      exact hno _ (by rw [he] at hmod13; exact hmod13)
    · have hno : ∀ v : ZMod 13, v^2 ≠ (20:ZMod 13) * ((4:ℤ): ZMod 13) := by decide
      exact hno _ (by rw [he] at hmod13; exact hmod13)
  have hGap : |x-y| ≤ C := by
    rw [show x-y = s/5 by dsimp only [x,y]; ring, abs_of_nonneg (by positivity)]
    apply (sq_le_sq₀ (by positivity) hc.le).mp
    rw [div_pow, hs]
    norm_num [C]
  by_contra! hbad
  have hY : |r-y| ≤ C+ε := by
    have he := abs_sub_le r x y
    rw [abs_sub_comm r x] at he
    linarith only [he,hbad.trans_le hB,hGap]
  have hProd : (5:ℝ) ≤ |(I:ℝ)| := by exact_mod_cast hmin
  rw [hI, abs_mul, abs_mul, abs_mul, abs_of_pos hq2, abs_sub_comm r x,
    abs_of_pos (by norm_num : (0:ℝ) < 5)] at hProd
  have hM := mul_le_mul_of_nonneg_left hY (mul_nonneg hq2.le (abs_nonneg (x-r)))
  have hL := (lt_div_iff₀ hD).mp hbad
  nlinarith only [hProd,hM,hL]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
