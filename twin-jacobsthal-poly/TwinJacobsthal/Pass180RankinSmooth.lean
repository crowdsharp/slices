import TwinJacobsthal.Pass180EulerCorrection
import TwinJacobsthal.Pass180SmoothCount
import TwinJacobsthal.Pass179RankinSmooth
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
namespace TwinJacobsthal.Pass180

theorem rankin_exp_chord {η t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.exp (η * t) ≤ 1 + (Real.exp η - 1) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ η)
    (sub_nonneg.mpr ht₁) ht₀ (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [mul_comm η t]
  linarith only [h]

theorem rankin_weighted_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {Y η : ℝ} (hY : 0 < Y) (hη : 0 ≤ η)
    (hlog : ∀ p ∈ S, Real.log (p : ℝ) ≤ Y)
    (hmoment : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ Y) :
    (∑ p ∈ S, (p : ℝ) ^ (-(1 - η/Y) : ℝ)) ≤
      (∑ p ∈ S, 1 / (p : ℝ)) + (Real.exp η - 1) := by
  let A := Real.exp η - 1
  have hA : 0 ≤ A := sub_nonneg.mpr (by simpa using Real.exp_le_exp.mpr hη)
  have hbound (p : ℕ) (hp : p ∈ S) :
      (p : ℝ) ^ (-(1 - η/Y) : ℝ) ≤
        1 / (p : ℝ) + (A/Y) * (Real.log (p : ℝ) / (p : ℝ)) := by
    have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (hS p hp).pos
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    have hl₀ := Real.log_nonneg hp₁
    have hr₀ := div_nonneg hl₀ hY.le
    have hr₁ := (div_le_one hY).mpr (hlog p hp)
    have hchord := rankin_exp_chord (η := η) hr₀ hr₁
    calc
      _ = (p : ℝ)⁻¹ * Real.exp (η * (Real.log (p : ℝ) / Y)) := by
        rw [Real.rpow_def_of_pos hp₀, show Real.log (p : ℝ) * -(1 - η/Y) =
          -Real.log (p : ℝ) + η * (Real.log (p : ℝ) / Y) by ring,
          Real.exp_add, Real.exp_neg, Real.exp_log hp₀]
      _ ≤ (p : ℝ)⁻¹ * (1 + A * (Real.log (p : ℝ) / Y)) :=
        mul_le_mul_of_nonneg_left hchord (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ S, (1 / (p : ℝ) + (A/Y) * (Real.log (p : ℝ) / (p : ℝ))) :=
      Finset.sum_le_sum hbound
    _ = (∑ p ∈ S, 1 / (p : ℝ)) + (A/Y) * ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑ p ∈ S, 1 / (p : ℝ)) + (A/Y) * Y := by
      gcongr
    _ = _ := by rw [div_mul_cancel₀ A hY.ne']

theorem rankin_euler_product_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {s : ℝ} (hs : 2 / 3 ≤ s) :
    (∏ p ∈ S, (1 - (p : ℝ) ^ (-s))⁻¹) ≤
      Real.exp ((∑ p ∈ S, (p : ℝ) ^ (-s)) + 8653 / 10000) := by
  have hs₀ : 0 < s := by linarith
  calc
    _ = Real.exp ((∑ p ∈ S, (p : ℝ) ^ (-s)) + rankinEulerCorrection S s) := by
      rw [rankinEulerCorrection, ← Finset.sum_add_distrib, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro p hp
      let r := (p : ℝ)^(-s)
      have hr : r < 1 := prime_neg_rpow_lt_one (hS p hp) hs₀
      change (1 - r)⁻¹ = Real.exp (r + eulerExcess r)
      rw [show r + eulerExcess r = -Real.log (1 - r) by unfold eulerExcess; ring,
        Real.exp_neg, Real.exp_log (sub_pos.mpr hr)]
    _ ≤ _ := Real.exp_le_exp.mpr (add_le_add_left (rankin_euler_manuscript_bound S hS hs) _)

/-- Transfer the two prime first-moment estimates to the count of pairs with
a smooth member. The coefficient and the logarithm use the actual count cutoff. -/
theorem rankin_smooth_pairs (U y : ℕ) {Y η : ℝ} (hY : 0 < Y) (hη : 0 ≤ η)
    (hσ : η/Y ≤ 1/3) (hlog : ∀ p ∈ y.primesBelow, Real.log (p : ℝ) ≤ Y)
    (hmoment : (∑ p ∈ y.primesBelow, Real.log (p : ℝ) / (p : ℝ)) ≤ Y)
    (hharmonic : (∑ p ∈ y.primesBelow, 1 / (p : ℝ)) ≤ Real.log Y + 3192 / 10000) :
    ((smoothTwinMembers U y).card : ℝ) ≤
      2*((U : ℝ)+2)*Y*Real.exp
        (-(η/Y)*Real.log ((U : ℝ)+2)+(Real.exp η-1+3192/10000+8653/10000)) := by
  let σ := 1 - η/Y
  let X := (U : ℝ) + 2
  let B := Real.exp η - 1 + 3192 / 10000 + 8653 / 10000
  have hX : 0 < X := by dsimp [X]; positivity
  have hs : 2 / 3 ≤ σ := by dsimp [σ]; linarith only [hσ]
  have hs₀ : 0 < σ := (by norm_num : (0:ℝ) < 2/3).trans_le hs
  have hpr (p : ℕ) (hp : p ∈ y.primesBelow) := Nat.prime_of_mem_primesBelow hp
  have hpower : ((U+2:ℕ) : ℝ)^σ = X*Real.exp (-(η/Y)*Real.log X) := by
    push_cast
    change X^σ = _
    rw [Real.rpow_def_of_pos hX, show Real.log X * σ = Real.log X + (-(η/Y)*Real.log X)
      by unfold σ; ring, Real.exp_add, Real.exp_log hX]
  have hp := rankin_weighted_primes y.primesBelow hpr hY hη hlog hmoment
  have hprod := rankin_euler_product_le y.primesBelow hpr hs
  have htop : (∏ p ∈ y.primesBelow, (1 - (p : ℝ)^(-σ))⁻¹) ≤
      Y*Real.exp B := by
    refine hprod.trans ?_
    rw [← Real.exp_log hY, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change (∑ p ∈ y.primesBelow, (p : ℝ)^(-(1-η/Y) : ℝ)) + 8653/10000 ≤ Real.log Y + B
    unfold B
    linarith only [hp, hharmonic]
  have hcard : ((smoothTwinMembers U y).card : ℝ) ≤
      2*((Nat.smoothNumbersUpTo (U+2) y).card : ℝ) := by
    exact_mod_cast smooth_twin_card_le U y
  calc
    _ ≤ 2*((Nat.smoothNumbersUpTo (U+2) y).card : ℝ) := hcard
    _ ≤ 2*(((U+2:ℕ) : ℝ)^σ * ∏ p ∈ y.primesBelow, (1 - (p : ℝ)^(-σ))⁻¹) :=
      mul_le_mul_of_nonneg_left (smooth_card_rankin _ _ hs₀) (by norm_num)
    _ ≤ 2*(((U+2:ℕ) : ℝ)^σ * (Y*Real.exp B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htop (by positivity)) (by norm_num)
    _ = 2*X*Y*Real.exp (-(η/Y)*Real.log X+B) := by
      rw [hpower, Real.exp_add (-(η/Y)*Real.log X) B]
      ring

/-- Use the smooth-pair count directly in a finite Rankin box. -/
theorem rankin_finite_smooth_count_of_half_index {n x y : ℕ} (hn : 10^25 ≤ n)
    (hU : Real.log (n : ℝ) ≤ 600)
    (hp₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hp₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))))
    (hlog : ∀ p ∈ y.primesBelow, Real.log (p : ℝ) ≤ Pass179.rankinLogY x)
    (hmoment : (∑ p ∈ y.primesBelow, Real.log (p : ℝ) / (p : ℝ)) ≤ Pass179.rankinLogY x)
    (hharmonic : (∑ p ∈ y.primesBelow, 1 / (p : ℝ)) ≤ Real.log (Pass179.rankinLogY x) + 3192/10000) :
    ∃ b : Pass170.RankinBox, Pass179.RankinSmoothInputs b x ∧ Pass179.rankinFiniteBudget b ≤ 73/1000 ∧
      ((smoothTwinMembers (Pass179.rankinLength x) y).card : ℝ) ≤
        (Pass179.rankinLength x:ℝ)*2*(20001/10000:ℝ)*(Pass170.q6 (Pass170.RankinBox.lnYhi b):ℝ)*(Pass170.q6 (Pass170.RankinBox.expMainHi b):ℝ) := by
  obtain ⟨b, hi, hb, hbound⟩ := Pass179.rankin_finite_smooth_of_half_index hn hU hp₀ hp₁
  have h := rankin_smooth_pairs (Pass179.rankinLength x) y hi.logY_pos hi.eta_pos hi.eta_ratio
    hlog hmoment hharmonic
  push_cast at h
  exact ⟨b, hi, hb, h.trans hbound⟩

end TwinJacobsthal.Pass180
