import JacobsthalFormal.ZetaStripSeparationV224
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

/-- A uniform bound for the complete reflected correction on the outer disk. -/
theorem reflectedZeroCorrection_outer_bound (S : Finset ℂ) (m : ℂ → ℕ) {c z : ℂ}
    (hS : ∀ a ∈ S, ‖a-c‖ ≤ 5/4) (hz : ‖z-c‖ ≤ 3/2) :
    ‖reflectedZeroCorrection S m c z‖ ≤ 4*(∑ a ∈ S, m a : ℕ) := by
  have hterm : ∀ a ∈ S, ‖conj (a-c)/reflectedZeroDenominator c a z‖ ≤ 4 := by
    intro a ha
    have hd := reflectedZeroDenominator_lower (hS a ha) hz
    rw [norm_div, RCLike.norm_conj]
    apply (div_le_iff₀ (by linarith : 0 < ‖reflectedZeroDenominator c a z‖)).mpr
    linarith [hS a ha]
  calc
    ‖reflectedZeroCorrection S m c z‖ ≤ ∑ a ∈ S,
        ‖(m a:ℂ)*(conj (a-c)/reflectedZeroDenominator c a z)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (m a:ℝ)*4 := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hterm a ha) (Nat.cast_nonneg _)
    _ = 4*(∑ a ∈ S, m a : ℕ) := by rw [← Finset.sum_mul, Nat.cast_sum, mul_comm]

/-- Explicit inverse distance to every zero in the local expansion. -/
theorem zetaLocalZero_reciprocal_bound {s a : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re)
    (ha : a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4)) :
    ‖1/(s-a)‖ ≤ 4000*zetaLocalErrorBudget s.im := by
  have hw := zetaZeroFreeWidth_pos s.im
  have hsep := zetaLocalZero_separation hs ha
  rw [norm_div, norm_one]
  have h := one_div_le_one_div_of_le (by positivity : 0 < zetaZeroFreeWidth s.im/4) hsep
  have he : 1/(zetaZeroFreeWidth s.im/4) = 4000*zetaLocalErrorBudget s.im := by
    have hA : zetaLocalErrorBudget s.im ≠ 0 := ne_of_gt
      (lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one s.im))
    unfold zetaZeroFreeWidth
    field_simp <;> ring
  exact h.trans_eq he

/-- Sum bound retaining all actual analytic multiplicities. -/
theorem zetaLocalZeroSum_norm_bound {s : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) :
    ‖∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4),
      (zetaZeroMultiplicity a:ℂ)/(s-a)‖ ≤
      (4000*zetaLocalErrorBudget s.im)*(zetaDiskZeroCount ((2:ℂ)+Complex.I*s.im) (5/4):ℝ) := by
  calc
    _ ≤ ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4),
        ‖(zetaZeroMultiplicity a:ℂ)/(s-a)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*s.im) (5/4),
        (zetaZeroMultiplicity a:ℝ)*(4000*zetaLocalErrorBudget s.im) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [show (zetaZeroMultiplicity a:ℂ)/(s-a) =
        (zetaZeroMultiplicity a:ℂ)*(1/(s-a)) by ring, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (zetaLocalZero_reciprocal_bound hs ha) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, zetaDiskZeroCount, Nat.cast_sum, mul_comm]

def zetaContourBound (t : ℝ) : ℝ :=
  (4000*zetaLocalErrorBudget t+4)*
    (Real.log (2*(1+3*(|t|+3)*(|t|+4)))/Real.log (6/5)) +
    1216*Real.log (2*(1+3*(|t|+3)*(|t|+4)))

/-- Quantitative logarithmic-derivative control in a strip that crosses Re(s)=1.
This pole-removed statement includes s=1. -/
theorem zetaPoleRemoved_logDerivative_contour_bound {s : ℂ}
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖deriv zetaPoleRemoved s/zetaPoleRemoved s‖ ≤ zetaContourBound s.im := by
  let c : ℂ := (2:ℂ)+Complex.I*s.im
  let N : ℝ := zetaDiskZeroCount c (5/4)
  let L : ℝ := Real.log (2*(1+3*(|s.im|+3)*(|s.im|+4)))
  have hmem := zetaQuarterStrip_mem_extended hs hs2
  have hinner : s ∈ closedBall c (5/4) := closedBall_subset_closedBall (by norm_num) hmem
  have houter : ‖s-c‖ ≤ 3/2 := (mem_closedBall_iff_norm.mp hmem).trans (by norm_num)
  have hnon := zetaPoleRemoved_ne_zero_explicit_strip
    (show 1-zetaZeroFreeWidth s.im ≤ s.re by have hw := zetaZeroFreeWidth_pos s.im; linarith)
  have he := zetaPoleRemoved_local_logDerivative hinner hnon
  have hzero := zetaLocalZeroSum_norm_bound hs
  have hH := zetaReflectedFunction_logDerivative_bound_extended s.im hmem
  have hC := reflectedZeroCorrection_outer_bound (zetaDiskZeros c (5/4)) zetaZeroMultiplicity
    (fun a ha => mem_closedBall_iff_norm.mp ((mem_zetaDiskZeros c a (5/4)).mp ha).1) houter
  have hcount : N ≤ L/Real.log (6/5) := zetaDiskZeroCount_le s.im
  have hA : 0 < zetaLocalErrorBudget s.im := lt_of_lt_of_le zero_lt_one (zetaLocalErrorBudget_ge_one s.im)
  rw [he]
  have htriangle := (norm_add_le
    ((∑ a ∈ zetaDiskZeros c (5/4), (zetaZeroMultiplicity a:ℂ)/(s-a))+
      deriv (zetaReflectedFunction c) s/zetaReflectedFunction c s)
    (reflectedZeroCorrection (zetaDiskZeros c (5/4)) zetaZeroMultiplicity c s)).trans
    (add_le_add_right (norm_add_le _ _) _)
  have hcount' := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ 4000*zetaLocalErrorBudget s.im+4 by positivity)
  change _ ≤ (4000*zetaLocalErrorBudget s.im+4)*(L/Real.log (6/5))+1216*L
  change _ ≤ 4000*zetaLocalErrorBudget s.im*N at hzero
  change _ ≤ 1216*L at hH
  change _ ≤ 4*N at hC
  linarith

/-- The actual negative zeta logarithmic derivative is bounded with its pole
term kept explicit throughout the quarter-width strip. -/
theorem zetaNegativeLogDerivative_contour_bound {s : ℂ} (hne : s ≠ 1)
    (hs : 1-zetaZeroFreeWidth s.im/4 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖zetaNegativeLogDerivative s‖ ≤ 1/‖s-1‖+zetaContourBound s.im := by
  have hn := zeta_ne_zero_explicit_strip hne
    (show 1-zetaZeroFreeWidth s.im ≤ s.re by have hw := zetaZeroFreeWidth_pos s.im; linarith)
  have he : zetaNegativeLogDerivative s = 1/(s-1)-deriv zetaPoleRemoved s/zetaPoleRemoved s := by
    rw [zetaPoleRemoved_logDerivative hne hn]
    unfold zetaNegativeLogDerivative
    ring
  rw [he]
  have h := (norm_sub_le (1/(s-1)) (deriv zetaPoleRemoved s/zetaPoleRemoved s)).trans
    (add_le_add_left (zetaPoleRemoved_logDerivative_contour_bound hs hs2) _)
  simpa only [norm_div, norm_one] using h

end
end JacobsthalFormal
