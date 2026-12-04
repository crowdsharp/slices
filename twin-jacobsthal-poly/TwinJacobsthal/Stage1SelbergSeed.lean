import TwinJacobsthal.Stage1BuchstabDensityStep
import TwinJacobsthal.Stage1VolterraDensityStep
import TwinJacobsthal.Pass129SeedBudgets

namespace TwinJacobsthal.Stage1

open Pass124 Pass129 Pass139
noncomputable section

/-- Produce the actual upper seed with a chosen strict Selberg cutoff.
The level loss affects the full norm while the normalized mass controls
its main term. Both bounds also apply when the cutoff is rounded down. -/
theorem stratum_selberg_seed {z x level : ℝ} (hx : 1 < x)
    {massLo majorantHi levelRatio : ℚ} (hmassLo : 0 < massLo)
    (hG : (massLo:ℝ) ≤ stratumSmoothMass z x)
    (hQ : sieveV z * (selbergQ6 (strictSievePrimes z) x:ℝ) ≤ (majorantHi:ℝ)*x)
    (hcut : x^2 ≤ (levelRatio:ℝ)*level) :
    let w := (strictSeed z (x^2)).upper.weights
    SieveUpper (strictSievePrimes z) w ∧
      stratumMainDebit true z w ≤ (↑(1/massLo-1:ℚ):ℝ) ∧
      fullNorm z w ≤ (↑((majorantHi/massLo)^2*levelRatio:ℚ):ℝ)*level := by
  dsimp only
  let Q := strictSievePrimes z
  let g : ℝ := selbergG2 Q x
  let q : ℝ := selbergQ6 Q x
  have hs : Real.sqrt (x^2) = x := Real.sqrt_sq (by linarith)
  have h5 : ∀ p ∈ Q, 5 ≤ p := fun p hp => ((mem_strictSievePrimes z p).mp hp).2.1
  have hg : 0 < g := Rat.cast_pos.mpr (selbergG2_pos h5 hx)
  have hq : 0 ≤ q := Rat.cast_nonneg.mpr (Pass125.selbergQ6_nonneg h5 x)
  have hv := sieveV_pos z
  have hb : 0 < (massLo:ℝ) := Rat.cast_pos.mpr hmassLo
  have hG' : (massLo:ℝ) ≤ sieveV z*g := hG
  have hQ' : sieveV z*q ≤ (majorantHi:ℝ)*x := hQ
  refine ⟨(strictSeed z (x^2)).upper.certificate.upper, ?_, ?_⟩
  · unfold stratumMainDebit stratumMainFactor
    simp only [if_true, strictSeed_upper_exact]
    have hmain : ((strictSeed z (x^2)).upper.main:ℝ) = 1/g := by
      unfold strictSeed
      simp [reindex, seed_upper_formula, hs, hx, g, Q]
    rw [hmain]
    push_cast
    rw [div_div, mul_comm g (sieveV z)]
    exact sub_le_sub_right (one_div_le_one_div_of_le hb hG') _
  · have hbudget : ((strictSeed z (x^2)).upper.budget:ℝ) = (q/g)^2 := by
      unfold strictSeed
      simp [reindex, seed_upper_full_budget, hs, hx, q, g, Q]
    have hfrac : q/g ≤ ((majorantHi:ℝ)/(massLo:ℝ))*x := by
      calc
        _ = (sieveV z*q)/(sieveV z*g) := by field_simp [hv.ne',hg.ne']; ring
        _ ≤ ((majorantHi:ℝ)*x)/(massLo:ℝ) :=
          div_le_div₀ ((mul_nonneg hv.le hq).trans hQ') hQ' hb hG'
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ (div_nonneg hq hg.le) hfrac 2
    calc
      _ ≤ ((strictSeed z (x^2)).upper.budget:ℝ) :=
        Rat.cast_le.mpr (strictSeed z (x^2)).upper.remainder_le
      _ = (q/g)^2 := hbudget
      _ ≤ (((majorantHi:ℝ)/(massLo:ℝ))*x)^2 := hsq
      _ = ((majorantHi:ℝ)/(massLo:ℝ))^2*x^2 := by ring
      _ ≤ ((majorantHi:ℝ)/(massLo:ℝ))^2*((levelRatio:ℝ)*level) :=
        mul_le_mul_of_nonneg_left hcut (sq_nonneg _)
      _ = _ := by push_cast; ring

/-- A fixed loss of `3/10` in the logarithm of the level allows the
rational factor `3/4` in the seed's squared-norm budget. -/
theorem selberg_seed_level_debit {z u s : ℝ} (hz : 1 < z)
    (hu : 3/20 < u*Real.log z) (hs : 2*u ≤ s) :
    let x := Real.exp (u*Real.log z-3/20)
    1 < x ∧ x^2 ≤ (3/4:ℝ)*z^s := by
  dsimp only
  refine ⟨Real.one_lt_exp_iff.mpr (sub_pos.mpr hu), ?_⟩
  have hlog := Real.log_pos hz
  have he := Real.sum_le_exp_of_nonneg (x:=(3/10:ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hinv : Real.exp (-(3/10:ℝ)) ≤ 3/4 := by
    rw [Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith only [he])
  rw [pow_two,← Real.exp_add,Real.rpow_def_of_pos (by linarith : 0 < z)]
  have hx : (u*Real.log z-3/20)+(u*Real.log z-3/20) =
      2*u*Real.log z+(-(3/10:ℝ)) := by ring
  rw [hx,Real.exp_add,mul_comm (Real.exp (2*u*Real.log z))]
  apply mul_le_mul hinv
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hs hlog.le]))
    (Real.exp_pos _).le (by norm_num)

end
end TwinJacobsthal.Stage1
