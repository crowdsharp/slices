import Subcubic.WindowLogCertificates
import Subcubic.WindowUniformBounds

/-! Rational lower Taylor sums for exp give certified upper bounds for
negative real powers. The finite inequalities are checked by the kernel. -/
namespace Subcubic
open scoped BigOperators

noncomputable def expPositivePartial (t : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, t^j/(j.factorial:ℝ)

theorem expNegative_le_of_partial {t U : ℝ} {m : ℕ}
    (ht : 0 ≤ t) (hU : 0 ≤ U) (hcert : 1 ≤ U*expPositivePartial t m) :
    Real.exp (-t) ≤ U := by
  have hs := Real.sum_le_exp_of_nonneg ht m
  have hp : 1 ≤ U*Real.exp t := hcert.trans (mul_le_mul_of_nonneg_left hs hU)
  have hd := (div_le_iff₀ (Real.exp_pos t)).mpr hp
  simpa only [Real.exp_neg,one_div] using hd

theorem negative_rpow_le_of_log_partial {N L δ U : ℝ} {m : ℕ}
    (hN : 0 < N) (hL : 0 ≤ L) (hlog : L ≤ Real.log N) (hδ : 0 ≤ δ)
    (hU : 0 ≤ U) (hcert : 1 ≤ U*expPositivePartial (δ*L) m) :
    N^(-δ) ≤ U := by
  have he := expNegative_le_of_partial (mul_nonneg hδ hL) hU hcert
  rw [Real.rpow_def_of_pos hN]
  apply le_trans (Real.exp_le_exp.mpr ?_) he
  nlinarith only [mul_le_mul_of_nonneg_left hlog hδ]

/-- The three decay exponents used by the level, cardinality and square errors. -/
noncomputable def tableDecayExponent (i : Fin 10) (j : Fin 3) : ℝ :=
  match j.val with
  | 0 => (tableWindow i).θ-(tableWindow i).τ
  | 1 => (tableWindow i).θ-(tableWindow i).bSp
  | _ => (tableWindow i).θ-1/2

theorem tableDecayExponent_lower (i : Fin 10) (j : Fin 3) :
    (1/50:ℝ) ≤ tableDecayExponent i j := by
  have h := tableWindow_decay_exponents i
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Subcubic
