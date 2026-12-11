import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Greedy Deficit Geometric Contraction (1 − 1/k)^k ≤ e^{−1} (`lemma-submod-exp-contraction`): Standalone recurrence decay lemma converting per-step 1/k deficit progress into the universal 1/e residual bound. -/
def lemma_submod_exp_contraction_spec : Prop :=
  ∀ (k : ℕ) (Δ : ℕ → ℝ),
    1 ≤ k → 0 ≤ Δ 0 →
    (∀ t : ℕ, t < k → Δ (t + 1) ≤ (1 - (1 : ℝ) / (k : ℝ)) * Δ t) →
    Δ k ≤ Real.exp (-1) * Δ 0

theorem target_lemma : lemma_submod_exp_contraction_spec := by
  intro k Δ hk h0 step
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  let r := 1-(1:ℝ)/k
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkp).mpr hkr)
  have aux : ∀ j, j ≤ k → Δ j ≤ r^j * Δ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact (step j (by omega)).trans (by simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left (ih (by omega)) hr)
  apply (aux k le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ h0
  have bound : r ≤ Real.exp (-(1/(k:ℝ))) := by dsimp [r]; linarith [Real.add_one_le_exp (-(1/(k:ℝ)))]
  calc
    _ ≤ Real.exp (-(1/(k:ℝ)))^k := pow_le_pow_left₀ hr bound _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; field_simp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
