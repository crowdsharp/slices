import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Second Zagreb Index M₂(Q_d) Lower Bound -/
noncomputable def lemma_w13_hypercube_zagreb2_ge_base_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (16 : ℝ) ≤ (((n : ℝ) ^ 3) * ((2 : ℝ) ^ (n - 1)))

theorem target_lemma : lemma_w13_hypercube_zagreb2_ge_base_spec := by
  intro n hn
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (2:ℝ)^1 ≤ (2:ℝ)^(n-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have lower : (16:ℝ) ≤ (n:ℝ)^3*(2:ℝ)^(n-1) := by
    calc
      (16:ℝ) = (2:ℝ)^3*(2:ℝ)^1 := by norm_num
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by norm_num) h 3) hp (by norm_num) (by positivity)
  exact lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
