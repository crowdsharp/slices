import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Complete Graph K_n First Zagreb Index M₁(K_n) Lower Bound -/
noncomputable def lemma_w16_kn_zagreb1_ge_base_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (12 : ℝ) ≤ ((n : ℝ) * (((n : ℝ) - 1) ^ 2))

theorem target_lemma : lemma_w16_kn_zagreb1_ge_base_spec := by
  intro n hn
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have lower : (12:ℝ) ≤ (n:ℝ)*((n:ℝ)-1)^2 := by
    calc
      (12:ℝ) = 3*2^2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  exact lower

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
