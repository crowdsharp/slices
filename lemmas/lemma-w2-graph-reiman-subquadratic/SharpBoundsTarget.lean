import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Reiman C₄-Free Bound Satisfies (n/4)(1 + √(4n-3)) ≤ n². -/
noncomputable def lemma_w2_graph_reiman_subquadratic_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n : ℝ) / 4) * (1 + Real.sqrt ((4 * n - 3 : ℕ) : ℝ)) ≤ (n : ℝ) ^ 2

theorem target_lemma : lemma_w2_graph_reiman_subquadratic_spec := by
  intro n hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((4*n-3:ℕ):ℝ) = 4*(n:ℝ)-3 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hs : Real.sqrt ((4*n-3:ℕ):ℝ) ≤ 4*(n:ℝ)-1 := by
    apply (Real.sqrt_le_iff).2
    rw [hcast]
    exact ⟨by linarith,by nlinarith only [sq_nonneg ((n:ℝ)-1),hnR]⟩
  have h := mul_le_mul_of_nonneg_left (show 1+Real.sqrt ((4*n-3:ℕ):ℝ) ≤ 4*(n:ℝ) by linarith)
    (show 0 ≤ (n:ℝ)/4 by positivity)
  nlinarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
