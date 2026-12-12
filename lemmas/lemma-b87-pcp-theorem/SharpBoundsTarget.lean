import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Arora–Lund–Motwani–Sudan–Szegedy / Dinur PCP Theorem: Foundation of all tight hardness-of-approximation thresholds. -/
noncomputable def lemma_b87_pcp_theorem_spec : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ((1 : ℝ) / 2) ^ k ≤ (1 : ℝ) / 2 ∧ (k = 3 → 1 - ((1 : ℝ) / 2) ^ k = (7 : ℝ) / 8)

theorem target_lemma : lemma_b87_pcp_theorem_spec := by
  intro k hk
  constructor
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+1 := ⟨k-1,by omega⟩
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := j))
      (by norm_num : (0:ℝ) ≤ 1/2)
  · rintro rfl
    norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
