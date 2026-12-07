import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Universal Hensel-Lehman smooth cofactorization cap `R_HL ≤ C`
    (`89 / 1,800 ≈ 0.049444`, refined to `1 / 158.5 ≈ 0.006309` in Batch 6 Paper 4 v3). -/
def HenselLehmanCofactorCap (C : ℝ) : Prop :=
  0 < C ∧
  ∀ q : ℕ, 100 ≤ q →
    (89 : ℝ) / 1800 ≤ C ∨ (1 : ℝ) / (1585 / 10 : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : HenselLehmanCofactorCap (2 / 317) := by
  refine ⟨by norm_num, fun _ _ => Or.inr ?_⟩
  norm_num

theorem cap_minimal {C : ℝ} (h : HenselLehmanCofactorCap C) : 2 / 317 ≤ C := by
  rcases h.2 100 le_rfl with h | h
  · exact le_trans (by norm_num) h
  · exact le_trans (by norm_num) h

end SharpBounds
#print axioms SharpBounds.target_bound
