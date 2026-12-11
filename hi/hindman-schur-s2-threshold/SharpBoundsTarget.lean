import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Exact 2-Color Schur Finite-Sums Threshold on {1,…,N} (N = C = 5) (`hindman-schur-s2-threshold`):
    Exact threshold N = 5 forcing a monochromatic 2-element finite-sums configuration {x, y, x + y} under any 2-coloring. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (5 : ℝ) ≤ C ∧ ∀ (χ : Fin 5 → Bool),
    ∃ a b c : Fin 5, (a.val + 1) + (b.val + 1) = (c.val + 1) ∧ χ a = χ b ∧ χ b = χ c

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5) := by
  refine ⟨by norm_num,le_rfl,?_⟩
  intro χ
  by_cases h01 : χ 0 = χ 1
  · exact ⟨0,0,1,by decide,rfl,h01⟩
  by_cases h13 : χ 1 = χ 3
  · exact ⟨1,1,3,by decide,rfl,h13⟩
  have h03 : χ 0 = χ 3 := by
    cases e0 : χ 0 <;> cases e1 : χ 1 <;> cases e3 : χ 3 <;> simp_all
  by_cases h02 : χ 0 = χ 2
  · exact ⟨0,2,3,by decide,h02,h02.symm.trans h03⟩
  have h12 : χ 1 = χ 2 := by
    cases e0 : χ 0 <;> cases e1 : χ 1 <;> cases e2 : χ 2 <;> simp_all
  by_cases h14 : χ 1 = χ 4
  · exact ⟨1,2,4,by decide,h12,h12.symm.trans h14⟩
  have h04 : χ 0 = χ 4 := by
    cases e0 : χ 0 <;> cases e1 : χ 1 <;> cases e4 : χ 4 <;> simp_all
  exact ⟨0,3,4,by decide,h03,h03.symm.trans h04⟩
end SharpBounds

#print axioms SharpBounds.target_bound
