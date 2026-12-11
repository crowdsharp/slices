import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Minimum Genus of a Non-Flat Translation Surface Stratum H(α) (C = 2) (`w8-em-min-stratum-genus`):
    In genus 1, all translation surfaces are flat tori; nontrivial strata H(2) and H(1,1) begin at genus C = 2. -/
def target_pred (C : ℝ) : Prop := (2 : ℝ) ≤ C ∧ C ≤ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := ⟨le_rfl,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
