import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: there exists a 3-coloring of `{1,…,S}` with no monochromatic
    solution to `x + y = z` (`S(3) = 13` is exact maximum!). -/
def B23SchurRamseyS313Bound (S : ℝ) : Prop :=
  ∃ (n : ℕ) (c : ℕ → Fin 3), S ≤ (n : ℝ) ∧
    ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → z ≤ n → x + y = z →
      ¬ (c x = c y ∧ c y = c z)

end SharpBounds

namespace SharpBounds
private def color (n : ℕ) : Fin 3 :=
  if n ∈ [1, 4, 7, 10, 13] then 0 else if n ∈ [2, 3, 11, 12] then 1 else 2

theorem target_bound : B23SchurRamseyS313Bound (13) := by
  have cert : ∀ a b : Fin 14, 1 ≤ a.val → 1 ≤ b.val → a.val+b.val ≤ 13 →
      ¬ (color a.val = color b.val ∧ color b.val = color (a.val+b.val)) := by decide +kernel
  refine ⟨13, color, by norm_num, ?_⟩
  intro x y z hx hy hz hupper heq
  subst z
  exact cert ⟨x, by omega⟩ ⟨y, by omega⟩ hx hy hupper
end SharpBounds

#print axioms SharpBounds.target_bound
