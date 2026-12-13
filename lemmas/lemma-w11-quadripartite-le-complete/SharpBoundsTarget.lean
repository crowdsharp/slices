import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- 4-Partite Edges Strictly Less Than K_{4n}. -/
noncomputable def lemma_w11_quadripartite_le_complete_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 6 * n ^ 2 ≤ (4 * n) * (4 * n - 1) / 2

theorem target_lemma : lemma_w11_quadripartite_le_complete_spec := by
  intro n hn
  apply (Nat.le_div_iff_mul_le Nat.zero_lt_two).2
  have hs : 4*n-1 = 3*n+(n-1) := by omega
  rw [hs]
  calc
    _ = (4*n)*(3*n) := by ring
    _ ≤ (4*n)*(3*n+(n-1)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
