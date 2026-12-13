import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Ladder Wiener Index Positivity W(P_n □ K₂) ≥ 1. -/
noncomputable def lemma_w9_ladder_wiener_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ (2 * n ^ 3 + 3 * n ^ 2 - 2 * n) / 3

theorem target_lemma : lemma_w9_ladder_wiener_pos_spec := by
  intro n hn
  have h2 : 1 ≤ n^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hn hn
  have h3 : n ≤ n^3 := by
    calc
      n = n*1 := by simp
      _ ≤ n*n^2 := Nat.mul_le_mul_left n h2
      _ = n^3 := by ring
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
