import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Path Wiener Index Dominates Star Wiener Index for n ≥ 2. -/
noncomputable def lemma_w4_graph_wiener_path_ge_star_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n - 1) ^ 2 ≤ Nat.choose (n + 1) 3

theorem target_lemma : lemma_w4_graph_wiener_path_ge_star_spec := by
  intro n hn
  by_cases he : n = 2
  · subst n
    norm_num [Nat.choose]
  have h₁ : Nat.choose (n+1) 2 * 2 = (n+1)*n := by
    simpa using Nat.choose_succ_right_eq (n+1) 1
  have h₂ : Nat.choose (n+1) 3 * 3 = Nat.choose (n+1) 2 * (n-1) := by
    simpa only [show n+1-2 = n-1 by omega] using Nat.choose_succ_right_eq (n+1) 2
  have hform : 6 * Nat.choose (n+1) 3 = (n+1)*n*(n-1) := by
    calc
      _ = (Nat.choose (n+1) 3 * 3) * 2 := by ring
      _ = (Nat.choose (n+1) 2 * 2) * (n-1) := by rw [h₂]; ring
      _ = _ := by rw [h₁]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6)
  rw [hform]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  rw [show m+3-1 = m+2 by omega]
  nlinarith only [Nat.zero_le (m*(m+1)*(m+2))]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
