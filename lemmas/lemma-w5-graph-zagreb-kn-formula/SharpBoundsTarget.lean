import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- First Zagreb Index of K_n Equals 2|E(K_n)|·(n - 1). -/
noncomputable def lemma_w5_graph_zagreb_kn_formula_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → n * (n - 1) ^ 2 = 2 * Nat.choose n 2 * (n - 1)

theorem target_lemma : lemma_w5_graph_zagreb_kn_formula_spec := by
  intro n hn
  have h : Nat.choose n 2 * 2 = n*(n-1) := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1
  calc
    _ = (n*(n-1))*(n-1) := by ring
    _ = _ := by rw [← h]; ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
