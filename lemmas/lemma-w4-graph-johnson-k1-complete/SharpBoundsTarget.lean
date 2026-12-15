import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 1) is the Complete Graph K_n (Edges = C(n,2)). -/
noncomputable def lemma_w4_graph_johnson_k1_complete_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose n 1 * 1 * (n - 1) / 2 = Nat.choose n 2

theorem target_lemma : lemma_w4_graph_johnson_k1_complete_spec := by
  intro n hn
  simp only [Nat.choose_one_right, Nat.mul_one, Nat.choose_two_right]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
