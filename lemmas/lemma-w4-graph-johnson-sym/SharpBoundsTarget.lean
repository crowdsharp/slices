import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Complement Isomorphism of Johnson Graphs |E(J(n, k))| = |E(J(n, n-k))|. -/
noncomputable def lemma_w4_graph_johnson_sym_spec : Prop :=
  ∀ n k : ℕ, k ≤ n → Nat.choose n k * k * (n - k) = Nat.choose n (n - k) * (n - k) * (n - (n - k))

theorem target_lemma : lemma_w4_graph_johnson_sym_spec := by
  intro n k hk
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
