import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Lemmas

/-- Sum of First n Fibonacci Numbers ∑_{k=0}^n F_k = F_{n+2} - 1. -/
noncomputable def lemma_w2_comb_fib_sum_spec : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), Nat.fib k) + 1 = Nat.fib (n + 2)

theorem target_lemma : lemma_w2_comb_fib_sum_spec := by
  intro n
  induction n with
  | zero => simp [Nat.fib_add_two]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = ((∑ k ∈ Finset.range (n + 1), Nat.fib k) + 1) + Nat.fib (n+1) := by ac_rfl
      _ = Nat.fib (n+1) + Nat.fib (n+2) := by rw [ih, Nat.add_comm]
      _ = _ := (Nat.fib_add_two (n := n+1)).symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
