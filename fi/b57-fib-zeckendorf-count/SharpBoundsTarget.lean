import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Zeckendorf's Theorem:
    every `n : ℕ` is a sum of distinct Fibonacci numbers `F_k` (`k ≥ 2`) with pairwise index gap `≥ C` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, ∃ S : Finset ℕ,
    (∀ k ∈ S, 2 ≤ k) ∧
    (∀ a ∈ S, ∀ b ∈ S, a < b → C ≤ ((b - a : ℕ) : ℝ)) ∧
    (∑ k ∈ S, Nat.fib k) = n

end SharpBounds

namespace SharpBounds

private theorem indexGap {l : List ℕ} (hpair : l.Pairwise (fun a b => b+2≤a))
    {a b : ℕ} (ha : a∈l) (hb : b∈l) (hab : a<b) : a+2≤b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hpair
    rcases List.mem_cons.mp ha with hax|hat
    · rcases List.mem_cons.mp hb with hbx|hbt
      · omega
      · have := hx b hbt
        omega
    · rcases List.mem_cons.mp hb with hbx|hbt
      · have := hx a hat
        omega
      · exact ih ht hat hbt

theorem target_bound : target_pred (2 : ℝ) := by
  intro n
  let l := Nat.zeckendorf n
  haveI : IsTrans ℕ (fun a b => b+2≤a) := ⟨fun a b c hab hbc => by omega⟩
  have hp : (l++[0]).Pairwise (fun a b => b+2≤a) :=
    List.isChain_iff_pairwise.mp (Nat.isZeckendorfRep_zeckendorf n)
  have hp' := List.pairwise_append.mp hp
  have hnd : l.Nodup := hp'.1.imp (fun {_ _} h => by omega)
  refine ⟨l.toFinset, ?_, ?_, ?_⟩
  · intro a ha
    simpa using hp'.2.2 a (List.mem_toFinset.mp ha) 0 (by simp)
  · intro a ha b hb hab
    have h : 2 ≤ b-a := by
      have := indexGap hp'.1 (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      omega
    exact_mod_cast h
  · rw [List.sum_toFinset _ hnd]
    exact Nat.sum_zeckendorf_fib n

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
