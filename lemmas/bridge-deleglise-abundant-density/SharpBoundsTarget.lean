/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-deleglise-abundant-density/ -/

import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Closure property of abundant numbers: if σ(n) > 2n, then every multiple m·n (m ≥ 1) is also abundant. -/
def bridge_abundant_multiple_spec : Prop :=
  ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
    2 * n < ∑ d ∈ n.divisors, d →
    2 * (m * n) < ∑ d ∈ (m * n).divisors, d

theorem target_lemma : bridge_abundant_multiple_spec := by
  intro n m hn hm h
  have hn' : n ≠ 0 := by omega
  have hm' : 0 < m := by omega
  have hmn : m * n ≠ 0 := Nat.mul_ne_zero hm'.ne' hn'
  have hsum : (∑ d ∈ n.divisors, m * d) ≤ ∑ d ∈ (m * n).divisors, d := by
    apply Finset.sum_le_sum_of_injOn (fun d : ℕ => m * d)
    · intro d _ e _ he
      exact Nat.eq_of_mul_eq_mul_left hm' he
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left m (Nat.mem_divisors.mp hx).1, hmn⟩
    · intro d _
      exact le_rfl
    · intro d _ _
      exact Nat.zero_le d
  rw [← Finset.mul_sum] at hsum
  calc
    2 * (m * n) = m * (2 * n) := by ring
    _ < m * (∑ d ∈ n.divisors, d) := Nat.mul_lt_mul_of_pos_left h hm'
    _ ≤ _ := hsum

#print axioms target_lemma

end CrowdSharp.Lemmas
