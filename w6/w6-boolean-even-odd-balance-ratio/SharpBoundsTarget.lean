/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-boolean-even-odd-balance-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Fraction of Even-Cardinality Subsets in the Boolean Cube 2^[n] (C = 1/2) (`w6-boolean-even-odd-balance-ratio`):
    Exact constant 1/2 of all subsets of a nonempty finite set having even cardinality. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    C * ((2 ^ n : ℕ) : ℝ) ≤ ((∑ k ∈ (Finset.range (n + 1)).filter Even, Nat.choose n k : ℕ) : ℝ)

private theorem even_choose_sum (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ k ∈ (Finset.range (n+1)).filter Even, Nat.choose n k) = 2^n := by
  let S := Finset.range (n+1)
  let f : ℕ → ℤ := fun k => n.choose k
  let E := ∑ k ∈ S.filter Even, f k
  let O := ∑ k ∈ S.filter (fun k => ¬Even k), f k
  have hz : (∑ k ∈ S, (-1:ℤ)^k * f k) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have he : (∑ k ∈ S, (-1:ℤ)^k * f k) = E-O := by
    dsimp [E, O]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : Even k
    · simp [hk, hk.neg_one_pow]
    · simp [hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]
  have hs : E+O = (2:ℤ)^n := by
    dsimp [E, O]
    rw [Finset.sum_filter_add_sum_filter_not]
    dsimp [S, f]
    exact_mod_cast Nat.sum_range_choose n
  have hr : 2*E = (2:ℤ)^n := by omega
  dsimp [E, S, f] at hr
  exact_mod_cast hr

theorem target_bound : target_pred (1/2) := by
  refine ⟨by norm_num, fun n hn => le_of_eq ?_⟩
  have h : (2:ℝ) * ((∑ k ∈ (Finset.range (n+1)).filter Even, Nat.choose n k : ℕ):ℝ) =
      ((2^n : ℕ):ℝ) := by exact_mod_cast even_choose_sum n hn
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
