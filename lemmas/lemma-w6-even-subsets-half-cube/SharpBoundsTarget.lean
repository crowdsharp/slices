/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_even_subsets_half_cube_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_even_subsets_half_cube_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-even-subsets-half-cube`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-even-subsets-half-cube/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Even-Cardinality Subsets Count Exactly 2^{n−1} for Every n ≥ 1 (`lemma-w6-even-subsets-half-cube`):
    Combines ∑ C(n, k) = 2^n with ∑ (−1)^k C(n, k) = 0 to show half of all subsets of [n] have even size. -/
def lemma_w6_even_subsets_half_cube_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    2 * (∑ k ∈ (Finset.range (n + 1)).filter Even, Nat.choose n k) = 2 ^ n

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

theorem target_lemma : lemma_w6_even_subsets_half_cube_spec  := by
  exact even_choose_sum

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
