/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-karger-mincut-contraction-bound`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-karger-mincut-contraction-bound/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Karger's Randomized Min-Cut Contraction Survival & n(n−1)/2 Distinct Min-Cuts Theorem (`summit-karger-mincut-contraction-bound`):
    Decomposed into single-step min-cut hit probability cap (cut(S)/E ≤ 2/n) + exact telescoping contraction product ∏_{k=3}^n (1 − 2/k) = 2 / (n(n−1)).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-karger-mincut-contraction-bound/`. -/
def target_conjecture : Prop :=
  (∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (c : ℝ),
    2 ≤ n → 0 < c →
    (∀ i j : Fin n, 0 ≤ W i j ∧ W i j = W j i) →
    (∀ i : Fin n, c ≤ ∑ j : Fin n, W i j) →
    (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) ≤ c →
    (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) / ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j) ≤ 2 / (n : ℝ)) ∧
  (∀ n : ℕ, 2 ≤ n →
    (∏ k ∈ Finset.Icc 3 n, (1 - 2 / (k : ℝ))) = 2 / ((n : ℝ) * ((n : ℝ) - 1)))

theorem target_theorem : target_conjecture := by
  constructor
  · intro n W S c hn hc _ hdegree hcut
    let total := ∑ i : Fin n, ∑ j : Fin n, W i j
    have h₁ : (n : ℝ) * c ≤ total := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdegree i)
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 < (1 / 2 : ℝ) * total := by nlinarith [mul_pos hnp hc]
    change (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) / ((1 / 2 : ℝ) * total) ≤ 2 / (n : ℝ)
    apply (div_le_div_iff₀ hp hnp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hcut hnp.le, h₁]
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num [Finset.Icc_eq_empty (by decide : ¬ 3 ≤ 2)]
    | succ n hn ih =>
      have ht : Finset.Icc 3 (n+1) = insert (n+1) (Finset.Icc 3 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [ht, Finset.prod_insert (by simp), ih]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      field_simp [show (n : ℝ) ≠ 0 by linarith,
        show (n : ℝ) + 1 ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]
      <;> ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
