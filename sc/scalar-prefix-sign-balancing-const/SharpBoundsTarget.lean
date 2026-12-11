import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ScalarPrefixSignBalancingConstBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ScalarPrefixSignBalancingConstBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/scalar-prefix-sign-balancing-const/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 1D Online Prefix Sign-Balancing Ceiling (|∑_{i<k} ε_i x_i| ≤ C) (`scalar-prefix-sign-balancing-const`):
    Exact sharp prefix discrepancy ceiling C = 1 for 1D unit-bounded sequences. -/
def ScalarPrefixSignBalancingConstBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    (∀ i : Fin n, |x i| ≤ 1) →
    ∃ ε : Fin n → Bool,
      ∀ k : ℕ, k ≤ n →
        |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (if ε i then x i else -x i)| ≤ C

private theorem greedyPrefixSigns (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    ∃ ε : Fin n → Bool, ∀ k : ℕ, k ≤ n →
      |∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (if ε i then x i else -x i)| ≤ 1 := by
  classical
  let y (i : ℕ) : ℝ := if hi : i < n then x ⟨i, hi⟩ else 0
  have hy (i : ℕ) : |y i| ≤ 1 := by
    by_cases hi : i < n
    · simpa only [y, dite_eq_left hi] using hx ⟨i, hi⟩
    · simp only [y, dite_eq_right hi, abs_zero, zero_le_one]
  let choose (a b : ℝ) : Bool :=
    if 0 ≤ a then (if 0 ≤ b then false else true) else (if 0 ≤ b then true else false)
  let acc (i : ℕ) : ℝ :=
    Nat.rec 0 (fun k t => t + (if choose t (y k) then y k else -y k)) i
  have hacc (i : ℕ) : |acc i| ≤ 1 := by
    induction i with
    | zero => simp only [acc, Nat.rec_zero, abs_zero, zero_le_one]
    | succ k hk =>
      change |acc k + (if choose (acc k) (y k) then y k else -y k)| ≤ 1
      have hka := abs_le.mp hk
      have hky := abs_le.mp (hy k)
      apply abs_le.mpr
      rcases le_or_gt 0 (acc k) with ha | ha
      · rcases le_or_gt 0 (y k) with hb | hb
        · simp only [choose, ite_eq_left ha, ite_eq_left hb, Bool.false_eq_true, ite_false]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
        · simp only [choose, ite_eq_left ha, ite_eq_right (not_le.mpr hb), ite_true]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
      · rcases le_or_gt 0 (y k) with hb | hb
        · simp only [choose, ite_eq_right (not_le.mpr ha), ite_eq_left hb, ite_true]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
        · simp only [choose, ite_eq_right (not_le.mpr ha), ite_eq_right (not_le.mpr hb), Bool.false_eq_true, ite_false]
          constructor <;> linarith only [hka.1, hka.2, hky.1, hky.2, ha, hb]
  let ε (i : Fin n) := choose (acc i.val) (y i.val)
  have hs (k : ℕ) : acc k = ∑ i ∈ Finset.range k, (if choose (acc i) (y i) then y i else -y i) := by
    induction k with
    | zero => simp only [acc, Nat.rec_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change acc k + _ = _
      rw [← ih]
  refine ⟨ε, fun k hk => ?_⟩
  have hconvert :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (if ε i then x i else -x i)) =
        ∑ i ∈ Finset.range k, (if choose (acc i) (y i) then y i else -y i) := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro i hi
      have hik := Finset.mem_range.mp hi
      exact ⟨⟨i, hik.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩, rfl⟩
    · intro i _
      have hiy : y i.val = x i := by simp only [y, dite_eq_left i.isLt, Fin.eta]
      simp only [ε, hiy]
  rw [hconvert, ← hs]
  exact hacc k

theorem target_bound : ScalarPrefixSignBalancingConstBound (1) := by
  exact greedyPrefixSigns

end SharpBounds

#print axioms SharpBounds.target_bound
