import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b41-proth-primes-distinct-count-n8-k15/ (exclude .lake/) -/


namespace SharpBounds

/-- Distinct Proth Primes p = k·2^n + 1 in the Grid 1 ≤ n ≤ 8, Odd 1 ≤ k ≤ min(15, 2^n − 1) (≥ C) (`|{k * 2^n + 1 prime : 1 <= n <= 8, 1 <= k <= 15 odd, k < 2^n}| >= C  (14 -> sharp 18)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc 1 8 ×ˢ Finset.Icc 1 15).filter (fun nk => nk.2 % 2 = 1 ∧ nk.2 < 2 ^ nk.1 ∧ Nat.Prime (nk.2 * 2 ^ nk.1 + 1))).image (fun nk => nk.2 * 2 ^ nk.1 + 1)).card : ℕ) : ℝ)

theorem target_bound : target_pred (18) := by
  classical
  unfold target_pred
  change ((18 : ℕ) : ℝ) ≤ _
  apply Nat.cast_le.mpr
  calc
    _ = ({3, 5, 13, 41, 17, 113, 241, 97, 353, 193, 449, 577, 641, 1153, 1409, 257, 769, 3329} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rw [Finset.mem_image]
      · refine ⟨(1, 1), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(2, 1), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(2, 3), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(3, 5), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(4, 1), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(4, 7), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(4, 15), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(5, 3), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(5, 11), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(6, 3), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(6, 7), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(6, 9), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(7, 5), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(7, 9), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(7, 11), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(8, 1), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(8, 3), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      · refine ⟨(8, 13), ?_, rfl⟩
        norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
