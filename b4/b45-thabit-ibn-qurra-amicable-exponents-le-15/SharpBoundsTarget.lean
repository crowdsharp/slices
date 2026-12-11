import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b45-thabit-ibn-qurra-amicable-exponents-le-15/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Thabit ibn Qurra Amicable Exponents 2 ≤ n ≤ 15 (3·2^{n−1}−1, 3·2ⁿ−1, 9·2^{2n−1}−1 All Prime) ≥ C (`|{2 <= n <= 15 : 3*2^(n-1)-1, 3*2^n-1, 9*2^(2n-1)-1 all prime}| >= C  (2 -> sharp 3: {2, 4, 7})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 15).filter (fun n => Nat.Prime (3 * 2 ^ (n - 1) - 1) ∧ Nat.Prime (3 * 2 ^ n - 1) ∧ Nat.Prime (9 * 2 ^ (2 * n - 1) - 1))).card : ℕ) : ℝ)

theorem target_bound : target_pred (3) := by
  classical
  unfold target_pred
  change ((3 : ℕ) : ℝ) ≤ _
  apply Nat.cast_le.mpr
  calc
    _ = ({2, 4, 7} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      all_goals norm_num [Finset.mem_filter, Finset.mem_Icc])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
