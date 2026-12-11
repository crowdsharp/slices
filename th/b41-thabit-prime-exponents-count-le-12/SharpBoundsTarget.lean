import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/th/b41-thabit-prime-exponents-count-le-12/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Thābit Prime Exponents #{0 ≤ n ≤ 12 : 3·2^n − 1 Prime} ≥ C (`|{0 <= n <= 12 : Prime(3 * 2^n - 1)}| >= C  (6 -> sharp 8: n in {0, 1, 2, 3, 4, 6, 7, 11})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 0 12).filter (fun n => Nat.Prime (3 * 2 ^ n - 1))).card : ℕ) : ℝ)

theorem target_bound : target_pred (8) := by
  classical
  unfold target_pred
  change ((8 : ℕ) : ℝ) ≤ _
  apply Nat.cast_le.mpr
  calc
    _ = ({0, 1, 2, 3, 4, 6, 7, 11} : Finset ℕ).card := by decide
    _ ≤ _ := Finset.card_le_card (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [Finset.mem_filter, Finset.mem_Icc])

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
