import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b38-proth-k3-second-kind-primes-count-n20-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of k = 3 Proth Primes 3 · 2ⁿ + 1 Across Exponents 1 ≤ n ≤ 20: ≥ C (`|{1 <= n <= 20 : 3 * 2^n + 1 is prime}| >= C  (exact count = 7: n in {1,2,5,6,8,12,18})`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 20).filter (fun n => Nat.Prime (3 * 2 ^ n + 1))).card : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  unfold target_pred
  change (↑(7:ℕ):ℝ) ≤ _
  apply Nat.cast_le.mpr
  rw [show (7:ℕ) = ({1,2,5,6,8,12,18}:Finset ℕ).card by decide]
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [Finset.mem_filter,Finset.mem_Icc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
