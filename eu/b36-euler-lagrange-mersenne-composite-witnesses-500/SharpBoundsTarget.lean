import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b36-euler-lagrange-mersenne-composite-witnesses-500/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Euler–Lagrange Mersenne Composite Exponents 5 ≤ p ≤ 500 (p ≡ 3 mod 4, 2p + 1 Prime) ≥ C (`|{5 <= p <= 500 prime : p % 4 = 3 and 2p + 1 prime}| >= C  (exact count = 13 exponents)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 5 500).filter (fun p => p % 4 = 3 ∧ Nat.Prime p ∧ Nat.Prime (2 * p + 1))).card : ℕ) : ℝ)

theorem target_bound : target_pred (13) := by
  let S : Finset ℕ := {11, 23, 83, 131, 179, 191, 239, 251, 359, 419, 431, 443, 491}
  have hS : S ⊆ (Finset.Icc 5 500).filter (fun p => p % 4 = 3 ∧ Nat.Prime p ∧ Nat.Prime (2*p+1)) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hCard : S.card = 13 := by decide
  have h := Finset.card_le_card hS
  rw [hCard] at h
  unfold target_pred
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
