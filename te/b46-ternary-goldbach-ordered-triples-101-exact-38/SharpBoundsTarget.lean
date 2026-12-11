/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under te/b46-ternary-goldbach-ordered-triples-101-exact-38/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Ordered Ternary Goldbach Multiplicity r₃^{ord}(101) = #{p ≤ q ≤ r Prime : p + q + r = 101} ≥ C (Exact 38) (`|{(p,q,r) primes : p <= q <= r and p + q + r = 101}| >= C  (30 -> sharp 38)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 101 ×ˢ Finset.Icc 2 101).filter (fun pq => pq.1 ≤ pq.2 ∧ pq.1 + 2 * pq.2 ≤ 101 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ Nat.Prime (101 - pq.1 - pq.2))).card : ℕ) : ℝ)

end SharpBounds


namespace SharpBounds


private def certifiedPairs : Finset (ℕ × ℕ) := {(2, 2), (3, 19), (3, 31), (3, 37), (5, 7), (5, 13), (5, 17), (5, 23), (5, 29), (5, 37), (5, 43), (7, 11), (7, 23), (7, 41), (7, 47), (11, 11), (11, 17), (11, 19), (11, 23), (11, 29), (11, 31), (11, 37), (11, 43), (13, 17), (13, 29), (13, 41), (17, 17), (17, 23), (17, 31), (17, 37), (17, 41), (19, 23), (19, 29), (19, 41), (23, 31), (23, 37), (29, 29), (29, 31)}

set_option maxRecDepth 4096 in
private theorem certifiedPairsEligible : certifiedPairs ⊆
    ((Finset.Icc 2 101 ×ˢ Finset.Icc 2 101).filter
      (fun pq => pq.1 ≤ pq.2 ∧ pq.1 + 2 * pq.2 ≤ 101 ∧ Nat.Prime pq.1 ∧
        Nat.Prime pq.2 ∧ Nat.Prime (101 - pq.1 - pq.2))) := by
  intro i hi
  simp only [certifiedPairs, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

theorem target_bound : target_pred 38 := by
  unfold target_pred
  have h : certifiedPairs.card = 38 := by decide
  have hc := Finset.card_le_card certifiedPairsEligible
  rw [h] at hc
  exact_mod_cast hc

end SharpBounds

#print axioms SharpBounds.target_bound
