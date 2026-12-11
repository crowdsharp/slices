import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under va/b43-van-der-corput-3ap-primes-count-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Nontrivial 3-Term Prime Progressions (p₁ < p₂ < p₃ ≤ 100, p₁ + p₃ = 2p₂) ≥ C (`|{(p1, p2, p3) prime : 2 <= p1 < p2 < p3 <= 100, p1 + p3 = 2 * p2}| >= C  (35 -> sharp 46)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc 2 100 ×ˢ Finset.Icc 2 100).filter (fun pq => pq.1 < pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ 2 * pq.2 - pq.1 ≤ 100 ∧ Nat.Prime (2 * pq.2 - pq.1))).card : ℕ) : ℝ))

set_option maxRecDepth 4096 in

theorem target_bound : target_pred (46) := by
  let witnesses : Finset (ℕ × ℕ) := {(3, 5), (3, 7), (3, 11), (3, 13), (3, 17), (3, 23), (3, 31), (3, 37), (3, 41), (3, 43), (5, 11), (5, 17), (5, 23), (5, 29), (5, 47), (7, 13), (7, 19), (7, 37), (7, 43), (11, 17), (11, 29), (11, 41), (11, 47), (13, 37), (13, 43), (17, 23), (17, 29), (17, 53), (19, 31), (19, 43), (23, 41), (23, 47), (23, 53), (29, 41), (29, 59), (31, 37), (37, 67), (41, 47), (43, 61), (47, 53), (47, 59), (53, 71), (59, 71), (61, 67), (61, 79), (67, 73)}
  have hsub : witnesses ⊆ ((Finset.Icc 2 100 ×ˢ Finset.Icc 2 100).filter (fun pq =>
      pq.1 < pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧ 2 * pq.2 - pq.1 ≤ 100 ∧
      Nat.Prime (2 * pq.2 - pq.1))) := by
    intro x hx
    simp only [witnesses, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      norm_num [Finset.mem_Icc]
  have hc := (show 46 ≤ witnesses.card by decide).trans (Finset.card_le_card hsub)
  unfold target_pred
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
