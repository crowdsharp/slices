module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b46-pretentious-dist-sq-1-chi3-x100-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Granville–Soundararajan Pretentious Distance Squared D(1, χ₃; 100)² = ∑_{p≤100 Prime} (1 − χ₃(p)) / p ≥ C (`1/3 + sum_{p <= 100 prime, p == 2 (mod 3)} 2 / p >= C  (11/5 -> sharp 2.4264258...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (1 / 3 : ℝ) + (((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % 3 = 2)).sum (fun p => (2 : ℝ) / (p : ℝ)))

theorem target_bound : target_pred (14347021543441098052 / 5912821155641975355) := by
  unfold target_pred
  let s : Finset ℕ := {2, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89}
  have hs : s ⊆ (Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % 3 = 2) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hsum : (∑ p ∈ s, (2:ℝ) / (p:ℝ)) = (4125360386075702089/1970940385213991785:ℝ) := by
    norm_num [s, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
  have hle : (∑ p ∈ s, (2:ℝ) / (p:ℝ)) ≤ ∑ p ∈ ((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % 3 = 2)), (2:ℝ) / (p:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  rw [hsum] at hle
  linarith only [hle]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
