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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b39-pretentious-distance-sq-mobius-one-p97/ (exclude .lake/) -/


namespace SharpBounds

/-- Granville–Soundararajan Pretentious Distance Squared 𝔻(μ, 1; 97)² = 2 ∑_{p≤97} 1/p ≥ C (`D(mu, 1; 97)^2 = sum_{p <= 97 prime} (1 - mu(p)) / p = 2 * sum_{p <= 97 prime} 1 / p >= C  (3.605634...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ 2 * (((Finset.Icc 2 97).filter Nat.Prime).sum (fun p => (1 : ℝ) / (p : ℝ)))

theorem target_bound : target_pred (4156517583588203716343221884611037839 / 1152783981972759212376551073665878035) := by
  unfold target_pred
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}
  have hs : s ⊆ (Finset.Icc 2 97).filter Nat.Prime := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hsum : (∑ p ∈ s, (1:ℝ) / (p:ℝ)) = (4156517583588203716343221884611037839/2305567963945518424753102147331756070:ℝ) := by
    norm_num [s, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
  have hle : (∑ p ∈ s, (1:ℝ) / (p:ℝ)) ≤ ∑ p ∈ ((Finset.Icc 2 97).filter Nat.Prime), (1:ℝ) / (p:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  rw [hsum] at hle
  linarith only [hle]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
