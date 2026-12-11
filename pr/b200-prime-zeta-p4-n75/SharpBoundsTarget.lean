module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b200-prime-zeta-p4-n75/ (exclude .lake/) -/


namespace SharpBounds

/-- Prime Zeta P(4) Partial Sum ∑_{p≤75} 1/p⁴ (N = 75). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 75), (1 : ℝ) / ((p : ℝ) ^ 4)

theorem target_bound : target_pred (211882565184004533298472780756562109359128633364406557518896458802626797385940543724805297899592942710725453881121 / 2751972042207497565686153548717170113601592073561100302731915469460715108881752370910828872634410548667536712810000) := by
  unfold target_pred
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73}
  have hs : s ⊆ Finset.filter Nat.Prime (Finset.Icc 1 75) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hsum : (∑ p ∈ s, (1:ℝ) / ((p:ℝ)^4)) = (211882565184004533298472780756562109359128633364406557518896458802626797385940543724805297899592942710725453881121/2751972042207497565686153548717170113601592073561100302731915469460715108881752370910828872634410548667536712810000:ℝ) := by
    norm_num [s, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
