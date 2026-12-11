module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b40-cousin-prime-pairs-gap4-le-500/ (exclude .lake/) -/


namespace SharpBounds

/-- Cousin-Prime Pair Count #{3 ≤ p ≤ 500 : p and p + 4 Prime} ≥ C (`pi_4(500) = |{3 <= p <= 500 : Prime(p) and Prime(p + 4)}| >= C  (22 -> sharp 27)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 4))).card : ℕ) : ℝ)

theorem target_bound : target_pred (27) := by
  unfold target_pred
  let S : Finset ℕ := {3, 7, 13, 19, 37, 43, 67, 79, 97, 103, 109, 127, 163, 193, 223, 229, 277, 307, 313, 349, 379, 397, 439, 457, 463, 487, 499}
  have hS : S ⊆ (Finset.Icc 3 500).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 4)) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hc : S.card = 27 := by decide
  have hL := Finset.card_le_card hS
  rw [hc] at hL
  refine le_trans (show _ ≤ (27:ℝ) by norm_num) ?_
  exact_mod_cast hL

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
