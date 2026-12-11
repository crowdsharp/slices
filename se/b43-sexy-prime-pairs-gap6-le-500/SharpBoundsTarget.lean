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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b43-sexy-prime-pairs-gap6-le-500/ (exclude .lake/) -/


namespace SharpBounds

/-- Sexy-Prime Pair Count π₆(500) = #{5 ≤ p ≤ 500 : p and p + 6 Prime} ≥ C (Singular Series 4C₂) (`pi_6(500) = |{5 <= p <= 500 : Prime(p) and Prime(p + 6)}| >= C  (38 -> sharp 46)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 500).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 6))).card : ℕ) : ℝ)

theorem target_bound : target_pred (46) := by
  unfold target_pred
  let S : Finset ℕ := {5, 7, 11, 13, 17, 23, 31, 37, 41, 47, 53, 61, 67, 73, 83, 97, 101, 103, 107, 131, 151, 157, 167, 173, 191, 193, 223, 227, 233, 251, 257, 263, 271, 277, 307, 311, 331, 347, 353, 367, 373, 383, 433, 443, 457, 461}
  have hS : S ⊆ (Finset.Icc 3 500).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 6)) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hc : S.card = 46 := by decide
  have hL := Finset.card_le_card hS
  rw [hc] at hL
  refine le_trans (show _ ≤ (46:ℝ) by norm_num) ?_
  exact_mod_cast hL

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
