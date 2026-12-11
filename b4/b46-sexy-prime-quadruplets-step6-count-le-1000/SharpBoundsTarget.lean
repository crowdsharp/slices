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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b46-sexy-prime-quadruplets-step6-count-le-1000/ (exclude .lake/) -/


namespace SharpBounds

/-- Sexy Prime Quadruplet Count #{p ≤ 1000 : p, p+6, p+12, p+18 All Prime} ≥ C (Exact 7 Constellations) (`|{2 <= p <= 1000 : p, p+6, p+12, p+18 all prime}| >= C  (5 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 1000).filter (fun p => Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 18))).card : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  unfold target_pred
  let S : Finset ℕ := {5, 11, 41, 61, 251, 601, 641}
  have hS : S ⊆ (Finset.Icc 2 1000).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12) ∧ Nat.Prime (p + 18)) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hc : S.card = 7 := by decide
  have hL := Finset.card_le_card hS
  rw [hc] at hL
  refine le_trans (show _ ≤ (7:ℝ) by norm_num) ?_
  exact_mod_cast hL

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
