module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b32-supersingular-y2-x3-plus-1-count/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified count `≥ C` of primes `5 ≤ p ≤ 100` where `y² = x³ + 1` is supersingular (`#E_aff(F_p) = p`; `C = 12` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 5 100).filter (fun p =>
    Nat.Prime p ∧ (((Finset.range p).product (Finset.range p)).filter
      (fun pt => ((pt.2 : ℤ) ^ 2 - ((pt.1 : ℤ) ^ 3 + 1)) % (p : ℤ) = 0)).card = p)).card : ℝ)

private def curve (p x y : ℕ) : Prop := ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (p:ℤ) = 0

private instance (p x y : ℕ) : Decidable (curve p x y) :=
  inferInstanceAs (Decidable (((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (p:ℤ) = 0))

private def pointCount (p : ℕ) : ℕ :=
  ((List.range p).map (fun x => ((List.range p).map
    (fun y => if curve p x y then 1 else 0)).sum)).sum

private theorem pointCount_eq (p : ℕ) :
    ((Finset.range p ×ˢ Finset.range p).filter (fun xy => curve p xy.1 xy.2)).card =
      pointCount p := by
  rw [Finset.card_filter, Finset.sum_product]
  rfl

section SupersingularChecks

set_option maxRecDepth 4096

private theorem pointCount5 : pointCount 5 = 5 := by decide +kernel
private theorem pointCount11 : pointCount 11 = 11 := by decide +kernel
private theorem pointCount17 : pointCount 17 = 17 := by decide +kernel
private theorem pointCount23 : pointCount 23 = 23 := by decide +kernel
private theorem pointCount29 : pointCount 29 = 29 := by decide +kernel
private theorem pointCount41 : pointCount 41 = 41 := by decide +kernel
private theorem pointCount47 : pointCount 47 = 47 := by decide +kernel
private theorem pointCount53 : pointCount 53 = 53 := by decide +kernel
private theorem pointCount59 : pointCount 59 = 59 := by decide +kernel
private theorem pointCount71 : pointCount 71 = 71 := by decide +kernel
private theorem pointCount83 : pointCount 83 = 83 := by decide +kernel
private theorem pointCount89 : pointCount 89 = 89 := by decide +kernel

end SupersingularChecks

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12) := by
  unfold target_pred
  let P : Finset ℕ := {5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89}
  have hs : P ⊆ (Finset.Icc 5 100).filter (fun p =>
      Nat.Prime p ∧ ((Finset.range p ×ˢ Finset.range p).filter
        (fun xy => curve p xy.1 xy.2)).card = p) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
    all_goals rw [pointCount_eq]
    all_goals simp only [pointCount5, pointCount11, pointCount17, pointCount23, pointCount29, pointCount41, pointCount47, pointCount53, pointCount59, pointCount71, pointCount83, pointCount89]
  have h := Finset.card_le_card hs
  rw [show P.card = 12 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
