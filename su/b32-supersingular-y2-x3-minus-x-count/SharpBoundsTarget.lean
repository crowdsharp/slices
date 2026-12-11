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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b32-supersingular-y2-x3-minus-x-count/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified count `≥ C` of odd primes `p ≤ 100` where `y² = x³ - x` is supersingular (`#E_aff(F_p) = p`; `C = 13` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 3 100).filter (fun p =>
    Nat.Prime p ∧ (((Finset.range p).product (Finset.range p)).filter
      (fun pt => ((pt.2 : ℤ) ^ 2 - ((pt.1 : ℤ) ^ 3 - (pt.1 : ℤ))) % (p : ℤ) = 0)).card = p)).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (13) := by
  unfold target_pred
  let P : Finset ℕ := {3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83}
  have hpz (p : ℕ) (f : ℕ → ℕ → Prop) [DecidableRel f] :
      ((Finset.range p ×ˢ Finset.range p).filter (fun xy => f xy.1 xy.2)).card =
        ((List.range p).map (fun x => ((List.range p).map (fun y => if f x y then 1 else 0)).sum)).sum := by
    rw [Finset.card_filter, Finset.sum_product]
    rfl
  have h3 : ((Finset.range 3 ×ˢ Finset.range 3).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (3:ℤ) = 0) xy.1 xy.2)).card = 3 := by
    exact (hpz 3 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (3:ℤ) = 0)).trans (by rfl)
  have h7 : ((Finset.range 7 ×ˢ Finset.range 7).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (7:ℤ) = 0) xy.1 xy.2)).card = 7 := by
    exact (hpz 7 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (7:ℤ) = 0)).trans (by rfl)
  have h11 : ((Finset.range 11 ×ˢ Finset.range 11).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (11:ℤ) = 0) xy.1 xy.2)).card = 11 := by
    exact (hpz 11 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (11:ℤ) = 0)).trans (by rfl)
  have h19 : ((Finset.range 19 ×ˢ Finset.range 19).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (19:ℤ) = 0) xy.1 xy.2)).card = 19 := by
    exact (hpz 19 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (19:ℤ) = 0)).trans (by rfl)
  have h23 : ((Finset.range 23 ×ˢ Finset.range 23).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (23:ℤ) = 0) xy.1 xy.2)).card = 23 := by
    exact (hpz 23 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (23:ℤ) = 0)).trans (by rfl)
  have h31 : ((Finset.range 31 ×ˢ Finset.range 31).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (31:ℤ) = 0) xy.1 xy.2)).card = 31 := by
    exact (hpz 31 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (31:ℤ) = 0)).trans (by rfl)
  have h43 : ((Finset.range 43 ×ˢ Finset.range 43).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (43:ℤ) = 0) xy.1 xy.2)).card = 43 := by
    exact (hpz 43 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (43:ℤ) = 0)).trans (by rfl)
  have h47 : ((Finset.range 47 ×ˢ Finset.range 47).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (47:ℤ) = 0) xy.1 xy.2)).card = 47 := by
    exact (hpz 47 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (47:ℤ) = 0)).trans (by rfl)
  have h59 : ((Finset.range 59 ×ˢ Finset.range 59).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (59:ℤ) = 0) xy.1 xy.2)).card = 59 := by
    exact (hpz 59 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (59:ℤ) = 0)).trans (by rfl)
  have h67 : ((Finset.range 67 ×ˢ Finset.range 67).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (67:ℤ) = 0) xy.1 xy.2)).card = 67 := by
    exact (hpz 67 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (67:ℤ) = 0)).trans (by rfl)
  have h71 : ((Finset.range 71 ×ˢ Finset.range 71).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (71:ℤ) = 0) xy.1 xy.2)).card = 71 := by
    exact (hpz 71 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (71:ℤ) = 0)).trans (by rfl)
  have h79 : ((Finset.range 79 ×ˢ Finset.range 79).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (79:ℤ) = 0) xy.1 xy.2)).card = 79 := by
    exact (hpz 79 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (79:ℤ) = 0)).trans (by rfl)
  have h83 : ((Finset.range 83 ×ˢ Finset.range 83).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (83:ℤ) = 0) xy.1 xy.2)).card = 83 := by
    exact (hpz 83 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (83:ℤ) = 0)).trans (by rfl)
  have hs : P ⊆ (Finset.Icc 3 100).filter (fun p => Nat.Prime p ∧ (((Finset.range p) ×ˢ (Finset.range p)).filter
      (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 - (x:ℤ))) % (p:ℤ) = 0) xy.1 xy.2)).card = p) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h3
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h7
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h11
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h19
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h23
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h31
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h43
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h47
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h59
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h67
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h71
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h79
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h83
  have h := Finset.card_le_card hs
  rw [show P.card = 13 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
