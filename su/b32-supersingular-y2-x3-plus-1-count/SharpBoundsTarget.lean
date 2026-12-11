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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (12) := by
  unfold target_pred
  let P : Finset ℕ := {5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89}
  have hpz (p : ℕ) (f : ℕ → ℕ → Prop) [DecidableRel f] :
      ((Finset.range p ×ˢ Finset.range p).filter (fun xy => f xy.1 xy.2)).card =
        ((List.range p).map (fun x => ((List.range p).map (fun y => if f x y then 1 else 0)).sum)).sum := by
    rw [Finset.card_filter, Finset.sum_product]
    rfl
  have h5 : ((Finset.range 5 ×ˢ Finset.range 5).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (5:ℤ) = 0) xy.1 xy.2)).card = 5 := by
    exact (hpz 5 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (5:ℤ) = 0)).trans (by rfl)
  have h11 : ((Finset.range 11 ×ˢ Finset.range 11).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (11:ℤ) = 0) xy.1 xy.2)).card = 11 := by
    exact (hpz 11 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (11:ℤ) = 0)).trans (by rfl)
  have h17 : ((Finset.range 17 ×ˢ Finset.range 17).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (17:ℤ) = 0) xy.1 xy.2)).card = 17 := by
    exact (hpz 17 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (17:ℤ) = 0)).trans (by rfl)
  have h23 : ((Finset.range 23 ×ˢ Finset.range 23).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (23:ℤ) = 0) xy.1 xy.2)).card = 23 := by
    exact (hpz 23 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (23:ℤ) = 0)).trans (by rfl)
  have h29 : ((Finset.range 29 ×ˢ Finset.range 29).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (29:ℤ) = 0) xy.1 xy.2)).card = 29 := by
    exact (hpz 29 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (29:ℤ) = 0)).trans (by rfl)
  have h41 : ((Finset.range 41 ×ˢ Finset.range 41).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (41:ℤ) = 0) xy.1 xy.2)).card = 41 := by
    exact (hpz 41 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (41:ℤ) = 0)).trans (by rfl)
  have h47 : ((Finset.range 47 ×ˢ Finset.range 47).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (47:ℤ) = 0) xy.1 xy.2)).card = 47 := by
    exact (hpz 47 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (47:ℤ) = 0)).trans (by rfl)
  have h53 : ((Finset.range 53 ×ˢ Finset.range 53).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (53:ℤ) = 0) xy.1 xy.2)).card = 53 := by
    exact (hpz 53 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (53:ℤ) = 0)).trans (by rfl)
  have h59 : ((Finset.range 59 ×ˢ Finset.range 59).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (59:ℤ) = 0) xy.1 xy.2)).card = 59 := by
    exact (hpz 59 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (59:ℤ) = 0)).trans (by rfl)
  have h71 : ((Finset.range 71 ×ˢ Finset.range 71).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (71:ℤ) = 0) xy.1 xy.2)).card = 71 := by
    exact (hpz 71 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (71:ℤ) = 0)).trans (by rfl)
  have h83 : ((Finset.range 83 ×ˢ Finset.range 83).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (83:ℤ) = 0) xy.1 xy.2)).card = 83 := by
    exact (hpz 83 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (83:ℤ) = 0)).trans (by rfl)
  have h89 : ((Finset.range 89 ×ˢ Finset.range 89).filter (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (89:ℤ) = 0) xy.1 xy.2)).card = 89 := by
    exact (hpz 89 (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (89:ℤ) = 0)).trans (by rfl)
  have hs : P ⊆ (Finset.Icc 5 100).filter (fun p => Nat.Prime p ∧ (((Finset.range p) ×ˢ (Finset.range p)).filter
      (fun xy => (fun (x y : ℕ) => ((y:ℤ)^2 - ((x:ℤ)^3 + 1)) % (p:ℤ) = 0) xy.1 xy.2)).card = p) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h5
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h11
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h17
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h23
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h29
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h41
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h47
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h53
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h59
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h71
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h83
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h89
  have h := Finset.card_le_card hs
  rw [show P.card = 12 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
