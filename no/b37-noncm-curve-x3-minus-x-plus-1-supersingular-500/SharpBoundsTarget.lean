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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b37-noncm-curve-x3-minus-x-plus-1-supersingular-500/ (exclude .lake/) -/


namespace SharpBounds

/-- Supersingular Prime Count π_{E,0}(500) ≥ C on Non-CM Curve E : y² = x³ − x + 1 (5 ≤ p ≤ 500) (`|{5 <= p <= 500 prime : N_aff(y^2 = x^3 - x + 1 mod p) = p}| >= C  (exact count = 5: p = 59, 97, 109, 157, 227)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 5 500).filter (fun p => Nat.Prime p ∧ (((Finset.range p ×ˢ Finset.range p).filter (fun xy => (xy.2 ^ 2 + xy.1) % p = (xy.1 ^ 3 + 1) % p)).card) = p)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (5) := by
  unfold target_pred
  let P : Finset ℕ := {59, 97, 109, 157, 227}
  have hpz (p : ℕ) (f : ℕ → ℕ → Prop) [DecidableRel f] :
      ((Finset.range p ×ˢ Finset.range p).filter (fun xy => f xy.1 xy.2)).card =
        ((List.range p).map (fun x => ((List.range p).map (fun y => if f x y then 1 else 0)).sum)).sum := by
    rw [Finset.card_filter, Finset.sum_product]
    rfl
  have h59 : ((Finset.range 59 ×ˢ Finset.range 59).filter (fun xy => (fun (x y : ℕ) => (y^2+x) % 59 = (x^3+1) % 59) xy.1 xy.2)).card = 59 := by
    exact (hpz 59 (fun (x y : ℕ) => (y^2+x) % 59 = (x^3+1) % 59)).trans (by rfl)
  have h97 : ((Finset.range 97 ×ˢ Finset.range 97).filter (fun xy => (fun (x y : ℕ) => (y^2+x) % 97 = (x^3+1) % 97) xy.1 xy.2)).card = 97 := by
    exact (hpz 97 (fun (x y : ℕ) => (y^2+x) % 97 = (x^3+1) % 97)).trans (by rfl)
  have h109 : ((Finset.range 109 ×ˢ Finset.range 109).filter (fun xy => (fun (x y : ℕ) => (y^2+x) % 109 = (x^3+1) % 109) xy.1 xy.2)).card = 109 := by
    exact (hpz 109 (fun (x y : ℕ) => (y^2+x) % 109 = (x^3+1) % 109)).trans (by rfl)
  have h157 : ((Finset.range 157 ×ˢ Finset.range 157).filter (fun xy => (fun (x y : ℕ) => (y^2+x) % 157 = (x^3+1) % 157) xy.1 xy.2)).card = 157 := by
    exact (hpz 157 (fun (x y : ℕ) => (y^2+x) % 157 = (x^3+1) % 157)).trans (by rfl)
  have h227 : ((Finset.range 227 ×ˢ Finset.range 227).filter (fun xy => (fun (x y : ℕ) => (y^2+x) % 227 = (x^3+1) % 227) xy.1 xy.2)).card = 227 := by
    exact (hpz 227 (fun (x y : ℕ) => (y^2+x) % 227 = (x^3+1) % 227)).trans (by rfl)
  have hs : P ⊆ (Finset.Icc 5 500).filter (fun p => Nat.Prime p ∧ (((Finset.range p) ×ˢ (Finset.range p)).filter
      (fun xy => (fun (x y : ℕ) => (y^2+x) % p = (x^3+1) % p) xy.1 xy.2)).card = p) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h59
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h97
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h109
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h157
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩
      exact h227
  have h := Finset.card_le_card hs
  rw [show P.card = 5 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
