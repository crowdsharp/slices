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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b44-mazur-anomalous-primes-37a1-count-p200/ (exclude .lake/) -/


namespace SharpBounds

/-- Mazur Anomalous Prime Count #{2 ≤ p ≤ 200 Prime, p ≠ 37 : a_p(E_{37a1}) = 1} ≥ C (Primes 53 and 127) (`|{2 <= p <= 200 prime, p != 37 : #E_{37a1}^{aff}(F_p) = p - 1}| >= C  (1 -> sharp 2)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 2 200).filter (fun p => Nat.Prime p ∧ p ≠ 37 ∧ ((Finset.Icc 0 (p - 1) ×ˢ Finset.Icc 0 (p - 1)).filter (fun xy => (xy.2 ^ 2 + xy.2) % p = (xy.1 ^ 3 + p ^ 2 - xy.1) % p)).card + 1 = p)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  let P : Finset ℕ := {53, 127}
  have hpz (p : ℕ) (f : ℕ → ℕ → Prop) [DecidableRel f] :
      ((Finset.range p ×ˢ Finset.range p).filter (fun xy => f xy.1 xy.2)).card =
        ((List.range p).map (fun x => ((List.range p).map (fun y => if f x y then 1 else 0)).sum)).sum := by
    rw [Finset.card_filter, Finset.sum_product]
    rfl
  have h53 : ((Finset.range 53 ×ˢ Finset.range 53).filter (fun xy => (fun (x y : ℕ) => (y^2+y) % 53 = (x^3+53^2-x) % 53) xy.1 xy.2)).card = 52 := by
    exact (hpz 53 (fun (x y : ℕ) => (y^2+y) % 53 = (x^3+53^2-x) % 53)).trans (by rfl)
  have h127 : ((Finset.range 127 ×ˢ Finset.range 127).filter (fun xy => (fun (x y : ℕ) => (y^2+y) % 127 = (x^3+127^2-x) % 127) xy.1 xy.2)).card = 126 := by
    exact (hpz 127 (fun (x y : ℕ) => (y^2+y) % 127 = (x^3+127^2-x) % 127)).trans (by rfl)
  have hs : P ⊆ (Finset.Icc 2 200).filter (fun p => Nat.Prime p ∧ p ≠ 37 ∧ (((Finset.Icc 0 (p-1)) ×ˢ (Finset.Icc 0 (p-1))).filter
      (fun xy => (fun (x y : ℕ) => (y^2+y) % p = (x^3+p^2-x) % p) xy.1 xy.2)).card + 1 = p) := by
    intro p hp
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, by norm_num, ?_⟩
      rw [show Finset.Icc (0:ℕ) (53-1) = Finset.range 53 by decide]
      rw [h53]
    · refine Finset.mem_filter.mpr ⟨by decide, by norm_num, by norm_num, ?_⟩
      rw [show Finset.Icc (0:ℕ) (127-1) = Finset.range 127 by decide]
      rw [h127]
  have h := Finset.card_le_card hs
  rw [show P.card = 2 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
