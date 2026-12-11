module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/b43-sathe-selberg-omega3-count-le-200/ (exclude .lake/) -/


namespace SharpBounds

/-- Sathe–Selberg Stratum Count #{1 ≤ n ≤ 200 : ω(n) = 3} ≥ C (`|{1 <= n <= 200 : omega(n) = 3}| >= C  (25 -> sharp 31)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card = 3)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (31) := by
  unfold target_pred
  have hEq (n : ℕ) (hn : 0 < n) :
      (Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors_of_ne_zero hn.ne']
    constructor
    · exact And.right
    · intro h
      exact ⟨⟨h.1.two_le,Nat.le_of_dvd hn h.2⟩,h⟩
  let S : Finset ℕ := {30, 42, 60, 66, 70, 78, 84, 90, 102, 105, 110, 114, 120, 126, 130, 132, 138, 140, 150, 154, 156, 165, 168, 170, 174, 180, 182, 186, 190, 195, 198}
  have hS : S ⊆ (Finset.Icc 1 200).filter (fun n => ((Finset.Icc 2 n).filter
      (fun p => Nat.Prime p ∧ p ∣ n)).card = 3) := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine Finset.mem_filter.mpr ⟨by decide,?_⟩ <;>
      rw [hEq _ (by norm_num)] <;> norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat, List.toFinset_cons,
      List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty, Finset.mem_insert, Finset.mem_singleton]
  have h := Finset.card_le_card hS
  rw [show S.card = 31 by decide] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
