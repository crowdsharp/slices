module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sl/b40-sl3z-primitive-lattice-vectors-box3/ (exclude .lake/) -/


namespace SharpBounds

/-- Primitive ℤ³ Lattice Vector Count #{(a,b,c) ∈ [−3, 3]³ \ {0} : gcd(|a|,|b|,|c|) = 1} ≥ C (`|{(a,b,c) in [-3, 3]^3 \ {0} : gcd(|a|, gcd(|b|, |c|)) = 1}| >= C  (250 -> sharp 290)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc (-3 : ℤ) 3) ×ˢ ((Finset.Icc (-3 : ℤ) 3) ×ˢ (Finset.Icc (-3 : ℤ) 3))).filter (fun v => (v.1 ≠ 0 ∨ v.2.1 ≠ 0 ∨ v.2.2 ≠ 0) ∧ Nat.gcd v.1.natAbs (Nat.gcd v.2.1.natAbs v.2.2.natAbs) = 1)).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (290) := by
  unfold target_pred
  have h : (Finset.Icc (-3 : ℤ) 3) = {-3,-2,-1,0,1,2,3} := by decide
  rw [h]
  simp only [Finset.card_filter, Finset.sum_product]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.filter_insert, Finset.filter_singleton, Finset.card_insert_of_notMem]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
