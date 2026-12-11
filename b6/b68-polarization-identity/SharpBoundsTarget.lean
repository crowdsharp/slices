module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b68-polarization-identity/ (exclude .lake/) -/


namespace SharpBounds

/-- Real Hilbert space polarization identity on `Fin n → ℝ` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → ℝ),
    |((∑ i : Fin n, (x i + y i) ^ 2) - (∑ i : Fin n, (x i - y i) ^ 2)) / 4 -
      (∑ i : Fin n, x i * y i)| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro n x y
  have h : (∑ i : Fin n, (x i + y i) ^ 2) - (∑ i : Fin n, (x i - y i) ^ 2) = 4 * ∑ i : Fin n, x i * y i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h]
  have hz : (4 * (∑ i : Fin n, x i * y i)) / 4 - (∑ i : Fin n, x i * y i) = 0 := by ring
  norm_num [hz]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
