import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/da/b58-data-processing-tv/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Data Processing Inequality (Total Variation):
    for any row-stochastic channel `K`, `TV(p K, q K) ≤ C · TV(p, q)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (K : Fin n → Fin m → ℝ) (p q : Fin n → ℝ),
    (∀ i j, 0 ≤ K i j) → (∀ i, (∑ j : Fin m, K i j) = 1) →
    (∑ j : Fin m, |∑ i : Fin n, (p i - q i) * K i j|) ≤ C * ∑ i : Fin n, |p i - q i|

theorem target_bound : target_pred (1) := by
  intro n m K p q hK hKsum
  rw [one_mul]
  calc
    _ ≤ ∑ j : Fin m, ∑ i : Fin n, |p i-q i| * K i j := by
      apply Finset.sum_le_sum
      intro j _
      have h := Finset.abs_sum_le_sum_abs (fun i : Fin n => (p i-q i)*K i j) Finset.univ
      simpa only [abs_mul,show ∀ i : Fin n, |K i j| = K i j from fun i => abs_of_nonneg (hK i j)] using h
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,hKsum,mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
