import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-cassels-reverse-cauchy-12-23/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-cassels-reverse-cauchy-12-23` — Matrix Analysis · Cassels–Kantorovich Conditioning):
    Cassels Weighted Multiplicative Reverse Cauchy–Schwarz Constant on Ratio Cone [12, 23].
    J. W. S. Cassels's (1951) exact weighted multiplicative reverse Cauchy–Schwarz constant (p+q)²/(4pq) = 1225/1104 for ratio cone [12, 23], sharpening the uncoupled ratio bound (p/q)² = 529/144. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x y : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ y i ∧ (12 : ℝ) * y i ≤ x i ∧ x i ≤ (23 : ℝ) * y i) →
    (∑ i : Fin n, w i * (x i) ^ 2) * (∑ i : Fin n, w i * (y i) ^ 2) ≤
      C * (∑ i : Fin n, w i * x i * y i) ^ 2

theorem target_bound : target_pred (1225/1104) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x y h
  let A : ℝ := ∑ i : Fin n, w i * (x i)^2
  let B : ℝ := ∑ i : Fin n, w i * (y i)^2
  let D : ℝ := ∑ i : Fin n, w i * x i * y i
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (h i).1 (sq_nonneg _))
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (h i).1 (sq_nonneg _))
  have hlin : A + (276 : ℝ)*B ≤ (35 : ℝ)*D := by
    simp only [A, B, D, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hw, _, hp, hq⟩ := h i
    nlinarith only [mul_nonneg hw (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq))]
  have hnonneg : 0 ≤ A + (276 : ℝ)*B := add_nonneg hA (mul_nonneg (by norm_num) hB)
  have hs := pow_le_pow_left₀ hnonneg hlin 2
  change A * B ≤ (1225/1104 : ℝ) * D^2
  nlinarith only [hs, sq_nonneg (A - (276 : ℝ)*B)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
