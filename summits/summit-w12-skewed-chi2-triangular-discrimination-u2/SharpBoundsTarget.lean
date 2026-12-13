import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-skewed-chi2-triangular-discrimination-u2`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-skewed-chi2-triangular-discrimination-u2/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-skewed-chi2-triangular-discrimination-u2`, `S-2231`):
    Skewed Pearson–Neyman χ² vs. Triangular-Discrimination All-n f-Divergence Theorem (Weight u = 2).
    Proves the sharp f-divergence dominance 9·Δ(P, Q) ≤ 4·χ²(P‖Q) + χ²(Q‖P) across all finite probability spaces.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-skewed-chi2-triangular-discrimination-u2/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    (9 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤
      (4 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / q i) + (∑ i : Fin n, (p i - q i) ^ 2 / p i)

theorem target_theorem : target_conjecture := by
  intro n p q h _ _
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp, hq⟩ := h i
  have hs := add_pos hp hq
  have hpoint : (9 : ℝ) / (p i + q i) ≤ (4 : ℝ) / q i + 1 / p i := by
    field_simp [hp, hq, hs]
    nlinarith only [sq_nonneg ((2 : ℝ) * p i - q i)]
  calc
    _ = (p i - q i)^2 * ((9 : ℝ) / (p i + q i)) := by ring
    _ ≤ (p i - q i)^2 * ((4 : ℝ) / q i + 1 / p i) :=
      mul_le_mul_of_nonneg_left hpoint (sq_nonneg _)
    _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
