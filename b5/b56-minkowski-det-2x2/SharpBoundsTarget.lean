import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Minkowski Determinant Inequality:
    for 2×2 symmetric PSD `A, B`, `C · (√(det A) + √(det B)) ≤ √(det (A + B))` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    A 0 1 = A 1 0 → B 0 1 = B 1 0 →
    0 ≤ A 0 0 → 0 ≤ A 1 1 → 0 ≤ A.det →
    0 ≤ B 0 0 → 0 ≤ B 1 1 → 0 ≤ B.det →
    C * (Real.sqrt A.det + Real.sqrt B.det) ≤ Real.sqrt (A + B).det

end SharpBounds

namespace SharpBounds
private theorem cross_bound : ∀ a b d a' b' d' : ℝ,
    0 ≤ a → 0 ≤ d → b ^ 2 ≤ a * d →
    0 ≤ a' → 0 ≤ d' → b' ^ 2 ≤ a' * d' →
    2 * Real.sqrt ((a * d - b ^ 2) * (a' * d' - b' ^ 2)) ≤ a * d' + a' * d - 2 * b * b' := by
  intro a b d a' b' d' ha hd hba ha' hd' hba'
  let u := Real.sqrt (a*d-b^2)
  let v := Real.sqrt (a'*d'-b'^2)
  have hu : u^2 = a*d-b^2 := Real.sq_sqrt (by linarith)
  have hv : v^2 = a'*d'-b'^2 := Real.sq_sqrt (by linarith)
  have hab : (b*b' + u*v)^2 ≤ (a*d)*(a'*d') := by
    rw [show a*d = b^2+u^2 by linarith, show a'*d' = b'^2+v^2 by linarith]
    nlinarith only [sq_nonneg (b*v-b'*u)]
  have hn : 0 ≤ a*d' + a'*d := add_nonneg (mul_nonneg ha hd') (mul_nonneg ha' hd)
  have hs : (2*(b*b'+u*v))^2 ≤ (a*d'+a'*d)^2 := by
    nlinarith only [hab, sq_nonneg (a*d'-a'*d)]
  rw [Real.sqrt_mul (sub_nonneg.mpr hba)]
  change 2*(u*v) ≤ _
  by_contra! h
  have ht : a*d'+a'*d < 2*(b*b'+u*v) := by linarith
  nlinarith only [hs, mul_self_lt_mul_self hn ht]

theorem target_bound : target_pred (1) := by
  intro A B hA hB ha hd hdet hb he hdet'
  have eA : A.det = A 0 0 * A 1 1 - (A 0 1)^2 := by rw [Matrix.det_fin_two, ← hA, sq]
  have eB : B.det = B 0 0 * B 1 1 - (B 0 1)^2 := by rw [Matrix.det_fin_two, ← hB, sq]
  have hc := cross_bound (A 0 0) (A 0 1) (A 1 1) (B 0 0) (B 0 1) (B 1 1) ha hd (by linarith only [hdet,eA]) hb he (by linarith only [hdet',eB])
  rw [← eA, ← eB, Real.sqrt_mul hdet] at hc
  have es : (A+B).det = A.det+B.det+(A 0 0*B 1 1+B 0 0*A 1 1-2*A 0 1*B 0 1) := by
    rw [eA,eB,Matrix.det_fin_two]
    simp only [Matrix.add_apply, ← hA, ← hB]
    ring
  have hu := Real.sq_sqrt hdet
  have hv := Real.sq_sqrt hdet'
  rw [one_mul, Real.le_sqrt (by positivity) (by nlinarith only [hc, es, hdet, hdet', mul_nonneg (Real.sqrt_nonneg A.det) (Real.sqrt_nonneg B.det)])]
  nlinarith only [hc,es,hu,hv]
end SharpBounds

#print axioms SharpBounds.target_bound
