import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

namespace Euclid347

theorem ptolemy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c q : E) :
    dist a c * dist b q ≤ dist a b * dist c q + dist a q * dist b c := by
  by_cases ha : a = q
  · subst a
    simp [dist_comm, mul_comm]
  by_cases hb : b = q
  · subst b
    simp only [dist_self, mul_zero]
    positivity
  by_cases hc : c = q
  · subst c
    simp
  let inv := EuclideanGeometry.inversion q 1
  have h (x y : E) (hx : x ≠ q) (hy : y ≠ q) :
      dist (inv x) (inv y) = (1 / (dist x q * dist y q)) * dist x y := by
    simpa only [inv, one_pow] using EuclideanGeometry.dist_inversion_inversion hx hy (1 : ℝ)
  let P := dist a q * dist b q * dist c q
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) dist_nonneg
  have hA := dist_ne_zero.mpr ha
  have hB := dist_ne_zero.mpr hb
  have hC := dist_ne_zero.mpr hc
  have ht := mul_le_mul_of_nonneg_right (dist_triangle (inv a) (inv b) (inv c)) hP
  rw [h a c ha hc, h a b ha hb, h b c hb hc, add_mul] at ht
  have hac : 1 / (dist a q * dist c q) * dist a c * P = dist a c * dist b q := by
    dsimp [P]
    field_simp
  have hab : 1 / (dist a q * dist b q) * dist a b * P = dist a b * dist c q := by
    dsimp [P]
    field_simp
  have hbc : 1 / (dist b q * dist c q) * dist b c * P = dist a q * dist b c := by
    dsimp [P]
    field_simp
  rwa [hac, hab, hbc] at ht

end Euclid347

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pt/b52-ptolemy-euclidean-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Ptolemy's Inequality in `ℝ^d`:
    `‖a-c‖‖b-d‖ ≤ C (‖a-b‖‖c-d‖ + ‖a-d‖‖b-c‖)` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (a b c q : Fin d → ℝ),
    let dist := fun u v : Fin d → ℝ => Real.sqrt (∑ k : Fin d, (u k - v k) ^ 2)
    dist a c * dist b q ≤ C * (dist a b * dist c q + dist a q * dist b c)

theorem target_bound : target_pred (1) := by
  intro d a b c q
  let e (u : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  have he (u v : Fin d → ℝ) :
      dist (e u) (e v) = Real.sqrt (∑ k : Fin d, (u k-v k)^2) := by
    rw [EuclideanSpace.dist_eq]
    simp only [e, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  simpa only [he, one_mul] using Euclid347.ptolemy (e a) (e b) (e c) (e q)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
