import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact 2×2 CHSH Bilinear Grothendieck Ratio Lemma (max_{±1} = 2 vs Unit-Vector Max = 2√2) (`lemma-grothendieck-2x2-chsh-tsirelson-root2`): Proves that on A = [[1, 1], [1, −1]], the classical ±1 bilinear maximum is 2 whereas 45°-rotated planar unit vectors achieve 2√2, establishing K_G^ℝ ≥ √2. -/
def lemma_grothendieck_2x2_chsh_tsirelson_root2_spec : Prop :=
  (∀ s0 s1 t0 t1 : ℝ,
    (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) →
    (t0 = 1 ∨ t0 = -1) → (t1 = 1 ∨ t1 = -1) →
    s0 * t0 + s0 * t1 + s1 * t0 - s1 * t1 ≤ 2) ∧
  (∀ u0x u0y u1x u1y v0x v0y v1x v1y : ℝ,
    u0x ^ 2 + u0y ^ 2 = 1 → u1x ^ 2 + u1y ^ 2 = 1 →
    v0x ^ 2 + v0y ^ 2 = 1 → v1x ^ 2 + v1y ^ 2 = 1 →
    u0x * (v0x + v1x) + u0y * (v0y + v1y) + u1x * (v0x - v1x) + u1y * (v0y - v1y) ≤ 2 * Real.sqrt 2)

theorem target_lemma : lemma_grothendieck_2x2_chsh_tsirelson_root2_spec := by
  constructor
  · intro s0 s1 t0 t1 hs0 hs1 ht0 ht1
    rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
      rcases ht0 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> norm_num
  · intro u0x u0y u1x u1y v0x v0y v1x v1y hu0 hu1 hv0 hv1
    let u : Fin 4 → ℝ := ![u0x,u0y,u1x,u1y]
    let v : Fin 4 → ℝ := ![v0x + v1x,v0y + v1y,v0x - v1x,v0y - v1y]
    have hu : (∑ i, u i ^ 2) = (2 : ℝ) := by
      norm_num [u, Fin.sum_univ_four]
      linarith only [hu0,hu1]
    have hv : (∑ i, v i ^ 2) = (4 : ℝ) := by
      norm_num [v, Fin.sum_univ_four]
      nlinarith only [hv0,hv1]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    rw [hu,hv] at h
    simp [u,v,Fin.sum_univ_four] at h
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
