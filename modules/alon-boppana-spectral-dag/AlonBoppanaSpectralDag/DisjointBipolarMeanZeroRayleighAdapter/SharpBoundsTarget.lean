import AlonBoppanaSpectralDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace AlonBoppanaSpectralDag.DisjointBipolarMeanZeroRayleighAdapter


theorem disjoint_bipolar_rayleigh_ok : AlonBoppanaSpectralDag.Specs.DisjointBipolarMeanZeroRayleighAdapterSpec := by
  intro n adj y z lam hsym hy hz hdisj hcross hyR hzR
  let a := ∑ u : Fin n, z u
  let b := ∑ u : Fin n, y u
  let x (u : Fin n) := a * y u - b * z u
  have hb : 0 < b := hy
  have ha : 0 < a := hz
  refine ⟨x, ?_, ?_, ?_⟩
  · simp_rw [x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change a * b - b * a = 0
    ring
  · have hn : ∃ u, y u ≠ 0 := by
      by_contra! h
      simp [h] at hy
    obtain ⟨u, hu⟩ := hn
    have hzu := (hdisj u).resolve_left hu
    exact ⟨u, by simpa only [x, hzu, mul_zero, sub_zero] using mul_ne_zero ha.ne' hu⟩
  · have hsq (u : Fin n) : (x u)^2 = a^2 * (y u)^2 + b^2 * (z u)^2 := by
      rcases hdisj u with h | h <;> simp [x, h, mul_pow]
    have henergy (u v : Fin n) :
        (if adj u v = true then x u * x v else 0) =
          a^2 * (if adj u v = true then y u * y v else 0) +
          b^2 * (if adj u v = true then z u * z v else 0) := by
      by_cases h : adj u v = true
      · have hrev : adj v u = true := (hsym v u).trans h
        have h₁ : y u * z v = 0 := hcross u v h
        have h₂ : z u * y v = 0 := by rw [mul_comm, hcross v u hrev]
        simp only [h, ite_true, x]
        calc
          _ = a^2 * (y u * y v) + b^2 * (z u * z v) -
              a * b * (y u * z v) - a * b * (z u * y v) := by ring
          _ = _ := by rw [h₁, h₂, mul_zero, sub_zero, sub_zero]
      · simp [h]
    simp_rw [hsq, henergy, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_add]
    convert add_le_add (mul_le_mul_of_nonneg_left hyR (sq_nonneg a))
      (mul_le_mul_of_nonneg_left hzR (sq_nonneg b)) using 1 <;> ring

end AlonBoppanaSpectralDag.DisjointBipolarMeanZeroRayleighAdapter
