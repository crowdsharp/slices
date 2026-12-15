import MontgomerySimpleZerosDag.Specs
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Star

namespace MontgomerySimpleZerosDag.UpperHalfPlaneReflectionSimpleZerosAdapter

open Specs
open scoped ComplexConjugate

theorem schwarz_refl_simple_zeros_ok : UpperHalfPlaneReflectionSimpleZerosAdapterSpec := by
  intro hreal hupper s hre hre1 hz
  rcases lt_trichotomy s.im 0 with hlow | hzero | hhigh
  · have hsz : s ≠ 1 := by
      intro he
      simp [he] at hre1
    have hsc : riemannZeta (conj s) = 0 := by rw [riemannZeta_conj, hz, map_zero]
    have hu := hupper (conj s) (by simpa using hre) (by simpa using hre1)
      (by simpa using hlow) hsc
    intro hdz
    have h := (differentiableAt_riemannZeta hsz).hasDerivAt.conj_conj
    have hfun : conj ∘ riemannZeta ∘ conj = riemannZeta := by
      funext z
      simp [Function.comp_apply, riemannZeta_conj]
    rw [hfun, hdz, map_zero] at h
    exact hu h.deriv
  · have hs : (s.re : ℂ) = s := Complex.ext (by simp) (by simp [hzero])
    exact (hreal s.re hre hre1 (hs ▸ hz)).elim
  · exact hupper s hre hre1 hhigh hz

#print axioms schwarz_refl_simple_zeros_ok

end MontgomerySimpleZerosDag.UpperHalfPlaneReflectionSimpleZerosAdapter
