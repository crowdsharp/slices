import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Flat Littlewood `±1` Polynomial of length `7`:
    existence of `a : Fin 7 → ℤ` (`±1`) such that `‖∑ k, a k · z^k‖ ≤ C` for all `|z| = 1`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ a : Fin 7 → ℤ,
    (∀ k : Fin 7, a k = 1 ∨ a k = -1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k : Fin 7, (a k : ℂ) * z ^ k.1‖ ≤ C

end SharpBounds

namespace SharpBounds
open scoped ComplexConjugate in
theorem target_bound : target_pred (450693909433/125000000000) := by
  let a : Fin 7 → ℤ := ![1,1,1,-1,-1,1,-1]
  refine ⟨by norm_num,a,by decide,?_⟩
  intro z hz
  let w := conj z
  let p : ℂ := 1 + z + z^2 - z^3 - z^4 + z^5 - z^6
  have ev : (∑ k : Fin 7, (a k:ℂ)*z^k.val) = p := by
    norm_num [a,p,Fin.sum_univ_succ] <;> ring
  rw [ev]
  have unit : z*w = 1 := by simp [w,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  have hw : ‖w‖ = 1 := by simpa [w] using hz
  have hp : p*conj p = 7 - z^2 - w^2 - z^4 - w^4 - z^6 - w^6 := by
    dsimp only [p]
    simp only [map_add,map_sub,map_one,map_pow]
    change (1 + z + z^2 - z^3 - z^4 + z^5 - z^6)*(1 + w + w^2 - w^3 - w^4 + w^5 - w^6) = _
    linear_combination (6 - w - 2*w^2 + w^3 - w^5 - z + 5*z*w - 2*z*w^2 - z*w^3 + 2*z*w^4 - z*w^5 - 2*z^2 - 2*z^2*w + 4*z^2*w^2 - z^2*w^3 + z^2*w^5 + z^3 - z^3*w - z^3*w^2 + 3*z^3*w^3 - 2*z^3*w^4 + z^3*w^5 + 2*z^4*w - 2*z^4*w^3 + 2*z^4*w^4 - z^4*w^5 - z^5 - z^5*w + z^5*w^2 + z^5*w^3 - z^5*w^4 + z^5*w^5)*unit
  rw [Complex.mul_conj] at hp
  have hr := congrArg Complex.re hp
  norm_num [Complex.add_re,Complex.sub_re,Complex.normSq_eq_norm_sq] at hr
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hr
  have bounds (v : ℂ) (h : ‖v‖ = 1) (j : ℕ) : -(1:ℝ) ≤ (v^j).re ∧ (v^j).re ≤ 1 := by
    apply abs_le.mp
    simpa [norm_pow,h] using Complex.abs_re_le_norm (v^j)
  have sq : ‖p‖^2 ≤ (450693909433/125000000000:ℝ)^2 := by linarith only [hr,(bounds z hz 2).1,(bounds w hw 2).1,(bounds z hz 4).1,(bounds w hw 4).1,(bounds z hz 6).1,(bounds w hw 6).1]
  nlinarith only [sq,norm_nonneg p]
end SharpBounds

#print axioms SharpBounds.target_bound
