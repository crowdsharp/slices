import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Flat Littlewood `±1` Polynomial of length `4`:
    existence of `a : Fin 4 → ℤ` (`±1`) such that `‖∑ k, a k · z^k‖ ≤ C` for all `|z| = 1`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ a : Fin 4 → ℤ,
    (∀ k : Fin 4, a k = 1 ∨ a k = -1) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k : Fin 4, (a k : ℂ) * z ^ k.1‖ ≤ C

end SharpBounds

namespace SharpBounds
open scoped ComplexConjugate in
theorem target_bound : target_pred (8/3) := by
  let a : Fin 4 → ℤ := ![1,1,1,-1]
  refine ⟨by norm_num,a,by decide,?_⟩
  intro z hz
  let w := conj z
  let p : ℂ := 1 + z + z^2 - z^3
  have ev : (∑ k : Fin 4, (a k:ℂ)*z^k.val) = p := by
    norm_num [a,p,Fin.sum_univ_succ] <;> ring
  rw [ev]
  have unit : z*w = 1 := by simp [w,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  have hw : ‖w‖ = 1 := by simpa [w] using hz
  have hp : p*conj p = 4 + z + w - z^3 - w^3 := by
    dsimp only [p]
    simp only [map_add,map_sub,map_one,map_pow]
    change (1 + z + z^2 - z^3)*(1 + w + w^2 - w^3) = _
    linear_combination (3 - w^2 + 2*z*w - z*w^2 - z^2 - z^2*w + z^2*w^2)*unit
  rw [Complex.mul_conj] at hp
  have hr := congrArg Complex.re hp
  norm_num [Complex.add_re,Complex.sub_re,Complex.normSq_eq_norm_sq] at hr
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hr
  have bounds (v : ℂ) (h : ‖v‖ = 1) (j : ℕ) : -(1:ℝ) ≤ (v^j).re ∧ (v^j).re ≤ 1 := by
    apply abs_le.mp
    simpa [norm_pow,h] using Complex.abs_re_le_norm (v^j)
  have circle : z.re*z.re+z.im*z.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]; norm_num
  have real3 : (z^3).re = 4*z.re^3-3*z.re := by
    simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
    linear_combination (-3*z.re)*circle
  have cw : w.re = z.re := Complex.conj_re z
  have cw3 : (w^3).re = (z^3).re := by rw [show w^3 = conj (z^3) by simp [w],Complex.conj_re]
  rw [cw3,cw,real3] at hr
  have range : -1 ≤ z.re ∧ z.re ≤ 1 := by simpa using bounds z hz 1
  have cert := mul_nonneg (sq_nonneg (z.re-577/1000)) (show 0 ≤ z.re+2*(577/1000) by linarith only [range.1])
  have sq : ‖p‖^2 ≤ (8/3:ℝ)^2 := by nlinarith only [cert,range.2,hr]
  nlinarith only [sq,norm_nonneg p]
end SharpBounds

#print axioms SharpBounds.target_bound
