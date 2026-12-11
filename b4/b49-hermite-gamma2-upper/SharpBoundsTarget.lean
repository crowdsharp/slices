import Mathlib.NumberTheory.Modular
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hermite's constant upper bound `γ_2^2 ≤ C`:
    for every full-rank 2D lattice `B`, there exists a nonzero integer vector `z` with
    `(‖B z‖²)^2 ≤ C · (det B)^2`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.det ≠ 0 →
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧
      (∑ i : Fin 2, (∑ j : Fin 2, B i j * (z j : ℝ)) ^ 2) ^ 2 ≤ C * (B.det) ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4/3) := by
  intro B hd
  let a := B 0 0
  let b := B 0 1
  let c := B 1 0
  let d := B 1 1
  have det : B.det = a*d-b*c := Matrix.det_fin_two B
  let X := a^2+c^2
  have hx : 0 < X := by
    by_contra! h
    have ha : a=0 := by nlinarith [sq_nonneg a,sq_nonneg c, show a^2+c^2 ≤ 0 from h]
    have hc : c=0 := by nlinarith [sq_nonneg c, show a^2+c^2 ≤ 0 from h,ha]
    exact hd (by rw [det,ha,hc]; ring)
  let τ : UpperHalfPlane := ⟨⟨(a*b+c*d)/X, |B.det|/X⟩,div_pos (abs_pos.mpr hd) hx⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd τ
  let p : ℤ := g 1 1
  let q : ℤ := g 1 0
  let z : Fin 2 → ℤ := ![p,q]
  have hn : z ≠ 0 := by
    intro h
    have hp : g 1 1 = 0 := congrFun h 0
    have hq : g 1 0 = 0 := congrFun h 1
    have hg1 := g.property
    rw [Matrix.det_fin_two,hp,hq] at hg1
    simp at hg1
  refine ⟨z,hn,?_⟩
  let V : ℝ := (a*p+b*q)^2+(c*p+d*q)^2
  have vpos : 0 ≤ V := add_nonneg (sq_nonneg _) (sq_nonneg _)
  let S : ℝ := Complex.normSq (UpperHalfPlane.denom g τ)
  have hS : 0 < S := UpperHalfPlane.normSq_denom_pos _ τ.im_ne_zero
  have he : S*X=V := by
    dsimp only [S]
    rw [ModularGroup.denom_apply,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero,sub_zero]
    change (((q:ℝ)*((a*b+c*d)/X)+p)*((q:ℝ)*((a*b+c*d)/X)+p) +
      ((q:ℝ)*(|B.det|/X))*((q:ℝ)*(|B.det|/X)))*X=V
    field_simp
    have hab := sq_abs B.det
    rw [det] at hab
    rw [det]
    dsimp [X,V]
    linear_combination (q:ℝ)^2 * hab
  have hy := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  rw [ModularGroup.im_smul_eq_div_normSq] at hy
  change 3 ≤ 4*((|B.det|/X)/S)^2 at hy
  rw [div_div,div_pow] at hy
  have hpos : 0 < (X*S)^2 := sq_pos_of_pos (mul_pos hx hS)
  have h := (le_div_iff₀ hpos).mp (show 3 ≤ 4*|B.det|^2 / (X*S)^2 by simpa [mul_div_assoc] using hy)
  rw [mul_comm X S,he,sq_abs] at h
  change (∑ i : Fin 2, (∑ j : Fin 2, B i j * (z j : ℝ))^2)^2 ≤ _
  simp only [Fin.sum_univ_two]
  change V^2 ≤ _
  linarith only [h]
end SharpBounds

#print axioms SharpBounds.target_bound
