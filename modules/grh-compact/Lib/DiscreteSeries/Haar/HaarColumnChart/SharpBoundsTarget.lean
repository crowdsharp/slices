import Lib.DiscreteSeries.Haar.CompactDualMeasure

/-! Part of: Haar measure of U(J) in Cayley coordinates, volume of U(n), polynomial volume growth
(known result; see Lib.DiscreteSeries.Haar.RegularRepL2).

This file: Splitting a skew matrix into one column and block; Jacobian of column chart. -/


open Haar Matrix MeasureTheory Complex Fintype Module LinearMap Norms.L2Operator MatMul
variable {n} [Fintype n] (k₀ : n)
set_option synthInstance.maxSize 999
set_option maxHeartbeats 4000000

omit [Fintype n] in
@[scoped simp] lemma Haar.val_ne_and_ne_val (i : Subtype (· ≠ k₀)) : i ≠ k₀ ∧ k₀ ≠ i := by lia

/-- A volume-preserving real linear homeomorphism onto real n×n matrices, inverse to y ↦
((y_{k₀k₀}, column k₀ of `skewOfReal` y without its diagonal entry), block of y off k₀). -/
noncomputable def skewColumnEquiv := (HasGaussianIntegral.exists_measurePreserving_equiv ⟨⟨fun y ↦
  ((y k₀ k₀, (skewOfReal y ·.1 k₀ : Subtype (· ≠ k₀) → ℂ)),
  y.toBlock (· ≠ k₀) (· ≠ k₀)), by aesop⟩, by aesop⟩ (by simp [add_assoc, skewOfReal,
  div_pow, sum_eq_add_sum_subtype_ne _ k₀, ← Finset.sum_add_distrib, RCLike.norm_sq_eq_def]; grind)
  (by simp [finrank_matrix]; zify [@card_pos _ _ ⟨k₀⟩]; lia)).choose.toContinuousLinearEquiv

@[simp] lemma skewColumnEquiv_spec : MeasurePreserving (skewColumnEquiv k₀) ∧ ∀ y, (skewColumnEquiv
  k₀).symm y = ((y k₀ k₀, (skewOfReal y ·.1 k₀)), y.toBlock _ _) := by simp [skewColumnEquiv]; grind

@[simp] lemma skewOfReal_skewColumnEquiv : ∀ p, letI S := skewOfReal (skewColumnEquiv k₀ p)
  S k₀ k₀ = p.1.1 * I ∧ ∀ i, S i.1 k₀ = p.1.2 i ∧ S k₀ i = -star (p.1.2 i) ∧ ∀ j, S i j.1 =
    skewOfReal p.2 i j := by simp [↓reindex_equiv
  (skewColumnEquiv _).symm, -skewColumnEquiv_spec]; simp [skewOfReal]; grind

/-- For J = 1, the map sending θ to the k₀-th column of the Cayley chart at the point
`skewColumnEquiv` k₀ (θ, 0), whose coordinate submatrix off k₀ vanishes, is injective. -/
lemma cayleyChart_col_injective :
  (fun θ ↦ (cayleyChart 1 (skewColumnEquiv k₀ (θ, 0))).1.1.col k₀).Injective := by
  let T := ℝ × ({i : n // i ≠ k₀} → ℂ)
  let S (θ : T) := skewOfReal (skewColumnEquiv k₀ (θ, 0))
  let M (θ : T) := (cayleyDenom 1 (skewColumnEquiv k₀ (θ, 0)))⁻¹
  intro p q h
  have hcol (i : n) : M p i k₀ = M q i k₀ := by
    have hi := congrFun h i
    simp only [Matrix.col, val_cayleyChart_coe, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul] at hi
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    change 2 * M p i k₀ - (1 : Matrix n n ℂ) i k₀ =
      2 * M q i k₀ - (1 : Matrix n n ℂ) i k₀ at hi
    linear_combination hi
  have e (θ : T) (i : n) :
      M θ i k₀ - 2⁻¹ * (S θ * M θ) i k₀ = (1 : Matrix n n ℂ) i k₀ := by
    have hi := congrFun₂
      (mul_nonsing_inv _ (det_cayleyDenom_one_ne_zero (skewColumnEquiv k₀ (θ, 0))).isUnit) i k₀
    simpa [M, S, cayleyDenom, sub_mul, smul_mul_assoc] using hi
  have off (θ : T) (i : {i : n // i ≠ k₀}) : M θ i.1 k₀ = 2⁻¹ * (θ.2 i * M θ k₀ k₀) := by
    have hi := sub_eq_zero.mp (by simpa [Matrix.one_apply, i.property] using e θ i.1)
    simpa [Matrix.mul_apply, sum_eq_add_sum_subtype_ne _ k₀, S, i.property] using hi
  have diag (θ : T) : M θ k₀ k₀ - 2⁻¹ *
      ((θ.1 : ℂ) * I * M θ k₀ k₀ - ∑ j : {i : n // i ≠ k₀}, star (θ.2 j) * M θ j.1 k₀) = 1 := by
    simpa [Matrix.mul_apply, sum_eq_add_sum_subtype_ne _ k₀, S, sub_eq_add_neg] using e θ k₀
  have hn : M p k₀ k₀ ≠ 0 := by
    intro hz
    have H (i : {i : n // i ≠ k₀}) : M p i.1 k₀ = 0 := by simpa [hz] using off p i
    simpa [hz, H] using diag p
  have h₂ (i : {i : n // i ≠ k₀}) : p.2 i = q.2 i := by
    have hi := (off p i).symm.trans ((hcol i.1).trans (off q i))
    rw [← hcol k₀] at hi
    exact mul_right_cancel₀ hn (mul_left_cancel₀ (inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0)) hi)
  have hsum : (∑ j : {i : n // i ≠ k₀}, star (p.2 j) * M p j.1 k₀) =
      ∑ j : {i : n // i ≠ k₀}, star (q.2 j) * M q j.1 k₀ := by simp only [h₂, hcol]
  have hp := diag p
  have hq := diag q
  rw [← hcol k₀, ← hsum] at hq
  refine Prod.ext (Complex.ofReal_injective (mul_right_cancel₀ I_ne_zero
    (mul_right_cancel₀ hn ?_))) (funext h₂)
  linear_combination -2 * hp + 2 * hq

/-- For the family θ ↦ Cayley chart of U(n) at `skewColumnEquiv` k₀ (θ,0), the form g⁻¹dg read in
the column coordinates has absolute determinant the Cayley weight `cayleyDensity` (J = 1) at that
point. -/
lemma abs_det_logDerivU_col_eq_cayleyDensity θ : |(fst .. ∘ₗ (skewColumnEquiv _).symm.1.1 ∘ₗ
  skewCoords ∘ₗ logDerivU (cayleyChart 1) (skewColumnEquiv k₀ (θ, 0)) ∘ₗ
  (skewColumnEquiv k₀).1.1 ∘ₗ inl ..).det| = cayleyDensity 1 (skewColumnEquiv _ (θ, 0)) := by
  have h := abs_det_skew_congruence (skewColumnEquiv k₀).1.symm ?D
    (coprod ?L ((skewColumnEquiv _).1.1 ∘ₗ inr ..))
  rw [← LinearMap.det_conj _ (.prodComm ..), det_eq_mul_of_block_triangular id _ (id.ext _),
    det_eq_mul_of_block_triangular (fst .. ∘ₗ (skewColumnEquiv _).symm.1.1 ∘ₗ ?L) _ (id.ext _)] at h
  simpa [cayleyDensity, pow_mul] using eq_inv_of_mul_eq_one_right (h.symm.trans (by simp))
  repeat simp [conjTranspose_nonsing_inv, Prod.mk_zero_zero,
    logDerivU_cayleyChart, -skewColumnEquiv_spec] <;> simp [entrywise, skewCoords, cayleyDenom,
    sum_eq_add_sum_subtype_ne _ k₀] <;> simp [skewOfReal] <;> grind
