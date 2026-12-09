import New.Exchange.CrudeRows
import New.Endgame.ShortAndEnough
import New.Selmer.FitTwistsExist
import New.Rows.LiftVolumeHeight

/-! Part of: The inequality (⋆): upper bound for weighted non-split primes (see New.Main).

This file: Theorem C (`Data.integral_forms_long`: a lower bound for the covolume of the lifts of an
almost spanning family of small index), and the family given by Theorems A and B. -/

open Finset LinearMap Real Submodule LevelPlaces.LevelForm

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem rowVolumeConstantBudget {P} (D : Data P) : (D.m : ℝ) * D.m * (2 * D.t * D.x ^ 999) ≤ 2 * (D.logB * D.budget) :=
  D.le_of_hasLogBound (e := by
    clear_aux_decl
    clear * - D
    obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
    have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
    have hB : 0 < D.logB := by linarith only [hX₁, h₄]
    have hLog := Real.log_le_self hB.le
    norm_num [max_def]
    (try split_ifs) <;> linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hX, hX₁, hB, hLog])

private theorem rowVolumeBaseBudget {P} (D : Data P) : D.b ≤ D.logB * D.budget :=
  D.le_of_hasLogBound (e := by
    clear_aux_decl
    clear * - D
    obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
    have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
    have hB : 0 < D.logB := by linarith only [hX₁, h₄]
    have hLog := Real.log_le_self hB.le
    norm_num [max_def]
    (try split_ifs) <;> linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hX, hX₁, hB, hLog])

private theorem rowCompletionBudget {P} (D : Data P) :
    (D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2) + (2 * (D.m : ℝ) * D.m) * (2 * D.t * D.x ^ 999) ≤
       4⁻¹ * D.b ^ 3 :=
  D.le_of_hasLogBound (e := by
    clear_aux_decl
    clear * - D
    obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
    have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
    have hB : 0 < D.logB := by linarith only [hX₁, h₄]
    have hLog := Real.log_le_self hB.le
    norm_num [max_def]
    (try split_ifs) <;> linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hX, hX₁, hB, hLog])

private abbrev determinantTarget {P} (D : Data P) (q : D.MFoldTwist) :=
  (D.levelPlaces q.toTameChar).LevelForm (D.lastResLevel q.toTameChar)
    (D.lastLevelChar q.toTameChar) D.columnsY (D.lastEntry D.m)

private theorem rowNormDet_eq_volume {P} (D : Data P) (q : D.MFoldTwist) :
    (normDet (𝕜 := ℂ) (U := ↥D.rows) (V := determinantTarget D q) (D.Θ q) : ℂ) ^ 2 = D.𝔷 q := rfl


private theorem completionBlockDet {R : Type*} [CommRing R] [Algebra R ℂ] {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (a : ℂ) :
    (Matrix.fromBlocks ((algebraMap R ℂ).mapMatrix M) 0 0
      (a • (1 : Matrix (Fin k) (Fin k) ℂ))).det = algebraMap R ℂ M.det * a ^ k := by
  have hRight : (a • (1 : Matrix (Fin k) (Fin k) ℂ)).det = a ^ k := by
    simpa only [Matrix.det_one, mul_one, Fintype.card_fin] using
      Matrix.det_smul (1 : Matrix (Fin k) (Fin k) ℂ) a
  have hInstance : Classical.decEq (Fin n ⊕ Fin k) =
      (fun a b ↦ instDecidableEqSum a b) := Subsingleton.elim _ _
  rw [hInstance]
  exact (Matrix.det_fromBlocks_zero₂₁ ((algebraMap R ℂ).mapMatrix M)
      (0 : Matrix (Fin n) (Fin k) ℂ) (a • (1 : Matrix (Fin k) (Fin k) ℂ))).trans
    (congrArg₂ (· * ·) ((algebraMap R ℂ).map_det M).symm hRight)

private theorem mapped_product_norm {K : Type*} [NormedField K] (j : ℂ →+* K) (a b : ℂ) (k : ℕ) :
    ‖j (a * b ^ k)‖ = ‖j a‖ * ‖j b‖ ^ k := by
  rw [map_mul, norm_mul, map_pow, norm_pow]

variable {P} {D : Data P} {n} {y : Fin n → _} {δ V} (i : LinearIndependent ℂ y) (hn :
  (1 - 4 / D.b ^ 2) * D.rowDim ≤ n) (I : D.IndexLe y δ) (hV : ∀ σ, covolumeSq (D.Θ 1 ∘ y) σ ≤ exp V)

/-- If the twists θ_ι satisfy `Data.IsFitFamily`, the family 𝔷(1)²/𝔷(θ_ι)² of squared ratios of
volumes (`Data.𝔷`) has height (`HeightLe`) at most 2D(2fa log⁴ b − h_main), where D is
the dimension of the rows and h_main = `Data.mainHeight`. -/
lemma Data.heightLe_volume_ratio_sq {θ} (o : D.IsFitFamily θ) : HeightLe (2 * D.rowDim *
  (2 * (D.logB * D.budget) - D.mainHeight)) fun ι ↦ D.𝔷 (1 : D.MFoldTwist) ^ 2 / D.𝔷 (θ ι) ^ 2 := by
  -- `vol : 𝔷 ϑ = ‖c ϑ‖ ^ D ∏ⱼ λⱼ ϑ`
  choose c const _ vol using D.volume_iota_eq_prod_liftVolume
  -- each of the `m` lifts has height `D k (log b B₀ - 𝖴)`; `m k B₀ = budget` and `m k 𝖴 = h_main`
  have lifts : HeightLe (D.rowDim * (D.logB * D.budget - D.mainHeight))
      (∏ j ∈ Icc 1 D.m, fun ι ↦ D.liftVolume 1 j / D.liftVolume (θ ι) j) := (HeightLe.prod
    fun j h ↦ by exact heightLe_liftVolume_ratio o ⟨j, mem_Icc.1 h⟩).mono
    (by simp [mainHeight]; field_simp [(HasLogBound.pos D).ne']; rfl) fun _ ↦ le_rfl
  -- the constants have height `2 m² t x ^ 999`
  have consts : HeightLe (2 * (D.logB * D.budget)) fun ι ↦ (‖c (θ ι) / c 1‖ ^ 2 :)⁻¹ :=
    (const θ o).mono (by simpa using rowVolumeConstantBudget D) fun _ ↦ le_rfl
  exact ((lifts.pow 2).mul (consts.pow D.rowDim)).mono (by grind) fun ι ↦
    (congrArg (‖ι.2 ·‖) (by simp [vol, mul_pow, div_pow, ← pow_mul]; ring)).le

include i hn I hV

set_option maxHeartbeats 10000000 in
/-- Let y be n ≥ (1 − 4/b²)·dim(rows) independent rows of index ≤ δ whose untwisted lifts have
squared covolume ≤ e^V at every σ. For twists θ satisfying `Data.IsFitFamily`, the ratios
𝔷(θ_ι)/𝔷(1) have height (`HeightLe`) at most V + 2δ + b·dim(rows). -/
lemma Data.heightLe_volume_rows {θ} (o : D.IsFitFamily θ) :
    HeightLe (V + 2 * δ + D.rowDim * D.b) fun ι ↦ D.𝔷 (θ ι) / D.𝔷 (1 : D.MFoldTwist) := by
  obtain ⟨⟨e, he, I⟩, γ, hγ, s⟩ := I, D.crude_rows
  -- the basis: `z a` is the good part of the auxiliary form `ψ a`
  choose k z ψ J c using exists_extend_basis_of_span_eq_top i ((s ▸ span_image
    (D.goodProjTranslate 1)).trans (by simp [range_smul, NeZero.ne, Module.End.one_eq_id]; rfl))
  choose ψ hψ ez using ψ
  have hRank : (D.rowDim : ℝ) = n + k := by
    exact_mod_cast c
  have hCompletion : (k : ℝ) ≤ (4 / D.b ^ 2) * D.rowDim := by
    linarith only [hn, hRank]
  have hScale : (k : ℝ) * ((D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2) +
      (2 * (D.m : ℝ) * D.m) * (2 * D.t * D.x ^ 999)) ≤ (D.rowDim : ℝ) * D.b := calc
    _ ≤ (k : ℝ) * (4⁻¹ * D.b ^ 3) :=
      mul_le_mul_of_nonneg_left (rowCompletionBudget D) (Nat.cast_nonneg k)
    _ ≤ ((4 / D.b ^ 2) * D.rowDim) * (4⁻¹ * D.b ^ 3) :=
      mul_le_mul_of_nonneg_right hCompletion (by positivity)
    _ = _ := by field_simp [Real.exp_ne_zero] <;> ring
  let completionArch := D.x ^ 99 + D.x₁ ^ 2 * D.b ^ 2
  let completionPadic : ℝ := ((2 * D.m * D.m : ℕ) : ℝ) * (2 * D.t * D.x ^ 999)
  have hArch (σ : ℂ ≃+* ℂ) :
      ‖σ (Matrix.gram ℂ (D.Θ 1 ∘ Sum.elim y z)).det‖ ≤ exp (V + k * completionArch) := by
    apply norm_map_det_gram_le
    intro τ
    refine Sum.comp_elim .. ▸ covolumeSq_elim_le ?_ (hV τ)
    intro a
    change (D.Θ 1 (z a)).normSqAt τ ≤ exp completionArch
    rw [← ez a]
    exact normSqAt_goodProjTranslate_le ((hψ a).2 τ)
  have hDim : Module.finrank ℂ ↥D.rows = Fintype.card (Fin n ⊕ Fin k) := by
    simpa using c
  have hTotalBudget : (V + k * completionArch) + 2 * δ + k * completionPadic ≤
      V + 2 * δ + D.rowDim * D.b := by
    dsimp only [completionArch, completionPadic]
    push_cast
    linarith only [hScale]
  refine (@one_determinant D.MFoldTwist (↥D.rows) (Fin n ⊕ Fin k)
    (inferInstanceAs (NormedAddCommGroup (↥D.rows)))
    (inferInstanceAs (InnerProductSpace ℂ (↥D.rows)))
    (inferInstanceAs (Module.Finite ℂ (↥D.rows)))
    θ (determinantTarget D)
    (fun q ↦ inferInstanceAs (NormedAddCommGroup (determinantTarget D q)))
    (fun q ↦ inferInstanceAs (InnerProductSpace ℂ (determinantTarget D q)))
    (fun q ↦ D.Θ q) 1 (by simp)
    (inferInstanceAs (Fintype (Fin n ⊕ Fin k))) (Sum.elim y z)
    J hDim (V + k * completionArch) δ completionPadic hArch
    (fun ι ↦ (γ (θ ι) / γ 1 : ℂ)) (by simp) (hγ θ o) e he
    (fun _ j ↦ (integralForms ⟨j⟩).carrier) k ?_ ?_).mono hTotalBudget ?_
  rotate_right
  · intro ι
    rw [rowNormDet_eq_volume, rowNormDet_eq_volume]
  · intro ι j _ a _ b
    simpa using (norm_inner_le_one _ _ ⟨j⟩
      (fun g ↦ by erw [D.classAut_eq_bot_of_le_chosenLevel (Subgroup.map_mono fun _ h ↦
      funext fun _ ↦ (h (.inl _) ⟨⟩).2) (by bound [D.card_Y_le .refl])]) a b :)
  · intro ι j
    letI : PadicPlace (ι.1 : ℕ) := ⟨j⟩
    exact (I _ ⟨j⟩ _ (o.1 ι)).imp' ((algebraMap ..).mapMatrix · |>.fromBlocks 0 0
      ((γ (θ ι) / γ 1 : ℂ) • 1)) fun M ↦
      .imp (fun h ↦ by
        let a : ℂ := γ (θ ι) / γ 1
        have hScaled : exp (-e ι.1) * ‖j a‖ ^ k ≤
            ‖j (algebraMap ↥embValRing ℂ M.det)‖ * ‖j a‖ ^ k :=
          mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg (j a)) k)
        exact hScaled.trans_eq ((mapped_product_norm j (algebraMap ↥embValRing ℂ M.det) a k).symm.trans
          (congrArg (fun t : ℂ ↦ ‖j t‖) (completionBlockDet (k := k) M a).symm)))
        (by simpa [Matrix.one_apply] using! And.intro · fun a ↦ ez a ▸
          goodProjTranslate_mem_integralForms ⟨j⟩ ((hψ a).1 _ _ ⟨j⟩ (o.1 ι)) 1)

/-- Integral forms are long: if n ≥ (1 − 4/b²)D independent rows, D = dim(rows), have index at
most δ and their untwisted lifts have squared covolume ≤ e^V at all σ ∈ Aut ℂ, then D(h_main
− 3fa log⁴ b) ≤ V + 2δ. -/
lemma Data.integral_forms_long : D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤
  V + 2 * δ := by
  -- one twist `θ ι` for each `ι`, with the congruence bounds; the volumes do not vanish
  obtain ⟨⟨θ, o⟩, _, -, Z⟩ := exists_isFitFamily D, D.volume_iota_eq_prod_liftVolume
  -- `(𝔷 θ / 𝔷 1)² (𝔷 1² / 𝔷 θ²) = 1`, heights add, and the height of `1` is `≥ 0`
  have formula : 0 ≤ 2 * (V + _ + _) + _ := ((((heightLe_volume_rows i hn I hV o).pow 2).mul
    (heightLe_volume_ratio_sq o)).mono le_rfl (by simp [field]; simp [(Z _).1])).nonneg
  linarith [(by gcongr; exact rowVolumeBaseBudget D : D.rowDim * D.b ≤
    D.rowDim * (D.logB * D.budget))]

omit I hV i hn

/-- There are n ≥ (1 − 4/b²)D independent rows, D = dim(rows), of index at most 5D log(1 + b²)
fa log³ b, whose untwisted lifts have squared covolume at most exp(n(h_main − m·rem + fa
log⁴ b)) at all σ ∈ Aut ℂ. -/
lemma Data.exists_family_covolumeSq_le (D : Data P) : ∃ n, ∃ y : Fin n → _, LinearIndependent ℂ y ∧
    (1 - 4 / D.b ^ 2) * D.rowDim ≤ n ∧
  (∃ δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget, D.IndexLe y δ) ∧ ∀ σ,
  covolumeSq (D.Θ 1 ∘ y) σ ≤ exp (n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget)) := by
  obtain ⟨⟨q, q0, B, hB, ⟨S, hS, sp, size⟩, index⟩, -, -, t, ht, big⟩ :=
    D.short_forms, D.enough_forms
  -- the family: a basis among the translates
  let Y := Set.image2 (B ·) t S
  obtain ⟨y, hy, -, i⟩ := exists_fun_fin_finrank_span_eq ℂ Y
  rw [(by simp [Y, ← Set.iUnion_image_left, span_iUnion₂, sp]
          simp [hB, range_smul, q0.ne'] : iSup _ = span ℂ Y)] at big
  -- index and length
  exact ⟨_, y, i, big, ⟨_, mul_le_mul_of_nonneg_right ht (HasLogBound.pos D).le, index t _ y
    (Set.image2_subset_left hS <| hy ·)⟩, fun σ ↦ covolumeSq_le
    (have ⟨s, _, φ, h, e⟩ := hy ·; by simpa [e] using size φ h s σ)⟩
