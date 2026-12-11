import New.Trace.GoodFormTransfer

/-! Part of: The rows repay the cost of the idle directions (see New.Rows.LiftVolumeHeight).

This file: Volume of the chain on rows factors into volumes of single lifts. -/

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 160000

open Finset Fint LinearMap Module

variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

/-- Let u: U → V be a linear map of finite-dimensional complex Hilbert spaces and S an
endomorphism of U with ⟨ux, uy⟩ = a⟨x, Sy⟩ for all x, y. Then det(u*u) = a^D·det S, D = dim
U. -/
lemma normDet_sq_eq_pow_mul_det [Module.Finite ℂ U]
    (u : U →ₗ[ℂ] V) (S : End ℂ U) {a} (h : ∀ x y, inner ℂ (u x) (u y) =
  a * inner ℂ x (S y)) : u.normDet ^ 2 = a ^ finrank ℂ U * S.det := by
  rw [← det_smul]; convert u.normDet_sq; simp
  ext; simp [ext_iff_inner_left ℂ, adjoint_inner_right, inner_smul_right, h]

/-- For an m-fold twist ϑ, the volume det(u*u) of u = θ_j^* for the twist ϑ^j, restricted to the
good forms on U(W_j). -/
noncomputable def Data.liftVolume (ϑ : D.MFoldTwist) j := by
  let sourceSpace := ↥(D.goodForms (D.spaceW j))
  let targetSpace := (D.auxPair (ϑ.pow j) j).FormV
  letI : Module.Finite ℂ (D.principalForms (D.spaceW j)) :=
    (D.spaceW j).finite_levelSpace D.isCuspKernel_paramW ⟨_, isOpen_levelOf⟩
  let lifted := D.goodLift (ϑ.pow j) j
  exact (normDet (𝕜 := ℂ) (U := sourceSpace) (V := targetSpace)
    { toFun := lifted, map_add' := lifted.map_add, map_smul' := lifted.map_smul' } : ℂ) ^ 2

/-- The lift Θ_ϑ: the composite `Data.iotaAtLevel` of the m theta lifts for the twist ϑ, restricted
to the rows. -/
noncomputable abbrev Data.Θ (ϑ : D.MFoldTwist) := D.iotaAtLevel ϑ ∘ₗ D.rows.subtype

/-- The volume 𝔷(ϑ) = det(u*u) of u = ι_ϑ (`Data.iotaAtLevel`) restricted to the space of rows. -/
noncomputable def Data.𝔷 ϑ := by
  let lifted := D.Θ ϑ
  let sourceSpace := ↥D.rows
  let targetSpace := (D.levelPlaces ϑ.toTameChar).LevelForm (D.lastResLevel ϑ.toTameChar)
    (D.lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m)
  letI : Module.Finite ℂ (D.principalForms (D.spaceY 0)) :=
    (D.spaceY 0).finite_levelSpace D.isCuspKernel_paramW ⟨_, isOpen_levelOf⟩
  exact (normDet (𝕜 := ℂ) (U := sourceSpace) (V := targetSpace)
    { toFun := lifted, map_add' := lifted.map_add, map_smul' := lifted.map_smul' } : ℂ) ^ 2

/-- There are c(ϑ) with 0 ≠ 𝔷(ϑ) = |c(ϑ)|^D ∏_{j=1}^m λ_j(ϑ^j), D = `Data.rowDim`, for all ϑ whose
first m powers are twists; under `Data.IsFitFamily`, |c(θ(ι))/c(1)|^{−2} has height at most
2m²t·x^999. Here λ_j(ϑ^j) is `Data.liftVolume` ϑ j.

The rows repay the cost of the idle directions. -/
lemma Data.volume_iota_eq_prod_liftVolume : ∃ c, D.CostsSquares (D.m * D.m) c ∧ ∀ ϑ, D.𝔷 ϑ ≠ 0 ∧
  D.𝔷 ϑ = ‖c ϑ‖ ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j := by
  choose! A n H using (@auxLift_injective_and_hasSum_inner _ D ⟨·, ·⟩)
  choose! C _ g using D.hasSum_inner_triLift false
  choose! p e e' using fun (ϑ : D.MFoldTwist) i h ↦
    D.exists_common_hecke_rallis (ϑ.pow _) _ (a' := _ * (D.auxPair ϑ 1).gramFactor)
    (V := D.spaceY 0) (fun _ ↦ (g i h ϑ · _)) (H (i + 1) (by simpa) _).2
  choose κ k T t K using (exists_isTriangle ..).choose_spec.inner_weightedChain_eq
    (s := fun y : D.rows ↦ (y.1 : D.triBase false)) rfl
    (fun ϑ i ↦ C i • D.heckeOnGood (D.spaceY 0) (p ϑ i))
    (fun i h ϑ x y ↦ by
      let x' : D.principalForms (D.spaceY 0) := x
      let y' := ((p ϑ i).1 (D.spaceY 0)) y.1
      have hScalar : inner ℂ x' (C i • y') = C i * inner ℂ x' y' := by
        change inner ℂ x'.1 (C i • y'.1) = C i * inner ℂ x'.1 y'.1
        exact inner_smul_right (𝕜 := ℂ) x'.1 y'.1 (C i)
      exact (e ϑ i h x' y.1).trans hScalar.symm) _ _ (zero_add _)
  refine D.stdLevelIndex_lastResLevel_eq.elim fun γ ⟨l, H⟩ ↦
    ⟨_, k.mul (.of_norm_sq_eq_mul_card_zpow (c := fun ϑ ↦ (∏ i : Fin D.m, C i /
    A i.succ) * Nat.card (WeylIndex (D.Y D.m) D.columnsY) * γ * Nat.card (D.𝔪 ϑ 0).ResRing ^ l) 0 _
    (l * 2) (by simp [mul_pow, zpow_mul]; rfl)) .refl, fun ϑ ↦ ⟨by simp [𝔷, ker_eq_bot,
    normDet_eq_zero_iff_ker_ne_bot], prod_Ico_add' (D.liftVolume ϑ) 0 _ 1 ▸ ?_⟩⟩
  have hLift (i : Fin D.m) := by
    let j := i.val + 1
    let U := ↥(D.goodForms (D.spaceW j))
    let V := (D.auxPair (ϑ.pow j) j).FormV
    letI : Module.Finite ℂ (D.principalForms (D.spaceW j)) :=
      (D.spaceW j).finite_levelSpace D.isCuspKernel_paramW ⟨_, isOpen_levelOf⟩
    let u : U →ₗ[ℂ] V := D.goodLift (ϑ.pow j) j
    let S : End ℂ U := D.heckeOnGood (D.spaceW j) (p ϑ i)
    have hGram (x y : U) :
        inner ℂ (u x) (u y) =
          (A j * (D.auxPair ϑ.toTameChar 1).gramFactor) * inner ℂ x (S y) :=
      e' ϑ i (Fin.isLt i) x.1 y.1
    exact normDet_sq_eq_pow_mul_det (U := U) (V := V) u S hGram
  let a : ℂ := (stdLevelIndex (levelOf _ (D.lastResLevel ϑ)) : ℂ) *
    (Fintype.card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) *
    (κ ϑ * ((triangleOrder false ϑ 0 : ℂ) * (triangleOrder false ϑ 1 : ℂ) ^ D.m /
      (triangleOrder false ϑ D.m : ℂ)))
  letI : Module.Finite ℂ (D.principalForms (D.spaceY 0)) :=
    (D.spaceY 0).finite_levelSpace D.isCuspKernel_paramW ⟨_, isOpen_levelOf⟩
  have hWhole (x y : D.rows) : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
      a * inner ℂ x (T ϑ y) := by
    change inner ℂ (D.iotaAtLevel ϑ x.1) (D.iotaAtLevel ϑ y.1) = _
    have hChain := K ϑ (x.1 : D.triBase false) y
    calc
      _ = _ := D.inner_iotaAtLevel ϑ x.1 y.1
      _ = _ := by
        let b : ℂ := (stdLevelIndex (levelOf _ (D.lastResLevel ϑ)) : ℂ) *
          (Fintype.card (WeylIndex (D.Y D.m) D.columnsY) : ℂ)
        exact (congrArg (fun z : ℂ ↦ b * z) hChain).trans (mul_assoc _ _ _).symm
  have hVolume := normDet_sq_eq_pow_mul_det (U := ↥D.rows) (D.Θ ϑ) (T ϑ) hWhole
  have L (i : Fin D.m) := congr((‖$(hLift i)‖ : ℂ))
  have Z := congr((‖$hVolume‖ : ℂ))
  clear hLift hVolume hWhole
  have ha : a = γ * (Fintype.card (D.𝔪 ϑ 0).ResRing : ℂ) ^ l *
      (D.auxPair ϑ.toTameChar 1).gramFactor ^ D.m *
      (Fintype.card (WeylIndex (D.Y D.m) D.columnsY) : ℂ) * κ ϑ := by
    have hOrder (j : ℕ) : (triangleOrder false ϑ j : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp [a]
    rw [H]
    field_simp [hOrder] <;> ring
  simp [ha, prod_range, t, D.det_heckeOnGood_eq (hasRigidLabels_spaceW _ ⟨_,
    _⟩) D.hasRigidLabels_spaceY_zero, ← D.finrank_rows_eq_finrank_goodForms ⟨_, _⟩] at L Z
  change (∀ i : Fin D.m, D.liftVolume ϑ i.succ = _) at L
  change D.𝔷 ϑ = _ at Z
  have L' (i : Fin D.m) :
      D.liftVolume ϑ (1 + (i : ℕ)) =
        ((‖A (1 + (i : ℕ))‖ : ℂ) * ‖(D.auxPair ϑ.toTameChar 1).gramFactor‖) ^ D.rowDim *
          ‖LinearMap.det (D.heckeOnGood (D.spaceY 0) (p ϑ i))‖ := by
    have h := L i
    change D.liftVolume ϑ ((i : ℕ) + 1) = _ at h
    simpa only [Nat.add_comm (i : ℕ) 1] using h
  have hProd : (∏ i : Fin D.m, D.liftVolume ϑ (1 + (i : ℕ))) =
      (∏ i : Fin D.m, (‖A (1 + (i : ℕ))‖ : ℂ)) ^ D.rowDim *
        (‖(D.auxPair ϑ.toTameChar 1).gramFactor‖ : ℂ) ^ (D.m * D.rowDim) *
        (∏ i : Fin D.m, (‖LinearMap.det (D.heckeOnGood (D.spaceY 0) (p ϑ i))‖ : ℂ)) := by
    simp only [L', mul_pow, prod_mul_distrib, Finset.prod_pow, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm D.rowDim D.m]
  rw [Z]
  simp [prod_range, n, univ.prod_pow, div_pow, prod_eq_zero_iff,
    mul_div, div_mul_eq_mul_div, eq_div_iff]
  first
  | rw [hProd]
  | simp_rw [Nat.add_comm _ 1]
    rw [hProd]
  ring

/-- For a representation f of the group algebra and a good tuple of labels c
(`Data.goodTupleFamilies`), the image of the idempotent of c lies in the image of `Data.e₀`. -/
lemma Data.range_tupleIdem_le {f : _ →ₐ[ℂ] End ℂ U} {c} (h : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem _ c)).range ≤ (f D.e₀).range := by
  erw [← tupleIdem_orthogonal.mul_sum_of_mem h, D.isCentralProj_e₀.2.commute, map_mul]
  apply range_comp_le_range

lemma Data.groupAlgAction_auxLift {ϑ} {j : D.LiftIndex} {x} y :
  D.auxLift ϑ j ((D.principalRep _).asAlgebraHom x y) = (D.auxPair ϑ j).groupAlgAction x (D.auxLift
  ϑ j y) := by erw [AuxPair.groupAlgAction, asAlgebraHom_eq_sum,
  asAlgebraHom_eq_sum]; simp [auxLift_principalRep]; rfl

/-- For 1 ≤ j ≤ m, a subspace N that contains θ_{j,ϑ}^* y for every good form y on U(W_j) with a
Hecke eigensystem whose lift lies in the image of the idempotent of one good tuple contains all
lifts of good forms (the range of `Data.goodLift`). -/
lemma Data.range_goodLift_le {ϑ} {j : D.LiftIndex} {N} (h : ∀ p, ∀ y ∈ D.goodForms _ ⊓ D.eigenPart _
  p, ∀ c ∈ D.goodTupleFamilies, D.auxLift ϑ j y ∈ (AuxPair.groupAlgAction _ (tupleIdem _ c)).range →
  D.auxLift ϑ j y ∈ N) : (D.goodLift ϑ j).range ≤ N := by
  erw [range_domRestrict, ← range_comp, range_le_iff_comap, eq_top_iff, ← iSup_eigenPart,
    iSup_le_iff]
  simp_intro p y a [e₀]
  exact sum_mem fun c k ↦ h p _ ⟨D.range_tupleIdem_le k ⟨y, rfl⟩,
    principalRep_mem_eigenPart _ _ a _⟩ c k ⟨_, (D.groupAlgAction_auxLift y).symm⟩
