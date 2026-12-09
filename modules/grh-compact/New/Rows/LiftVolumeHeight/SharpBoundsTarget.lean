import New.Rows.HeckeValueHeight
import New.Rows.ComparisonForms

set_option maxHeartbeats 4000000

/-! The rows repay the cost of the idle directions. The volume of the chain of lifts on the D rows
is a controlled factor times the volumes of m single lifts, and at the chosen twists each
untwisted-to-twisted ratio of these has height at most D times (a small error minus the cost of k
directions), which gives the lower bound that cancels this cost. Bounding the norm of a lift
by an integral form and a congruence denominator is known for one eigenform. Related work:
Böcherer–Dummigan–Schulze-Pillot, Yoshida lifts and Selmer groups, 2012; X. Zhang, Special L-values
and Selmer groups of Siegel modular forms of genus 2, 2018; Hida, Congruences of cusp forms and
special values of their zeta functions, 1981.

This file: Height bound for untwisted over twisted volume of one lift on good forms. -/

set_option maxRecDepth 16384
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 180000

open Module ComplexConjugate Finset Function PolyRep IsAlgClosed LinearMap Matrix NumberField
  AuxPair Real Space LevelPlaces.LevelForm

variable {T U V} [NormedAddCommGroup T] [InnerProductSpace ℂ T] [Module.Finite ℂ T]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [Module.Finite ℂ V] {gl : T →ₗ[ℂ] V} {u : U →ₗ[ℂ] V} {A} {γ : ℂ} (k : ℂ)

namespace Data

/-- The endomorphism z ↦ k·pr_L(gl(gl* z)) of the subspace L of V, where gl* is the adjoint of
gl and pr_L the orthogonal projection to L. -/
noncomputable def compressedGramOp (L : Submodule ℂ V) (gl : T →ₗ[ℂ] V) :
    End ℂ L := k • (L.orthogonalProjectionOnto.toLinearMap ∘ₗ gl) ∘ₗ gl.adjoint.domRestrict L

/-- If u* ∘ gl = γA for linear maps of finite-dimensional complex inner product spaces, then gl*
∘ u = γ̄A*. -/
lemma adjoint_comp_eq_conj_smul (h : u.adjoint ∘ₗ gl = γ • A) :
  gl.adjoint ∘ₗ u = conj γ • A.adjoint := by simpa [map_smulₛₗ] using congr(adjoint $h)


/-- `normDet(u)² · det(compressedGramOp k (range u) gl) = k^(dim range u) · normDet(gl* ∘ u)²`. -/
lemma det_compressedGramOp : u.normDet ^ 2 * (compressedGramOp k u.range gl).det = k ^ finrank ℂ
  u.range * (gl.adjoint ∘ₗ u).normDet ^ 2 := by rw [compressedGramOp, (eq_adjoint_iff (_ ∘ₗ gl)
  (gl.adjoint.domRestrict _)).2, normDet_comp] <;> simp [adjoint_inner_right, ← normDet_sq, field]

variable {P} {D : Data P} {j : D.LiftIndex} {ϑ : D.Twist} {gl : Tables j →ₗ[ℂ]
  (D.auxPair ϑ j).FormV} {L : Submodule ℂ _} {β} (sep : ∀ z : L, gl.adjoint z = 0 → z = 0)
  (tst : ∀ (z : SubmoduleElem L), (D.auxPair ϑ.toTameChar j).IsTested D.e₀ Lᗮ (gl ((adjoint gl) z)))

include sep tst in
/-- Let gl* be injective on L, gl gl*L tested (`AuxPair.IsTested`), gl ζ integral at φ: ℂ → ℂ_ℓ
whenever ζ̄ is integral at φ∘conj, and `DenominatorLe` hold at ι. Then |ι det(𝗁·pr_L gl
gl* on L)| ≤ exp(dim L·rβ), 𝗁 = `smallHookNumber`. -/
lemma norm_det_compressedGramOp_padic_le (ι : PrimePadicIso) (int : ∀ ζ (φ : PadicPlace ι.1),
  (∀ a, weylGauge (ι := ⟨φ.ιₚ.comp conj⟩) _ 0
  a.2.out (star (ζ a)) ≤ 1) → gl ζ ∈ integralForms φ) (h : DenominatorLe ι.2 _ D.e₀ L β) :
  ‖ι.2 (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * (D.r * β)) := by
  choose δ hγ _ using fun c : D.SmallClasses ↦ exists_mul_mem_integralAbove ι.1 c.out 1
  let f (a : (MemberIndex j × D.SmallClasses) ×
      WeylIndex D.SmallIndex (untwistedAuxPair j).colsMinus) : Tables j := .toLp 2 fun b ↦ (star (weightRep _ 0 _ (δ b.2)⁻¹
    (star (((ite (b = a.1) (of fun i k ↦ fockPairing ℤ (nablaBasis ℤ _ _ i)
    (nablaBasis ℤ _ (untwistedAuxPair j).colsMinus k)) 0).map (↑)).col a.2))) :)
  have Y a (ζ : Tables j) : inner ℂ (f a) ζ = smallHookNumber j * conj (weightRep _ 0 _ (δ a.1.2) (star (ζ a.1))
    a.2) := by erw [PiLp.inner_apply, Fintype.sum_eq_single a.1, show inner .. = gramForm _ _ from
    dotProduct_comm .., ← conj_gramForm, ← star_star (R := _ → ℂ) (ζ _), ← gramForm_map_weightRep
    (e := 0) conj (δ a.1.2)] <;> simp +contextual [f, comp_def, gramForm_apply, ← mulVec_single_one,
    -mulVec_single, ← map_mul_intCast, weylGram_mul_fockPairing, ← diagonal_intCast]
  choose c z e hz using exists_auerbach (finBasis ..) (fun a ↦ innerₛₗ ℂ (f a) ∘ₗ
    gl.adjoint.domRestrict _) (fun v h ↦ sep v (PiLp.ext fun c ↦ star_injective (R := _ → ℂ)
    ((Representation.apply_bijective ..).1 (by ext; simpa [Y] using h (c, _)))))
    (complexToCp ι.2) fun _ ↦ continuous_bot
  convert card_rowIndex D ▸ h _ rfl (gl ∘ f ∘ c) _ ?_ fun a ↦
    ⟨?_, tst ((smallHookNumber j : ℂ) • z a)⟩
  any_goals intros; apply int; intro; rw [← weylGauge_embFin, @weylGauge_le_one_iff (hk := hγ _)]
  simp [← det_toMatrix z, toMatrix_apply, ← z.coord_apply, e, compressedGramOp, adjoint_inner_right,
    det_apply]
  · simp [f, IsUltrametricDist.norm_intCast_le_one]
  simpa [Y] using fun i ↦ hz (_, i) a

include sep tst in
/-- Let gl* be injective on L and gl gl*L tested (`AuxPair.IsTested`). If L is the range of the lift
and gl has the size bound S at all σ, every conjugate of the determinant of `compressedGramOp` on L
has absolute value at most exp(dim L · β). -/
lemma norm_det_compressedGramOp_arch_le (e : L = (D.goodLift ϑ j).range) (S : ∀ ζ σ,
  smallHookNumber j * (gl ζ).normSqAt σ ≤ exp β * ∑ a, weylNormSq (σ ∘ ζ a)) (σ : ℂ ≃+* ℂ) : ‖σ
  (compressedGramOp (smallHookNumber j) L gl).det‖ ≤ exp (finrank ℂ L * β) := by
  erw [← place_apply σ.toRingHom, End.det_eq_prod_roots_charpoly_of_splits (splits _), exp_nat_mul,
    map_multiset_prod, ← charpoly_natDegree, ← card_roots_eq_natDegree]
  refine Multiset.prod_map_le_pow_card (by simp) fun α h ↦ ((End.hasEigenvalue_iff_isRoot_charpoly
    ..).2 (Polynomial.mem_roots'.1 h).2).exists_hasEigenvector.elim fun z h ↦ ?_
  obtain ⟨w, hw, t⟩ := (frequently_isSplit_notMem_places (D.auxPair ϑ j)).exists
  let ζ := gl.adjoint z
  have := congr(‖σ (inner ℂ (gl (.toLp 2 (star ∘ σ.symm ∘ star ∘ σ ∘ ζ ·)))
    ($h.apply_eq_smul).1)‖).ge
  simp [compressedGramOp, ← adjoint_inner_right gl _ z, ← le_div_iff₀'] at this S
  grw [show σ (inner ..) = ∑ i, weylNormSq (σ <| ζ i ·) by simp [ζ, inner, coe_weylNormSq,
    dotProduct, mulVec, mul_comm (conj _)], norm_map_inner_le, normSqAt_starProjection_le _ hw t
    D.isCentralProj_e₀ (e ▸ D.range_goodLift_le fun _ _ a _ k m ↦ ⟨D.range_tupleIdem_le k m,
    heckePolyOnForms_testValue_eq_zero _ _ (D.lifts_auxLift _ a.2)⟩) (tst z), S, S] at this
  simpa [ζ, comp_def, abs_of_pos, field, ↓Complex.norm_real, le_of_lt, (sum_pos' (by simp)
    ((not_forall.1 (h.2 ∘ sep z ∘ PiLp.ext)).imp (⟨mem_univ ·,
    weylGram_posDef.re_dotProduct_pos <| by simpa [funext_iff, SmallFormValues] using! ·⟩)) : 0 <
    ∑ i, weylNormSq (σ <| ζ i ·)), exp_pos] using this

private theorem lift_height_budget {P} (D : Data P) :
    2 * (D.r * D.B₀) + D.r * D.B₀ + 10 * D.m * D.x ^ 999 +
      D.k * (6 * D.B₀ - D.dirCost) ≤ D.k * (D.logB * D.B₀ - D.dirCost) := by
  have h : 2 * (D.r * D.B₀) + D.r * D.B₀ + 10 * D.m * D.x ^ 999 +
      D.k * (6 * D.B₀) ≤ D.k * (D.logB * D.B₀) :=
    D.le_of_hasLogBound (e := by
      clear_aux_decl
      clear * - D
      obtain ⟨hc, _, _, _⟩ := Data.c_ge (P := P)
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
      have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
      have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
      have hB : 0 < D.logB := by linarith only [hX₁, h₄]
      have hLog := Real.log_le_self hB.le
      norm_num [max_def]
      split_ifs <;> linarith only [hc, h₁, h₂, h₃, h₄, h₅, hX, hX₁, hB, hLog])
  nlinarith only [h]

private theorem normDet_conj_smul_sq {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ U]
    (f : U →ₗ[ℂ] V) (c : ℂ) :
    (((conj c • f).normDet : ℂ) ^ 2) = ((‖c‖ : ℂ) ^ 2) ^ finrank ℂ U * (f.normDet : ℂ) ^ 2 := by
  rw [LinearMap.normDet_smul, Complex.norm_conj, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (finrank ℂ U)]

private theorem ratio_from_det_multiplication {v₀ v₁ u₀ u₁ δ : ℂ} {dim : ℕ}
    (h : (v₀ * u₀) * δ ^ dim = v₁ * u₁) (hv : v₁ ≠ 0) (hu : u₀ ≠ 0) (hδ : δ ≠ 0) :
    v₀ / v₁ = u₁ / u₀ * (δ⁻¹) ^ dim := by
  rw [inv_pow]
  field_simp [hv, hu, pow_ne_zero dim hδ]
  linear_combination h


private theorem ratio_from_normDet_gram {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ U]
    (f : U →ₗ[ℂ] V) {k c₀ c₁ δ v₀ v₁ u₀ u₁ : ℂ}
    (h₀ : v₀ * u₀ = k * ((conj c₀ • f).normDet : ℂ) ^ 2)
    (h₁ : v₁ * u₁ = k * ((conj c₁ • f).normDet : ℂ) ^ 2)
    (hδ : (‖c₁ / c₀‖ : ℂ) ^ 2 = δ)
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hv : v₁ ≠ 0) (hu : u₀ ≠ 0) :
    v₀ / v₁ = u₁ / u₀ * (δ⁻¹) ^ finrank ℂ U := by
  have hNorm₀ : (‖c₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc₀
  have hNorm₁ : (‖c₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hc₁
  rw [norm_div, Complex.ofReal_div, div_pow] at hδ
  have hRatio := (div_eq_iff (pow_ne_zero 2 hNorm₀)).mp hδ
  have hNe : δ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hRatio
    exact pow_ne_zero 2 hNorm₁ hRatio
  apply ratio_from_det_multiplication _ hv hu hNe
  rw [h₀, h₁, normDet_conj_smul_sq, normDet_conj_smul_sq, hRatio, mul_pow]
  ring

set_option maxHeartbeats 12000000 in
/-- For m-fold twists θ(ι) satisfying `Data.IsFitFamily` and 1 ≤ j ≤ m, the volume ratios
λ_j(1)/λ_j(θ(ι)^j) (`Data.liftVolume`) have height (`HeightLe`) at most d·k·(B₀·log b − 𝖴), with d
the dimension of `Data.rows` and 𝖴 = `Data.dirCost` (size of a jet less its forced divisibility), B₀
= fa(log b)³/(mk) = `Data.B₀`.

The rows repay the cost of the idle directions. -/
lemma heightLe_liftVolume_ratio {θ} (O : D.IsFitFamily θ) (j : D.LiftIndex) :
  HeightLe (D.rowDim * (D.k * (D.logB * D.B₀ - D.dirCost))) fun ι ↦
  D.liftVolume 1 j / D.liftVolume (θ ι) j := (O.denominator_le j).elim fun β ⟨g, g'⟩ ↦ by
  letI : Module.Finite ℂ (D.principalForms (D.spaceW j)) :=
    (D.spaceW j).finite_levelSpace D.isCuspKernel_paramW ⟨_, isOpen_levelOf⟩
  let volumeAt (q : D.TameChar) : ℂ :=
    (normDet (𝕜 := ℂ) (U := ↥(D.goodForms (D.spaceW j))) (V := (D.auxPair q j).FormV)
      (D.goodLift q j) : ℂ) ^ 2
  have hPowOne : TameChar.pow (1 : D.MFoldTwist).toTwist.toTameChar j = TameChar.one := by
    rw [TameChar.pow]
    congr <;> apply one_pow
  have hVolOne : D.liftVolume 1 j = volumeAt TameChar.one := congrArg volumeAt hPowOne
  rw [D.finrank_rows_eq_finrank_goodForms j, hVolOne]
  obtain ⟨γ, A, gl, H, ad, sur, tst, int, S⟩ := exists_comparison_forms j
  have d ϑ := finrank_range_of_inj (f := D.goodLift ϑ j) (by simp [auxLift_injective])
  let adjA : D.goodForms (D.spaceW j) →ₗ[ℂ] Tables j :=
    LinearMap.adjoint (𝕜 := ℂ) (E := Tables j) (F := ↥(D.goodForms (D.spaceW j))) A
  let adjGl (ϑ : D.Twist) : (D.auxPair ϑ j).FormV →ₗ[ℂ] Tables j :=
    LinearMap.adjoint (𝕜 := ℂ) (E := Tables j) (F := (D.auxPair ϑ j).FormV) (gl ϑ)
  have adjComp (ϑ : D.Twist) :
      adjGl ϑ ∘ₗ D.goodLift ϑ j = conj (γ ϑ) • adjA :=
    @adjoint_comp_eq_conj_smul (Tables j) (↥(D.goodForms (D.spaceW j))) ((D.auxPair ϑ j).FormV)
      (inferInstanceAs (NormedAddCommGroup (Tables j)))
      (inferInstanceAs (InnerProductSpace ℂ (Tables j)))
      (inferInstanceAs (Module.Finite ℂ (Tables j)))
      (inferInstanceAs (NormedAddCommGroup (↥(D.goodForms (D.spaceW j)))))
      (inferInstanceAs (InnerProductSpace ℂ (↥(D.goodForms (D.spaceW j)))))
      (inferInstanceAs (Module.Finite ℂ (↥(D.goodForms (D.spaceW j)))))
      (inferInstanceAs (NormedAddCommGroup ((D.auxPair ϑ j).FormV)))
      (inferInstanceAs (InnerProductSpace ℂ ((D.auxPair ϑ j).FormV)))
      (inferInstanceAs (Module.Finite ℂ ((D.auxPair ϑ j).FormV)))
      (gl ϑ) (D.goodLift ϑ j) A (γ ϑ) (ad ϑ)
  have tstImage (ϑ : D.Twist) (y : ↥(D.goodForms (D.spaceW j))) :
      (D.auxPair ϑ j).IsTested D.e₀ (D.goodLift ϑ j).rangeᗮ
        (gl ϑ (adjGl ϑ (D.goodLift ϑ j y))) := by
    have hEval : adjGl ϑ (D.goodLift ϑ j y) = conj (γ ϑ) • adjA y :=
      congrArg (fun f : D.goodForms (D.spaceW j) →ₗ[ℂ] Tables j ↦ f y) (adjComp ϑ)
    have hMap : adjA (conj (γ ϑ) • y) = conj (γ ϑ) • adjA y :=
      LinearMap.map_smul adjA (conj (γ ϑ) : ℂ) y
    have hTestedEq := congrArg (fun ζ : Tables j ↦
      (D.auxPair ϑ j).IsTested D.e₀ (D.goodLift ϑ j).rangeᗮ (gl ϑ ζ)) (hMap.trans hEval.symm)
    exact hTestedEq.mp (tst ϑ (conj (γ ϑ) • y))
  let u (ϑ : D.Twist) := (compressedGramOp (smallHookNumber j) (D.goodLift ϑ j).range (gl ϑ)).det
  have V (ϑ : D.Twist) :
      (LinearMap.normDet (𝕜 := ℂ) (U := ↥(D.goodForms (D.spaceW j)))
          (V := (D.auxPair ϑ j).FormV) (D.goodLift ϑ j) : ℂ) ^ 2 * u ϑ =
        (smallHookNumber j : ℂ) ^ finrank ℂ ↥(D.goodForms (D.spaceW j)) *
          (LinearMap.normDet (𝕜 := ℂ) (U := ↥(D.goodForms (D.spaceW j))) (V := Tables j)
            (conj (γ ϑ) • adjA) : ℂ) ^ 2 := by
    have hGram := det_compressedGramOp (T := Tables j)
      (U := ↥(D.goodForms (D.spaceW j))) (V := (D.auxPair ϑ j).FormV)
      (u := D.goodLift ϑ j) (gl := gl ϑ) (k := (smallHookNumber j : ℂ))
    have hRank := congrArg (fun rank : ℕ ↦ (smallHookNumber j : ℂ) ^ rank) (d ϑ.toTameChar)
    have hDet := congrArg (fun f : D.goodForms (D.spaceW j) →ₗ[ℂ] Tables j ↦
      (LinearMap.normDet (𝕜 := ℂ) (U := ↥(D.goodForms (D.spaceW j))) (V := Tables j) f : ℂ) ^ 2)
      (adjComp ϑ)
    exact hGram.trans (congrArg₂ (· * ·) hRank hDet)
  have T (ϑ : D.Twist) : u ϑ ≠ 0 := right_ne_zero_of_mul ((V ϑ).trans_ne
    (by simp [adjA, H, normDet_eq_zero_iff_ker_ne_bot, ← orthogonal_range, range_eq_top.2 sur]))
  have sep (ϑ : D.Twist) (z : ↥(D.goodLift ϑ j).range)
      (h : adjGl ϑ z.1 = 0) : z = 0 := by
    have hadj : (LinearMap.adjoint (𝕜 := ℂ) (E := Tables j) (F := (D.auxPair ϑ j).FormV)
      (gl ϑ)) z.1 = 0 := h
    exact ker_eq_bot'.1 (equivOfDetNeZero _ (T ϑ)).ker z (by simp [compressedGramOp, hadj])
  let dim := finrank ℂ ↥(D.goodForms (D.spaceW j))
  let archCost : ℝ := dim * (2 * (D.r * D.B₀))
  let primeCost (p : ℕ) : ℝ := dim * (D.r * β p)
  let gramRatio (ι : PrimePadicIso) : ℂ := u ((θ ι).powTwist j) / u 1
  have hGramRatio : HeightLe (archCost + dim * (D.r * D.B₀)) gramRatio := by
    refine ⟨u 1, archCost, primeCost, T 1, ?_, ?_, .of_forall ?_⟩
    · intro σ
      have hArch := norm_det_compressedGramOp_arch_le
        (D := D) (j := j) (ϑ := (1 : D.Twist)) (gl := gl 1)
        (sep 1) (fun | ⟨_, y, rfl⟩ => tstImage 1 y) rfl S σ
      simpa only [u, archCost, dim, d] using hArch
    · intro ι
      let q := (θ ι).powTwist j
      have hPadic := norm_det_compressedGramOp_padic_le
        (D := D) (j := j) (ϑ := q) (gl := gl q)
        (sep q) (fun | ⟨_, y, rfl⟩ => tstImage q y) ι (int q · _ · (O.1 ι)) (g' ι).1
      change ‖ι.2 (u 1 * (u q / u 1))‖ ≤ (primeCost ι.1).exp
      rw [mul_div_cancel₀ _ (T 1)]
      simpa only [u, primeCost, dim, d] using hPadic
    · intro M
      have hSum := g ((range M).filter Nat.Prime) (fun l hl ↦ (mem_filter.mp hl).2)
      have hScaled := mul_le_mul_of_nonneg_left hSum
        (show 0 ≤ (dim : ℝ) * D.r from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      simpa only [primeCost, ← mul_assoc, ← mul_sum] using add_le_add (show archCost ≤ archCost from le_rfl) hScaled
  have hCombined := hGramRatio.mul ((heightLe_inv_heckeValueProd_div O j).pow dim)
  refine O.heightLe_of_eq_zpow_mul hCombined ?_ ?_
  · dsimp only [archCost]
    rw [← mul_add, ← mul_add]
    simpa only [add_assoc] using mul_le_mul_of_nonneg_left (lift_height_budget D) (Nat.cast_nonneg dim)
  · intro ι hn
    let q := (θ ι).powTwist j
    let ratio := heckeValueProd j q / heckeValueProd j 1
    have hVol : D.liftVolume (θ ι) j = volumeAt q.toTameChar := rfl
    have hVolumeNe : volumeAt q.toTameChar ≠ 0 :=
      hVol ▸ (div_ne_zero_iff.1 hn).2
    have hCalc : volumeAt TameChar.one / volumeAt q.toTameChar =
        (u q / u 1) * (ratio⁻¹) ^ dim :=
      @ratio_from_normDet_gram (↥(D.goodForms (D.spaceW j))) (Tables j)
        (inferInstanceAs (NormedAddCommGroup (↥(D.goodForms (D.spaceW j)))))
        (inferInstanceAs (InnerProductSpace ℂ (↥(D.goodForms (D.spaceW j)))))
        (inferInstanceAs (NormedAddCommGroup (Tables j)))
        (inferInstanceAs (InnerProductSpace ℂ (Tables j)))
        (inferInstanceAs (FiniteDimensional ℂ (↥(D.goodForms (D.spaceW j)))))
        adjA ((smallHookNumber j : ℂ) ^ dim) (γ 1) (γ q) ratio
        (volumeAt TameChar.one) (volumeAt q.toTameChar) (u 1) (u q)
        (V 1) (V q) (H q).2 (H 1).1 (H q).1 hVolumeNe (T 1)
    refine ⟨0, ?_⟩
    have hZpow : ((θ ι).levelNorm : ℂ) ^ (0 : ℤ) * ((u q / u 1) * (ratio⁻¹) ^ dim) =
        (u q / u 1) * (ratio⁻¹) ^ dim := by simp only [zpow_zero, one_mul]
    exact (congrArg (volumeAt TameChar.one / ·) hVol).trans (hCalc.trans hZpow.symm)
