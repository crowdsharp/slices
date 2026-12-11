import Lib.DiscreteSeries.CuspKernel.SchurOrthogonality

set_option maxHeartbeats 4000000

/-! Part of: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors (known result; see Lib.DiscreteSeries.Rigidity.CasimirGrowth).

This file: Discrete series projector on representations: idempotent, fixes highest vectors,
positivity, kills other K-types. -/

open Matrix MeasureTheory ComplexConjugate Complex Norms.L2Operator ComplexOrder GlModule Submodule
  WithLp HCParam
attribute [-simp] _root_.mul_apply
variable {n} [Fintype n] {ε A X} {l : @HCParam n ε} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (π : USign ε →* X →L[ℂ] X) (f : USign ε → ℂ)
attribute [local simp] dsKernel mul_assoc maxCompactU.coe_inv weightMinors_pos div_eq_inv_mul
  conj_weightMinors integral_smul integral_add ne_of_gt strongIntegral_apply casimir RingHom.map_mul

@[fun_prop] lemma continuous_dsKernel : Continuous l.dsKernel := by fun_prop [dsKernel]

/-- For a parameter l = 2λ of any gap h, the complex conjugate of e_{−λ}(x) equals e_λ(x) for
every x in U(diag ε), where e_λ = deg_λ · conj ψ_λ. -/
lemma conj_dsKernel_neg {h} (hg : l.HasGap h) x : conj ((-l).dsKernel x) =
  l.dsKernel x := by simp [formalDegree]

/-- For a representation π of U(diag ε) by bounded operators and a function f, the operator π(f)
with π(f)x = ∫ f(g)π(g)x dg, when such a bounded operator exists. -/
noncomputable def integratedRep := strongIntegral volume fun g ↦ f g • π g

variable {π f} [Nonempty n] {M Y W} [AddCommGroup M] [Module ℂ M] {B ι v c} {ρ : GlModule n M}
  (hg : l.HasLargeGap A) (hu : IsUnitaryRep A π B) (hd : IsDerivedAction π ι ρ) [MeasurableSpace W]
  {ν : Measure W} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (hf :
  Integrable fun g ↦ f g * ‖g.1.1‖ ^ A) (hv : l.IsKHighest ρ l.lowestKType v) (hc :
  ι (ρ.casimirK 1 v) = ofReal c • ι v) (hl : l.casimirValue ≤ c)
attribute [local fun_prop] IsUnitaryRep.continuous

lemma re_integral_pos [NeZero ν] {f} (i : Integrable f ν) (h : ∀ w, 0 < re (f w)) :
    0 < (integral ν f).re := (integral_re i).subst ((integral_pos_iff_support_of_nonneg (h · |>.le)
  i.re).2 (by simp_all [Function.support, neZero_iff]))

include hu hd in
omit [Nonempty n] in
/-- Let l have some gap, π be as in `IsUnitaryRep` with derivative ρ along ι, and v be K-highest of
K-dominant weight ν. Then ∫_K conj(m_ν(k)) φ(π(k)ιv) dk = c_ν φ(ιv), c_ν = ∫_K |m_ν|², for
every continuous linear functional φ. -/
lemma HCParam.IsKHighest.integral_conj_weightMinors_smul {h} {ν : HCParam ε} (hx :
  l.IsKHighest ρ ν v) [hg : l.HasGap h] (hν : IsKDominant ε (-l) ν) (φ :
  _ →L[ℂ] ℂ) : ∫ k, conj (weightMinors ν k) * φ (π k (ι v)) ∂haarK ε = ν.kTypeNormSq * φ (ι v) := by
  let coeff (g : USign ε) : M →ₗ[ℂ] ℂ :=
    φ.toLinearMap.comp ((π g).toLinearMap.comp ι)
  have hHol : IsHolOfWeight ε (-l) (fun _ : Unit => ν)
      (fun g : Unit → USign ε => φ (π (g ()) (ι v))) ε := by
    have hExt := isHolOfWeight_coeffMap (Φ := Unit) (c := fun _ => coeff)
      (x := fun _ => v) (u := fun _ => ν) (ρ := fun _ => ρ) (ε' := ε) (o := -l)
      hg.neg.1 (fun _ => by simpa using hx) (fun _ => hd.isCoeffMap φ)
      (ContinuousMultilinearMap.mkPiAlgebra ℂ Unit ℂ)
      (by intro _ y; dsimp [coeff]; fun_prop)
    simpa [coeff] using hExt
  simpa [mul_comm] using
    hHol.integral_mul_conj_weightMinors hg.neg.1 hν (by fun_prop)


include hu hf in
lemma integrable_smul_rep x : Integrable fun g ↦ f g • π g x := by simpa [Pi.smul_def', smul_smul]
  using (hf.smul_bdd (_ * ‖x‖) (f := fun g ↦ (‖g.1.1‖ ^ A : ℂ)⁻¹ • π g x) (by fun_prop)
  (.of_forall fun g ↦ by grw [norm_smul, (π g).le_opNorm, hu.5.choose_spec]; simp [field]))

variable [CompleteSpace X]

include hu hf in lemma map_integratedRep (T : X →L[ℂ] Y) x : T (integratedRep π f x) = ∫ g,
  f g • T (π g x) := by simp [integratedRep, ← T.integral_comp_comm, integrable_smul_rep hu hf]

include hg

/-- For n ≥ 1 and l = 2λ of gap 500n³ + A, the function e_λ = deg_λ·conj(ψ_λ) on U(diag ε) is a
continuous integrable minimal idempotent in the sense of `IsIdempotentKernel`. -/
lemma HCParam.HasLargeGap.isIdempotentKernel_dsKernel : IsIdempotentKernel l.dsKernel :=
  ⟨by fun_prop, by simpa using! hg.integrable_norm_pow_smul_dsKernel 0, by simp [↓dsCoeff_inv], by
  simp, fun x y ↦ by simpa [↓← dsCoeff_inv, mul_left_comm,
  mul_comm] using congr(l.formalDegree * $(dsCoeff_schur_orthogonality hg y⁻¹ x))⟩

/-- For n ≥ 1 and l = 2λ of gap 500n³ + A, some smooth compactly supported α on U(diag ε) has ∫
α(x⁻¹) e_λ(x⁻¹g) dx = e_λ(g) for all g. -/
lemma HCParam.HasLargeGap.exists_bump_conv_dsKernel : ∃ α : Bumps ε, ∀ g, ∫ x,
  α.1.1 x⁻¹ * l.dsKernel (x⁻¹ * g) = l.dsKernel g := (exists_smear_dsCoeffSmooth_eq hg
  l.dsGenerator).imp fun _ e ↦ (by simpa [↓← dsCoeff_inv, mul_left_comm] using congr($e ·⁻¹))

include hu hd

/-- Integration by parts: for λ of gap 500n³+A and π as in `IsUnitaryRep` with derivative ρ along ι,
some linear P from U(𝔤)ψ_{−λ} to bounded operators has P(ψ_{−λ}) = π(e_λ) and P(f)ι(Yv) =
−P(Yf)ι(v) for all Y in gl_n(ℂ), f, v. -/
lemma exists_integration_by_parts : ∃ P : _ →ₗ[ℂ] _, integratedRep π l.dsKernel = P dsGenerator ∧
    ∀ Y f v, P f (ι (ρ Y v)) = -P ((-l).dsAction Y f) (ι v) := by
  have i f := integrable_smul_rep hu (HasLargeGap.integrable_norm_pow_smul hg.neg f)
  let P : (-l).DsModule →ₗ[ℂ] _ := by use! (integratedRep π ·.1) <;> simp [DFunLike.ext_iff,
    integratedRep, i, add_smul, mul_smul, Integrable.fun_smul]
  have k Y (f : (-l).DsModule) v := by simpa [i, add_eq_zero_iff_eq_neg, -map_mul, integral_sub,
    measureReal_def, Set.univ_inter, Real.volume_Ioc,
    (i ..).comp_mul_right, integral_mul_right_eq_self fun g ↦ f.1.1 g • π g (ι v)] using
    ((integral_skew_product (map_mul_right_eq_self _ <|
    expU <| · • Y) (((i ..).add (i ((-l).dsAction Y f) _)).comp_snd _)).2.symm
    |>.trans (congrArg _ (funext fun g ↦ (intervalIntegral.integral_of_le zero_le_one).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hasDerivAt_rightDeriv_expU ..).smul
    (hd.isCoeffMap 1 g Y v t)) (Continuous.intervalIntegrable (by fun_prop) ..)))))
  use l.formalDegree • P, (congrArg _ (funext (by simp))).trans (P.map_smul ..),
    (eq_unitaryLiePart_add_I_smul ε · ▸ by simp_intro .. [↓map_add, P, integratedRep, *]; abel)

lemma integratedRep_dsKernel_casimir : integratedRep π l.dsKernel (ι (ρ.casimirK 1 v)) =
  ofReal l.casimirValue • integratedRep π l.dsKernel (ι v) := by
  obtain ⟨⟨P⟩, _⟩ := exists_integration_by_parts hg hu hd,
    hg.neg; simp [*, casimirValue]; rw [Finset.sum_comm]
  simpa [twoRho_neg, casimirValue] using! congr(P $(casimirK_generatedBy casimir_dsCoeffSmooth _) _)

lemma integratedRep_eq_zero_of_notMem_rootCone {ν} (hv : l.IsKHighest ρ ν v) (q :
  ν - l.lowestKType ∉ l.rootCone) y : integratedRep π l.dsKernel (π y (ι v)) = 0 := by
  by_contra p; choose _ _ _ _ e u using hu.exists_innerProductSpace
  have hν : IsKDominant ε (-l) ν :=
    fun a b _ _ ↦ have := hd.form_E_eq_sign_mul hu b a v _ ▸ e .. ▸ inner_self_nonneg
    by simp_all [ρ.apply_apply_eq_swap_add_bracket, IsKHighest, hu.4 (ι v) (by grind)]
  absurd hu.4 _ p; rw [map_integratedRep hu hg.integrable_norm_pow_smul_dsKernel,
    ← integral_inv_eq_self]
  rcases (hv.integral_conj_weightMinors_smul hu hd hν <| B ·),
    (integral_conj_weightMinors_mul_dsCoeff hg y · hν (.inr q) |>.trans
    (ite_eq_right (q <| by simp [·, rootCone]))), fun w ↦ (_root_.integral_conv (y * ·.1)⁻¹ (ν :=
      haarK ε)
    (k := (conj <| weightMinors ν ·)) integrable_of_compactSpace
    (hg.integrable_norm_pow_smul l.dsGenerator 0) (F := (B w <| π ·⁻¹ (ι v)))
    (.of ⟨_, fun g ↦ by grw [← e, norm_inner_le_norm, u]⟩)).elim (·.symm.trans)
  simp_all [↓dsCoeff_inv, hu.form_apply_eq_form_inv_apply, ← real_smul]

include hv in lemma re_integratedRep_dsKernel_pos (hp : ∀ z, z.1.1.PosDef →
    0 < B (ι v) (π z (ι v))) : 0 < (B (ι v) (integratedRep π l.dsKernel (ι v))).re := by
  have hR w g := hv.integral_conj_weightMinors_smul hu hd hg.isKDominant_lowestKType (B w ∘L π g)
  have hL w := congr(conj $(by simpa [hu.form_apply_eq_form_inv_apply] using hR w 1))
  simp [← integral_conj, hu.3, rep_apply_apply, -map_mul] at *
  refine (integral_skew_product (fun q ↦ ((measurePreserving_mul_right _ q.2).mul_left _ q.1⁻¹).2)
    (((B (ι v)).integrable_comp (integrable_smul_rep hu hg.integrable_norm_pow_smul_dsKernel
    (ι v))).comp_snd ((haarK ε).prod (haarK ε)))).elim (re_integral_pos · (fun g ↦
    ?_) |>.trans_eq <| by simp [↓·, map_integratedRep hu hg.integrable_norm_pow_smul_dsKernel])
  obtain ⟨κ, z, hz, ⟨⟨⟩⟩⟩ := exists_polar g
  have P (u : USign ε) := hz.conjTranspose_mul_mul_same (mulVec_injective_of_invertible u)
  simp [fun p ↦ (by simpa using dsCoeff_polar hg (p⁻¹ * κ) ·⁻¹ hz), ← integral_conj, hz.1.eq,
    ← integral_const_mul, ← integral_mul_const, -map_mul]
  rw [integral_integral_swap ?j]; refine re_integral_pos (.integral_prod_right ?j) fun u ↦
    (pos_iff.1 ?_).1
  rw [← integral_mul_left_eq_self _ (κ * u, u), integral_prod_symm _ integrable_of_compactSpace]
  simp [← maxCompactU.coe_inv, mul_left_comm (weightMinors _ (Units.val _)),
    mul_left_comm _ (ofReal _), hL]
  simp [*, -map_mul, rep_apply_apply, ← mul_assoc]
  exact integrable_of_compactSpace (by fun_prop (disch := simp [P, ← mul_assoc]))

omit hg hu hd [Nonempty n] in
private lemma orthogonal_filtration_of_two_highest {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {R : GlModule n H} {x a : H} (gap : l.HasLargeGap A)
    (hR : IsUnitaryCasimirGe l R) (hx : l.IsKHighest R l.lowestKType x)
    (ha : l.IsKHighest R l.lowestKType a)
    (h0 : a ∈ Submodule.orthogonal (𝕜 := ℂ) (R.filtration ε x 0)) (s : ℕ) :
    a ∈ Submodule.orthogonal (𝕜 := ℂ) (R.filtration ε x s) := by
  haveI : l.HasLargeGap A := gap
  have hCas : R.casimirK ε a = Complex.ofReal (l.casimirKValue l.lowestKType) • a := by
    rw [Complex.ofReal_intCast]
    exact ha.casimirK_eq_smul
  exact mem_orthogonal_filtration_of_casimirK (A := A) (ρ := R) (x := x)
    0 hR hx a hCas (by simp) h0 s

include hv hc hl

set_option maxHeartbeats 5500000 in
attribute [local simp] WithLp.ext_iff IsKHighest in
attribute [-simp] Complex.coe_smul coe_inner coe_norm Subtype.forall casimir ne_of_gt in
omit [CompleteSpace X] in
/-- Rigidity: let λ have gap 500n³+A, π, B satisfy `IsUnitaryRep` with exponent A, ρ be the
derivative of π along ι, v K-highest of weight Λ, ι(Ωv) = c·ιv, c ≥ `HCParam.casimirValue` real.
Then B(ιv, π(g)ιv) = B(ιv, ιv)ψ_λ(g).

Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. -/
lemma coeff_eq_dsCoeff_of_isKHighest g : B (ι v) (π g (ι v)) = B (ι v) (ι v) * l.dsCoeff g := by
  obtain ⟨H, _, _, j, f, U⟩ := hu.exists_innerProductSpace
  have hForm := hd.form_E_eq_sign_mul hu
  let x := (j.1 ∘ₗ ι).rangeRestrict v
  obtain ⟨σ, q⟩ := ρ.onRange (j.1 ∘ₗ ι) fun X v h ↦ by
    apply (inner_self_eq_zero (𝕜 := ℂ)).1
    change inner ℂ (j (ι (ρ X v))) (j (ι (ρ X v))) = 0
    have h0 : ι v = 0 := j.injective (by simpa using h)
    have hZero (a b : n) : inner ℂ (j (ι (ρ.E a b v))) (j (ι (ρ X v))) = 0 := by
      rw [f, hForm, h0]
      simp
    nth_rw 1 [ρ.apply_eq_sum X]
    simp [hZero]
  have t X y : σ.generatedBy x X y = ⟨_, _⟩ := rfl
  have hCas : σ.casimirK 1 x = (c : ℂ) • x := by
    ext
    simp_all [x, casimir, ← map_sum]
  have hUn : IsUnitaryCasimirGe (H := ↥(σ.filtration 1 x 0)) l (σ.generatedBy x) := by
    constructor
    · rintro a b ⟨⟨_, v, rfl⟩, _⟩ ⟨⟨_, w, rfl⟩, _⟩
      simp [t, coe_inner]
      erw [q, q]
      simp [*]
    · intro y
      rw [casimirK_generatedBy hCas]
      simpa [sq] using (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y‖))
  obtain ⟨hDS, hDN, b⟩ := hg.isUnitaryCasimirGe_dsAction
  have hHighestDS := isKHighest_dsGenerator hg
  let E₁ := ↥(σ.filtration 1 x 0)
  let E₂ := ↥((rightDeriv ε ℂ).filtration 1 l.dsCoeffSmooth 0)
  letI pairNormed : NormedAddCommGroup (WithLp 2 (E₁ × E₂)) := inferInstance
  letI pairInner : InnerProductSpace ℂ (WithLp 2 (E₁ × E₂)) := inferInstance
  let P : GlModule n (WithLp 2 (E₁ × E₂)) :=
    GlModule.mk ((WithLp.linearEquiv 2 ..).symm.conj.1 ∘ₗ .prodMapLinear .. ∘ₗ
    (σ.generatedBy x).ρ.prod l.dsAction.ρ) (by simp [DFunLike.ext_iff, map_bracket])
  have p (Y : Matrix n n ℂ) (y : WithLp 2 (E₁ × E₂)) :
      P Y y = toLp 2 ((σ.generatedBy x) Y y.fst, l.dsAction Y y.snd) := rfl
  have hCasProd (y : WithLp 2 (E₁ × E₂)) :
      P.casimirK 1 y = toLp 2 ((σ.generatedBy x).casimirK 1 y.fst, l.dsAction.casimirK 1 y.snd) := by
    rw [WithLp.ext_iff]
    apply Prod.ext <;> simp [casimir, ↓p, Prod.fst_sum, Prod.snd_sum, GlModule.E]
  have hP : IsUnitaryCasimirGe (H := WithLp 2 (E₁ × E₂)) l P ∧
      ∀ t : ℂ, l.IsKHighest P l.lowestKType
    (toLp _ (⟨x, self_mem_filtration⟩, t • l.dsGenerator)) := by
    constructor
    · constructor
      · intro a b u v
        have h1 := hUn.1 a b u.fst v.fst
        have h2 := hDS.1 a b u.snd v.snd
        simp only [GlModule.E, p, prod_inner_apply, ofLp_fst, ofLp_snd, mul_add]
        exact congrArg₂ (· + ·) h1 h2
      · intro y
        have h1 := hUn.2 y.fst
        have h2 := hDS.2 y.snd
        simp only [hCasProd, prod_inner_apply, prod_norm_sq_eq_of_L2, mul_add, add_re, toLp_fst, toLp_snd]
        exact add_le_add h1 h2
    · intro z
      simp_all [IsKHighest, ↓p, x, smul_smul, mul_comm]
      all_goals intros; exact Subtype.ext rfl
  obtain ⟨I, W⟩ := hP
  let aNeg : WithLp 2 (E₁ × E₂) :=
    toLp 2 (⟨x, self_mem_filtration⟩, (-inner ℂ x x) • l.dsGenerator)
  let coefficient (g : USign ε) : WithLp 2 (E₁ × E₂) →ₗ[ℂ] ℂ :=
    (B (ι v) ∘L π g).1 ∘ₗ (j.symm.1.domRestrict _).domRestrict _ ∘ₗ fstₗ .. -
      inner ℂ x x • .domRestrict (.proj g) _ ∘ₗ l.DsModule.subtype ∘ₗ sndₗ ..
  have hDiff : P.IsCoeffMap coefficient := by
    rintro g Y ⟨⟨⟨⟨_, u, rfl⟩, hu⟩, _⟩⟩ t
    let u₁ : E₁ := ⟨(j.1 ∘ₗ ι).rangeRestrict u, hu⟩
    have hRep : j.symm (((σ.generatedBy x) (Y : Matrix n n ℂ) u₁).1.1) = ι (ρ Y u) := by
      change j.symm (σ Y ((j.1 ∘ₗ ι).rangeRestrict u)).1 = _
      rw [q]
      simp
    refine .sub ?_ (.const_mul _ (hasDerivAt_rightDeriv_expU ..))
    simp only [LinearMap.comp_apply, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, p]
    change HasDerivAt
      (fun r => (B (ι v)) (π (g * expU (r • Y)) (j.symm (j (ι u)))))
      ((B (ι v)) (π (g * expU (t • Y)) (j.symm (((σ.generatedBy x) (Y : Matrix n n ℂ) u₁).1.1)))) t
    rw [j.symm_apply_apply, hRep]
    exact hd.isCoeffMap (B (ι v)) g Y u t
  have hNorm (g : USign ε) (y : WithLp 2 (E₁ × E₂)) :
      ‖coefficient g y‖ ≤ (‖j (ι v)‖ + ‖inner ℂ x x‖) * ‖y‖ := by
    simp [coefficient, ← f]
    grw [norm_sub_le, norm_inner_le_norm, norm_mul, b, U, j.apply_symm_apply, norm_coe,
      norm_coe, WithLp.norm_fst_le, WithLp.norm_snd_le, add_mul]
    simp [norm_pow]
  let xPlus : WithLp 2 (E₁ × E₂) := toLp 2 (⟨x, self_mem_filtration⟩, (1 : ℂ) • l.dsGenerator)
  let Fil (s : ℕ) : Submodule ℂ (WithLp 2 (E₁ × E₂)) := P.filtration ε xPlus s
  have hHighest : l.IsKHighest P l.lowestKType xPlus := W 1
  have hNeg : l.IsKHighest P l.lowestKType aNeg := W (-inner ℂ x x)
  have hInit : aNeg ∈ Submodule.orthogonal (𝕜 := ℂ) (Fil 0) := by
    rw [mem_orthogonal]
    have hKer : P.filtration ε xPlus 0 ≤ (innerSLFlip ℂ aNeg).ker := by
      apply HCParam.IsKHighest.filtration_le_of_word_mem (l := l) (ρ := P)
        (ν := l.lowestKType) (x := xPlus) (s := 0) hHighest
      · intro a b hab hlt y hy
        change inner ℂ (P.E a b y) aNeg = 0
        rw [I.1, hNeg.2 b a hab.symm hlt]
        simp
      · intro w hw
        have hw' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
        subst w
        change inner ℂ xPlus aNeg = 0
        have hn : ‖(⟨x, self_mem_filtration⟩ : E₁)‖ = ‖(x : H)‖ := rfl
        simp [xPlus, aNeg, hDN, hn]
    exact fun y hy => hKer hy
  have hOrtho (s : ℕ) : aNeg ∈ Submodule.orthogonal (𝕜 := ℂ) (Fil s) := by
    have hStep := @orthogonal_filtration_of_two_highest n _ ε A l
      (WithLp 2 (E₁ × E₂)) pairNormed pairInner P xPlus aNeg hg I hHighest hNeg
    have hOrthoZero : aNeg ∈ Submodule.orthogonal (𝕜 := ℂ) (P.filtration ε xPlus 0) := hInit
    exact hStep hOrthoZero s
  have hDSInner (y : E₂) : inner ℂ l.dsGenerator y = y.1.1 1 := by
    have hPoint := hg.toL2_spec.2.1 y (1 : USign ε)
    rw [map_one, one_apply_eq_self] at hPoint
    exact hPoint
  have hConj : starRingEnd ℂ (inner ℂ x x) = inner ℂ x x := inner_conj_symm _ _
  have hVanish (s : ℕ) (y : WithLp 2 (E₁ × E₂)) (hy : y ∈ P.filtration ε xPlus s) :
      coefficient 1 y = 0 := by
    have heq : inner ℂ aNeg y = 0 := (Submodule.mem_orthogonal' (P.filtration ε xPlus s) aNeg).1 (hOrtho s) y hy
    have hInner : inner ℂ (⟨x, self_mem_filtration⟩ : E₁) y.fst =
        B (ι v) (j.symm y.fst.1.1) := by
      change inner ℂ (j (ι v)) y.fst.1.1 = _
      rw [← f, j.apply_symm_apply]
    have hSum : inner ℂ aNeg y = B (ι v) (j.symm y.fst.1.1) -
        inner ℂ x x * y.snd.1.1 1 := by
      simp only [aNeg, prod_inner_apply, ofLp_fst, ofLp_snd, toLp_fst, toLp_snd,
        hInner, inner_smul_left, map_neg, hConj, neg_mul, hDSInner, sub_eq_add_neg]
    rw [hSum] at heq
    simp only [coefficient, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      map_one, one_apply_eq_self, smul_eq_mul]
    change B (ι v) (j.symm y.fst.1.1) - inner ℂ x x * y.snd.1.1 1 = 0
    exact heq
  have hZero : coefficient g xPlus = 0 :=
    hHighest.coeffMap_eq_zero (c := coefficient) I hDiff hNorm hVanish g
  have hEval : coefficient g xPlus = B (ι v) (π g (ι v)) - B (ι v) (ι v) * l.dsCoeff g := by
    simp only [coefficient, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      xPlus, ofLp_fst, ofLp_snd, toLp_fst, toLp_snd, one_smul, smul_eq_mul]
    change B (ι v) (π g (j.symm (j (ι v)))) - inner ℂ x x * l.dsCoeff g = _
    rw [j.symm_apply_apply]
    have hInner : inner ℂ x x = B (ι v) (ι v) := f (ι v) (ι v)
    rw [hInner]
  rw [← sub_eq_zero, ← hEval]
  exact hZero

include hf in
/-- Rigidity: let λ have gap 500n³+A, π satisfy `IsUnitaryRep` with exponent A, ρ be its derivative
along ι, x K-highest of weight Λ, ι(Ωx) = c·ιx, c ≥ |λ|²−|ρ|². Then π(f) fixes ιx if ‖g‖^A f
is integrable and f∗e_λ = e_λ.

Known result: Lowest K-type and Casimir value determine a discrete series coefficient; analytic
vectors. -/
lemma integratedRep_fix_of_isKHighest (hr : ∀ g, ∫ y, f y * l.dsKernel (y⁻¹ * g) = l.dsKernel g) :
  integratedRep π f (ι v) = ι v := by
  by_contra k; rcases coeff_eq_dsCoeff_of_isKHighest hg hu hd hv hc hl, hr 1,
    hu.4 _ (sub_ne_zero.2 k)
  simp_all [by simpa using dsCoeff_inv hg, map_integratedRep hu, hu.form_apply_eq_form_inv_apply _
    (π _ _), rep_apply_apply, -map_mul, ← hu.3 _ ((_ : X →L[ℂ] X) _), mul_left_comm (f _)]

/-- Rigidity: let ρ differentiate π (`IsUnitaryRep`) along ι, l = 2λ have gap 500n³ + A, v be
K-highest of weight Λ, and ι(Ωv) = c·ιv for the full Casimir Ω. If c ≥ c(λ) and ιv ≠ 0, then
c = c(λ). -/
lemma eq_casimirValue_of_ge (o : ι v ≠ 0) : c =
  l.casimirValue := by simpa [*, -casimir, smul_left_inj, (integratedRep_fix_of_isKHighest hg hu hd
  hg.integrable_norm_pow_smul_dsKernel hv hc hl hg.isIdempotentKernel_dsKernel.convolution_self)]
  using integratedRep_dsKernel_casimir hg hu hd (v := v)
