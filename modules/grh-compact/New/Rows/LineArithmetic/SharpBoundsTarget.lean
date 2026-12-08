import New.Columns.SizeEstimates
import New.Selmer.FitTwists
import New.Rows.LineCoordinates

set_option maxHeartbeats 7000000

/-! Twisted theta forms lie on one line. Explicit theta forms on U(W_j), whose coefficient vectors
are integral off the conductor and small when untwisted, are for every twist multiples of one
twist-free form, with squared ratio a product of Hecke L-value ratios and a power of the conductor's
norm, and this gives the number carrying the twist. The rank one case (the lift is a scalar of
square modulus an L-value), twisting on a square block and integral theta data are known. Related
work: T. Yang, Theta liftings and Hecke L-functions, 1997; Böcherer–Schmidt, p-adic measures
attached to Siegel modular forms, 2000; Harris–Li–Skinner, The Rallis inner product formula and
p-adic L-functions, 2005.

This file: Coefficient vectors are integral off the conductor and small when untwisted. -/

open RingHom ComplexConjugate Finset Fintype Ideal Matrix MvPolynomial NeZero Real Sum

variable {P} {D : Data P} (j : D.LiftIndex)

lemma Data.norm_mul_gProd_pow_mem_modulus {ϑ c} : ↑(ϑ.levelNorm * D.gProd ^ c) ∈ (D.𝔪 ϑ
  c).ideal := by with_unfolding_all simpa [← ϑ.Q.prod_coe_sort] using! mul_mem_mul_rev (pow_mem_pow
  (span_piGBar D ▸ mem_span_singleton.2 ⟨_, D.piGBar_mul_star.symm⟩) c) (prod_mem_prod fun _ _ ↦
  absNorm_mem _)

/-- One c ≠ 0, depending on j, makes every y = conj(c·`Data.lineMultiplier` ϑ j i h) integral at h
(`weylGauge` ≤ 1) for all ι: ℂ → ℂ_p, p prime to N(Q); if Q = ∅, all Aut(ℂ)-conjugates have squared
norm ≤ exp(rB₀).

Twisted theta forms lie on one line. -/
lemma Data.lineMultiplier_integral_and_small : ∃ c ≠ (0 : ℂ), ∀ i ϑ h, let y := star (c •
    lineMultiplier ϑ j i h); (∀ p [Fact p.Prime] [PadicPlace p], p.Coprime ϑ.levelNorm →
    weylGauge _ 0 h y ≤ 1) ∧ (ϑ.Q = ∅ → ∀ φ : ℂ ≃+* ℂ, weylNormSq (φ ∘ y) ≤ .exp (D.r * D.B₀)) := by
  have ⟨n, d, H, H₀, H₁, hQ⟩ := exists_denom_linePolyCoords j
  grw [(card_detIndex j _).2, sum_const, smul_eq_mul] at d; have g :=
    d.trans (D.nat_le_of_hasLogBound (B := D.gProd) (e := by
        clear_aux_decl
        clear * - D
        obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
        have hx : 0 < D.logX := by linarith only [hc, h₁, h₂]
        have hx₁ : 0 < D.logX₁ := by linarith only [hx, h₃]
        have hb : 0 < D.logB := by linarith only [hx₁, h₄]
        have hLog : Real.log D.logB ≤ D.logB := Real.log_le_self hb.le
        norm_num
        have hM₁ :
            max (max (max (D.logB + 2) (D.logB - D.logX₁ + D.logX + 2) + 1) (40 * D.logX + 27) + 1)
              (D.logX / 2 + 2 + (40 * D.logX + 27)) = D.logB + 2 + 1 + 1 := by
          rw [max_eq_left (show D.logB - D.logX₁ + D.logX + 2 ≤ D.logB + 2 by linarith only [hx, h₃]),
            max_eq_left (show 40 * D.logX + 27 ≤ D.logB + 2 + 1 by
              linarith only [hc, h₁, h₂, h₃, h₄]),
            max_eq_left (show D.logX / 2 + 2 + (40 * D.logX + 27) ≤ D.logB + 2 + 1 + 1 by
              linarith only [hc, h₁, h₂, h₃, h₄])]
        have hM₂ : max (6 + (D.logX / 2 + 2)) 0 = 6 + (D.logX / 2 + 2) :=
          max_eq_left (by linarith only [hx])
        have hM₃ : max (99 + log D.logB) (max (22 * D.logB) (-(20 * D.logB)) - 99 * D.logB) =
            99 + log D.logB := by
          rw [max_eq_left (show -(20 * D.logB) ≤ 22 * D.logB by linarith only [hb])]
          exact max_eq_left (by linarith only [hc, h₁, hb])
        try simp only [hM₁, hM₂, hM₃]
        try simp only [← lt_sub_iff_add_lt, max_lt_iff]
        repeat' apply And.intro
        all_goals linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hx, hx₁, hb, hLog]))
  obtain ⟨⟨c₀, _, K₀⟩, ⟨c₁, _, K₁⟩, ⟨c₂, _, K₂⟩, c, _, E⟩ := exists_modKernel_integral_bound
    (Fin D.m) D.CarrierIndex D 0, exists_modKernel_integral_bound (Fin j) (BigIndex j) D 0,
    exists_modKernel_integral_bound (LPlusIndex j) (BigIndex j) D n,
    exists_modKernel_neg_left (stdSpace D.E (Fin j)) (stdSpace _ (BigIndex j))
  use D.chosenGroupOrder * D.chosenGroupOrder * c₂ * H * c₀ * conj c₁ *
    c, by simp [ne]; grind [norm_zero]
  intro ⟨u, i⟩ ϑ h Y
  obtain ⟨⟨hL, hY⟩, e⟩ := (Space.exists_short_basis_stdSpace P.cycloConductor_mem_different
    i.1.out).choose_spec, let b := (@hasWeight_liftChar _ D ϑ j).mul_upsilonU1_pow (bigCharExp
      j); PProd.mk b (b.inv.mul_upsilonU1_pow (.card (BigIndex j)))
  specialize K₀ (unitModulus _) ϑ.levelNorm 1 (twistedChi_hasWeight ϑ j) .one ⟨⟩ (by simp) 1
  specialize K₁ _ ϑ.levelNorm (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <|
    (D.𝔪 ϑ 2).normNegOne • ·) .one e.2 norm_mul_gProd_pow_mem_modulus (by simp [apply_ite]) 1 1
  specialize K₂ _ _ (lPlusDatum ϑ j u) e.1 e.1 norm_mul_gProd_pow_mem_modulus fun _ ↦
    ite_mem.2 ⟨fun _ ↦ sum_mem fun _ _ _ _ _ ι ↦ ((ι.compAddChar _).norm_apply _).le, by simp⟩
  let F₀ (w : Gf D.E D.CarrierIndex) (v : Gf D.E (Fin D.m)) : ℂ :=
    c₀ * modKernelI (stdSpace D.E (Fin D.m)) (twistedChi ϑ j) 1 (unitModulus D.E) 1 1 (1, v) w
  let F₁ : ℂ := c₁ *
    modKernelI (stdSpace D.E (Fin j)) 1
      ((bigChar ϑ j)⁻¹ * WeilData.upsilonU1 ^ Nat.card (BigIndex j)) (D.𝔪 ϑ 2)
      (conj ∘ Pi.single (inclMatrix _ (inl ∘ inr ∘ inl)) 1 <| (D.𝔪 ϑ 2).normNegOne • ·)
      1 (1, 1) h
  rw [(?_ : Y = (D.chosenGroupOrder * (D.chosenGroupOrder * 1) : ℂ) • stdClassSum
    (Kf D.E D.CarrierIndex) fun w ↦ stdClassSum (Kf D.E (Fin D.m)) fun v ↦ star
    ((F₀ w v * conj F₁ : ℂ) • c₂ • modKernelBilin (stdSpace D.E (LPlusIndex j))
      (stdSpace D.E (BigIndex j)) (bigChar ϑ j) (bigChar ϑ j) (D.𝔪 ϑ 2)
      (1, U.blockSumOne (1, U.blockSumOne (i.1.out, w))) (1, h) (lPlusDatum ϑ j u) ∘
      (H • linePolyCoords j i)))]
  swap
  · apply _root_.funext
    intro l
    simp [Y, F₀, F₁, -Pi.single_apply, inv_mul_cancel_comm, ← Pi.evalAlgHom_apply ℂ _ l (_ • _),
      lineMultiplier, bigChar, E, carrierXi, mul_classSum, map_classSum,
      ↓← Int.cast_smul_eq_zsmul ℂ H, modKernelI]
    try ac_rfl
  constructor
  · intro p _ _ hp
    iterate 2 apply weylGauge_classSum_le_one _ (card_classAut_dvd_chosenGroupOrder (by simpa using
      (D.nat_le_of_hasLogBound (e := by
        clear_aux_decl
        clear * - D
        obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
        have hx : 0 < D.logX := by linarith only [hc, h₁, h₂]
        have hx₁ : 0 < D.logX₁ := by linarith only [hx, h₃]
        have hb : 0 < D.logB := by linarith only [hx₁, h₄]
        have hLog : Real.log D.logB ≤ D.logB := Real.log_le_self hb.le
        norm_num
        have hM₁ :
            max (max (max (D.logB + 2) (D.logB - D.logX₁ + D.logX + 2) + 1) (40 * D.logX + 27) + 1)
              (D.logX / 2 + 2 + (40 * D.logX + 27)) = D.logB + 2 + 1 + 1 := by
          rw [max_eq_left (show D.logB - D.logX₁ + D.logX + 2 ≤ D.logB + 2 by linarith only [hx, h₃]),
            max_eq_left (show 40 * D.logX + 27 ≤ D.logB + 2 + 1 by
              linarith only [hc, h₁, h₂, h₃, h₄]),
            max_eq_left (show D.logX / 2 + 2 + (40 * D.logX + 27) ≤ D.logB + 2 + 1 + 1 by
              linarith only [hc, h₁, h₂, h₃, h₄])]
        have hM₂ : max (6 + (D.logX / 2 + 2)) 0 = 6 + (D.logX / 2 + 2) :=
          max_eq_left (by linarith only [hx])
        have hM₃ : max (99 + log D.logB) (max (22 * D.logB) (-(20 * D.logB)) - 99 * D.logB) =
            99 + log D.logB := by
          rw [max_eq_left (show -(20 * D.logB) ≤ 22 * D.logB by linarith only [hb])]
          exact max_eq_left (by linarith only [hc, h₁, hb])
        try simp only [hM₁, hM₂, hM₃]
        try simp only [← lt_sub_iff_add_lt, max_lt_iff]
        repeat' apply And.intro
        all_goals linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hx, hx₁, hb, hLog]))) le_rfl); intro
    rename_i w v
    let ι := ιₚ.comp conj
    choose γ hγ _ using fun {n} [Fintype n] ↦ (exists_mul_mem_integralAbove p · 1 (stdSpace D.E n))
    have h₀ : ‖ιₚ (conj (F₀ w v))‖ ≤ 1 := by
      change ‖ι (F₀ w v)‖ ≤ 1
      simpa [F₀, modKernel_embFin_mul (twistedChi_hasWeight ..) .one] using!
        (@(K₀ _ _ (by simp)).1 p _ ⟨ι⟩ hp (hγ v) (hγ w) (by simp))
    have h₁ : ‖ιₚ F₁‖ ≤ 1 := by
      simpa [F₁, by simpa using
        (modKernel_embFin_mul (L := Fin j) .one e.2 · · 1 1 (γ h) 1)] using!
        ((K₁ _ (by simp)).1 _ hp (by simp) (hγ h) (by simp))
    erw [one_smul, star_smul, weylGauge_smul]
    have hScalar : ‖ιₚ (star (F₀ w v * conj F₁))‖ ≤ 1 := by
      have hStar : star (F₀ w v * conj F₁) = conj (F₀ w v) * F₁ := by
        change star (F₀ w v * star F₁) = star (F₀ w v) * F₁
        rw [star_mul', star_star]
      rw [hStar, map_mul]
      simpa only [one_mul] using norm_mul_le_of_le h₀ h₁
    use mul_le_one₀ hScalar (norm_nonneg _) ?_
    erw [← (?_ : (stdSpace ..).weightRep _ 0 _⁻¹ _ = star _), ← weylGauge_embFin,
      Representation.self_inv_apply, weylGauge_le_one_iff _ (hγ _)]
    use fun l ↦ @(K₂ _ _ _ (hQ i (D.shortRows i * (γ _).1.1ᵀ) l).1).1 p _ ⟨ι⟩ hp
      (sum_mem_integralAbove 1 1 (by simp) (sum_mem_integralAbove _ _ (hγ i.1.out) (hγ w))) (hγ h)
      ((hQ ..).2 _ fun τ x y ↦ let σ := ι.comp (Φ τ); by simpa [← Matrix.map_mul,
        shortRows, ← transpose_mul, mul_assoc, Function.comp_def] using! ((adeleExtension_mem_intGL σ
        (hγ i.1.out)).isIntMatrix.mul (N :=
        .map _ (adeleExtension σ)) (norm_adeleExtension_le_one _ <| hL · ·) y x))
    apply star_injective ((map_weightRep conj ..).trans _); ext
    simp [weylRep, mulVec_eq_sum, RingHom.comp, @starRingEnd_apply D.E, ← modKernelBilin_apply,
      -zsmul_eq_mul, mul_left_comm _ c₂, ← mul_sum, ← smul_sum, -coe_units_inv]
    simp_rw [← smul_eq_mul (schur ..), ← map_smul, ← map_sum]
    apply congrArg (fun z : ℂ ↦ H • (c₂ * z))
    rename_i l
    let z : Gf D.E (LPlusIndex j) := U.blockSumOne (1, U.blockSumOne (i.1.out, w))
    let ζ : ↥(U (stdSpace D.E (LPlusIndex j)).J) :=
      U.blockSumOne (1, U.blockSumOne (γ i.1.out, γ w))
    let A (τ : D.Φ) : Matrix (BigIndex j) (BigIndex j) ℂ :=
      ((GeneralLinearGroup.map (Φ τ) (γ h).1)⁻¹).1
    let Ql : MvPolynomial (NumberField.InfinitePlace D.E × BigIndex j × LPlusIndex j) ℂ :=
      ∑ a, schur (untwistedAuxPair j).colsPlus A l a •
        linePolyCoords j i (D.shortRows i * (γ i.1.out).1.1ᵀ) a
    have hTranslate := modKernel_embFin_mul (L := LPlusIndex j) (N := BigIndex j)
      e.1 e.1 (D.𝔪 ϑ 2) (lPlusDatum ϑ j u) Ql ζ (γ h) z h
    refine hTranslate.trans ?_
    dsimp only [Ql, A, ζ, z]
    erw [twoSidedSubst_firstColsCoord _ _
      (.trans (congrArg _ (congrArg _ ?_)) (twoSidedSubst_stackedDetProd _ (detRows j i) ..))]
    simp [← modKernelBilin_apply, ← map_det, mul_pow, ← card_detIndex_add_bigCharExp,
      add_assoc, -card_sum, ← mapMatrix_apply]
    field_simp [prod_ne_zero_iff]
    ext τ (k | k) x (y | y | y | y) <;>
      simp [U.sum, detRows, mul_apply, inclMatrix] <;>
      simp [Matrix.fromBlocks_transpose, Matrix.fromCols_mul_fromBlocks, Matrix.mul_apply,
        eq_comm] <;>
      split_ifs <;> simp [eq_comm] <;>
      first
      | assumption
      | rename_i h
        simpa only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, eq_comm,
          one_ne_zero, zero_ne_one] using h

  · intro _ φ
    let σ := starRingAut.trans φ
    grw (transparency := default) [weylNormSq_comp_smul, (sqrt_le_iff.1 (sqrt_weylNormSq_classSum_le
      φ fun u ↦ sqrt_weylNormSq_classSum_le _ fun v ↦ sqrt_weylNormSq_le_of_dual σ fun w k ↦ by
    simp_rw [dotProduct_smul, dotProduct, Function.comp, ← smul_eq_mul (w _), ← map_smul, ← map_sum]
    rw [smul_eq_mul, map_mul, map_mul]
    refine norm_mul_le_of_le (norm_mul_le_of_le ((K₀ v u ?_).2 ?_ ?_ ?_ ?_ _ 1 1 ?_ ?_) ((K₁ h
      ?_).2 ?_ ?_ ?_ ?_ (starRingAut.trans σ) 1 1 ?_ ?_)) ((K₂ _ _ _ ?_).2 ?_ ?_ g ?_ σ _ _ (fun σ
      _ ↦ by rw [lPlusDatum]; split; simpa using! norm_sum_le_of_le univ fun _ _ ↦
      ((σ.toRingHom.compAddChar _).norm_apply _).le; simp) fun z hz ↦ by
      specialize k ((H : ℂ) • eval z ∘ linePolyCoords j i); grw (transparency :=
        default) [weylNormSq_comp_smul, (weylNormSq_linePolyCoords_le j _ _ σ z).2 ⟨fun τ a b ↦
        (hY (.comp σ (Φ τ)) ..).trans (by simpa using (D.le_of_hasLogBound (e := by
          clear_aux_decl
          clear * - D
          obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
          obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
          have hx : 0 < D.logX := by linarith only [hc, h₁, h₂]
          have hx₁ : 0 < D.logX₁ := by linarith only [hx, h₃]
          have hb : 0 < D.logB := by linarith only [hx₁, h₄]
          have hLog : Real.log D.logB ≤ D.logB := Real.log_le_self hb.le
          norm_num
          have hM₁ :
              max (max (max (D.logB + 2) (D.logB - D.logX₁ + D.logX + 2) + 1) (40 * D.logX + 27) + 1)
                (D.logX / 2 + 2 + (40 * D.logX + 27)) = D.logB + 2 + 1 + 1 := by
            rw [max_eq_left (show D.logB - D.logX₁ + D.logX + 2 ≤ D.logB + 2 by linarith only [hx, h₃]),
              max_eq_left (show 40 * D.logX + 27 ≤ D.logB + 2 + 1 by
                linarith only [hc, h₁, h₂, h₃, h₄]),
              max_eq_left (show D.logX / 2 + 2 + (40 * D.logX + 27) ≤ D.logB + 2 + 1 + 1 by
                linarith only [hc, h₁, h₂, h₃, h₄])]
          have hM₂ : max (6 + (D.logX / 2 + 2)) 0 = 6 + (D.logX / 2 + 2) :=
            max_eq_left (by linarith only [hx])
          have hM₃ : max (99 + log D.logB) (max (22 * D.logB) (-(20 * D.logB)) - 99 * D.logB) =
              99 + log D.logB := by
            rw [max_eq_left (show -(20 * D.logB) ≤ 22 * D.logB by linarith only [hb])]
            exact max_eq_left (by linarith only [hc, h₁, hb])
          try simp only [hM₁, hM₂, hM₃]
          try simp only [← lt_sub_iff_add_lt, max_lt_iff]
          repeat' apply And.intro
          all_goals linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hx, hx₁, hb, hLog]))), hz⟩, (card_detIndex j
        _).2] at k; simpa [dotProduct] using k; use (D.le_of_hasLogBound (e := by
        clear_aux_decl
        clear * - D
        obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
        have hx : 0 < D.logX := by linarith only [hc, h₁, h₂]
        have hx₁ : 0 < D.logX₁ := by linarith only [hx, h₃]
        have hb : 0 < D.logB := by linarith only [hx₁, h₄]
        have hLog : Real.log D.logB ≤ D.logB := Real.log_le_self hb.le
        norm_num
        have hM₁ :
            max (max (max (D.logB + 2) (D.logB - D.logX₁ + D.logX + 2) + 1) (40 * D.logX + 27) + 1)
              (D.logX / 2 + 2 + (40 * D.logX + 27)) = D.logB + 2 + 1 + 1 := by
          rw [max_eq_left (show D.logB - D.logX₁ + D.logX + 2 ≤ D.logB + 2 by linarith only [hx, h₃]),
            max_eq_left (show 40 * D.logX + 27 ≤ D.logB + 2 + 1 by
              linarith only [hc, h₁, h₂, h₃, h₄]),
            max_eq_left (show D.logX / 2 + 2 + (40 * D.logX + 27) ≤ D.logB + 2 + 1 + 1 by
              linarith only [hc, h₁, h₂, h₃, h₄])]
        have hM₂ : max (6 + (D.logX / 2 + 2)) 0 = 6 + (D.logX / 2 + 2) :=
          max_eq_left (by linarith only [hx])
        have hM₃ : max (99 + log D.logB) (max (22 * D.logB) (-(20 * D.logB)) - 99 * D.logB) =
            99 + log D.logB := by
          rw [max_eq_left (show -(20 * D.logB) ≤ 22 * D.logB by linarith only [hb])]
          exact max_eq_left (by linarith only [hc, h₁, hb])
        try simp only [hM₁, hM₂, hM₃]
        try simp only [← lt_sub_iff_add_lt, max_lt_iff]
        repeat' apply And.intro
        all_goals linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hx, hx₁, hb, hLog]))) <;> simp +contextual
      [smul_sum, smul_comm (_ ^ n), -aeval_eq_bind₁, apply_ite, *,
      -zsmul_eq_mul, ↓card_rowIndex] <;> clear * - <;> grind)).2]
    have hCarrier : (Nat.card (StdClasses (Kf D.E D.CarrierIndex)) : ℝ) ≤ Real.exp (D.x ^ 30) :=
      D.card_stdClasses_le_exp principalLevel_le_Kf
    have hRows : (Nat.card (StdClasses (Kf D.E (Fin D.m))) : ℝ) ≤ Real.exp (D.x ^ 30) :=
      D.card_stdClasses_le_exp principalLevel_le_Kf
    grw [hCarrier, hRows]
    have hMem : (↑(D.gProd ^ 2) : NumberField.RingOfIntegers D.E) ∈
        (D.untwistedModulus 2).ideal := by
      rw [D.ideal_untwistedModulus_eq_span, Ideal.mem_span_singleton, Nat.cast_pow]
      exact pow_dvd_pow_of_dvd ⟨star D.piGBar, D.piGBar_mul_star.symm⟩ 2
    have hMod := Modulus.card_resRing_le hMem (pow_pos (NeZero.pos D.gProd) 2)
    have hGL : Fintype.card (GL D.CarrierIndex (D.untwistedModulus 2).ResRing) ≤
        ((D.gProd ^ 2) ^ (2 * numInfPlaces D.E)) ^ Fintype.card D.CarrierIndex ^ 2 := by
      rw [card_eq_nat_card]
      exact (card_GL_le _).trans (Nat.pow_le_pow_left hMod _)
    have hGLReal : (Fintype.card (GL D.CarrierIndex (D.untwistedModulus 2).ResRing) : ℝ) ≤
        (((D.gProd : ℝ) ^ 2) ^ (2 * numInfPlaces D.E)) ^ Fintype.card D.CarrierIndex ^ 2 := by
      exact_mod_cast hGL
    have hH : (H : ℝ) ≤ ((n : ℝ) ^ n) ^ 3 := by exact_mod_cast H₁
    have hHR : (H : ℝ) ^ 2 ≤ ((D.gProd : ℝ) ^ n) ^ 6 := by
      rw [show 6 = 3 * 2 by decide, pow_mul]
      have hNG : (n : ℝ) ≤ (D.gProd : ℝ) := by exact_mod_cast g
      exact pow_le_pow_left₀ (by exact_mod_cast H₀.le)
        (hH.trans (by gcongr)) _
    grw [hGLReal, hHR]
    clear * - g d
    have hGPos : 0 < (D.gProd : ℝ) := by exact_mod_cast NeZero.pos D.gProd
    have hCPos : 0 < (D.chosenGroupOrder : ℝ) := by exact_mod_cast NeZero.pos D.chosenGroupOrder
    have hNorm : ‖φ ((D.chosenGroupOrder : ℂ) * ((D.chosenGroupOrder : ℂ) * 1))‖ ^ 2 =
        (D.chosenGroupOrder : ℝ) ^ 4 := by
      simp only [mul_one, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      ring
    rw [hNorm]
    apply le_exp_of_log_le
    simp (disch := positivity) only [Nat.cast_one, mul_one, log_mul, log_sqrt, log_pow, log_exp]
    have hGone : 1 ≤ (D.gProd : ℝ) := by exact_mod_cast NeZero.one_le
    have hLogG := log_nonneg hGone
    grw [d]
    simp only [Nat.cast_pow, Nat.cast_mul, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact D.le_of_hasLogBound (e := by
      clear_aux_decl
      clear * - D
      obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
      have hB : 0 ≤ D.logB := by linarith
      have hLog := Real.log_le_self hB
      norm_num
      have hₓ : 0 < D.logX := by linarith
      have hMax₁ :
          max (max (max (D.logB + 2) (D.logB - D.logX₁ + D.logX + 2) + 1)
            (40 * D.logX + 27) + 1) (D.logX / 2 + 2 + (40 * D.logX + 27)) =
            D.logB + 2 + 1 + 1 := by
        rw [max_eq_left (show D.logB - D.logX₁ + D.logX + 2 ≤ D.logB + 2 by linarith),
          max_eq_left (show 40 * D.logX + 27 ≤ D.logB + 2 + 1 by linarith),
          max_eq_left (show D.logX / 2 + 2 + (40 * D.logX + 27) ≤ D.logB + 2 + 1 + 1 by linarith)]
      have hMax₃ : max (99 + log D.logB) (max (22 * D.logB) (-(20 * D.logB)) - 99 * D.logB) =
          99 + log D.logB := by
        rw [max_eq_left (show -(20 * D.logB) ≤ 22 * D.logB by linarith)]
        exact max_eq_left (by linarith)
      try simp only [hMax₁, hMax₃]
      have maxAdd (a b c : ℝ) : max a b + c = max (a + c) (b + c) := by
        rcases le_total a b with hab | hba
        · exact (congrArg (· + c) (max_eq_right hab)).trans
            (max_eq_right (show a + c ≤ b + c by linarith only [hab])).symm
        · exact (congrArg (· + c) (max_eq_left hba)).trans
            (max_eq_left (show b + c ≤ a + c by linarith only [hba])).symm
      have addMax (a b c : ℝ) : c + max a b = max (c + a) (c + b) := by
        rw [add_comm c (max a b), maxAdd, add_comm a c, add_comm b c]
      simp only [maxAdd, addMax, max_lt_iff]
      repeat' constructor
      all_goals linarith)
