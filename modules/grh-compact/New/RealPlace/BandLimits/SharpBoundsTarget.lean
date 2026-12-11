import New.RealPlace.ComplexShells

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-! Part of: Real-place Bessel integrals: band limits, energy and open-cell bound (see
New.Filling.FillingData).

This file: Band limits and energy bound for cut Bessel function at a real place. -/


open Matrix MeasureTheory Measure Fintype Real ENNReal InnerProductSpace Finset IsCutBessel Function
  Norms.L2Operator Level Gauge
section

variable {𝔰 : Shape} {s I} [Fintype I] {rep ρ b n} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
  (hF : IsCutBessel F rep ρ s b W n) {p}

variable (F) in
/-- The vector Ξ(p) = ω(p)J_F(γ_p) (`normCorrelation`), with γ_p = w_{(p₁,…,p_ϱ)}·w_ϱ(p_n/min(1,
|p_n|)), n = ϱ+1, and w_ϱ the boost `cellChart`. -/
noncomputable def sieveVector p := normCorrelation (cellChart 𝔰 𝔰.ϱ (p 𝔰.ϱ)) F p

include hF
attribute [local simp] weylRatio ContinuousLinearMap.inner_map_map_of_mem_unitary upperPairing
  Unitary.map_mem cellDensity sqrt_eq_zero' abs_of_pos normCorrelation embedH_mem_floorGroup
  cellChart_mem weylElem_mul_left_comm

set_option maxHeartbeats 8000000 in
/-- If F satisfies `IsCutBessel`, the normalised Bessel integral Ξ(p) = `sieveVector` F p is a
continuous function of p. -/
lemma IsCutBessel.continuous_sieveVector : Continuous (sieveVector F) := .of_at fun p ↦ by
  choose L hL a _ using hF.exists_gauge_isHead 𝔰.ϱ p p 0
  have hNorm (i : ℕ) : Continuous (fun q : ℕ → ℂˣ ↦ ‖(q i).1‖) :=
    (Units.continuous_val.comp (continuous_apply i)).norm
  have hWeight : Continuous (fun q : ℕ → ℂˣ ↦
    √𝔰.openCellConst * √(‖(q 𝔰.ϱ).1‖ ^ 2 - 1) ^ (𝔰.k - 1) / (card I : ℝ) *
      ∏ a ∈ range 𝔰.ϱ, ‖(q a).1‖ ^ (𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1)))) := by
    have hSqrt : Continuous (fun q : ℕ → ℂˣ ↦ √(‖(q 𝔰.ϱ).1‖ ^ 2 - 1)) :=
      Real.continuous_sqrt.comp (((hNorm 𝔰.ϱ).pow 2).sub continuous_const)
    exact ((continuous_const.mul (hSqrt.pow _)).div_const _).mul
      (continuous_finsetProd _ (fun i _ ↦ (hNorm i).pow _))
  have hChart : Continuous fun c : (ℕ → ℂˣ) × 𝔰.G₁ ↦ cellChart 𝔰 𝔰.ϱ (c.1 𝔰.ϱ) := by
    refine continuous_U_iff_matrix.2 (.congr ?_ fun _ ↦ by simp [cellChart, field]; rfl)
    fun_prop (disch := simp [ne_of_gt])
  refine .smul (M := ℝ) hWeight.continuousAt (((PiLp.continuous_toLp ..).comp_continuousOn (continuousOn_pi.2 fun i ↦
      continuousOn_integral_of_compact_support (hF.gauge (hL.trans (le_add_of_nonneg_right zero_le_one))
    ).isCompact_hasMatSize ?_ fun c y m ↦ not_imp_comm.1 fun n ↦
      hasMatSize_of_ne_zero _ hF.isCut_complexLevel m cellChart_mem (n <| · ▸ by simp) (n <|
    · ▸ by simp))).continuousAt ((Set.finite_Iic _).eventually_all.2 fun i l ↦ (ContinuousAt.norm
    ?_).eventually_le_const ((a i l).trans_lt (by simp)))) <;> fun_prop (disch := simp [ne_of_gt])

end

section

variable {𝔰 : Shape} {I : Type} [Fintype I] [Place ℂ]

private lemma bandLimits_bessel_sub {F W : 𝔰.G₁ → EuclideanSpace ℂ I}
    (hF : Place.IsBessel F (1 : ℂˣ)) (hW : Place.IsBessel W (1 : ℂˣ)) :
    Place.IsBessel (F - W) (1 : ℂˣ) := by
  obtain ⟨CF, hf⟩ := hF.bounded
  obtain ⟨CW, hw⟩ := hW.bounded
  refine ⟨⟨hF.stronglyMeasurable.sub hW.stronglyMeasurable, CF + CW, ?_⟩, ?_⟩
  · exact fun y ↦ norm_sub_le_of_le (hf y) (hw y)
  · intro u hu y
    simp only [Pi.sub_apply, hF.law u hu y, hW.law u hu y, smul_sub]

end

variable {𝔰 : Shape} {s I} [Fintype I] {rep ρ b n} {F W : C(𝔰.G₁, EuclideanSpace ℂ I)}
  (hF : IsCutBessel F rep ρ s b W n) {p}

private lemma bandLimits_norm_sq_le (a b : ℂ) :
    ‖a‖ₑ ^ 2 ≤ ‖a - b‖ₑ ^ 2 + 2 * (‖a‖ₑ * ‖b‖ₑ) := by
  have hs : (‖a‖ - ‖b‖) ^ 2 ≤ ‖a - b‖ ^ 2 :=
    sq_le_sq.2 ((abs_norm_sub_norm_le a b).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  have h : ‖a‖ ^ 2 ≤ ‖a - b‖ ^ 2 + 2 * (‖a‖ * ‖b‖) := by
    nlinarith only [hs, sq_nonneg ‖b‖]
  have hn : ‖a‖₊ ^ 2 ≤ ‖a - b‖₊ ^ 2 + 2 * (‖a‖₊ * ‖b‖₊) := by
    exact_mod_cast h
  have hp := ENNReal.coe_le_coe.2 hn
  simpa [eNorm_eq_nnNorm] using hp

include hF

private lemma bandLimits_formModulus_zero_le
    (hV : Place.IsBessel (⇑F - ⇑W) 1) (p q : ℕ → ℂˣ) (x : 𝔰.G₁) :
    hF.complexLevel.formModulus 0 p q F x 1 ≤
      ‖hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1 x‖ₑ ^ 2 +
        2 * hF.complexLevel.formMajorant 0 p q F (F - W) x := by
  let L := hF.complexLevel
  have c := hF.isCut_complexLevel
  have Γ := hF.gauge
  let K {W' : C(𝔰.G₁, EuclideanSpace ℂ I)} (hW' : Place.IsBessel (⇑W') L.g⁻¹) :
      L.IsPairingKernel 0 (translatePairing F W' 1) 1 := by
    simpa only [weylRatio, inv_mul_cancel, mul_one] using
      Γ.isPairingKernel_translatePairing (W' := W') c hW' 0 1 1
  have kF := K (W' := F) c.1
  have kV := K (W' := F - W) hV
  let a := L.upperPairing 0 (translatePairing F F 1) 1 x
  let d := L.upperPairing 0 (translatePairing F (F - W) 1) 1 x
  have hForm : L.formModulus 0 p q F x 1 = ‖a‖ₑ ^ 2 := by
    simp [L, a, formModulus, descConv, ← Level.formIntegrandOne_eq Γ c,
      formIntegrandOne, weylRatio, pow_two]
  have hDiff : a - d = L.upperPairing 0 (translatePairing F W 1) 1 x := by
    simp only [a, d, upperPairing]
    have hd : Integrable
        (fun y : 𝔰.G₁ ↦ translatePairing F (⇑F - ⇑W) 1 (y * 1) (y * x))
        (L.upperMeasure 0) := by
      simpa only [ContinuousMap.coe_sub] using kV.integrable_upperMeasure 0 1 x
    rw [← integral_sub (kF.integrable_upperMeasure 0 1 x) hd]
    apply integral_congr_ae
    filter_upwards with y
    simp
  have hNoise : ‖a‖ₑ * ‖d‖ₑ ≤ L.formMajorant 0 p q F (F - W) x := by
    simpa [L, formMajorant, descConv, weylRatio] using
      (mul_le_mul' (kF.enorm_upperPairing_le (l := 0) (g := 1) (y := x))
        (kV.enorm_upperPairing_le (l := 0) (g := 1) (y := x)))
  calc
    L.formModulus 0 p q F x 1 = ‖a‖ₑ ^ 2 := hForm
    _ ≤ ‖a - d‖ₑ ^ 2 + 2 * (‖a‖ₑ * ‖d‖ₑ) := bandLimits_norm_sq_le a d
    _ ≤ _ := by rw [hDiff]; gcongr

omit hF

set_option maxHeartbeats 4000000 in
private lemma bandLimits_measurable_fixed_left {R ι} {𝔰 : Shape}
    [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
    [Fintype ι] {m j l : ℕ} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {L : Level ι T m}
    {k : T.G → T.G → ℂ} {d : T.G} (hK : L.IsPairingKernel j k d) (a : T.G) :
    Measurable (L.upperPairing l k a) := by
  have hPair : Measurable (fun z : T.G × T.G ↦ L.upperPairing l k z.1 z.2) :=
    (hK.stronglyMeasurable_upperPairing (l := l)).measurable
  have hInput : Measurable (fun x : T.G ↦ (a, x)) :=
    measurable_const.prodMk measurable_id
  exact hPair.comp hInput

include hF

private lemma bandLimits_smallScale {deg : ℝ} (hd : 0 < deg)
    (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) :
    2 * (𝔰.bandConst * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
      b⁻¹ ^ (5 * 𝔰.r ^ 2)) ≤ b⁻¹ ^ 10 / deg := by
  have hn : 24 ≤ 𝔰.n := by
    have hl := hF.ten_pow_le_varrho
    unfold Shape.n
    omega
  have hk : 10 ^ 9 * 𝔰.n ^ 3 ≤ 𝔰.k := by
    rw [hF.k_eq]
    exact hF.mul_cube_lt_s.le.trans (by omega)
  have hkr : 𝔰.k ≤ 𝔰.r := by
    simp [Shape.r, Shape.BesselIndex, Shape.MiddleIndex, SplitIndex, Shape.k]
    omega
  have hk11 : 11 ≤ 𝔰.k :=
    (show 11 ≤ 𝔰.n ^ 7 from
      (show 11 ≤ 𝔰.n by omega).trans (Nat.le_self_pow (by decide) _)).trans hF.pow_seven_le_k
  have hKn : 10 ^ 9 * 𝔰.n ^ 4 ≤ 𝔰.k * 𝔰.n := by
    rw [pow_succ 𝔰.n 3, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hk
  have hN5 : 24 ≤ 𝔰.n ^ 5 := hn.trans (Nat.le_self_pow (by decide) _)
  have hPoly : 14 * 𝔰.n ^ 2 + 1 ≤ 𝔰.k := by
    refine le_trans ?_ hF.pow_seven_le_k
    calc
      14 * 𝔰.n ^ 2 + 1 ≤ 𝔰.n ^ 2 * 24 := by
        have hn0 : 1 ≤ 𝔰.n ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      _ ≤ 𝔰.n ^ 2 * 𝔰.n ^ 5 := Nat.mul_le_mul_left _ hN5
      _ = 𝔰.n ^ 7 := (pow_add _ 2 5).symm
  let A := (6 * 𝔰.n + 2) * (10 ^ 9 * 𝔰.n ^ 4 + 24 * 𝔰.k)
  have hA : A + 11 ≤ 𝔰.r ^ 2 := by
    calc
      A + 11 ≤ (7 * 𝔰.n) * (𝔰.k * 𝔰.n + 24 * 𝔰.k) + 11 := by
        dsimp only [A]
        exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.add_le_add_right hKn _)) _
      _ = (7 * 𝔰.n) * (𝔰.k * (𝔰.n + 24)) + 11 := by ring
      _ ≤ (7 * 𝔰.n) * (𝔰.k * (2 * 𝔰.n)) + 11 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _
      _ = 14 * 𝔰.n ^ 2 * 𝔰.k + 11 := by ring
      _ ≤ (14 * 𝔰.n ^ 2 + 1) * 𝔰.k := by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left hk11 _
      _ ≤ 𝔰.r ^ 2 := by
        simpa only [pow_two] using (Nat.mul_le_mul (hPoly.trans hkr) hkr)
  have hb1 : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 2).trans hF.two_le_b
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hρ : 0 ≤ ρ := by rw [hF.rho_eq]; positivity
  have hΘ : 0 ≤ 𝔰.bandConst :=
    mul_nonneg (div_nonneg (volU_pos _).le (volU_pos _).le) (pow_nonneg Real.pi_pos.le _)
  apply (le_div_iff₀ hd).2
  calc
    _ = 2 * (deg * 𝔰.bandConst) * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        b⁻¹ ^ (5 * 𝔰.r ^ 2) := by ring
    _ ≤ b * b ^ (4 * 𝔰.r ^ 2) * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
        b⁻¹ ^ (5 * 𝔰.r ^ 2) := by
      have h := mul_le_mul hF.two_le_b hD (mul_nonneg hd.le hΘ) hb.le
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr hb.le) _)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ _)
      exact mul_le_mul_of_nonneg_right h (pow_nonneg hρ _)
    _ = b ^ (1 + 4 * 𝔰.r ^ 2 + A) * b⁻¹ ^ (5 * 𝔰.r ^ 2) := by
      simp only [hF.rho_eq, A, pow_add, pow_mul, pow_one]
      ring
    _ ≤ b⁻¹ ^ 10 := by
      rw [inv_pow, inv_pow, ← div_eq_mul_inv]
      apply (div_le_iff₀ (pow_pos hb _)).2
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ (pow_pos hb _)).2
      rw [← pow_add]
      exact pow_le_pow_right₀ hb1 (by omega)

private lemma bandLimits_noiseBound [Nonempty I]
    (V : Place.IsBessel (⇑F - ⇑W) 1) (p q : ℕ → ℂˣ) :
    ‖(hF.formConst : ℂ)‖ₑ *
      (∫⁻ x, hF.complexLevel.formMajorant 0 p q F (F - W) x ∂hF.complexLevel.groupMeasure) ≤
      .ofReal (𝔰.bandConst * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) * b⁻¹ ^ (5 * 𝔰.r ^ 2)) := by
  have ε0 : 0 ≤ b⁻¹ ^ (5 * 𝔰.r ^ 2) :=
    pow_nonneg (inv_nonneg.mpr (zero_le_two.trans hF.two_le_b)) _
  have hp : (hF.gauge (le_rfl : ρ ≤ ρ)).IsHead 0 p := by
    simp [Size.IsHead, Size.zero_one_mem_ofSize]
  have hq : (hF.gauge (le_rfl : ρ ≤ ρ)).IsHead 0 q := by
    simp [Size.IsHead, Size.zero_one_mem_ofSize]
  have hn {y : 𝔰.G₁} (hy : (F - W) y ≠ 0) : hF.complexLevel.IsNear 0 y := by
    exact ⟨y⁻¹, by simp [hF.ten_le.trans']⟩
  simpa only [headDensity, prod_range_zero, one_mul, one_pow, div_one, mul_one] using
    hF.formConst_mul_lintegral_le (L := ρ) (t := 1)
      (ε := b⁻¹ ^ (5 * 𝔰.r ^ 2)) (hL := le_rfl) zero_le V hF.lintegral_sq_sub_le
      ε0 hp hq hn le_rfl le_rfl (by simp)

private lemma bandLimits_haarMass [Nonempty I] {deg : ℝ} (hd : 0 < deg) :
    ‖(hF.formConst : ℂ)‖ₑ *
      (hF.haarRatio * (hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I))) ≤
        .ofReal deg⁻¹ := by
  obtain ⟨⟨h0, hFinite⟩, _, _, hl⟩ := hF.haarRatio_spec
  have hv : 0 ≤ volU 𝔰.k / volU 𝔰.r := div_nonneg (volU_pos _).le (volU_pos _).le
  have hf : 0 ≤ hF.formConst := div_nonneg hv (sq_nonneg _)
  have hVol : volU 𝔰.k / volU 𝔰.r * hF.haarRatio.toReal ≤ 1 := by
    have hm := (ENNReal.toReal_le_toReal (by finiteness) ENNReal.one_ne_top).2 hl
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hv, ENNReal.toReal_one] using hm
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hf]
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hf, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le)]
  have hH : hF.haarRatio.toReal ≠ 0 := (ENNReal.toReal_ne_zero.2 ⟨h0, hFinite⟩)
  have hI : (card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (volU 𝔰.k / volU 𝔰.r * hF.haarRatio.toReal) * deg⁻¹ := by
      rw [formConst]
      field_simp [hH, hI, hd.ne'] <;> ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hVol (inv_nonneg.mpr hd.le)

private lemma bandLimits_full_bessel : Place.IsBessel (⇑W) 1 := by
  have hw : IsBesselFunction rep (⇑W) := hF.isBesselFunction .full
  refine ⟨hw.1, ?_⟩
  intro u hu y
  rw [Units.val_one, one_mul]
  with_unfolding_all change W (u * y) = wave (simpleRootSum u) • W y
  exact hw.map_U u hu y

set_option maxHeartbeats 4000000 in
private lemma bandLimits_assemble_bottom [Nonempty I] {deg : ℝ} (hd : 0 < deg)
    (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2))
    (V : Place.IsBessel (⇑F - ⇑W) 1)
    (hSchur : (∫⁻ x, ‖hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1 x‖ₑ ^ 2 ∂volume) ≤
      hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)) (p q : ℕ → ℂˣ) :
    ‖(hF.formConst : ℂ) * hF.complexLevel.floorForm 0 p q F 1‖ ≤ (1 + b⁻¹ ^ 10) / deg := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  let Q : ℝ≥0∞ := hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)
  let E : ℝ := 𝔰.bandConst * ρ ^ (10 ^ 9 * 𝔰.n ^ 4) * ρ ^ (24 * 𝔰.k) *
    b⁻¹ ^ (5 * 𝔰.r ^ 2)
  let noise (x : 𝔰.G₁) := hF.complexLevel.formMajorant 0 p q F (F - W) x
  have hWBessel := bandLimits_full_bessel hF
  have k : hF.complexLevel.IsPairingKernel 0 (translatePairing F W 1) 1 := by
    simpa only [weylRatio, inv_mul_cancel, mul_one] using
      hF.gauge.isPairingKernel_translatePairing hF.isCut_complexLevel
        (W' := W) hWBessel 0 1 1
  have hδ : Measurable δ := bandLimits_measurable_fixed_left (l := 0) k 1
  have hδ2 : Measurable (fun x ↦ ‖δ x‖ₑ ^ 2) := hδ.eNorm.pow_const 2
  have hdInv : 0 ≤ deg⁻¹ := inv_nonneg.mpr hd.le
  have hbInv : 0 ≤ b⁻¹ := inv_nonneg.mpr (zero_le_two.trans hF.two_le_b)
  have hSmall : 0 ≤ b⁻¹ ^ 10 / deg := div_nonneg (pow_nonneg hbInv _) hd.le
  have hPoint (x : 𝔰.G₁) :
      hF.complexLevel.formModulus 0 p q F x 1 ≤ ‖δ x‖ₑ ^ 2 + 2 * noise x :=
    bandLimits_formModulus_zero_le hF V p q x
  have hSmallScale : 2 * E ≤ b⁻¹ ^ 10 / deg := bandLimits_smallScale hF hd hD
  have hNoise : ‖(hF.formConst : ℂ)‖ₑ *
      (∫⁻ x, noise x ∂hF.complexLevel.groupMeasure) ≤ .ofReal E := bandLimits_noiseBound hF V p q
  have hMass : ‖(hF.formConst : ℂ)‖ₑ * (hF.haarRatio * Q) ≤ .ofReal deg⁻¹ :=
    bandLimits_haarMass hF hd
  have v := hF.haarRatio_spec.2.1
  rw [add_div, one_div]
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hdInv hSmall)).1
  rw [ofReal_norm, ofReal_add hdInv hSmall]
  calc
    _ ≤ ‖(hF.formConst : ℂ)‖ₑ *
        (∫⁻ x, hF.complexLevel.formModulus 0 p q F x 1 ∂hF.complexLevel.groupMeasure) := by
      rw [eNorm_mul]
      exact mul_le_mul_right
        (by simpa only [headDensity, prod_range_zero, one_mul] using
          Level.enorm_floorForm_le (F := hF.complexLevel) (j := 0) (p := p) (q := q) (W := F) 1) _
    _ ≤ ‖(hF.formConst : ℂ)‖ₑ *
        (∫⁻ x, ‖δ x‖ₑ ^ 2 + 2 * noise x ∂hF.complexLevel.groupMeasure) :=
      mul_le_mul_right (lintegral_mono hPoint) _
    _ = ‖(hF.formConst : ℂ)‖ₑ *
          (hF.haarRatio * ∫⁻ x, ‖δ x‖ₑ ^ 2 ∂volume) +
        2 * (‖(hF.formConst : ℂ)‖ₑ * ∫⁻ x, noise x ∂hF.complexLevel.groupMeasure) := by
      rw [lintegral_add_left hδ2, lintegral_const_mul' _ _ (by simp)]
      rw [show (∫⁻ x, ‖δ x‖ₑ ^ 2 ∂hF.complexLevel.groupMeasure) =
          hF.haarRatio * ∫⁻ x, ‖δ x‖ₑ ^ 2 ∂volume by rw [v, lintegral_smul_measure, smul_eq_mul]]
      rw [mul_add, mul_left_comm _ 2]
    _ ≤ _ := add_le_add
      ((mul_le_mul_right (mul_le_mul_right hSchur _) _).trans hMass)
      ((mul_le_mul_right hNoise _).trans (by
        simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
          ENNReal.ofReal_le_ofReal hSmallScale))

set_option maxHeartbeats 6000000 in
private lemma bandLimits_schur {deg : ℝ} (hS : SchurLe W (.ofReal deg⁻¹ * card I)) :
    (∫⁻ x, ‖hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1 x‖ₑ ^ 2 ∂volume) ≤
      hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I) := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  let Q : ℝ≥0∞ := hF.haarRatio ^ 2 * card I * (.ofReal deg⁻¹ * card I)
  have B : IsBesselFunction rep (⇑F) := hF.isBesselFunction .cut
  have hW : IsBesselFunction rep (⇑W) := hF.isBesselFunction .full
  have hWBessel := bandLimits_full_bessel hF
  obtain ⟨r0, v, H, l⟩ := hF.haarRatio_spec
  have k' : hF.complexLevel.IsPairingKernel 0 (translatePairing F W 1) 1 := by
    simpa only [weylRatio, inv_mul_cancel, mul_one] using
      hF.gauge.isPairingKernel_translatePairing hF.isCut_complexLevel
        (W' := W) hWBessel 0 1 1
  have hδ : Measurable δ :=
    bandLimits_measurable_fixed_left (l := 0) k' 1
  refine lintegral_le_of_forall_fin_meas_le (μ := (volume : Measure 𝔰.G₁))
    (f := fun x : 𝔰.G₁ ↦ ‖δ x‖ₑ ^ 2) Q ?_
  intro s hs h
  obtain ⟨C, hC, hCt⟩ := k'.exists_lintegral_le 0
  letI : Fact ((volume : Measure 𝔰.G₁) s < ∞) := ⟨h.lt_top⟩
  let β := s.indicator (star δ)
  have hBound (y : 𝔰.G₁) : ‖δ y‖ₑ ≤ C :=
    (enorm_integral_le_lintegral_enorm _).trans (hCt 1 y)
  have m (r : ℝ≥0∞) : MemLp β r := by
    refine (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 ?_
    exact (MemLp.of_enorm_bound hδ.aestronglyMeasurable hC.ne (.of_forall hBound)).star
  have i : Integrable β := memLp_one_iff_integrable.1 (m 1)
  have e := lintegral_enorm_sq i (m ⊤)
  dsimp only [Q]
  grw [setLIntegral_mono' hs (g := (‖β ·‖ₑ ^ 2)) (by simp +contextual [β]), restrict_le_self,
    ← ENNReal.mul_div_cancel_right' id (e.trans_ne coe_ne_top).elim, div_le_of_le_mul]
  grw [← sq, mul_assoc, mul_assoc, ← hS _ i, ← hF.lintegral_sq_cut_le, ← sq_lintegral_le
    (by fun_prop) (Measurable.aemeasurable (by fun_prop)) fun z ↦ (mul_pow ..).le, ← mul_pow, ← H _
    (by fun_prop) (by simp +contextual [B.enorm_besselS_mul (mem_unitriGroup_of_mem_besselU _),
    hW.enorm_integral_besselS_mul (mem_unitriGroup_of_mem_besselU _)]), e,
    ofReal_le_enorm, ← Complex.ofRealLI.enorm_map, ← LinearIsometry.integral_comp_comm,
    integral_congr_ae (.of_forall fun x ↦ .trans (b := β x * δ x) (by by_cases x ∈ s <;> simp [β, *,
    RCLike.conj_mul]) (integral_const_mul ..).symm), integral_integral_swap ⟨by fun_prop,
    (lintegral_prod_le _).trans_lt ?_⟩, enorm_integral_le_lintegral_enorm]
  · gcongr
    simp [← inner_smul_right, integral_inner, hW.integrable_smul i]
    simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using
      (nnNorm_inner_le_nnNorm (𝕜 := ℂ) (F a) (∫ y, β y • W (a * y)))
  · simp_rw [uncurry, eNorm_mul, lintegral_const_mul' _ _ eNorm_ne_top]
    grw [hCt, lintegral_mul_const'] <;> finiteness [i.2]

attribute [local simp] weylRatio ContinuousLinearMap.inner_map_map_of_mem_unitary upperPairing
  Unitary.map_mem cellDensity sqrt_eq_zero' abs_of_pos normCorrelation embedH_mem_floorGroup
  cellChart_mem weylElem_mul_left_comm

/-- Let W, F be a cut pair of Bessel functions with the numerical conditions of `IsCutBessel`. If W
has Schur's bound with constant deg⁻¹|I|, where 0 < deg and deg·Θ ≤ b^{4r²} (Θ =
`Shape.bandConst`), then F has the band
limits `HasBandLimits` for some forms J.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
lemma hasBandLimits_of_isCutBessel [Nonempty I]
    {deg} (hd : 0 < deg) (hS : SchurLe W (.ofReal deg⁻¹ * card I))
  (hD : deg * 𝔰.bandConst ≤ b ^ (4 * 𝔰.r ^ 2)) : ∃ J, HasBandLimits b F deg J := by
  let δ := hF.complexLevel.upperPairing 0 (translatePairing F W 1) 1
  obtain ⟨c, Γ, ⟨_, _, a⟩, ⟨_, _, d⟩, hW, b2, _, B, _, v, H, l⟩ := hF.isCut_complexLevel, hF.gauge,
    hF.isCut_complexLevel.1.1, (hF.isBesselFunction .full).1, hF.isBesselFunction .full,
    hF.two_le_b, hF.k_eq, hF.isBesselFunction .cut, hF.haarRatio_spec
  choose _ _ x y _ using (hF.exists_gauge_isHead 𝔰.ϱ · · 0)
  refine ⟨fun i p q ↦ ite (i ≤ 𝔰.ϱ) (hF.formConst * hF.complexLevel.floorForm i p q
    F 1) ⟪sieveVector F p, sieveVector F q⟫_ℂ, ⟨by simp [wave], fun i p q ξ hi ↦
    .imp_right (fun e ↦ ⟨(e.trans <| by simp [·, hi, Pi.one_def]), ((congrArg _ e).trans_le <|
    hF.norm_floorForm_le hi ·.unit (by simp) (·.formModulus_sq_le_of_char c hi · ⟨⟩
    fun _ _ ↦ rfl))⟩) ?_, fun _ _ _ ↦ by simpa using! posSemidef_gram .., by
    simpa using! hF.continuous_sieveVector.fst'.inner hF.continuous_sieveVector.snd', fun p q ↦ ?_,
    fun i p q h y ↦ ite_eq_left h ▸ hF.norm_floorForm_le h y.unit (by simp)
    (·.formModulus_sq_le_of_heads c h · ⟨⟩ rfl (by simp))⟩, fun σ h p q e f ↦ by
    -- the isometry clause
    by_cases! t : ‖(p 𝔰.ϱ).1‖ ≤ 1
    simp [sieveVector, *]
    obtain ⟨k, k', rfl⟩ := cartan_decomposition h e t
    simp [sieveVector, *, inner_besselCorrelation _ c F.2 (x p q)]
    nth_rw 2 [← integral_mul_left_eq_self _ (embedH k, embedH k)]; simp [mul_assoc, ← map_inv _ k',
      -map_inv, B.3, weylElem_mul_left_comm]⟩
  obtain h | rfl := hi.lt_or_eq
  simpa [h] using Γ.integral_floorForm_succ c ⟨i, h⟩ _ ξ (hF.lintegral_formMajorant_ne_top hi)
  -- the top floor is the integral of the products of two vectors with one last entry
  refine integral_succ_floor_eq Γ c 𝔰.top ξ (hF.lintegral_formMajorant_ne_top hi)
    (hF.complexLevel.measureH_spec.1.mono unitriGroup_inf_floorGroup_last.ge) (by simp)
    ((ite_eq_right (by simp)).trans (ite_eq_left rfl)) (Place.ae_isUnit.mono fun
      | _, ⟨z, rfl⟩ => ?_)
  by_cases! hl : ‖z.1‖ ≤ 1; simp [sieveVector, *]
  erw [← stackMeasure_top, (by simp [descConv_add] : _ ∗ₘ _ = hF.complexLevel.groupMeasure), v]
  simp [sieveVector, inner_besselCorrelation _ c F.2 (x p q) (y p q), prod_smul_left,
    prod_smul_right, realFrameGram_cellChart hl,
    mul_left_comm _ (wave _), ← mul_assoc _ _ (integral ..)]
  rw [← (measurePreserving_prod_mul_swap ..).hasLaw.integral_comp (by fun_prop)]
  norm_cast; congr 3
  simp [headDensity, prod_range, ne_of_lt, ← toReal_rpow, ← one_div,
    ← sqrt_eq_rpow, mul_pow, posPart_def]; rw [toReal_ofReal (by positivity)]
  grind [formConst, toReal_ne_zero, Shape.openCellConst, 𝔰.openCellConst_pos, pow_right_comm]
  simp (disch := fun_prop) [formIntegrandOne, descConv, integral_map]
  simp [mul_assoc, weylElem_mul_left_comm, B.3]
  have hFBessel : Place.IsBessel (⇑F) 1 := hF.isCut_complexLevel.1
  have hWBessel := bandLimits_full_bessel hF
  have V : Place.IsBessel (⇑F - ⇑W) 1 := bandLimits_bessel_sub hFBessel hWBessel
  simpa only [ite_eq_left (Nat.zero_le _)] using
    bandLimits_assemble_bottom hF hd hD V (bandLimits_schur hF hS) p q
