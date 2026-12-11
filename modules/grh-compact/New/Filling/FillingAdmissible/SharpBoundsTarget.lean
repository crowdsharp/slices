import New.Filling.GlobalToLocal
import New.Filling.DegreeBounds

set_option maxHeartbeats 9000000

/-! Set-up for this proof: size bookkeeping for the data of this proof.

This file: Index and class counts of columns; the filling data are admissible. -/

namespace Data

open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField
variable {P} (D : Data P)

/-- The elements of the stabiliser of the standard lattice of X₀ that preserve the lattice of Y₀
have
index (N^k − 1)^f. -/
lemma relIndex_latStabilizer : (comap D.filling.inclHFin D.filling.latStabilizer).relIndex (Kf ..) =
  (D.N ^ D.k - 1 : ℝ) ^ D.f := by
  rw [(?_ : comap .. = levelOf (↑) (pi ⊤ fun w : D.piPlaces ↦
    (stabilizer _ (Pi.single D.shape.k₀ 1 : _ → ResField w.1)).comap invTransposeGL.toMonoidHom)),
    relIndex_levelOf (h := ⟨by simp, by simp [D.isSplitLevel_piPlaces.star_notMem]⟩)]
  simp [index_pi_univ, index_comap, index_stabilizer_GL_vector, card_ResField,
    D.isSplitLevel_piPlaces.q_eq, ↓card_X₀, card_piPlaces, Fin.pos']
  ext; erw [inclHFin_mem_latStabilizer, mem_levelOf]
  refine exists_prop.symm.trans (exists_congr fun h ↦
    (?_ : _ ↔ ∀ w _, (transposeGL _)⁻¹ ∈ stabilizer ..))
  simpa [funext_iff, Units.smul_def, ↓dvd_def, ← mem_piPlaces, Subtype.ext_iff, -reduceAt_eq_zero]
    using! (forall₂_congr fun (_ : Unit) j ↦ dvd_iff_reduceAt_eq_zero D.intValuation_pi (⟨_,
    h.isIntMatrix (.inr ()) j⟩ - ite (j = D.shape.k₀) 1 0)).trans forall₂_comm

lemma card_classes_filling : card D.filling.Classes =
  Nat.card (D.filling.reducedImage besselH) * (D.N ^ D.k - 1) ^ D.f * mass D.E D.k := by
  erw [card_eq_nat_card, card_classes_eq_classSum D.classAut_columnLevel_eq_bot,
    classSum_one_of_le IsLevel.le, columnLevel_zero_eq_comap, ← relIndex_mul_relIndex _ _ _
    (comap_mono (map_subtype_le _)) fun _ ↦ ((inclHFin_mem_latStabilizer _).1 · |>.1),
    relIndex_comap, map_comap_eq, ← subgroupOf_map_subtype, relIndex_map_map_of_injective _ _ (by
    simp), relIndex_ker, range_inclHFin, classSum_stdRatPoints_eq_mass,
    card_X₀]; simp [D.relIndex_latStabilizer, reducedImage]

private theorem filling_weight_log_estimate : |D.f * (D.m - 1) * (D.ϱ *
    log (D.gProd * D.rootDisc / 2 / π) + log (√D.rootDisc / 2 / π)) - D.m * ∑ v,
    log (D.nominalWeight v)| + (log 2 + log (1 + D.b⁻¹ ^ 9) + D.m * (D.m * ∑ v, log (D.nominalWeight
    v) + D.f * D.r * D.x⁻¹) + D.f * D.k * √D.logB) ≤ D.f * D.k * D.logB / 4 := by
  exact D.le_of_hasLogBound (e := by
    obtain ⟨hc, _, _, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hLogB : 0 < log D.logB := by linarith only [hc, h₁]
    have hX : 0 < D.logX := by linarith only [hLogB, h₂]
    have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
    have hB : 0 < D.logB := by linarith only [hX₁, h₄]
    have hLog := Real.log_le_self hB.le
    norm_num
    have hXmax : max (D.logX / 2 + 2) 0 = D.logX / 2 + 2 := max_eq_left (by linarith)
    have hBmax : max 0 (-(9 * D.logB)) = 0 := max_eq_left (by linarith)
    have hx₁ : max (22 * D.logB + 12 * D.logX) (4 + (2 + (-(10 * D.logX) + -(20 * D.logB)))) =
        22 * D.logB + 12 * D.logX := max_eq_left (by linarith)
    have hx₂ : max (12 * D.logX / 2) (4 + (2 + -(10 * D.logX / 2))) =
        12 * D.logX / 2 := max_eq_left (by linarith)
    have hx₃ : max (D.logB + 1) (D.logX₁ + -D.logB) =
        D.logB + 1 := max_eq_left (by linarith)
    have hB₁ : max (99 + log D.logB) (22 * D.logB + 12 * D.logX - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have hB₂ : max (99 + log D.logB) (12 * D.logX / 2 - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have hB₃ : max (99 + log D.logB) (D.logB + 1 - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have hB₄ : max (99 + log D.logB) (2 - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have hB₅ : max (99 + log D.logB) (1 - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have maxAdd (a b c : ℝ) : max a b + c = max (a + c) (b + c) := by
      rcases le_total a b with hab | hba
      · exact (congrArg (· + c) (max_eq_right hab)).trans
          (max_eq_right (show a + c ≤ b + c by linarith only [hab])).symm
      · exact (congrArg (· + c) (max_eq_left hba)).trans
          (max_eq_left (show b + c ≤ a + c by linarith only [hba])).symm
    have addMax (a b c : ℝ) : c + max a b = max (c + a) (c + b) := by
      rw [add_comm c (max a b), maxAdd, add_comm a c, add_comm b c]
    simp only [hXmax, hBmax, neg_zero, zero_add, max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      hx₁, hx₂, hx₃, hB₁, hB₂, hB₃, hB₄, hB₅, maxAdd, addMax, max_lt_iff]
    repeat' constructor
    all_goals linarith)

private theorem filling_final_column_log_bound : D.f * ((D.m - 1) * (D.ϱ * log (2 / D.rootDisc / D.gProd) - log √D.rootDisc) - (D.ϱ + 1) ^ 7 *
    ((D.m - 1) * log (D.gProd * D.rootDisc / 2 / π) - log (D.gProd * D.N))) ≤ D.f * D.k * D.logB := by
  exact D.le_of_hasLogBound (e := by
    obtain ⟨hc, _, _, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hLogB : 0 < log D.logB := by linarith only [hc, h₁]
    have hX : 0 < D.logX := by linarith only [hLogB, h₂]
    have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
    have hB : 0 < D.logB := by linarith only [hX₁, h₄]
    have hLog := Real.log_le_self hB.le
    norm_num
    have hXmax : max (D.logX / 2 + 2) 0 = D.logX / 2 + 2 := max_eq_left (by linarith)
    have hx₁ : max (2 + -(10 * D.logX) + -(20 * D.logB)) (22 * D.logB + 12 * D.logX) =
        22 * D.logB + 12 * D.logX := max_eq_right (by linarith)
    have hx₂ : max (12 * D.logX / 2) (-(10 * D.logX / 2)) =
        12 * D.logX / 2 := max_eq_left (by linarith)
    have hx₃ : max (22 * D.logB + 12 * D.logX) (4 + (2 + (-(10 * D.logX) + -(20 * D.logB)))) =
        22 * D.logB + 12 * D.logX := max_eq_left (by linarith)
    have hx₄ : max (22 * D.logB) (-(20 * D.logB)) = 22 * D.logB := max_eq_left (by linarith)
    have hB₁ : max (99 + log D.logB) (22 * D.logB + 12 * D.logX - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have hB₂ : max (99 + log D.logB) (12 * D.logX / 2 - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have hB₃ : max (99 + log D.logB) (22 * D.logB - 99 * D.logB) =
        99 + log D.logB := max_eq_left (by linarith)
    have maxAdd (a b c : ℝ) : max a b + c = max (a + c) (b + c) := by
      rcases le_total a b with hab | hba
      · exact (congrArg (· + c) (max_eq_right hab)).trans
          (max_eq_right (show a + c ≤ b + c by linarith only [hab])).symm
      · exact (congrArg (· + c) (max_eq_left hba)).trans
          (max_eq_left (show b + c ≤ a + c by linarith only [hba])).symm
    have addMax (a b c : ℝ) : c + max a b = max (c + a) (c + b) := by
      rw [add_comm c (max a b), maxAdd, add_comm a c, add_comm b c]
    simp only [hXmax, hx₁, hx₂, hx₃, hx₄, hB₁, hB₂, hB₃, maxAdd, addMax, max_lt_iff]
    repeat' constructor
    all_goals linarith)

/-- The filling data of D satisfies `Filling.IsAdmissible`. -/
private theorem filling_two_div_N_le : (2 : ℝ) / D.N ≤ D.logB := by
  exact D.le_of_hasLogBound (e := by
    obtain ⟨hc, _, _, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
    have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
    have hB : 0 < D.logB := by linarith only [hX₁, h₄]
    norm_num [max_def]
    (try split_ifs) <;> linarith)

instance : D.filling.IsAdmissible := by
  obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
  have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
  have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
  have hB : 0 < D.logB := by linarith only [hX₁, h₄]
  have hLog := Real.log_le_self hB.le
  have hNormN : (1 : ℝ) < D.N :=
    D.lt_of_hasLogBound (G := D.N) (e := by
        clear_aux_decl
        clear * - hc hN hd h₁ h₂ h₃ h₄ h₅ hX hX₁ hB hLog
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)
  have p : 0 < (D.N : ℝ) ^ D.k - 1 := sub_pos.mpr (one_lt_pow₀ hNormN D.k_pos.ne')
  obtain ⟨m, f, _⟩ := @mass_pos D.E, @nsmul_le_nsmul_right ℝ, pos D.gProd,
    D.filling.besselDegree_pos, rootDiscr_pos D.E, D.filling.frameScaleProd_pos,
    @Nat.card_pos (D.filling.reducedImage besselH) _ _, @card_pos D.filling.BesselCoord _ _,
    D.N_prime.two_le, Nat.le_self_pow D.k_pos.ne'
    D.N, D.log_N_mem_Icc, D.k_le_r, D.k_pos, log_natCast_nonneg (card D.filling.BesselCoord),
    congr(D.k * D.m * $(mul_div_cancel₀ (∑ v, log (D.nominalWeight v)) (ne ↑D.f)))
  obtain _ := D.card_besselCoord_mul_factorial_le, m D.k, m D.r,
    f (log_natCast_nonneg (D.k - 1).factorial) D.f, f (log_le_log (by positivity)
    ((D.le_of_hasLogBound (e := by
        clear_aux_decl
        clear * - hc hN hd h₁ h₂ h₃ h₄ h₅ hX hX₁ hB hLog
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) : D.b ^ 19 ≤ D.gProd)) (D.f * D.k), f (log_le_log p (sub_one_lt
    _).le) D.f, D.log_filling_besselDegree_mem_Icc,
    congr(D.f * ∑ i ∈ $(D.k.Ico_pred_singleton ‹_›), log i.factorial), (nsmul_right_mono (D.f *
    D.k)).mapsTo_Icc D.log_N_mem_window
  have hNComp := (nsmul_right_mono D.f).mapsTo_Icc ⟨(log_le_sub_one_of_pos (div_pos (p.trans
    (sub_one_lt _)) p)).trans (by field_simp; norm_cast; lia),
    filling_two_div_N_le D⟩
  have hMassRatio := (abs_sum_le_sum_abs _ (Ico D.k D.r)).trans (sum_le_sum
    fun i _ ↦ abs_log_mass_ratio_sub_le D.E i D.ϱ (D.nat_le_of_hasLogBound (e := by
        clear_aux_decl
        clear * - hc hN hd h₁ h₂ h₃ h₄ h₅ hX hX₁ hB hLog
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) (by grind))
  have hSigma : (∑ _i ∈ Ico D.k D.r, (2 : ℝ) / 2 ^ D.ϱ) ≤
      log (1 + D.b⁻¹ ^ 9) - D.f * (2 / D.N) := by
    grw [le_sub_iff_add_le, ← le_log_one_add_of_nonneg (by positivity)]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hCount : ((D.r - D.k : ℕ) : ℝ) ≤ D.m := by
      exact_mod_cast (show D.r - D.k ≤ D.m by have := D.r_add; omega)
    have hM : (D.m : ℝ) ≤ exp (D.logX / 2 + 2) := by
      simpa [abs_of_nonneg (show 0 ≤ (D.m : ℝ) by positivity)] using
        (inferInstance : D.HasLogUpper (D.m : ℝ) (D.logX / 2 + ite true 2 0)).out
    have hF : (D.f : ℝ) ≤ exp (11 * D.logX + (log D.logB / 5 + P.c)) := by
      simpa [abs_of_nonneg (show 0 ≤ (D.f : ℝ) by positivity)] using
        (inferInstance : D.HasLogUpper (D.f : ℝ) (11 * D.logX + ite true (log D.logB / 5 + P.c) 0)).out
    have hDen : exp (10 * D.logB) ≤ (2 : ℝ) ^ D.ϱ :=
      (inferInstance : D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB)).out
    have hLevel : exp ((D.m : ℝ) * D.logB) ≤ (D.N : ℝ) :=
      (le_log_iff_exp_le (by exact_mod_cast D.N_prime.pos)).1 D.log_N_mem_Icc.1
    have hLarge : 100 ≤ D.logB := by linarith only [hc, h₁, hLog]
    have hXle : 1000000 * D.logX ≤ D.logB := by linarith only [h₃, h₄, hX₁]
    have hMB : (10000 : ℝ) * D.logB ≤ D.m * D.logB :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast D.le_m) hB.le
    let q := D.b⁻¹ ^ 9
    have hq : q = exp (- (9 * D.logB)) := by
      change (exp D.logB)⁻¹ ^ 9 = exp (-(9 * D.logB))
      rw [← exp_neg, ← exp_nat_mul]
      congr 1
      ring
    have hq₀ : 0 ≤ q := hq ▸ (exp_pos _).le
    have hq₁ : q ≤ 1 := by rw [hq, exp_le_one_iff]; linarith only [hB]
    have hEight : exp (-8) ≤ (8 : ℝ)⁻¹ := by
      rw [exp_neg]
      exact inv_anti₀ (by norm_num) (by linarith only [add_one_le_exp (8 : ℝ)])
    have hTiny : exp (-(9 * D.logB) - 8) ≤ q / 8 := by
      rw [sub_eq_add_neg, exp_add, ← hq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hEight hq₀
    have hMDiv : (D.m : ℝ) / (2 : ℝ) ^ D.ϱ ≤ q / 8 := calc
      _ ≤ exp (D.logX / 2 + 2) / exp (10 * D.logB) :=
        div_le_div₀ (exp_pos _).le hM (exp_pos _) hDen
      _ ≤ exp (-(9 * D.logB) - 8) := by
        rw [← exp_sub]
        exact exp_le_exp.mpr (by linarith only [hLarge, hXle, hX])
      _ ≤ _ := hTiny
    have hFDiv : (D.f : ℝ) / D.N ≤ q / 8 := calc
      _ ≤ exp (11 * D.logX + (log D.logB / 5 + P.c)) / exp ((D.m : ℝ) * D.logB) :=
        div_le_div₀ (exp_pos _).le hF (exp_pos _) hLevel
      _ ≤ exp (-(9 * D.logB) - 8) := by
        rw [← exp_sub]
        exact exp_le_exp.mpr (by linarith only [hLarge, hXle, hX, hLog, h₁, hMB])
      _ ≤ _ := hTiny
    calc
      _ ≤ (D.m : ℝ) * (2 / 2 ^ D.ϱ) + D.f * (2 / D.N) :=
        add_le_add (mul_le_mul_of_nonneg_right hCount (by positivity)) le_rfl
      _ ≤ q / 2 := by
        convert add_le_add (mul_le_mul_of_nonneg_left hMDiv (by norm_num : 0 ≤ (2 : ℝ)))
          (mul_le_mul_of_nonneg_left hFDiv (by norm_num : 0 ≤ (2 : ℝ))) using 1 <;> ring
      _ ≤ 2 * q / (q + 2) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith only [mul_nonneg hq₀ (sub_nonneg.2 hq₁), hq₀]
  have := hMassRatio.trans hSigma
  have := le_sub_iff_add_le.2 (filling_weight_log_estimate D)
  have := filling_final_column_log_bound D
  apply (by simpa only [← and_imp] using IsAdmissible.mk D.columnLevel_zero_eq_comap (⟨_,
    D.filling_fits.reduction_finiteEquiv_iff _ · |>.2 ⟨_, reduceFamily_liftResidue
    (w := D.chosen) _⟩ |>.2⟩) : _ → _)
  rify [card_X₀, @id (D.filling.g = D.gProd) rfl, abs_kappa_eq, ← InfinitePlace.apply, mk_Φ,
    besselEnergy, codimFactor, columnDim, tailScale, packetConst, card_reducedImage_besselS,
    card_classes_filling, D.relIndex_latStabilizer, siegelConst, Filling.unipCovolume,
    openCellConst, bandConst, ↓card_rowIndex, volU, Shape.k, mainEnergy, volÔ_eq,
    abs_discr_eq_rootDiscr_pow, prod_mul_distrib, prod_div_distrib, prod_pow, prod_pow_eq_pow_sum]
  simp only [filling, P.prod_varpi_eq_rootDiscr_pow, eq_tsub_of_add_eq D.r_add] at *
  iterate 3 use fun _ ↦ (D.le_of_hasLogBound (e := by
      clear_aux_decl
      clear * - hc hN hd h₁ h₂ h₃ h₄ h₅ hX hX₁ hB hLog
      norm_num [max_def]
      first
      | (try split_ifs) <;> linarith
      | left; (try split_ifs) <;> linarith
      | right; (try split_ifs) <;> linarith))
  simp (disch := intros; first | positivity | omega) only [← log_le_log_iff, log_div, log_mul,
    log_pow, log_sqrt, log_rpow, log_exp, log_inv, log_prod, log_one, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, sum_range_id, ← Nat.choose_two_right, card_univ, logLevelTarget,
    abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum, sum_singleton, ← sum_mul, ←
    Nat.cast_sum _ (·), ↓sum_range_sub (log <| mass D.E ·)] at *
  have hXLarge : 100 < D.logX := by
    linarith only [(Data.c_ge (P := P)).1, h₁, h₂]
  have hIndexSmall : (7 : ℝ) * (1 + 1) + 2 < 5 * D.logX := by linarith only [hXLarge]
  have hIndexLarge : 7 * (D.logX / 2 + 2 + 1) + 2 < 5 * D.logX := by linarith only [hXLarge]
  have hIndexZero : 3 < 5 * D.logX := by linarith only [hXLarge]
  push_cast (disch := apply (D.nat_le_of_hasLogBound (e := by
      norm_num [max_def]
      (try split_ifs) <;> first | exact hIndexSmall | exact hIndexLarge | exact hIndexZero))) [Nat.cast_choose_two, ← add_assoc,
    m_eq_two_mul_varrho_add_two] at *
  have hNDiff := hNComp.1
  have hTwoWeighted := mul_le_mul_of_nonneg_left (filling_two_div_N_le D)
    (by positivity : 0 ≤ (D.f : ℝ))
  and_intros <;> linarith [log_two_gt_d9]
