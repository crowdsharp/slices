import New.RealPlace.BandLimits
import New.RealPlace.BesselCut
import New.Exchange.SteepParameters
import New.Filling.ColumnCoords
import New.Rows.LineCoordinates

set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 55000
set_option maxRecDepth 2048

/-! Band limits, energy and open-cell bound for real-place Bessel integrals. At a real place,
integrals of a Bessel function on an indefinite unitary group against its translates have bounded
energy, Fourier transforms decaying beyond a band and a mean-square bound on the open cell, and they
replace Petersson's J-Bessel kernel in showing that few translates almost span the rows. Rank one is
classical and Bessel kernels are studied for GL(n) and GSp(4). Related work: Petersson, Über die
Entwicklungskoeffizienten der automorphen Formen, 1932; NIST DLMF §10.22; Baruch, Bessel
distributions on the open cell, 2001–2004; Comtat et al., Effective Kuznetsov trace formula for
GSp(4), 2025.

This file: A polynomial identity that splits a product of determinants (used in
New.Rows.Separation). Existence of a Bessel
system with tail, Schur and band bounds for the data. Builds the filling record from the global
data, with chosen Bessel systems. -/

open Matrix MvPolynomial Finset Filling MatrixOrder MeasureTheory Norms.L2Operator

/-- The product L of the determinants det(η; x), η from `Data.detRows`, equals ∑_l P_l·Q_l, with
P_l the polynomial `letterPoly` of the l-th basis vector in the positive letters of W_j and Q_l
from `Data.linePolyCoords`; columns of W_j are renamed by f, those of L⁺ by g. -/
lemma Data.stdClassSum_carrierXi_eq_lineMultiplier {P} {D : Data P} j i {n} (f g : _ → n) :
  renameRowsCols id (f ∘ D.basisVec ∘ (↑) ⊕ᵥ g) (stackedDetProd (posEquiv j) (detRows j i)) = ∑ l,
  renameRowsCols id f (letterPoly (D.signsW j) (untwistedAuxPair j).ord 1 _ (Pi.single l 1)) *
  renameRowsCols id g ((linePolyCoords j i) l) := by
  rw [(?_ : renameRowsCols .. = (aevalTower (renameRowsCols id g) (renameRowsCols id f <|
    fockLetters _ _ 1 <| .X ·)).comp inFirstCols)]
  simpa [← toPoly_linePolyCoords, toPoly, letterPoly, entrywise, nablaBasis, tableauPoly, minor,
    smul_eq_C_mul, AlgHom.map_det, Matrix.map,
    Fintype.linearCombination_apply, sum_mul, mul_right_comm _ (rename _ _)] using! sum_comm
  ext1 ⟨τ, a, s | s⟩ <;> simp [inFirstCols, fockLetters, auxPair]
  rw [sum_eq_single] <;> grind [basisVec, D.basisNumber.eq_symm_apply, signsW]

attribute [local simp] ConjAct.units_smul_def

variable {P} (D : Data P)

lemma Data.card_X₀ : Fintype.card (D.X 0) = D.k := by grind [card_X, n]

/-- An orthonormal frame with the signs of Y₀ (`Data.signsY` 0). -/
noncomputable instance Data.unitarySignFrameY : Frame _ (D.signsY 0 ·) := Nonempty.some <|
  have ⟨_, a, b⟩ := exists_frame_gradedGram D.shape.besselIndexEquiv (.id ℂ) one_pos
    ((D.card_neg_gridSigns false 0 0).trans (by grind)); ⟨@.mk _ _
    ⟨(.mkOfMulEqOne _ _ (b rfl))⁻¹, by convert! a; simp [← ext_iff, gradedGram,
    Shape.besselIndexEquiv, splitGram, middleGram, Fin.rev]; lia⟩ ⟨b rfl, Units.inv_mul _⟩⟩

private lemma besselKernelFixOfConvolve {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
    [Frame 𝔰 ε] {I : Type} [Fintype I]
    {rep : U (1 : Matrix 𝔰.κ _ ℂ) →* unitaryGroup I ℂ}
    (l : HCParam ε) (F : 𝔰.G₁ → EuclideanSpace ℂ I)
    (hF : IsBesselFunction rep F)
    (hK : IsIdempotentKernel (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.psiInFrame g))
    (hConv : convolve F (fun g : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.psiInFrame g) = F)
    (y : 𝔰.G₁) (i : I) :
    ∫ x, l.dsKernel x * F (y * frameEquiv.symm x) i = F y i := by
  let e : 𝔰.G₁ → ℂ := fun g ↦ (l.formalDegree : ℂ) * l.psiInFrame g
  have hInv (a : 𝔰.G₁) : e a⁻¹ = l.dsKernel (frameEquiv a) := by
    rw [show e a⁻¹ = star (e a) from hK.apply_inv a]
    simp [e, HCParam.dsKernel, HCParam.psiInFrame]
  have hInt : Integrable (fun a ↦ e a⁻¹ • F (y * a)) :=
    hF.integrable_smul hK.integrable.comp_inv y
  have hI : (∫ a, e a⁻¹ • F (y * a)) i = ∫ a, e a⁻¹ * F (y * a) i := by
    simpa only [PiLp.smul_apply, smul_eq_mul] using eval_integral_piLp hInt.eval_piLp i
  calc
    _ = ∫ a : 𝔰.G₁, e a⁻¹ * F (y * a) i := by
      rw [← integral_comp_frameEquiv]
      simp only [hInv, ContinuousMulEquiv.symm_apply_apply]
    _ = (∫ a, e a⁻¹ • F (y * a)) i := hI.symm
    _ = _ := congrArg (fun f : 𝔰.G₁ → EuclideanSpace ℂ I ↦ f y i) hConv

private noncomputable def compactVolumeNumerator (n : ℕ) : ℝ :=
  ∏ i ∈ range n, 2 * Real.pi ^ (i + 1)

private noncomputable def compactVolumeFactorials (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (i.factorial : ℝ)

private lemma compactVolume_mul_factorials (n : ℕ) :
    volU n * compactVolumeFactorials n = compactVolumeNumerator n := by
  rw [volU, compactVolumeFactorials, compactVolumeNumerator, ← prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [Nat.factorial_ne_zero]

private lemma compactVolumeNumerator_mono_shift (k d : ℕ) :
    compactVolumeNumerator k * Real.pi ^ (d * k) ≤ compactVolumeNumerator (k + d) := by
  have hStep (n : ℕ) : compactVolumeNumerator (n + 1) =
      compactVolumeNumerator n * (2 * Real.pi ^ (n + 1)) := by
    simp only [compactVolumeNumerator, prod_range_succ]
  induction d with
  | zero => simp
  | succ d ih =>
    change compactVolumeNumerator k * Real.pi ^ ((d + 1) * k)
      ≤ compactVolumeNumerator (k + d + 1)
    rw [hStep, Nat.add_mul, one_mul, pow_add, ← mul_assoc]
    have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hTerm : Real.pi ^ k ≤ 2 * Real.pi ^ (k + d + 1) :=
      (pow_le_pow_right₀ hπ (show k ≤ k + d + 1 by omega)).trans
        (le_mul_of_one_le_left (pow_nonneg Real.pi_pos.le _) (by norm_num))
    exact mul_le_mul ih hTerm (by positivity)
      (show 0 ≤ compactVolumeNumerator (k + d) by unfold compactVolumeNumerator; positivity)

private lemma compactVol_scaled_le (k d : ℕ) :
    volU k * Real.pi ^ (d * k) / compactVolumeNumerator (k + d) ≤ 1 := by
  have hFact : 1 ≤ compactVolumeFactorials k := by
    unfold compactVolumeFactorials
    exact Finset.one_le_prod₀ (fun i _ => by exact_mod_cast Nat.factorial_pos i)
  have hk : volU k ≤ compactVolumeNumerator k := by
    rw [← compactVolume_mul_factorials]
    exact le_mul_of_one_le_right (volU_pos k).le hFact
  have hPos : 0 < compactVolumeNumerator (k + d) := by
    unfold compactVolumeNumerator
    positivity
  apply (div_le_iff₀ hPos).2
  simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hk (pow_nonneg Real.pi_pos.le _)).trans
      (compactVolumeNumerator_mono_shift k d)

private lemma weylDegree_mul_scaled_compactVol_le {ι : Type} [Fintype ι] (l : ι → ℤ)
    (k d : ℕ) (hc : Fintype.card ι = k + d) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ i, |(l i : ℝ)| ≤ B) :
    weylDimensionPoly l * (volU k / volU (k + d) * Real.pi ^ (d * k))
      ≤ B ^ ((k + d) ^ 2) := by
  classical
  let P : ℝ := ∏ i, ∏ j with l j < l i, ((l i : ℝ) - l j) / 2
  have hTerm (i j : ι) (hij : l j < l i) : 0 ≤ ((l i : ℝ) - l j) / 2 := by
    exact div_nonneg (sub_nonneg.2 (by exact_mod_cast hij.le)) (by norm_num)
  have hNonneg : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j hj
    exact hTerm i j (Finset.mem_filter.1 hj).2
  have hProd : P ≤ B ^ ((k + d) ^ 2) := by
    have hInner (i : ι) :
        (∏ j with l j < l i, ((l i : ℝ) - l j) / 2) ≤ B ^ (k + d) := calc
      _ ≤ ∏ j ∈ univ.filter (fun j => l j < l i), B := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact hTerm i j (Finset.mem_filter.1 hj).2
        · intro j _
          linarith only [le_abs_self (l i : ℝ), neg_le_abs (l j : ℝ), h i, h j]
      _ = B ^ (univ.filter (fun j => l j < l i)).card := by rw [Finset.prod_const]
      _ ≤ B ^ (k + d) := pow_le_pow_right₀ hB (by simpa [hc] using Finset.card_filter_le (univ : Finset ι) (fun j => l j < l i))
    calc
      P ≤ ∏ _i : ι, B ^ (k + d) :=
        Finset.prod_le_prod₀ (fun i _ => by
          exact Finset.prod_nonneg fun j hj => hTerm i j (Finset.mem_filter.1 hj).2)
          (fun i _ => hInner i)
      _ = B ^ ((k + d) ^ 2) := by simp [hc, ← pow_mul, pow_two]
  have hFact : compactVolumeFactorials (k + d) ≠ 0 := by
    unfold compactVolumeFactorials
    positivity
  have hVol : volU (k + d) ≠ 0 := (volU_pos _).ne'
  calc
    _ = P * (volU k * Real.pi ^ (d * k) / compactVolumeNumerator (k + d)) := by
      change P / compactVolumeFactorials (Fintype.card ι) * _ = _
      rw [hc, ← compactVolume_mul_factorials]
      field_simp [hFact, hVol]
    _ ≤ P := mul_le_of_le_one_right hNonneg (compactVol_scaled_le k d)
    _ ≤ _ := hProd

/-- For every infinite place v there is a Bessel system on G₁ with the formal degree and the
reproducing property of the parameter ς(v) (doubled: `Data.paramW` v) and the U(X₀)-type with column
numbers `Data.κ` v, in the sense of `Filling.IsBessel`.

Real-place Bessel integrals: band limits, energy and open-cell bound. -/
lemma Data.exists_besselSystem v : ∃ B : BesselSystem _ D.b D.f,
  IsBessel B (D.paramW v) (D.κ v) := by
  have hc : 64 ≤ P.c := (Data.c_ge (P := P)).1
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
  have hX : 10000 ≤ D.logX := by linarith only [hc, h₁, h₂]
  have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
  have hB : 0 < D.logB := by linarith only [hX₁, h₄]
  let w (_ : Unit) := D.κ v
  obtain ⟨ck : Fintype.card D.shape.κ = _, _, _ : D.k ≤ D.a, b1 : 1 ≤ D.b, u, h⟩ := D.card_X₀,
    @isHermInvolution_J₁ D.shape, (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)), (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)),
    Exists.intro _ (isHCParam_hcParameter D.shape.κ w 0)
  have hL i : |D.paramW v i| ≤ ↑(3 * D.a) :=
    (D.abs_gridParam_le (z := false) v bot_le bot_le i).trans (mod_cast (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)))
  obtain ⟨hg : HCParam.HasLargeGap _ (D.r ^ 7), i, _⟩ := (D.hasGap_signsY_paramW v).mono
    (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)), h.exists_decrPosition_eq () Fintype.card_pos
  have L j : (toHCParam 1 (u ())).lowestKType j = ite (j = i) (D.κ v 1) 0 ∧ |u () j| ≤
    ↑(3 * D.a) := by have := h.eq_hcParameter () j; rw [h.lowestKType_eq, hcParameter,
    diagramWeight_apply, sum_eq_ite 1, Pi.zero_apply] at * <;> grind [κ, (h ()).1, decrPosition]
  obtain ⟨d1, ⟨p, q⟩, ⟨_, ⟨B, rfl⟩, hG⟩, K, ⟨dq⟩, _, _, x, hR, T⟩ := _root_.formalDegree_pos hg,
    exists_equiv_decrPosition (h ()).1,
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 (weylGram_posDef.isStrictlyPositive
    (n := WeylIndex D.shape.κ w)), isIdempotentKernel_psiInFrame (p := D.unitarySignFrameY.1) hg,
    Orbital.harish_chandra_degree_and_orbital (hg.mono (D.le_of_hasLogBound (e := by
      have hl : 500 + 3 * (5 * D.logX + 3) ≤ 10 + 5 * (5 * D.logX + 3) := by
        linarith only [hX]
      have hr : 3 * (5 * D.logX) ≤ 7 * (5 * D.logX) := by linarith only [hX]
      norm_num [max_eq_right hl, max_eq_right hr]
      linarith only [hX]))),
    D.shape.besselGraphMeasure_isMulRightInvariant, D.shape.besselGraphMeasure_finiteOnCompacts,
    ((D.exists_isSteep false).choose_spec v).exists_isTwoFactor_besselPairHom (b :=
    D.b) (.swap (.inr ()) i) (by simpa using (L · |>.1)) (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))
    (by grw [show D.κ .. ≤ D.a by grind [κ]]; use (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))) (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))
  let φ := MulSemiringAction.toAlgEquiv ℂ (type_of% B.1) (ConjAct.toConjAct B)
  -- `rep` is Sym^(κ v 1) in an orthonormal basis for the Gram form
  let rep : U (1 : Matrix D.shape.κ _ ℂ) →* unitaryGroup _ ℂ := .mk' (fun h ↦ ⟨φ (schur w fun _ ↦
    h), by simpa [mem_unitaryGroup_iff', φ, hG, star, ← U.inv_val_eq_conjTranspose,
    conjTranspose_nonsing_inv, mul_assoc]
    using congr(B.1ᴴ⁻¹ * $(PolyRep.schur_conjTranspose_weylGram_schur .refl (κ := w) (fun _ ↦ h.1.1)
             fun _ ↦ h) * B⁻¹)⟩) (by simp [schur_mul_left])
  obtain ⟨Y, hS⟩ := exists_isBesselFunction (rep := rep) (by simp [rep, φ]; fun_prop) (v :=
    .toLp ..) (fun k ↦ (dotProduct_comm (_ *ᵥ B.1 *ᵥ highestVector w u) (star (_ *ᵥ _))).trans (by
    simpa [weylRep, hG, q, rep, φ, ↓star_mulVec, ↓star_highestVector, highestVector,
      dotProduct_mulVec, mul_assoc, dsCoeff_of_mem_maxCompactU (h.hasGap () 0) (k := ⟨k, _⟩) k.2,
      _root_.funext (h.lowestKType_eq _)] using! weylRep_coeff_eq_prod_weightMinors (κ := w) (e :=
      0) (fun _ ↦ p) _)) hg (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) (T.laplace_method (β := D.b ^ 3) _ hg (h.hasGap ..)
    (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) hL (L · |>.2) (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) (ck ▸ (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))) (ck ▸
    (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))) (isProperMap_fst_besselPairHom x) (.subtype_mk (by simp; fun_prop) _) fun s
    _ ↦ (CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.1.2)).trans_le
      (D.le_of_hasLogBound (e := by
        have hb' : 0 ≤ 3 * D.logB := by linarith only [hB]
        norm_num [max_eq_left hb']
        linarith only [hB])))
  obtain ⟨F, V, fx, t⟩ := (pow_mul D.b .. ▸ hS).exists_cut_isCutPair hg hL D.f hR
    (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) (ck ▸ (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))) (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)) (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))
  have s := t.isBesselFunction .full
  have k B := t.lintegral_sq_full_eq ▸ s.hasSchurBound_of_convolve_eq hg hL t.integrable B fx
  use ⟨_, _, _, d1, _, t, fun M H ↦ (scalar_of_commute_schur fun g a ↦ by
    simpa [rep] using! (H (U.of isUnit_one (g ()) (by simp [a]))).map φ.symm).imp (φ.commutes · ▸
    φ.eq_symm_apply.1 ·), (k · ∘ (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)).trans), (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)), _,
    (hasBandLimits_of_isCutBessel ⟨t, rfl, (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)).trans (le_self_pow₀ b1 nofun),
    (Nat.sub_add_cancel (m := _ + 2) (ck.ge.trans' (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)))).symm,
    lt_tsub_iff_right.2 (ck.ge.trans_lt' (D.nat_lt_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))),
    ck.ge.trans' (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)), (D.nat_le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith)), (D.le_of_hasLogBound (e := by
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))⟩ d1 ((k _
    le_rfl).elim fun _ j ↦ by simpa [j] using (j.2 []).2.2) ?_).choose_spec⟩, dq, ⟨star B, (star
    B)⁻¹.1, by simp [s.3, rep, φ, w, ← mul_assoc, hG ▸ weylGram_mul_schur _, ← star_mul]⟩,
    fun y i ↦ besselKernelFixOfConvolve (D.paramW v) _ s K fx y i
  have hRank : D.shape.r = D.shape.k + (2 * D.shape.ϱ + 1) := by
    simp [Shape.r, Shape.k, Shape.BesselIndex, SplitIndex, Shape.MiddleIndex]
    omega
  have hBase : (1 : ℝ) ≤ D.b := by exact_mod_cast b1
  have hA : 3 * (D.a : ℝ) ≤ (D.b : ℝ) ^ 3 := D.le_of_hasLogBound (e := by
    norm_num [max_def]
    first
    | (try split_ifs) <;> linarith
    | left; (try split_ifs) <;> linarith
    | right; (try split_ifs) <;> linarith)
  have hParam (i : D.RowIndex) : |(D.paramW v i : ℝ)| ≤ (D.b : ℝ) ^ 3 := by
    have hi : |(D.paramW v i : ℝ)| ≤ 3 * (D.a : ℝ) := by exact_mod_cast hL i
    exact hi.trans hA
  rw [dq, Shape.bandConst, hRank]
  refine (weylDegree_mul_scaled_compactVol_le (D.paramW v) D.shape.k (2 * D.shape.ϱ + 1)
    hRank (one_le_pow₀ hBase) hParam).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hBase (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4))

open scoped NumberField

variable {P : _} (D : Data P)
instance Data.instLbHPowRealNatOfNatϱHMulLb :
    D.HasLogLower (ofNat(2) ^ D.ϱ) (10 * D.logB) := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := D.scale
  have hc : 64 ≤ P.c := (Data.c_ge (P := P)).1
  have hB : 0 < D.logB := by linarith only [h₁, h₂, h₃, h₄, hc]
  have hR : Real.exp (D.logX / 2 - 4) ≤ (D.ϱ : ℝ) := by
    have h := (inferInstance : D.HasLogLower (D.ϱ : ℝ) (D.logX / 2 + ite false 2 (-4))).out
    simpa [sub_eq_add_neg] using h
  have hTwenty : 20 * D.logB ≤ (D.ϱ : ℝ) := calc
    _ = Real.exp (Real.log 20 + Real.log D.logB) := by
      rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hB]
    _ ≤ _ := (Real.exp_le_exp.mpr (by
      linarith only [h₁, h₂, hc, Real.log_le_self (show (0 : ℝ) ≤ 20 by norm_num)])).trans hR
  constructor
  change Real.exp (10 * D.logB) ≤ (2 : ℝ) ^ D.ϱ
  apply (Real.le_log_iff_exp_le (by positivity)).mp
  rw [Real.log_pow]
  have hLog : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [hTwenty, mul_nonneg (Nat.cast_nonneg D.ϱ) (sub_nonneg.2 hLog)]

/-- The filling data `Filling` attached to the admissible data D: its level N with π̄, primes
g₀, g₁ with chosen places, ϖ, and Bessel systems chosen from `Data.exists_besselSystem`. -/
noncomputable def Data.filling := by
  refine' (Filling.mk
  (fintypeChosen := fun i ↦ (inferInstance : Fintype (D.ChosenPlace i))) D.N D.g D.piIdele (P.ϖ D.s) D.b
  (fun i ↦ {w | D.IsChosen w ∧ (D.g i : 𝓞 D.E) ∈ w.1}) _
  D.classAut_columnLevel_eq_bot (D.exists_besselSystem · |>.choose) (mod_cast D.piIdele_spec.1.symm)
  D.N_prime (by grind [D.piIdele_spec.2, D.isSplitLevel_piPlaces.q_eq]) (coe_mem_Ô _) (⟨D.g_prime ·,
  (D.nat_lt_of_hasLogBound (e := by
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := D.scale
    have hc : 64 ≤ P.c := (Data.c_ge (P := P)).1
    norm_num
    linarith only [h₁, h₂, h₃, h₄, hc])).ne⟩) (D.g_mem · |>.1) (D.g_mem · |>.2)
  (fun i w hw ↦ D.q_eq_g hw.2) D.isConjApart_chosen.1 (fun hw hs ↦ IsChosen.not_star hw.1 hs.1) (fun r ↦ by
       refine .trans ?_ (.trans (forall_congr' fun i ↦ (dvd_iff_reduceAt_eq_zero
         (Parameters.intValuation_p · (Parameters.not_dvd_N₁_mul_d_of_modEq_one (D.g_modEq_one i)))
         r).trans ?_) Sigma.forall.symm) <;> simp
       use (by grw [← ·]; simp),
         And.elim (Nat.Coprime.cast (by grind [Nat.coprime_primes, Data])).mul_dvd
       constructor
       · intro h a ha k
         exact ⟨h a k, h (star a) (by simpa using k)⟩
       · intro h w k
         by_cases hw : D.IsChosen w
         · exact (h w hw k).1
         · have wk : (D.g i : 𝓞 D.E) ∈ (star w).asIdeal := by simpa using k
           exact (congrArg (fun v : FinPlace D.E ↦ Valued.v (r.1 v) < 1) (star_star w)).mp
             (h (star w) ((D.isChosen_star_iff k).2 hw) wk).2) D.card_chosenPlace P.star_ϖ
  P.different_eq_span_varpi ..) <;> and_intros <;> (try rify [Shape.k, card_X₀,
  finrank_eq_two_mul_card_infinitePlace, inv_pow, pow_mul']) <;> 
    use D.le_of_hasLogBound (e := by
      clear_aux_decl
      clear * - D
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
      obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
      have hB : 0 ≤ D.logB := by linarith only [h₁, h₂, h₃, h₄, hc]
      have hLog := Real.log_le_self hB
      norm_num [max_def]
      try split_ifs
      all_goals linarith)

/-- The level group `Data.columnLevel` on X₀ is the preimage of the principal congruence subgroup
K(g) under the embedding of the finite adelic points of U(X₀) in those of U(Y₀). -/
lemma Data.columnLevel_zero_eq_comap : D.columnLevel 0 =
  D.filling.principalLevel.comap D.filling.inclHFin := by
  ext; simp [columnLevel, Filling.principalLevel, _root_.funext_iff,
    D.filling.reduction_inclHFin_eq_one_iff, levelOf, Sigma.forall,
    D.filling.inclHFin_mem_latStabilizer, -Subtype.forall]
  use by tauto, fun ⟨c, b⟩ ↦ ⟨⟨c.1, b⟩, c⟩
