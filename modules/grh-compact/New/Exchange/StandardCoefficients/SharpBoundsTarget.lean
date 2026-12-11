import New.Exchange.ExchangeDifference
import Lib.Weil.MixedModel.EquivariantCoefficients

set_option maxHeartbeats 4000000

/-! Part of: Exchange theorem for theta integrals of complementary rank (see
New.Exchange.ExchangeTheorem).

This file: If coefficients at unimodular indices vanish, all standard ramified data are killed. -/

open G Gf MatMul Matrix RingHom SemilocalField WeilData Space.Splitting
open scoped Pointwise

attribute [local simp] conjTranspose_nonsing_inv isUnit_iff_isUnit_det Matrix.map_neg map_smul'
  Units.smul_def add_mul mul_add mul_assoc mul_sub smul_smul star_idem star_invDifferentIdele_inv

/-- Assume `IsEquivariantLift` for M, 𝒟, nested adapted splittings, the standard Ψ of the frame in
M, and that ȷT-coefficients of 𝒟Ψ vanish on the parabolic for T = J_{V′} at unimodular
lattices and for invertible T off the real class of V′. Then 𝒟 kills every standard datum of
an integral z. -/
lemma IsEquivariantLift.apply_stdColDatum_eq_zero {E} [Field E] [CMType E] [H : WeilData E] {n a b
  m} [Fintype n] [Fintype a] [Fintype b] [Fintype m] {s t r μ} {𝔠 : SplitTameChar E μ} {ρ} {X :
  Space E m r} {W₁ : Space E n s} {W : Space E a t} {M 𝒟} (h : IsEquivariantLift 𝔠 X ρ M 𝒟) (D :
  X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit) [IsBaseAdapted D] [IsBaseAdapted D₁] {t'} (V' : Space
  E b t') (h₀ : ∀ T c z q g, (∃ Y, ∃ k ∈ intGL b (Ô E), scaleIdele E • V'.x * Y = q ∧ Y.map (.snd
  ..) * k ∈ U 1 ∧ V'.J = T) ∨ IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele) → D.centreCoeff (H.j • T)
  (𝒟 (stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L')) (D.radicalElt c z * D.levi (q, g)) = 0) (hΨ :
  stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L' ∈ M) (σ : b ⊕ b ⊕ n ≃ m) {z} (i : IsIntMatrix O z) :
  𝒟 (stdColDatum 𝔠.χ z) = 0 := ((adaptedFrame 𝔠.readsAt D.symm).partner_mem_of_unimodular_vanishing
  h.comp_mul_mem_ker (fun _ ↦ (h.le_schwartzBruhat ·.1)) (stdColDatum_mem_schwartzBruhat _ i).1
  (isPartner_stdRowDatum_stdColDatum σ i) 𝔠.readsAt.hasIntegralConductor_psi
  (by simpa using! ((h.exists_linear_centreCoeff D 0 1).choose_spec _ hΨ).2 · |>.1) fun Ψ w c ↦
  have k := h.isAutFunction w; ⟨w, funext ((X.weak_approximation 𝔠.S.finite_toSet).eq (fun ⟨γ, g,
    hg⟩ ↦ .trans (by simp [k.2]) (IsDualFamily.eq_zero_of_coeff (D.isContPeriodic_radicalCentre k
    (1, g)) (fun T p ↦ (h.exists_linear_centreCoeff ..).elim fun _ L ↦ (L _ w).1.symm.trans
    (c _ _ (by simpa [-map_smul', atPlaces_of_mem_trivialOn hg, fun x ↦ (id rfl : (mat x).map
    (componentsAt 𝔠) = (atPlaces _ _).1)] using! (L _ hΨ).2 · |>.2) fun P ↦ (L _ hΨ).1.trans (by
change D.centreCoeff T (𝒟 (stdColDatum 𝔠.χ (adaptedFrame 𝔠.readsAt D).L')) (1, g) = 0
have hSum : Tᴴ + T = 0 := by
  apply isDualFamily_ratMatrices.6
  intro X
  have hHerm : (Xᴴ + X)ᴴ = Xᴴ + X := by simp [add_comm]
  have hCentre : D.radicalCentre (Xᴴ + X) = 1 := by
    apply ext_mat
    simp only [mat_radicalCentre, hHerm, sub_self, Matrix.mul_zero, Matrix.zero_mul, add_zero, mat_one]
  have hChar := p (Xᴴ + X) 1 (by
    intro Z
    rw [one_mul, AddChar.map_add_eq_mul, hCentre, mul_one])
  simpa [↓isDualFamily_ratMatrices.2, ↓isDualFamily_ratMatrices.3,
    ← stdAddChar_half (trace _), ← trace_conjTranspose, add_comm,
    X.trace_mul_comm, Xᴴ.trace_mul_comm] using hChar
have hT := eq_neg_of_add_eq_zero_left hSum
have a := h.isAutFunction hΨ
have d : T.det ≠ 0 := by
  intro hDet
  simpa [← mapMatrix_apply, ← map_det, hDet] using (isPrimitiveMatrix_iff_isIntegralUnit_det.1 P).2
have hPlaceStar : star (star (𝔠.S : Set (FinPlace E))) = 𝔠.S := by
  ext v
  change star (star v) ∈ (𝔠.S : Set (FinPlace E)) ↔ v ∈ (𝔠.S : Set (FinPlace E))
  rw [star_star]
have hIdem : (star (idemAdele (star (𝔠.S : Set (FinPlace E)))) : 𝔸 E) =
    idemAdele 𝔠.S := by
  simp only [idemAdele, Prod.star_def, star_zero, star_idem]
  exact congrArg (fun S : Set (FinPlace E) ↦ ((0, idem S) : 𝔸 E)) hPlaceStar
obtain ⟨A, _, e', -⟩ := exists_isBaseAdapted_stage (D.comp D₁) (.sumComm ..)
refine freitag (supportedOn_compl.substr (h.law_off _ hΨ)) a A _ congr(toCols₂ $(congr(_ * ($e').map
  _).symm.trans (comp_kAdelic ..))) d (.star 𝔠.nonempty) (fun A e g w σ ν c₀ B p q ↦
  (h.exists_linear_centreCoeff ..).elim fun _ l ↦ have k : (adaptedFrame 𝔠.readsAt D).L' =
    ((removePlanes b W).lCoord * A.iCoord * (ν * g).mat).map (componentsAt 𝔠) := ?_; .trans (l _
    hΨ).1.symm ((h.centreCoeff_shear _ _ hΨ (ν := ν) (B := B)
      (by simpa only [hIdem, idemAdele, Prod.star_def, star_zero, star_idem, Set.star_preimage, star_star] using q) p _).elim fun a c
  ↦ shear_invariant (adaptedFrame _ D).blocks_spec.1 ?_ h.le_schwartzBruhat (fun Ψ a z ↦ ?_) hΨ a ▸
    (l _ a).1 ▸ c.trans (by simp [borderedCentreCoeff, ← mul_assoc]))) (fun x γ
  v ⟨y, _, y', _⟩ ↦ ?_) (by clear * -; aesop (add simp idem_apply)) (supportedOn_compl.ge hg)
funext i j ⟨u, h⟩
simpa [lCoord.eq_1 D, componentsAt, adaptedFrame, 𝔠.star_notMem, *, ↓mat_preserves_stdForm] using
  congr((($wᴴ * stdForm E r * g.mat) i j).2 u)
simp [*, ← Matrix.map_mul, ← mat_mul, ← (mat _).mul_assoc]
have hTr :
    (((invDifferentIdele E)⁻¹.1 • (σ.fromRows (fromCols 0 T)).map toAdele).map
      (componentsAt 𝔠) * (fromCols 0 z).fromRows 0).trace = 0 := by
  rw [trace]
  apply Finset.sum_eq_zero
  intro j hj
  cases j with
  | inl u =>
    unfold Matrix.diag
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hZero :
        ((fromCols (0 : Matrix Unit Unit (LocProd 𝔠.S)) z).fromRows
          (0 : Matrix b (Unit ⊕ b) (LocProd 𝔠.S))) k (.inl u) = 0 := by
      cases k <;> rfl
    rw [hZero, mul_zero]
  | inr j => simp
have hL := ((l _ a).2 ((fromCols 0 z).fromRows 0)).2
rw [hTr] at hL
simpa [k, comp_kAdelic] using hL
let τ := (invDifferentIdele E)⁻¹ • (GeneralLinearGroup.mkOfDetNeZero T d).map toAdele
obtain ⟨hτ, l, z, q, g, rfl, o⟩ := (by simp [*, τ] : τ.1ᴴ = τ), D.exists_eq_radicalElt_mul_levi v
have i {M N : Matrix b ..} (hN : Nᴴ = N) (a : IsIntMatrix (closureIntegers _) M) (c :
  IsIntMatrix O (N.map (componentsAt 𝔠))) : let e : 𝔸 E := idemAdele (Set.conjClosure
    𝔠.S)ᶜ.conjClosure; IsIntMatrix (Ô E) ((e • M + (1 - e) • N).map Prod.snd) :=
  fun i j ↦ by
    have hAll : ∀ v ∈ Set.conjClosure (𝔠.S : Set (FinPlace E)),
        Valued.v ((N i j).2 v) ≤ 1 := by
      intro v hv
      change v ∈ (𝔠.S : Set (FinPlace E)) ∨ star v ∈ (𝔠.S : Set (FinPlace E)) at hv
      rcases hv with hv | hv
      · exact c i j ⟨v, hv⟩ ⟨⟩
      · have hEntry : star (N j i) = N i j := congrArg (fun M : Matrix b b (𝔸 E) ↦ M i j) hN
        rw [← hEntry]
        exact (v_star_apply ..).trans_le (c j i ⟨_, hv⟩ ⟨⟩)
    exact add_mem (a i j) (by simpa [← idem_compl, idem_mul_mem_Ô] using hAll)
have hComplementStar :
    (star (idemAdele ((𝔠.S : Set (FinPlace E))ᶜ ∩ (star (𝔠.S : Set (FinPlace E)))ᶜ)) : 𝔸 E) =
      idemAdele ((𝔠.S : Set (FinPlace E))ᶜ ∩ (star (𝔠.S : Set (FinPlace E)))ᶜ) := by
  simp only [idemAdele, Prod.star_def, star_zero, star_idem, Set.star_preimage,
    Set.inter_star, Set.compl_star, star_star, Set.inter_comm]
have hComplementIdem :
    (idemAdele ((𝔠.S : Set (FinPlace E))ᶜ ∩ (star (𝔠.S : Set (FinPlace E)))ᶜ) : 𝔸 E) ^ 2 =
      idemAdele ((𝔠.S : Set (FinPlace E))ᶜ ∩ (star (𝔠.S : Set (FinPlace E)))ᶜ) := by
  simp [pow_two, idemAdele, idem_mul_self]
have hComplementSubIdem :
    (1 - (idemAdele ((𝔠.S : Set (FinPlace E))ᶜ ∩ (star (𝔠.S : Set (FinPlace E)))ᶜ) : 𝔸 E)) ^ 2 =
      1 - idemAdele ((𝔠.S : Set (FinPlace E))ᶜ ∩ (star (𝔠.S : Set (FinPlace E)))ᶜ) := by
  linear_combination hComplementIdem
have ⟨k, K, e⟩ := exists_orthonormal_Ô ⟨by simp [← conjTranspose_map _ Prod.snd_star,
  siegelBracket, hComplementStar, *], isPrimitiveMatrix_iff.1 ⟨i hτ y P.1, _,
  i ?_ y' ((isPrimitiveMatrix_iff_mem_intGL (τ.map _)).1 P).isIntMatrix_inv, ?_⟩⟩
rw [show _ + _ = siegelBracket T q.1 by simp [o, siegelBracket, τ, hComplementStar, ← pow_two, hComplementIdem, hComplementSubIdem, mul_sub, mul_comm], siegelBracket] at e
obtain ⟨⟨β, rfl⟩, q, rfl⟩ := MulAction.surjective₀ H.j_ne_zero T,
  MulAction.surjective (scaleIdele E) q
simp [show scaleIdele E * (toAdele H.j * star (scaleIdele E).1) =
  invDifferentIdele E by simp [invDifferentIdele, mul_left_comm]] at d e ⊢
by_cases R : RepresentedBy t' (β.map toAdele)
obtain ⟨c, w, rfl : _ = β, f, -⟩ := V'.exists_eq_move ⟨β, _, gram_mkAdelicGL (b := q.map (.snd ..) *
  k) (fun v ↦ gram_inv_of_gram_eq (x := (isUnit_of_mul_isUnit_right ((R v).choose_spec.substr
  (.map (mapMatrix _) (by simpa)))).unit) (R v).choose_spec) (by simpa [← coe_snd] using! e)⟩
rw [← smul_mul, ← mul_smul_comm, ← centreCoeff_rat_mul _ a _ (levi_mem_Γ _ _ (one_mem _)) _
  (levi_mul_kAdelic ..), ← mul_assoc, levi_conj_radicalElt, mul_assoc, ← map_mul, h₀]
refine .inl ⟨V'.x⁻¹ * (c.map toAdele * q), _, K, Units.ext (by simp), ?_, rfl⟩
convert w.2.2; simpa using! congr($(inv_mul_eq_of_eq_mul f).map _)
all_goals simp [← coe_snd, ← Matrix.map_mul, idem_mul_self, sub_mul, *]))) 0)) k.1)⟩).2
