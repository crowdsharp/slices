import New.Seesaw.MovedVacuumComb
import New.Forms.AuxiliaryPair
import New.Exchange.CrudeModularData

set_option maxHeartbeats 4000000

/-! Crude denominators and conjugate bounds for theta jets. For theta kernels between definite
unitary groups given by jets of finite sums of translates of the standard theta function, one
non-zero constant makes the values integral away from the denominators of the data and all
conjugates obey a Cauchy-type bound, and this bounds lifts, crude rows and test forms. Algebraicity
and integrality of jets of CM theta functions are known, and the crude clearing of denominators with
a Cauchy bound on conjugates is a standard computation, up to the explicit constants. Related work:
Bannai–Kobayashi, Algebraic theta functions and Eisenstein–Kronecker numbers, 2010; Kings–Sprang,
Eisenstein–Kronecker classes and integrality of critical values, 2019; Katz, p-adic L-functions for
CM fields, 1978.

Part of: Integral comparison forms seeing the twist through one number (see
New.Rows.ComparisonForms).

This file: Cauchy-type bounds for all conjugates of theta jets and Schur jets. Regular parameters
come from weights; bounds for rows and boxes. Integrality and conjugate bounds for theta kernels of
definite pairs; rational automorphy law. Point forms with prescribed residue datum: pairing, and
theta descent as a kernel. Kernel as a vector, the free level, and one class sum at that level. -/
seal Finset.univ Finset.sum Finset.prod

open NumberField.InfinitePlace RingHom ComplexConjugate Finset Fintype MatMul Matrix MeasureTheory
  MvPolynomial NeZero Parameters Real Space

private lemma eval_scaled_rename_map {ι : Type*} (e : ι ≃ ι) (υ : ℂ ≃+* ℂ)
    (c t : ℂ) (w : ι → ℂ) (p : MvPolynomial ι ℂ) :
    eval w (aeval (fun i ↦ t • X i)
      (rename e (MvPolynomial.map υ.toRingHom (aeval (fun i ↦ c • X i) p)))) =
        υ (eval (fun i ↦ c * υ.symm (t * w (e i))) p) := by
  let f : MvPolynomial ι ℂ →+* ℂ := (eval w).comp
    ((aeval (fun i ↦ t • X i)).toRingHom.comp ((rename e).toRingHom.comp
      ((MvPolynomial.map υ.toRingHom).comp (aeval (fun i ↦ c • X i)).toRingHom)))
  let g : MvPolynomial ι ℂ →+* ℂ :=
    υ.toRingHom.comp (eval (fun i ↦ c * υ.symm (t * w (e i))))
  have hfg : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, g]
    · intro i
      simp [f, g, ← C_mul', mul_assoc]
  exact RingHom.congr_fun hfg p

private lemma eval_positive_fock_conjugate (P : Parameters) {s : ℕ} {n n' : Type}
    [Fintype n] [Fintype n'] (υ : Gal(ℂ/Parameters.K P)) (c t : ℂ) :
    let J := NumberField.InfinitePlace (P.E s) × n' × n
    ∀ (e : J ≃ J) (y : J → ℂ) (p : MvPolynomial J ℂ),
      eval (holCoord (realSigns (P.E s) (homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ))) y)
        (aeval (fun i ↦ t • X i)
          ((renameEquiv ℂ e.symm).symm (MvPolynomial.map υ.toRingHom (aeval (fun i ↦ c • X i) p)))) =
        υ (eval (fun i ↦ c * υ.symm (t * star (y (e i)))) p) := by
  intro J e y p
  let z : J → ℂ := fun i ↦ c * υ.symm (t * star (y (e i)))
  have hSign (i : J) :
      realSigns (P.E s) (homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ)) i = 1 := by
    simp only [realSigns, homSigns, pairSign, Pi.one_apply, mul_one]
  have hHol : holCoord (realSigns (P.E s) (homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ))) y =
      fun i ↦ star (y i) := by
    funext i
    rw [holCoord_eq]
    exact if_pos (hSign i)
  rw [hHol]
  change eval (fun i ↦ star (y i))
    (aeval (fun i ↦ t • X i)
      (rename e (MvPolynomial.map υ.toRingHom (aeval (fun i ↦ c • X i) p)))) = υ (eval z p)
  exact eval_scaled_rename_map e υ.toRingEquiv c t (fun i ↦ star (y i)) p

variable {E L N : Type} [Field E] [CMType E] [Fintype L] [Fintype N] (P : Parameters)

/-- If at every τ in Φ one has |n| ≤ |n'| and κ_τ(h) = 0 for |n| < h < |n'|, then ∑_τ
∑_{0≤i<|n|} ∑_{i<h<|n'|} κ_τ(h) equals the number of boxes ∑_τ ∑_{h<|n'|} h·κ_τ(h). -/
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ} [Fintype n] [Fintype n'] [Fintype Φ] {κ} (h :
  FitsRanks n n' κ) : ∑ x :
  Φ × Fin (card n), diagramWeight (rankAt n') κ (x.1, x.2) = boxes κ (card n') := by
  simp [sum_prod_type, diagramWeight_apply]; congr!; rw [sum_comm' (s' := ({i | ↑i < ·}))]
  congr!; simp [Fin.card_filter_val_lt]; repeat grind

lemma Parameters.exists_algEquiv_norm_eq (σ : ℂ ≃+* ℂ) : ∃ σ' : Gal(ℂ/P.K), ∀ z, ‖σ z‖ = ‖σ' z‖ :=
  (mk_eq_iff.1 (by
  subsingleton) : .domRestrict σ P.K = _ ∨ _).elim (⟨.ofRingEquiv <| RingHom.congr_fun ·, by tauto⟩)
  (⟨{ σ.trans starRingAut with commutes' := RingHom.congr_fun · }, by simp⟩)

set_option maxHeartbeats 8000000 in
/-- Crude bounds for σ-conjugates of jets of ω(g,h)f, g, h finite, f a combination of translated
vacua of size B: at most B_L·A·e^w along Q if |σQ(z)| ≤ A·e^{w+LR} on balls of squared radius
(2L+2)R·e^u, u = log(|σc|²/Ω); likewise an operator bound for `schurJet`.

Crude denominators and conjugate bounds for theta jets. -/
private lemma Parameters.norm_jet_le_of_isAdmissibleComb_core {s n n'} [Fintype n] [Fintype n'] {ea eb a b ψ ψ'}
  [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ'] {B f} (H :
  IsAdmissibleComb (finHeisOp _ · (intVacuum _)) .univ 0 0 True B f) {σ : ℂ ≃+* ℂ} {c}
  g h : let u := log (‖σ c‖ ^ 2 / P.bigOmega s)
  let M L w := B * exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)
  let F := jetSeries _ (c * P.jetScale s)
    (pairWeil (stdSpace (P.E s) n) (stdSpace _ n') a b ((1, g), 1, h) f)
  (∀ Q (L : ℕ) w {A}, 0 ≤ A → (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R → ‖σ (eval z Q)‖
    ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A) := by
  obtain ⟨⟨r, hr, ⟨⟩⟩, υ, hA⟩ := H, P.exists_algEquiv_norm_eq σ
  intro u M F
  dsimp only [M, F]
  simp_intro Q L w A hY H [↓hA, -card_prod, Finsupp.sum, ω_ϱ, mulVec_finVec, finHeisOp, smul_smul,
    ↓pairWeil_apply, AutChar.HasWeight.norm_map_eq_one, funext_iff]
  choose t _ _ Λ ht _ l₁ _ l₃ _ using
    exists_semilinear_isJetConjugate ((stdSpace (P.E s) n).hom (stdSpace _ n')) disjoint_bot_left υ
  let C := exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w) * A
  have hSize : ∑ x ∈ r.support, ‖υ (r x)‖ ≤ B := by
    simpa only [Finsupp.sum] using! hr.3 True.intro υ.toRingEquiv
  have hTotal : ∑ x ∈ r.support, ‖υ (r x)‖ * C ≤ B * C := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hSize (mul_nonneg (exp_pos _).le hY)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun x ↦ ‖υ (r x)‖ * C)
    fun x hx ↦ ?_).trans ?_)
  swap
  · simpa [C, Parameters.N₁, mul_assoc] using hTotal
  rw [norm_mul, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold C
  let Q₀ : MvPolynomial (NumberField.InfinitePlace (P.E s) × n' × n) ℂ :=
    aeval (fun i ↦ c • X i) Q
  have hBind : bind₁ (fun i ↦ (c * P.jetScale s) • X i) Q =
      aeval (fun i ↦ P.jetScale s • X i) Q₀ := by
    change bind₁ _ Q = bind₁ (fun i ↦ P.jetScale s • X i) (bind₁ (fun i ↦ c • X i) Q)
    rw [bind₁_bind₁]
    apply congrArg (fun F ↦ bind₁ F Q)
    funext i
    simp [smul_smul]
  let V := (stdSpace (P.E s) n).hom (stdSpace _ n')
  let gh : G (P.E s) (1 : n → ℤˣ) × G (P.E s) (1 : n' → ℤˣ) :=
    ((1, g), (1, h))
  let gInv : G (P.E s) (1 : n → ℤˣ) := (1, g⁻¹)
  let k := (G.onHom gh).2
  let z := (((kroneckerMap (fun x₁ x₂ ↦ x₁ * x₂) (G.mat gh.2) (G.mat gInv))ᵀ).map
    fun x ↦ x.2) *ᵥ x
  let f₀ := V.ϱ (finVec z) (V.ω (1, k) (intVacuum V))
  have hf₀ : f₀ ∈ V.finitePart := by
    apply rho_finVec_mem_finitePart
    apply omega_mem_finitePart
    exact V.finitePart.smul_mem _ (by simp)
  have hConj := l₁ f₀ hf₀
  have hFin : G.onHom gh = (1, k) := G.onHom_fin (s₁ := (1 : n → ℤˣ))
    (s' := (1 : n' → ℤˣ)) g h
  rw [hFin]
  erw [← Space.θ_apply V]
  rw [hBind]
  conv_lhs =>
    arg 2
    arg 1
    arg 2
    rw [← Space.jet_jetSeries_eq_theta _ _ _ (P.jetScale s)]
  have hJetMap (F : MvPowerSeries (NumberField.InfinitePlace (P.E s) × n' × n) ℂ) :
      υ (jet ℂ Q₀ F) = jet ℂ (MvPolynomial.map υ.toRingHom Q₀) (MvPowerSeries.map υ.toRingHom F) :=
    map_jet υ.toRingHom Q₀ F
  rw [hJetMap]
  have hSeries (f : 𝒮 V) (hf : f ∈ V.finitePart) :
      (V.jetSeries (P.jetScale s) f).map υ.toRingHom =
        (V.jetSeries t (Λ f)).rename (.map (placePerm s υ).symm id) := l₁ f hf
  rw [hSeries]
  swap
  · repeat apply_rules [rho_finVec_mem_finitePart, omega_mem_finitePart, Submodule.smul_mem,
      vacElem_mem_finitePart]
  erw [jet_rename (Equiv.prodCongr _ 1).toEmbedding ((renameEquiv ..).right_inv _)]
  rw [jet_jetSeries_eq_theta]
  let J := NumberField.InfinitePlace (P.E s) × n' × n
  have hIntegral (f : (J → ℂ) → ℂ) :
      (∫ y, f y ∂realMeasure J) = ((NNReal.pi⁻¹ ^ card J : NNReal) : ℝ) • ∫ y, f y := by
    simpa only [realMeasure, NNReal.smul_def] using integral_smul_nnreal_measure (μ := volume) f (NNReal.pi⁻¹ ^ card J)
  have hTheta v f := (Space.theta_integrated V v f).trans (hIntegral _)
  rw [hTheta]
  simp only [exp_add, exp_nat_mul]
  grw [norm_smul, norm_integral_le_of_norm_le
    (.const_mul (.of_integral_ne_zero ((HasGaussianIntegral.integral_exp_eq (t :=
    (2 * L + 2)⁻¹) (by bound)).trans_ne (by positivity))) (A * exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 + w))) (.of_forall fun y ↦ ?_)]
  · have hChar : ‖υ (stdLattice.semichar x)‖ = 1 := by
      simp [stdLattice.semichar]
    have hGauss :
        (∫ y : J → ℂ, exp (-(2 * (L : ℝ) + 2)⁻¹ * ∑ i, ‖y i‖ ^ 2)) =
          (π / (2 * L + 2 : ℝ)⁻¹) ^ card J := by
      simpa only [one_mul, Real.rpow_natCast] using
        (HasGaussianIntegral.integral_exp_eq (V := J → ℂ) (t := (2 * L + 2 : ℝ)⁻¹)
          (by positivity))
    rw [hChar, one_mul, integral_const_mul, hGauss]
    have hScale : ‖((NNReal.pi⁻¹ ^ card J : NNReal) : ℝ)‖ = π⁻¹ ^ card J := by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_pow]
      congr 1 <;> rfl
    have hCount : card J = card (P.Φ s × n' × n) := rfl
    apply le_of_eq
    rw [hScale, hCount, exp_add, exp_log (by positivity), div_inv_eq_mul, mul_pow, inv_pow]
    field_simp <;> ring
  erw [polyVector_apply]
  grw [norm_mul₃_le, l₃]
  let e : J ≃ J := (placePerm s υ).prodCongr (Equiv.refl _)
  let z : J → ℂ := fun i ↦ c * υ.symm (t * star (y (e i)))
  let R : ℝ := (∑ i : J, ‖y i‖ ^ 2) / (2 * (L : ℝ) + 2)
  have hR : (2 * (L : ℝ) + 2) * R = ∑ i : J, ‖y i‖ ^ 2 := by
    dsimp only [R]
    field_simp
  have hScaleBound : ‖υ c‖ ^ 2 * ‖t‖ ^ 2 ≤ exp u := by
    have heq : ‖υ c‖ ^ 2 * ‖t‖ ^ 2 = ‖σ c‖ ^ 2 / P.bigOmega s := by
      rw [← hA c, ht, div_eq_mul_inv]
    rw [heq]
    exact Real.le_exp_log (‖σ c‖ ^ 2 / P.bigOmega s)
  have hPoint (i : J) : ‖υ (z i)‖ ^ 2 = (‖υ c‖ ^ 2 * ‖t‖ ^ 2) * ‖y (e i)‖ ^ 2 := by
    simp [z, norm_mul, mul_pow, mul_assoc]
  have hBall : (∑ i : J, ‖υ (z i)‖ ^ 2) ≤ exp u * (2 * (L : ℝ) + 2) * R := by
    rw [mul_assoc, hR]
    simp only [hPoint]
    rw [← Finset.mul_sum, e.sum_comp (fun i ↦ ‖y i‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hScaleBound (by positivity)
  have hPoly (p : MvPolynomial J ℂ) :
      eval (holCoord (realSigns (P.E s) (homSigns (1 : n → ℤˣ) (1 : n' → ℤˣ))) y)
        (aeval (fun i ↦ t • X i)
          ((renameEquiv ℂ e.symm).symm (MvPolynomial.map υ.toRingHom (aeval (fun i ↦ c • X i) p)))) =
        υ (eval z p) := by
    exact eval_positive_fock_conjugate P υ c t e y p
  have hVac : ‖realVac y‖ = exp (-(∑ i : J, ‖y i‖ ^ 2) / 2) := by
    simp [realVac, star_dot_self_eq_sum, sq]
  dsimp only [Q₀]
  erw [hPoly Q]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (H z R hBall) (norm_nonneg _)) (exp_pos _).le).trans_eq ?_
  rw [hVac]
  simp only [mul_assoc, ← exp_add]
  congr 2
  dsimp only [R]
  field_simp
  ring


private lemma sqrt_weighted_schur_product_le {ι : Type*} [Fintype ι] (N : ℕ)
    (w : ι → ℕ → ℕ) (x : ι → ℕ → NNReal) {l u r : ℝ} (hl : 0 < l)
    (h : (∑ a, ∑ i ∈ range N, (x a i : ℝ)) ≤ exp u * (2 * l + 2) * r) :
    sqrt (∏ a, ∏ i ∈ range N, (x a i : ℝ) ^ w a i) ≤
      exp ((∑ a, ∑ i ∈ range N, ((w a i : ℝ) / l + log (w a i).factorial +
        w a i * u)) / 2 + l * r) := by
  classical
  let v := u + l⁻¹
  let E (a : ι) (i : ℕ) : ℝ := log (w a i).factorial + w a i * v + (x a i : ℝ) / exp v
  have hP : (∏ a, ∏ i ∈ range N, (x a i : ℝ) ^ w a i) ≤ exp (∑ a, ∑ i ∈ range N, E a i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun a _ ↦ Finset.prod_nonneg (fun i _ ↦ by positivity)) fun a _ ↦ ?_
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by positivity)
      (fun i _ ↦ pow_le_exp_log_factorial_add (w a i) (x a i) v)
  have hR : 0 ≤ (exp u * (2 * l + 2)) * r :=
    (by positivity : 0 ≤ ∑ a, ∑ i ∈ range N, (x a i : ℝ)).trans h
  have hr : 0 ≤ r := (mul_nonneg_iff_of_pos_left (by positivity : 0 < exp u * (2 * l + 2))).mp hR
  have hDiv : (∑ a, ∑ i ∈ range N, (x a i : ℝ) / exp v) ≤ 2 * l * r := by
    simp_rw [← Finset.sum_div]
    apply (div_le_iff₀ (exp_pos v)).2
    refine h.trans ?_
    calc
      exp u * (2 * l + 2) * r = (2 * l * r) * (exp u * (1 + l⁻¹)) := by
        field_simp
      _ ≤ (2 * l * r) * exp v := by
        dsimp only [v]
        rw [exp_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp l⁻¹) (exp_pos u).le)
          (by positivity)
  have hExpand a i :
      E a i = ((w a i : ℝ) / l + log (w a i).factorial + w a i * u) + (x a i : ℝ) / exp v := by
    simp only [E, v, div_eq_mul_inv]
    ring
  have hE : (∑ a, ∑ i ∈ range N, E a i) ≤
      (∑ a, ∑ i ∈ range N, ((w a i : ℝ) / l + log (w a i).factorial + w a i * u)) + 2 * l * r := by
    simp only [hExpand, Finset.sum_add_distrib]
    exact add_le_add_right hDiv _
  calc
    _ ≤ sqrt (exp (∑ a, ∑ i ∈ range N, E a i)) := sqrt_le_sqrt hP
    _ = exp ((∑ a, ∑ i ∈ range N, E a i) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, mul_one_div]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hE])

set_option maxHeartbeats 8000000 in
lemma Parameters.norm_jet_le_of_isAdmissibleComb {s n n'} [Fintype n] [Fintype n'] {ea eb a b ψ ψ'}
  [AutChar.HasWeight a ea ψ] [hb : AutChar.HasWeight b eb ψ'] {B f} (H :
  IsAdmissibleComb (finHeisOp _ · (intVacuum _)) .univ 0 0 True B f) {σ : ℂ ≃+* ℂ} {c}
  g h : let u := log (‖σ c‖ ^ 2 / P.bigOmega s)
  let M L w := B * exp (P.c * (P.N₁ s * card (n' × n) + 1) ^ 2 +
    card (P.Φ s × n' × n) * log (2 * L + 2) + w)
  let F := jetSeries _ (c * P.jetScale s)
    (pairWeil (stdSpace (P.E s) n) (stdSpace _ n') a b ((1, g), 1, h) f)
  (∀ Q (L : ℕ) w {A}, 0 ≤ A → (∀ z R, ∑ i, ‖σ (z i)‖ ^ 2 ≤ exp u * (2 * L + 2) * R → ‖σ (eval z Q)‖
    ≤ A * exp (w + L * R)) → ‖σ (jet ℂ Q F)‖ ≤ M L w * A) ∧ ∀ (L : ℕ+) {κ e}, IsLiftWeight n n' κ eb
    e → ∀ ξ, √(weylNormSq (σ ∘ (schurJet κ F *ᵥ ξ))) ≤ M L ((∑ τ, ∑ i ∈ Finset.range (card n),
    (diagramWeight (rankAt n') κ (τ, i) / L + log (diagramWeight (rankAt n') κ (τ, i)).factorial +
    diagramWeight (rankAt n') κ (τ, i) * u)) / 2) * √(weylNormSq (σ ∘ ξ)) := by
  intro u M F
  have hExpansion := P.norm_jet_le_of_isAdmissibleComb_core (a := a) (b := b) H (σ := σ) (c := c) g h
  refine ⟨hExpansion, fun L κ _ U ξ ↦ sqrt_weylNormSq_le_of_dual _ fun y k ↦ ?_⟩
  choose ρ i j using by simpa using weylNormSq_schur_le U.1
  rw [dotProduct_schurJet_mulVec]
  let W : ℝ := (∑ τ, ∑ i ∈ Finset.range (card n),
    ((diagramWeight (rankAt n') κ (τ, i) : ℝ) / (L : ℝ) +
      log (diagramWeight (rankAt n') κ (τ, i)).factorial +
      diagramWeight (rankAt n') κ (τ, i) * u)) / 2
  refine hExpansion (schurCoeffPoly y ξ) (L : ℕ) W (sqrt_nonneg _) ?_
  intro z R m
  dsimp only [W]
  rw [eval_schurCoeffPoly U]
  refine (k _).trans ?_
  let X : NumberField.InfinitePlace (P.E s) → Matrix n' n ℂ :=
    fun τ ↦ Matrix.of (z ⟨τ, ·, ·⟩)
  let Z : NumberField.InfinitePlace (P.E s) → Matrix n' n ℂ :=
    fun τ ↦ (X τ).map σ.toRingHom
  have hSchurMap : (schur κ X).map σ.toRingHom = schur κ Z :=
    (schur_map U.1 X σ.toRingHom).symm
  have hMap : σ ∘ (schur κ X *ᵥ ξ) = schur κ Z *ᵥ (σ ∘ ξ) := by
    funext v
    exact (σ.toRingHom.map_mulVec (schur κ X) ξ v).trans
      (congrArg (fun A ↦ (A *ᵥ (σ ∘ ξ)) v) hSchurMap)
  change √(weylNormSq (σ ∘ (schur κ X *ᵥ ξ))) ≤ _
  rw [hMap]
  refine (Real.sqrt_le_sqrt (j Z (σ ∘ ξ))).trans ?_
  have hData : (∑ τ, ∑ i ∈ Finset.range (card n), (ρ Z τ i : ℝ)) ≤
      exp u * (2 * (L : ℝ) + 2) * R := by
    calc
      _ ≤ ∑ τ, ∑ a, ∑ b, ‖Z τ a b‖ ^ 2 := Finset.sum_le_sum (fun τ _ ↦ i Z τ)
      _ = ∑ q, ‖σ (z q)‖ ^ 2 := by
        have hEntry (τ : NumberField.InfinitePlace (P.E s)) (a : n') (b : n) :
            Z τ a b = σ (z (τ, a, b)) := rfl
        simp only [hEntry, Fintype.sum_prod_type]
      _ ≤ _ := m
  have hProduct := sqrt_weighted_schur_product_le (card n)
    (fun τ i ↦ diagramWeight (rankAt n') κ (τ, i)) (ρ Z)
    (show 0 < (L : ℝ) by positivity) hData
  rw [Real.sqrt_mul (by positivity), mul_comm (Real.sqrt _)]
  exact mul_le_mul_of_nonneg_left hProduct (Real.sqrt_nonneg _)

attribute [local grind] HasGap hcParameter diagramWeight_apply

lemma boxes_le_of_isHCParam {e : N → ℤ} {l : N → L → ℤ} {κ} [Nonempty L] (h :
  IsHCParam κ e l) {β : ℕ} (hβ : ∀ w i, |l w i| ≤ β) : boxes κ (card L) ≤ card N * card L * β ∧ ∀ w,
  (e w).natAbs ≤ β := by grw [← FitsRanks.refl.sum_diagramWeight_eq_boxes,
  sum_le_card_nsmul _ _ β] <;> simp <;> intro w <;> grind [h.exists_decrPosition_eq w
  (Nat.sub_one_lt (by simp)), h.exists_decrPosition_eq w, card_pos_iff, Ioo_eq_empty]

lemma exists_isHCParam_of_le {Φ n : Type} [Fintype Φ] [Fintype n] {s : n → ℤˣ} (κ : Φ → ℕ → ℕ) {e :
  Φ → ℤ} {c : ℝ} {l : Φ → n → ℤ} (hc : ∀ w, (toHCParam s (l w)).HasGap c) (hg : ∀ w i, e w ≤
  l w i / 2 + card n /
  2) : ∃ f, IsHCParam f (fun w ↦ e w + f w (card n)) l ∧ ∀ᵉ (w) (k > card n), f w k = κ w k := by
  choose! f _ p _ using fun w ↦ (induction_on_min_value (l w) · (by aesop) fun a S _ _ ih g f
    _ ↦ (ih (l w a / 2 + 1) (Function.update f (#S + 1) (l w a / 2 - g).toNat) (by grind)).imp
    (by simp; grind [Ioc_self, sum_Ioc_succ_top]) : ∀ S g f, (∀ i ∈ S, g ≤ l .. / 2) → ∃ κ,
    (∀ k > #S, κ k = f k) ∧ ∀ i ∈ S, ∃ p < #S, l .. / 2 + p + 1 = g +
    ↑(#S + (Ioc p #S).sum κ)) univ (e w - card n / 2) (κ w) (by grind)
  use f, fun w ↦ ⟨?_, (⟨p w ·, ?_⟩)⟩ <;> grind [Ioo_insert_right]

/-- If every l_w satisfies `HasGap` (in particular has distinct entries ≡ n − 1 mod 2), then l
is twice the Harish-Chandra parameter of some weight (κ,e). -/
lemma exists_isHCParam_of_hasGap {s : L → ℤˣ} {c : ℝ} {l : N → L → ℤ} (hc : ∀ w,
  (toHCParam s (l w)).HasGap c) :
  ∃ κ e, IsHCParam κ e l := by grind [exists_isHCParam_of_le 0 hc fun _ ↦ Finite.ciInf_le _]

/-- For characters a, b of weights e, e′ and rational γ ∈ U(I_L), γ′ ∈ U(I_N), left translating
the finite arguments of the theta kernel by γ, γ′ multiplies it by ∏_τ Φ_τ(det
γ′)^{−e_τ}Φ_τ(det γ)^{e′_τ} and substitutes (γ′⁻¹, γ) into the polynomial Q. -/
lemma modKernel_embFin_mul [WeilData E]
    {a b e e' ψ ψ'} (ha : a.HasWeight e ψ) (hb : b.HasWeight e' ψ') 𝔪 Ψ Q γ
  γ' g h : modKernelI (stdSpace ..) a b 𝔪 Ψ Q (1, (stdSpace E L).embFin γ * g)
  ((stdSpace E N).embFin γ' * h) = (∏ τ, Φ τ γ'.1.1.det ^ (-e τ) * Φ τ γ.1.1.det ^ e' τ) *
  modKernelI (stdSpace ..) a b 𝔪 Ψ (twoSidedSubst (γ'⁻¹.1.1.map <| Φ ·) (γ.1.1.map <| Φ ·) Q) (1, g)
  h := by erw [modKernelI, modKernel, pairTheta, ← (pairThetaKer ..).4 ⟨γ⁻¹, rfl⟩ ⟨γ'⁻¹, rfl⟩,
  pairWeil_integrated_all, realPairWeil_polyVector, mul_one] <;> simp [↓stdSpace_ratEmbed_apply,
  embFin, modKernel, modDatum, pairTheta, ← map_det, ← mapMatrix_apply]

lemma sum_mem_integralAbove γ g {p γ' g'} (h : (stdSpace E L).embFin γ * g ∈ integralAbove L p)
  (h' : stdEmbFin γ' * g' ∈ integralAbove N p) : stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne
  (g, g') ∈ integralAbove _ p := have := stdSpace_embFin (U.blockSumOne (γ, γ'))
  by simp_all [mem_localLevel, Gf.atPlace, mem_intGL, Matrix.map_zero, Matrix.mul_apply, U.sum, ← map_inv]

variable {E : Type} {r n} [Field E] [CMType E] [Fintype r]
  [Fintype n] {O : AuxPair E r n} (h : Gf E n) {Y : ∀ i,
  Matrix n r (ResField (O.placeAt (.inl i)))} (hY : ∀ i, (Y i).mulVec.Injective) (e : r ↪ n)
  (L N : Type) [Fintype L] [Fintype N] {E' r' n'} {m : Type} [Field E'] [CMType E'] [Fintype r']
  [Fintype n'] [Fintype m] [WeilData E'] (O' : AuxPair E' r' n') (b)

/-- For each d some c ≠ 0 serves all kernels θ of definite pairs with Q homogeneous of degree d, qg²
∈ 𝔪, Ψ integral off q: c·θ is p-integral for p ∤ q, Q and points integral at p; for q = 1, ranks ≤
40k, d ≤ g, |σ(c·θ)| ≤ exp(x₁)MB if M bounds all conjugates of Ψ and B bounds σQ on entries ≤ g⁴.

Crude denominators and conjugate bounds for theta jets. -/
lemma exists_modKernel_integral_bound {P} (D : Data P) d : ∃ c ≠ 0, ∀ {a b ea eb ψ ψ'} 𝔪 q Ψ,
  a.HasWeight ea ψ → b.HasWeight eb ψ' → ↑(q * D.gProd ^ 2) ∈ 𝔪.ideal →
  (∀ x, Ψ x ∈ integralAway q) → ∀ Q g h, (∀ c ≠ (0 : ℂ), Q.aeval (c • X ·) = c ^ d • Q) →
  let v := c * modKernelI (stdSpace D.E L) a b 𝔪 Ψ Q (1, g) h; (∀ p [Fact p.Prime] [PadicPlace p],
  p.Coprime q → g ∈ integralAbove L p → h ∈ integralAbove N p → Q ∈ (MvPolynomial.map
  embValRing.subtype).range → ‖ιₚ v‖ ≤ 1) ∧ (card L ≤ 40 * D.k → card N ≤ 40 * D.k → d ≤ D.gProd →
  q = 1 → ∀ (σ : ℂ ≃+* ℂ) (M : ℕ) B, (∀ (σ : ℂ ≃+* ℂ) x, ‖σ (Ψ x)‖ ≤ M) → (∀ z, (∀ i, ‖σ (z i)‖ ≤
  D.gProd ^ 4) → ‖σ (Q.eval z)‖ ≤ B) → ‖σ v‖ ≤ exp D.x₁ * M * B) := by
  repeat constructor
  swap; introv ha hb hk hΨ hQ v; rw [← (?_ : _ = v)]
  use fun p _ _ hp hg hh ⟨_, k⟩ ↦ norm_jet_jetSeries_le_one ?_
    (pairWeil_mem_standardData ha hb (smul_vacuumDatum_mem_standardData hk hΨ hp) hg hh) k
  rintro l n hd rfl σ M B hM hB; have := (norm_nonneg _).trans (hB 0 (by simp))
  grw [map_smul, map_smul, map_smul, smul_eq_mul, map_mul, norm_mul,
    (P.norm_jet_le_of_isAdmissibleComb (isAdmissibleComb_vacuumDatum M
    hM) g h).1 Q d 0 this fun z R e ↦ by simpa [exp_nat_mul, field, mul_comm B, ↓hQ] using (
    comp_aeval_apply (σ.symm (exp R)⁻¹ • X ·) (aeval z) Q ▸ hB _ fun i ↦ le_of_sq_le_sq (by
      simp [field]; grw [(single_le_sum (by simp) (mem_univ i)).trans e, mul_comm]; gcongr
      nlinarith [add_one_le_exp R]; grw [hd]
      simpa [exp_log_eq_abs, bigOmega_pos.ne', ne] using (D.le_of_hasLogBound (e := by
    clear_aux_decl
    clear * - D
    obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hB : 0 ≤ D.logB := by linarith
    have hLog : Real.log D.logB ≤ D.logB := Real.log_le_self hB
    have hLX : 0 ≤ Real.log D.logX₁ := Real.log_nonneg (by linarith only [hc, h₁, h₂, h₃])
    norm_num
    try simp only [max_def]
    try split_ifs
    all_goals linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hB, hLog, hLX]))) (by simp) :)]
  simp [mul_right_comm _ (M : ℝ), ← mul_assoc]
  grw [@card_eq_nat_card 𝔪.ResRing, 𝔪.card_resRing_le hk one_le, ← le_exp_of_log_le]
  simp [ne, log_mul]; norm_cast; grw [le_abs_self P.c, hd, l, n]; use (D.le_of_hasLogBound (e := by
    clear_aux_decl
    clear * - D
    obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
    have hB : 0 ≤ D.logB := by linarith
    have hLog : Real.log D.logB ≤ D.logB := Real.log_le_self hB
    have hLX : 0 ≤ Real.log D.logX₁ := Real.log_nonneg (by linarith only [hc, h₁, h₂, h₃])
    norm_num
    try simp only [max_def]
    try split_ifs
    all_goals linarith only [hc, hN, hd, h₁, h₂, h₃, h₄, h₅, hB, hLog, hLX]))
  swap; simp [↓hQ, ne, ← pairWeil_integrated_fin, ← mul_assoc]; rfl
  all_goals simp [ne]

attribute [-simp] Sum.elim_inl Sum.elim_inr

include hY in
lemma exists_reduceAt_mul_incl_eq : ∃ k, ↑k ∈ Gf.supportedOn n O.places ∧
  (∀ i, (Kf.reduceAt _ k).1 * inclMatrix _ O.incl = Y i) ∧ ∀ i,
  (Kf.reduceAt (O.placeAt (.inr i)) k).1ᵀ * inclMatrix _ e = inclMatrix _ O.incl := by
  choose A a using (exists_GL_mul_inclMatrix O.incl <| hY ·)
  choose B b using (exists_GL_mul_inclMatrix e <| inclMatrix_mulVecLin_injective O.incl <|
    ResField <| O.twistPlace ·)
  peel exists_reduceFamily_eq (Sum.rec A (transposeGL <| B ·))
  simp_all [_root_.funext_iff, Kf.reduceFamily]; tauto

/-- The point form: v ↦ `deltaForm` of v at hk, for a chosen k in K₀ with columns `O.incl` equal to
Y at M and rows e equal to the rows `O.incl` of 1 at Q. -/
noncomputable def pointForm : (WeylIndex n O.κ → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm _ _ _ (h * (exists_reduceAt_mul_incl_eq hY e).choose)

lemma inner_pointForm φ v : inner ℂ (pointForm h hY e v) φ =
  gramForm v (φ (h * (exists_reduceAt_mul_incl_eq hY e).choose)) := by
  simp_rw [inner, LevelPlaces.LevelForm.innerAt_eq_stdClassSum]
  apply classSum_deltaForm (φ · |> gramForm.flip |>.toAddMonoidHom)
  simp [↓levelSpace_smoothFormRep_apply φ.2, gramForm_conjWeylRep, ← mul_assoc, Complex.conj_mul',
    -MonoidHom.coe_comp, weightRep_apply, (LevelPlaces.isOfFinOrder_level_char _).norm_eq_one]

set_option backward.isDefEq.respectTransparency false in
lemma theta_pointForm [WeilData E]
    v g : O.θ (pointForm h hY e v) g = conj (modKernel O.W (stdSpace ..) O.a O.b
  (O.levelModulus 2) (fun T ↦ if ∀ i, T.map (levelResidueAt _) = Y i then ∏ i,
  O.ψ _ ((T.map (levelResidueAt (.inr i))).submatrix e _root_.id).det else 0)
  (O.harmonicPoly (star v)) g h) := (classSum_deltaForm (O.conjKernel g · |>.toAddMonoidHom)
  (O.conjKernel_equivariant · · ..)).trans ((congrArg star (modKernel_mul_Kf_right ..)).trans (by
  have ⟨s, t⟩ := (exists_reduceAt_mul_incl_eq hY e).choose_spec.2
  set A := Exists.choose _; simp [← map_inv]
  simp [AuxPair.resDetDatum, s, ← inclMatrix_transpose_mul, ← t,
    inv_mul_eq_iff_eq_mul_of_invertible]))

/-- The vector whose i-th coordinate is the conjugate theta kernel of (W, I_m) at (g, h), with
datum Ψ modulo 𝔪 and basis polynomial i of weight κ in the negative letters. -/
noncomputable def kernelVector 𝔪 Ψ κ g h (i : WeylIndex m κ) := star
    (modKernelI O'.W O'.a b 𝔪 Ψ (fockLetters O'.signs O'.ord (-1) (nablaBasis ℂ _ κ i)) g h)

/-- The subgroup of K₀ of points whose reduction mod M²Q has the columns of 1 off e and whose
reduction A mod M² satisfies wA = w. -/
noncomputable abbrev rowFixingLevel {E r m} [Field E] [CMType E] [Fintype r] [Fintype m] {c} (S :
  LevelPlaces E) (w : Matrix c m _) (e : r ↪ m) :=
  (S.levelModulus 2).levelOfSubgroup (rowStabilizer reduceToR₀ w e)

/-- The class sum, at level `rowFixingLevel`, over h of the theta kernel of (W, I_m) at (g, h) with
datum `columnDatum` and the polynomial of y(h) in the positive letters. -/
noncomputable def cosetKernelSum {c} (w : Matrix c m O'.chosenModulusSq.ResRing) e (y : _ →
  WeylIndex m O'.colsPlus → ℂ) g := stdClassSum (rowFixingLevel _ w
  e) fun h ↦ modKernelI O'.W O'.a b _ (columnDatum (Modulus.charOfTamePart _ O'.ψ) reduceToR₀ w e)
  (letterPoly O'.signs O'.ord 1 _ (y h)) g h
