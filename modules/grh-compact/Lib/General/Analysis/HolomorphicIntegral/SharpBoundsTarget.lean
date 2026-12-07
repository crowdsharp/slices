import Lib.General.Analysis.OstrowskiTaussky

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

/-! General lemmas of real and complex analysis (textbook or folklore).

This file: Holomorphic implies analytic in several variables; analyticity of parameter integrals.
Cauchy estimate, holomorphy of parametric integrals, Mellin integrals on a strip. -/

open MeasureTheory Metric ContinuousMap Module Real Finset AbstractMeasure Complex Set
variable {E F K} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {p : E}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K] {f : E → K → ℂ}
  {_ : MeasurableSpace K} [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]

lemma strongIntegral_eval (f : C(K, ℂ)) : strongIntegral μ (evalCLM ℂ) f = ∫ k, f k ∂μ :=
  strongIntegral_apply _ _ (·.memLp μ ℂ |>.integrable le_rfl) f

/-- f : E → K → ℂ agrees near a with a map from E to the Banach space C(K, ℂ) that is analytic
at a. -/
def IsAnalyticFamily (f : E → K → ℂ) a := ∃ g : _ → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x in nhds a,
  g x = f x

omit [FiniteDimensional ℂ E] in
lemma IsAnalyticFamily.analyticAt_integral : IsAnalyticFamily f p → AnalyticAt ℂ (∫ k,
  f · k ∂μ) p := fun ⟨_, a, b⟩ ↦ (((strongIntegral μ (evalCLM ℂ)).analyticAt _).comp a).congr
  (b.mono (by grind [strongIntegral_eval]))

variable [R1Space K]

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Let K be compact and R1, E finite-dimensional. If, for all x near p and all k, f is jointly
continuous at (x, k) and f(·, k) is complex differentiable at x, then f is analytic at p as a map to
C(K, ℂ). -/
lemma isAnalyticFamily_of_differentiable (hf : ∀ᶠ x in nhds p, ∀ k, ContinuousAt f.uncurry (x, k) ∧
    DifferentiableAt ℂ (f · k) x) : IsAnalyticFamily f p := by
  induction' hrank : finrank ℂ E with n i generalizing E K
  · have hz : ∀ x : E, x = 0 := finrank_zero_iff_forall_zero.mp hrank
    have hc (k : K) : ContinuousAt (f p) k :=
      (hf.self_of_nhds k).1.comp' (continuousAt_const.prodMk continuousAt_id)
    let c : C(K, ℂ) := ⟨f p, .of_at hc⟩
    refine ⟨fun _ ↦ c, analyticAt_const (v := c), .of_forall fun x ↦ ?_⟩
    change f p = f x
    rw [hz p, hz x]
  have e : E ≃L[ℂ] ℂ × ULift (Fin n → ℂ) := .ofFinrankEq (by simpa [add_comm])
  choose r o s using (nhds_basis_closedBall.1 _).1 (e.symm_map_nhds_eq _ ▸ hf)
  let u (w : ℂ) : C(K × sphere (e p).1 r, ℂ) :=
    ⟨fun q ↦ q.2.1, continuous_subtype_val.comp continuous_snd⟩ - w • 1
  have u_apply (w : ℂ) (q : K × sphere (e p).1 r) : u w q = q.2.1 - w := by
    simp [u, smul_eq_mul]
  have U {w} (hw : dist w (e p).1 < r) : IsUnit (u w) := by
    apply (u w).isUnit_iff_forall_isUnit.2
    intro q
    apply isUnit_iff_ne_zero.mpr
    rw [u_apply]
    intro h
    have hEq : q.2.1 = w := sub_eq_zero.mp h
    rw [← hEq] at hw
    exact hw.ne q.2.2
  let c₀ : ℂ := 2 * π * .I
  let A (x : ULift (Fin n → ℂ)) (q : K × sphere (e p).1 r) : ℂ :=
    u (e p).1 q * .I * f (e.symm (q.2, x)) q.1 / c₀
  have hA : ∀ᶠ x in nhds (e p).2, ∀ q,
      ContinuousAt A.uncurry (x, q) ∧ DifferentiableAt ℂ (A · q) x := by
    filter_upwards [ball_mem_nhds (e p).2 o] with x hx
    intro q
    have hx' : dist x (e p).2 < r := hx
    have hq : dist q.2.1 (e p).1 = r := q.2.2
    have hz : (q.2.1, x) ∈ closedBall (e p) r := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le hq.le hx'.le
    obtain ⟨hc, hd⟩ := @s (q.2.1, x) hz q.1
    constructor
    · let j (z : ULift (Fin n → ℂ) × (K × sphere (e p).1 r)) :=
        (e.symm (z.2.2.1, z.1), z.2.1)
      have hj : Continuous j :=
        (e.symm.continuous.comp ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)).prodMk continuous_fst)).prodMk
            (continuous_fst.comp continuous_snd)
      have hf' : ContinuousAt (f.uncurry ∘ j) (x, q) :=
        ContinuousAt.comp' (f := j) (x := (x, q)) hc hj.continuousAt
      have hu' := ((u (e p).1).continuous.continuousAt (x := q)).comp'
        (continuous_snd.continuousAt (x := (x, q)))
      exact ((hu'.mul_const Complex.I).mul hf').div_const c₀
    · have hj : DifferentiableAt ℂ (fun y : ULift (Fin n → ℂ) ↦ e.symm (q.2.1, y)) x :=
        (e.symm.analyticAt _).differentiableAt.comp x
          ((differentiableAt_const q.2.1).prodMk differentiableAt_id)
      have hf' : DifferentiableAt ℂ (fun y : ULift (Fin n → ℂ) ↦
          f (e.symm (q.2.1, y)) q.1) x :=
        DifferentiableAt.fun_comp' (g := fun z : E ↦ f z q.1) x hd hj
      simpa only [A, div_eq_mul_inv] using
        (hf'.const_mul (u (e p).1 q * Complex.I)).mul_const c₀⁻¹
  have hdim : finrank ℂ (type_of% (e p).2) = n := by simp
  obtain ⟨H, a, g⟩ := i (f := A) hA hdim
  let μc : Measure (sphere (e p).1 r) :=
    (volume.restrict (.Icc 0 (2 * π))).map (⟨_, circleMap_mem_sphere _ o.le ·⟩)
  let J : C(K × sphere (e p).1 r, ℂ) →L[ℂ] C(K, ℂ) :=
    contractSndCLM (strongIntegral μc (evalCLM ℂ))
  have hu : AnalyticAt ℂ u (e p).1 := by dsimp [u]; fun_prop
  have hInv : AnalyticAt ℂ (Ring.inverse ∘ u) (e p).1 :=
    (analyticOnNhd_inverse _ (U (by simpa))).comp hu
  have hProduct := ((hInv.comp analyticAt_fst).mul (a.comp analyticAt_snd)).comp (e.analyticAt _)
  refine ⟨_, (J.analyticAt _).comp hProduct,
    .mono (e.continuousAt (prod_mem_nhds (ball_mem_nhds _ o) (g.and (ball_mem_nhds _ o))))
      fun y ⟨w, g, x⟩ ↦ ?_⟩
  ext; simp only [J, μc]; erw [strongIntegral_eval, integral_map] <;> try fun_prop
  simpa [circleIntegral_def_Icc, g, A, c₀, u_apply, integral_div, mul_left_comm, field, mul_div,
    eq_inv_of_mul_eq_one_left congr($(Ring.inverse_mul_cancel _ (U w)) _)] using
    DifferentiableOn.circleIntegral_sub_inv_smul (fun z h ↦ (@s (z, _) (max_le h x.le)
    _).2.comp_differentiableWithinAt z (by fun_prop)) w

/-- If ι: K → F is continuous, K compact and R1, and Θ is analytic at (p, ι k) for every k,
then x ↦ Θ(x, ι ·) is analytic at p as a map to C(K, ℂ). -/
lemma IsAnalyticFamily.of_analyticAt {ι : K → F} (c : Continuous ι) Θ (h : ∀ k,
  AnalyticAt ℂ Θ (p, ι k)) : IsAnalyticFamily (Θ ⟨·, ι ·⟩) p :=
  isAnalyticFamily_of_differentiable ((isCompact_univ.eventually_forall_mem (·, ι ·) _
  fun k _ ↦ (h k).eventually_analyticAt).mono (by simp; refine fun _ _ _ ↦ ⟨?_, ?_⟩ <;> fun_prop))

/-- A map between finite-dimensional complex normed spaces that is complex differentiable at
every point near p is analytic at p. -/
lemma analyticAt_of_eventually_differentiable [FiniteDimensional ℂ F] {f : E → F} (h : ∀ᶠ z in nhds
  p, DifferentiableAt ℂ f z) : AnalyticAt ℂ f p := let e := (finBasis ℂ F).equivFunL; by simpa using
    ((e.symm.analyticAt _).fun_comp (.pi fun i ↦
    (isAnalyticFamily_of_differentiable (f := fun y _ ↦ e (f y) i) (h.mono fun _ h _ ↦
    fun _ ↦ by use ?_ <;> fun_prop h.continuousAt)).analyticAt_integral (.dirac ())))

/-- A complex polynomial P in finitely many variables is differentiable at every x, with
derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives. -/
@[fun_prop] lemma hasFDerivAt_mvPolynomial_eval {ι} [Fintype ι] (P : MvPolynomial ι ℂ) x :
  HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i, (P.pderiv i).eval x • .proj i) x := by
  classical
  apply P.induction_on
  · intro c
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero] using (hasFDerivAt_const c x : HasFDerivAt (𝕜 := ℂ) (fun _ ↦ c) 0 x)
  · intro p q hp hq
    simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  · intro p j hp
    let proj : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have hj : HasFDerivAt (fun v : ι → ℂ ↦ v j) proj x :=
      proj.hasFDerivAt
    convert hp.mul hj using 1
    · funext v
      simp
    · apply ContinuousLinearMap.ext
      intro v
      simp [proj, Pi.single_apply, apply_ite, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum, smul_eq_mul, mul_left_comm, mul_comm, mul_assoc, ite_mul, mul_ite, add_comm]

variable {E F : _} {X} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace
  ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- A map P between complex normed spaces that is complex differentiable at 0 and satisfies
P(2w) = 2P(w) for all w equals its derivative at 0, so is ℂ-linear. -/
lemma eq_fderiv_of_double (P : E → F) (hP : DifferentiableAt ℂ P 0) (h : ∀ w, P (w + w) = P w +
    P w) w : P w = fderiv ℂ P 0 w := tendsto_const_nhds_iff.1 ((hP.hasFDerivAt.lim w (c := (2 ^ ·))
    (l := .atTop) (by simp [tendsto_pow_atTop_atTop_of_one_lt])).congr (Nat.rec
    (by simpa using h 0) (by norm_num [← h, pow_add, mul_smul, smul_sub, two_smul, ← add_smul])))

/-- Schwarz lemma in Lipschitz form: if f is complex differentiable and of norm at most B on the
open ball of radius r about c, then ‖f(z) − f(c)‖ ≤ (2B/r)·‖z − c‖ for z in that ball. -/
lemma norm_sub_le_of_holomorphic_bdd {f : E → F} {c r B} (h : ∀ w ∈ ball c r, DifferentiableAt ℂ f
  w ∧ ‖f w‖ ≤ B) z (hz : z ∈ ball c r) : ‖f z - f c‖ ≤ (B + B) / r * ‖z - c‖ := by
  simpa [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball (h · · |>.1.differentiableWithinAt)
    (by simp_all [MapsTo, dist_eq_norm, norm_sub_le_of_le, pos_of_mem_ball hz]) hz

/-- Complex differentiation under the integral sign: if each f(w, ·) is a.e. strongly measurable
and, for w near z and all x, f(·, x) is differentiable at w with ‖f(w, x)‖ ≤ g(x), g
integrable, then ∫ f(w, x) dμ is differentiable at z. -/
lemma eventually_differentiableAt_integral {f : E → X → F} {z g} [FiniteDimensional ℂ E] (i :
  Integrable g μ) (m : ∀ w, AEStronglyMeasurable (f w) μ) (h : ∀ᶠ w in nhds z, ∀ x,
  DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) : ∀ᶠ w in nhds z, DifferentiableAt ℂ (∫ x,
  f · x ∂μ) w := h.eventually_nhds.mono fun z k ↦ have ⟨_, o, h⟩ := eventually_nhds_iff_ball.1 k
  have d := .of_forall (k.self_of_nhds · |>.1.hasFDerivAt)
  ⟨_, (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds z o) (by tauto) (by simp_all
    [i.mono']) ((((finBasis ℂ E).equivFunL.arrowCongr 1).trans (.piRing _)).isHomeomorph.isEmbedding
  |>.aestronglyMeasurable_comp_iff.1 (.of_eval fun _ ↦ memLp_zero_iff_aestronglyMeasurable.2
  (aestronglyMeasurable_of_tendsto_ae _ (by
  fun_prop) (d.mono fun _ d ↦ (d.hasLineDerivAt _).tendsto_slope_zero)) : MemLp _ 0
    _).aestronglyMeasurable
  )
  (.of_forall fun x ↦ norm_sub_le_of_holomorphic_bdd (h · · x)) (by fun_prop) d).2⟩

/-- Let N > 0 be measurable, T·N^t integrable and the integral of |T|·N^s finite. Then ∫ T·N^z dμ
converges absolutely and is continuous for real z in [s, t], and is real-analytic on (s, t). -/
lemma mellin_analytic_on_strip {T : X → ℂ} {N} {s t : ℝ} (p : ∀ a, 0 < N a) (n : Measurable N) :
    let F z a := T a * (N a ^ z : ℝ); HasFiniteIntegral (F s) μ → Integrable (F t) μ →
    (∀ z ∈ Set.Icc s t, Integrable (F z) μ) ∧ ContinuousOn (∫ a, F · a ∂μ) (Set.Icc s t) ∧
    AnalyticOnNhd ℝ (∫ a, F · a ∂μ) (Set.Ioo s t) := by
  push_cast [Real.rpow_def_of_pos, p]; intro h k
  have m := by simpa [← Complex.exp_add, mul_assoc, mul_sub] using fun z ↦
    k.1.fun_mul (n.log.complex_ofReal.mul_const (z - t)).cexp.aestronglyMeasurable
  have I := (k.prodMk ⟨m s, h⟩).norm
  exact (fun b ↦ have J z h := .of_forall (b z h · |>.2)
    ⟨(I.mono' (m _) <| J · ·), continuousOn_of_dominated (by tauto) J I (.of_forall (by fun_prop)),
    fun z h ↦ (analyticAt_of_eventually_differentiable (eventually_differentiableAt_integral I m
      (.mono (continuous_re.tendsto _ (by simpa)) b))).restrictScalars.comp (ofRealCLM.analyticAt
      z)⟩) fun _ _ a ↦ ⟨by fun_prop, by simp_all [← Real.rpow_def_of_pos]; bound [le_total 1 (N a)]⟩
