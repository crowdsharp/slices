import Lib.GaloisRep.BaseChange.TwistedTraceSum

set_option maxHeartbeats 4000000

/-! Part of: Cyclic base change of prime degree for definite unitary groups (weak lift, local
matching) (known result; see Lib.GaloisRep.BaseChange.BaseChangeEigenchar).

This file: Matching of spherical Hecke functions at places splitting completely in the extension.
Twisted character of base-changed weight equals character at the norm. -/

open Set Matrix RingHom Polynomial Gf Module
private lemma trace_mul_ofFn_eq_cyclic_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (A : Matrix ι ι ℂ) (M : ℕ → Matrix ι ι ℂ) :
    (A * (List.ofFn (fun j : Fin k ↦ M j)).prod).trace =
      ∑ x : Fin (k + 1) → ι,
        A (x (Fin.last k)) (x 0) * ∏ j : Fin k, M j (x j.castSucc) (x j.succ) := by
  induction k generalizing A M with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 ↦ ι)).sum_comp]
    simp [Matrix.trace, Fintype.sum_prod_type, Finset.prod_of_isEmpty]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    calc
      _ = ∑ x : Fin (k + 1) → ι,
          (A * M 0) (x (Fin.last k)) (x 0) *
            ∏ j : Fin k, M ((j : ℕ) + 1) (x j.castSucc) (x j.succ) :=
        ih (A * M 0) (fun j ↦ M (j + 1))
      _ = _ := by
        rw [← (Fin.consEquiv (fun _ : Fin (k + 2) ↦ ι)).sum_comp]
        simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
          Fin.succ_last, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ, Fin.val_succ,
          Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Fin.succ_last, Fin.cons_succ, Fin.val_zero]

variable {E E' n W} [Field E] [CMType E] [Field E'] [CMType E'] [Algebra E E'] [Fintype n] {σ :
  Gal(E'/E)} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (Gf E' n) W} {u : FinPlace E'}

attribute [local simp] map_aeval_matrix map_smul' adeleMap_apply star_idem Matrix.map_add
  atPlace_baseChangeGf twistedNorm_map_eq_prod adeleMap_gal_pow indicator_subgroup_mul_left
  idem_apply Polynomial.map_prod cutGL Set.ext_iff below_star atPlace_atSplit_of_ne
  placesAbove mul_mem_cancel_left mul_mem_cancel_right leftTranslation funext_iff

attribute [-simp] evalAt_apply in
omit [CMType E'] in
/-- Let μ be trivial at T, T contain no place with its conjugate, B be the places above T and their
conjugates. If z = 1 off T and P ∣ Nm z − X above T, z is a root on B, and z(γ)/z(γ)* is z(γ) above
T. -/
lemma IsStep.isNormRoot_of_one_side {μ} (hμ : IsStep E' μ) {B T} (e : B = placesAbove E' T) (hD :
  ∀ w ∈ T, ∀ x, μ (locIdele w x) = 1) (s : ∀ w ∈ T, star w ∉ T) {p P z} [NeZero p] (hz : ∀ u,
  .below E u ∉ T → z.map (evalAt u) = 1) (N : ∀ u, .below E u ∈ T →
  P.map (evalAt u) ∣ (twistedNorm (.map (adeleMap σ)) p z).map (evalAt u) - X) :
  IsNormRoot n (adeleMap σ) p (idem B) (normKer _ μ) P z ∧ ∀ γ a : Gf E' n, IsRootQuotient γ
  (idem B • z) a → ∀ u, .below E u ∈ T → a.atPlace u = aeval (γ.atPlace u).1 (z.map (evalAt u)) :=
  have I (u : FinPlace E') S := (evalAt_apply ..).trans (idem_apply S u)
  ⟨⟨by
    apply Polynomial.ext
    intro j
    ext u : 1
    change evalAt u (((1 - idem B) • z).coeff j) = evalAt u (((1 - idem B) • (1 : (𝔸f E')[X])).coeff j)
    simp only [Polynomial.coeff_smul, smul_eq_mul, map_mul, map_sub, map_one, I]
    by_cases hu : u ∈ B
    · simp [hu]
    · have hbu : FinPlace.below E u ∉ T := fun H ↦ hu (e ▸ Or.inl H)
      have hCoeff := congrArg (fun f : (LocField u)[X] => f.coeff j) (hz u hbu)
      simp only [coeff_map] at hCoeff
      simp [hu, hCoeff, ← coeff_map], by
  rintro g rfl
  have N : (twistedNorm (.map (adeleMap σ)) p z).aeval g.1.1 = cutGL (idem_mul_self (.below E ⁻¹'
    T)) g.1 := matrix_ext_evalAt fun u ↦ if a : _ then (N u a).elim (by simp_all [sub_eq_iff_eq_add,
    aeval_self_charpoly, ← charpoly_map]) else by simp [*, (map_map (adeleMap _) (evalAt u) z).trans
    (map_map (evalAt _) (locMap _ rfl) _).symm]
  choose _ _ h using (twistedNorm_map_eq_prod p z ▸ isUnit_aeval_iff_isCoprime.1 ⟨_,
    N.symm⟩).of_prod_right 0 (by grind [NeZero])
  use fun k M _ ↦ (isUnit_det_of_left_inverse (by simpa [*, one_def] using congr(aeval M $h))).imp
    fun d c ↦ ⟨mem_of_locIdele_mem hμ.isClopen_normKer.1 fun u ↦ if a :
    u.below E ∈ T then by simp [adeleNorm_locIdele,
    *] else by simp [show ideleAt u d = 1 by ext; simp_all [ideleAt, map_det]], c⟩,
    matrix_ext_evalAt fun u ↦ by simp_all [← U.inv_val_eq_conjTranspose, Matrix.map_sub]; aesop⟩,
    fun _ _ a u _ ↦ by simpa [*, fun M ↦ (id rfl : Mᴴ.map (evalAt u) =
    (M.map (evalAt _))ᵀ.map (conjLoc (star_star u)))] using! congr(map $a (evalAt u))⟩

lemma heckeSplit_comp_baseChangeGf hu hw (s : (⇑(locMap _ (.refl (u.below E)))).Surjective) {j x}
  (hx : x ∈ sphericalAt π u) (h : ∀ k ∈ supportedOn n (.below E ⁻¹' {u.below E} \ {u}), π k x = x) :
  heckeSplit (π.comp baseChangeGf) (w :=
  u.below E) hw j x = heckeSplit π (w := u) hu j x := heckeFun_comp _ (by simp)
  ((mem_sphericalAt_iff _).1 hx) (by simp) (GL_map_surjective _ s) (by apply locMap_mem_Kw) (fun _ ↦
  by erw [← π.inv_apply_eq_iff, ← End.mul_apply, ← map_mul, h _ (mem_supportedOn.2 fun v _ _ ↦ ?_)]
     by_cases star v = u <;> [rw [← atPlace_star_eq_one_iff]; by_cases v = u] <;> aesop)
  (by simp [basicDoubleCoset, indicator_apply, ← map_inv, -coe_units_inv, ← map_det,
  ← mapMatrix_apply, v_locMap_eq_of_isUnit_log _ rfl ((s (uniformizer u)).imp (by simp_all))])

attribute [local grind =] star_star below_star below_comap atPlace_star_mem_iff InjOn

/-- For a step E'/E, σ ≠ 1 and a set S of split matched places (`IsMatched`), some set of
matching pairs (`IsMatchingPairAbove`) contains the pair of level indicators and, for each w ∈ S, is
stable under all (T_{w,j}, T_{u,j}) for some place u above w. -/
lemma exists_hecke_stable_matching {μ} (hσ : σ ≠ 1) [hμ : IsStep E' μ] {S} (h : ∀ w ∈ S, w.IsSplit ∧
  IsMatched E' μ w) : let B := localLevel n (placesAbove _ S); ∃ St : Set _, (indicator B 1 ∘
    baseChangeGf (E' := E'), indicator B 1) ∈ St ∧ (∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2) ∧
    ∀ w : S, ∃ u, .below E u = w.1 ∧ ∀ x ∈ St, ∀ hw hu j, (heckeSplit
  leftTranslation (w := w) hw j x.1, heckeSplit leftTranslation (w := u) hu j x.2) ∈ St := by
  intro B
  obtain ⟨V, hV, -, b, c⟩ := exists_subset_bijOn (.below E ⁻¹' S) fun u : FinPlace E' ↦
    s(u.below E, (star u).below E)
  let A := FinPlace.below E ⁻¹' .below E '' V \ V
  have s : placesAbove E' S =
    placesAbove _ (.below E '' V) := by simp [SurjOn] at c ⊢; grind [=_ below_star]
  have l {g} : g ∈ B ↔ g ∈ localLevel n V ∧
    g ∈ localLevel n A := by grind [mem_localLevel, placesAbove, =_ atPlace_star_mem_iff]
  use {(F ∘ baseChangeGf, indicator (localLevel n A) 1 * F) | (F) (_ : ∀ k ∈ localLevel n V,
    leftTranslation k F = F ∧ ∀ g, F (g * k)
    = F g)}, ⟨indicator (localLevel n V) 1, by simp +contextual [indicator], by
    ext <;> simp [indicator, l, ite_and, mem_localLevel,
      A]; congr! with H; erw [ite_eq_left fun _ _ a e _ ↦
    (locMap_mem_Kw (w := .below E _) _).2 (e ▸ (locMap_mem_Kw _).1 (H _ a))]⟩, ?_, fun ⟨w, m⟩ ↦ ?_
  rintro _ ⟨F, hF, rfl⟩; have ⟨β, η⟩ := bijective_pow_gal hσ
  have key {u : FinPlace E'} {g d : Gal(E'/E)} (a : u.comap g ∈ V) : u.comap d ∈ V ↔ d = g :=
    (mul_left_surjective g d).rec fun d e ↦ e ▸ ⟨(mul_eq_left.2 <| (((h _ (hV a)).2.2 _ rfl).2
    _).mtr <| b · a (by grind)), by grind⟩
  have t i {u} : ∀ ⦃k⦄, atPlace (.comap ↑(σ ^ i) u) k ∈ Kw n _ → ((galoisGf σ)^[i] k).atPlace u ∈
    Kw .. := i.rec (by tauto) fun _ a _ ↦ @a _ ∘ (locMap_mem_Kw _).2
  use fun k hk ↦ ?_, fun P _ _ ↦ ⟨1 + idem V • (X - 1),
    (hμ.isNormRoot_of_one_side s (forall_mem_image.2 fun _
    a ↦ (h _ (hV a)).2.1) (by grind) (by simp; tauto) fun u ⟨v, a, e⟩ ↦ ?_).imp_right fun H γ a _ d
    ↦ ?_⟩; simp_all [indicator, (@l (galoisGf σ k)).1 fun u a ↦ t 1 (hk _ (by simpa))]
  obtain ⟨i, rfl⟩ := η.exists.1 (FinPlace.exists_gal_comap_eq e.symm)
  simp [Finset.prod_range, add_ite, key a, β.eq_iff]
  have ⟨_, a₂⟩ : a ∈ localLevel n A ∧ γ⁻¹ * a ∈ localLevel n V :=
    .imp (trivialOn_le_localLevel ·) (trivialOn_le_localLevel ·) (by
    simp +contextual [↓mem_trivialOn, Units.ext_iff, H _ _ d, ↓mem_image_of_mem, A])
  rw [← Nat.succ_pred_prime hμ.out] at *
  simp +contextual [← (hF _ a₂).2 γ, *]
  rintro δ _ rfl h _; simpa [twistedNorm, mul_div_assoc] using div_mem (inv_mem a₂) (list_prod_mem
    (List.forall_mem_map.2 fun i m u a ↦ t _ (h _ ⟨⟨u, by simpa⟩, β.ne
    (Fin.succ_ne_zero ⟨i, List.mem_range.1 m⟩) ∘ (@key u 1 _ a).1⟩)))
  obtain ⟨u, rfl, e⟩ : ∃ u, .below E u = w ∧ u ∈ V.conjClosure := by
    simp at s; grind [w.comap_surjective (algebraMap E E')]
  use u, rfl; rintro _ ⟨F, hF, rfl⟩ hw hu j
  have o a : atSplit hu a ∈ localLevel n A :=
    trivialOn_le_localLevel (supportedOn_le_trivialOn (by grind) (atSplit_mem_supportedOn hu a))
  use heckeSplit leftTranslation hu j F, fun k hk ↦ ⟨(heckeSplit_comm_of_atPlace_mem hu j ?_ (by
    grind [mem_localLevel])).symm.trans (congrArg _ ?_), ?_⟩, Prod.ext (heckeSplit_comp_baseChangeGf
    hu hw (fun y ↦ ⟨_, congr(evalAt u $(finAdeleIncl_adeleNorm E _ (1 + singleAdele u
    (y - 1)))).trans (by erw [map_prod, Fintype.prod_eq_single 1, adeleMap_id] <;> simp +contextual
    [(h _ m).2.2])⟩) ?_ (fun k a ↦
    (hF _ (trivialOn_le_localLevel (supportedOn_le_trivialOn (by grind) a))).1) ▸ map_heckeSplit _ _
    (LinearMap.funLeft ℂ ℂ baseChangeGf) ?_) ?_ <;> simp +contextual [heckeSplit, *, by simpa using
    hF, heckeGL, heckeFun_sum, ← mul_assoc, mem_localLevel, mem_Kf_iff, Finset.mul_sum]

open NumberField ComplexEmbedding ComplexConjugate Finset Fin Equiv Function

attribute [local implicit_reducible] stdSpace

variable {E E' n : _} [Field E] [Field E'] [Algebra E E'] [IsGalois E E'] [Fintype n] {σ :
  Gal(E'/E)}

/-- Base change of a weight κ from E to E': its column numbers and determinant exponent at an
infinite place are those of κ at the place of E below. -/
noncomputable def Weight.baseChange (κ : Weight E) : Weight E' :=
  ((κ.1 <| ·.comap (algebraMap ..)), (κ.2 <| ·.comap (algebraMap ..)))

set_option maxHeartbeats 12000000 in
/-- For E'/E Galois of prime degree p, σ ≠ 1, compatible CM types and ρ the pulled-back weight
representation, some s has sρ(δ) = ρ(σδ)s, and tr(ρ(δ)s) is the character of weight κ at γ
whenever δσ(δ)⋯σ^{p−1}(δ) = γ. -/
lemma exists_twisted_weightRep_trace (hσ : σ ≠ 1) [hp : Fact (finrank E E').Prime] [CMType E] [c :
  CMOver E E'] (κ : Weight E) : let j := U.map (J := 1) (algebraMap E E') (map_star_CM _)
  let ω := U.mapEnd (map_star_CM σ)
  let ρ := (stdSpace _ n).weightRep κ.baseChange.1 κ.baseChange.2
  ∃ s, (∀ δ, s * ρ δ = ρ (ω δ) * s) ∧ ∀ δ γ, twistedNorm ω (finrank E E') δ = j γ →
    (s * ρ δ).trace ℂ _ =
  ((stdSpace ..).weightRep κ.1 κ.2 γ).trace ℂ _ := (Nat.exists_eq_add_one.2 hp.1.pos).elim (by
  intro k hE j ω ρ
  choose i hi using fun u ↦ (AlgEquiv.symm_bijective.comp (hE ▸ bijective_pow_gal hσ)).2.exists.1
    (exists_comp_symm_eq_of_comp_eq (lift _ ((Φ (u.comap (algebraMap E _))).comp conj)) ((Φ u).comp
    conj) (RingHom.ext (by simp [@starRingEnd_apply E, @starRingEnd_apply E', by
    simpa [RingHom.ext_iff] using c.2 (Φ u)])))
  let e := ofBijective _ ((Nat.bijective_iff_injective_and_card fun u ↦ (⟨i u, u.comap (algebraMap E
    _)⟩ : Σ _, _)).2 ⟨fun _ ↦ by grind [mk_Φ, cancel_right, surjective], by simp [mul_comm, *, (⟨by
    simp [InfinitePlace.IsUnramified]⟩ : IsUnramifiedAtInfinitePlaces E E').card_infinitePlace]⟩)
  let A : WeylIndex n κ.baseChange.1 ≃ (_ → WeylIndex ..) :=
    .trans (.symm (e.symm.piCongrLeft' _)) (piCurry _)
  let G l := (weylRep κ.1 κ.2).comp (.pi fun v ↦ GeneralLinearGroup.map (n := n)
    ((lift _ ((Φ v).comp conj)).comp (σ ^ l).toRingHom))
  have hReindex (f : Fin (k + 1) → InfinitePlace E → ℂ) :
      (∏ u : InfinitePlace E', f (i u) (u.comap (algebraMap E E'))) =
        ∏ j, ∏ v, f j v := by
    calc
      _ = ∏ a : Σ _ : Fin (k + 1), InfinitePlace E, f a.1 a.2 :=
        Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
      _ = _ := by simp [Fintype.prod_sigma']
  have hρ (δ : U (1 : Matrix n n E')) : ρ δ = (of fun a b ↦ ∏ l, G l.1 δ (A a l) (A b l)).toLin' := by
    refine (LinearMap.ext (stdSpace_weightRep_apply δ)).trans (congrArg Matrix.toLin' ?_)
    apply Matrix.ext
    intro x y
    simp [reindex_equiv A.symm, ← hi, G, weylRep, @schur_apply_eq_prod (InfinitePlace _),
      Units.smul_def, smul_eq_mul]
    let D (l : Fin (k + 1)) (v : InfinitePlace E) : ℂ :=
      (δ.1.1.map (⇑(lift E' ((Φ v).comp (starRingEnd E))) ∘ (⇑σ)^[↑l])).det ^ κ.2 v
    let L (l : Fin (k + 1)) (v : InfinitePlace E) : ℂ :=
      schur (fun _ : Unit => κ.1 v)
        (fun _ => δ.1.1.map (⇑(lift E' ((Φ v).comp (starRingEnd E))) ∘ (⇑σ)^[↑l]))
        (fun _ => A x l v) (fun _ => A y l v)
    change (_ : ℂ) * _ = (∏ l, ∏ v, D l v) * ∏ l, ∏ v, L l v
    rw [← hReindex D, ← hReindex L]
    apply congrArg₂ (fun (a b : ℂ) ↦ a * b)
    · apply Finset.prod_congr rfl
      intro v _
      rfl
    · apply Finset.prod_congr rfl
      intro v _
      have hA (u : WeylIndex n κ.baseChange.1) :
          A u (i v) (v.comap (algebraMap E E')) = u v := by
        let P : (Σ _ : Fin (k + 1), InfinitePlace E) → Type :=
          fun a ↦ StdTableau n (Fintype.card n) (κ.1 a.2)
        change (e.symm.piCongrLeft' P).symm u (e v) = u v
        exact Equiv.piCongrLeft'_symm_apply_apply P e.symm u v
      let v₀ : InfinitePlace E := v.comap (algebraMap E E')
      let H : StdTableau n (Fintype.card n) (κ.1 v₀) →
          StdTableau n (Fintype.card n) (κ.1 v₀) → ℂ :=
        fun a b ↦ schur (fun _ : Unit ↦ κ.1 v₀)
          (fun _ ↦ δ.1.1.map (⇑(lift E' ((Φ v₀).comp (starRingEnd E))) ∘ (⇑σ)^[↑(i v)]))
          (fun _ ↦ a) (fun _ ↦ b)
      change H (x v) (y v) = H (A x (i v) v₀) (A y (i v) v₀)
      exact congrArg₂ H (hA x).symm (hA y).symm
  use (submatrix 1 (A.trans ((finRotate _).piCongrLeft' _)) A).toLin'
  simp only [hρ, End.mul_eq_comp, ← toLin'_mul, mul_submatrix_one, one_submatrix_mul]
  use fun δ ↦ congrArg _ (Matrix.ext fun i _ ↦ .trans (.symm (Equiv.prod_comp (finRotate _) _)) (by
    simp [G, val_add, ← hE, ← IsGalois.card_aut_eq_finrank]; rfl)), fun δ γ h ↦ .symm ?_
  rw [Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply, Function.comp_apply,
    Equiv.trans_apply, Equiv.apply_symm_apply, id_eq, Matrix.of_apply]
  let T (z : Fin (k + 1) → WeylIndex n κ.1) : ℂ :=
    ∏ x, G x.1 δ (((finRotate (k + 1)).piCongrLeft' _) z x) (z x)
  change _ = ∑ i, T (A i)
  rw [A.sum_comp T]
  dsimp only [T, Equiv.piCongrLeft'_apply]
  simp only [prod_univ_succ, ← cycleRange_last]
  trans (G 0 (j γ)).trace
  · simp [LinearMap.ext (g := toLin' _) (stdSpace_weightRep_apply γ), G, j, U.map, weylRep,
      Units.smul_def, comp_def]
  · have hIter (m : ℕ) : (↑(ω^[m] δ) : GL n E') =
        GeneralLinearGroup.map (σ ^ m).toRingHom (↑δ) := by
      induction m with
      | zero =>
        apply Units.ext
        ext a b
        simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        change GeneralLinearGroup.map (n := n) σ.toRingHom ((ω^[m] δ).1 : GL n E') = _
        rw [ih]
        apply Units.ext
        ext a b
        simp [AlgEquiv.mul_apply]
    have hStep (m : ℕ) : G 0 ↑(ω^[m] δ) = G m ↑δ := by
      rw [hIter]
      simp only [G, MonoidHom.comp_apply]
      congr 1
    let V := WeylIndex n κ.1
    let H : U (1 : Matrix n n E') →* Matrix V V ℂ := (G 0).comp (U _).subtype
    have hm : G 0 ↑(twistedNorm (⇑ω) (k + 1) δ) =
        (List.ofFn (fun j : Fin (k + 1) ↦ G j.1 ↑δ)).prod := by
      change H (twistedNorm (⇑ω) (k + 1) δ) = _
      rw [twistedNorm, map_list_prod, List.map_map]
      apply congrArg List.prod
      apply List.ext_getElem
      · simp
      · intro i hi hi'
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
        exact hStep i
    rw [← h, hE, hm, List.ofFn_succ, List.prod_cons]
    calc
      _ = ∑ x : Fin (k + 1) → V,
          G 0 ↑δ (x (Fin.last k)) (x 0) *
            ∏ j : Fin k, G ((j : ℕ) + 1) ↑δ (x j.castSucc) (x j.succ) :=
        trace_mul_ofFn_eq_cyclic_sum k (G 0 ↑δ) (fun j ↦ G (j + 1) ↑δ)
      _ = _ := by
        simp only [Equiv.piCongrLeft', Equiv.coe_fn_mk, Fin.cycleRange_symm_zero,
          Fin.cycleRange_symm_succ, Fin.succAbove_last, Fin.val_succ, Fin.val_zero]
        first
        | exact rfl
        | refine Finset.sum_congr (by ext x; simp) fun x _ ↦ ?_
          first
          | exact rfl
          | congr 1
            refine Finset.prod_congr (by ext j; simp) fun j _ ↦ ?_
            exact rfl)
