import New.Patching.OnePrime
import New.Selmer.RibetFirstOrder
import Lib.GaloisRep.LocalGlobal.TypeFrobenius
import Lib.LocalGL.TaylorWiles.AuxPlaceOperators

set_option maxHeartbeats 6000000
set_option maxRecDepth 2048
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false

/-! Deformed trace at one auxiliary level bounds the denominator. At one deep auxiliary level the
trace to the old level is deformed in parameters, one per prime, tying tame inertia to Frobenius,
and the top coefficient of Ribet's Hecke element, a polynomial in them, clears the denominator of
the projection to lifts up to a known factor. Auxiliary tame level and first-order derivatives in
diamond operators occur in the literature in other settings. Related work: Wiles, The Iwasawa
conjecture for totally real fields, 1990; Lecouturier, Mazur–Tate conjecture for prime conductor,
2019; Dotto–Thorne, Residually reducible representations of rank 2, 2026.

Ties hold on forms and weak lifts do not move. At a suitable Frobenius element the Hecke polynomial
of a weak lift (an eigenform whose normalised Galois representation has the eigenvalue 1 at every
element) is a full string of roots times a factor integral once normalised, and with the chain
lemma this gives, at each added prime, an integral operator on forms under which the tie of inertia
to Frobenius holds and weak lifts do not move. The chain lemma follows from the spherical unitary
dual and Jacquet modules. Related work: Tadić, Spherical unitary dual of GL(n), 1986; Casselman,
Unramified principal series of p-adic groups I, 1980; Clozel–Harris–Taylor, Automorphy for some
l-adic lifts (Lemma 3.1.3, §3.4), 2008.

This file: Tie at each new prime; top coefficient of Ribet's element clears the projection's
denominator. -/

open Function Nat Algebra ComplexOrder Fint Fintype Group Module MonoidHom Pi Polynomial Submodule

attribute [-instance] LinearMap.instLoewnerPartialOrder SetLike.GradeZero.instCommRing
  Subalgebra.normedCommRing SubfieldClass.toSubringClass

attribute [-simp] _root_.mul_apply

variable {ℓ} [ThePrime ℓ] [PadicIso ℓ] {E} [Field E] [CMType E]
  [Algebra E Ω] {n} [Fintype n] [Nonempty n] {V κ J} [Fintype J] {ν c}
  {D : BaseLevel V κ c} (Q : TaylorWilesPlaces E J (ℓ ^ ν)) (hQ : ∀ j, D.IsOffLevel ![] (Q.w j))
  {N : Isotypic V κ → GalRep ℓ E n} {L : J → FinPlace E} [V.IsStd] [WeilData E] {a :
  _ →* EllAdicIntegers} (hN : ∀ x g, (N x g).1 = algebraMap EllAdicIntegers (PadicAlgCl ℓ) (a g) •
  (x.galRep g).1) (ha : ∀ j, a (Q.frobData j).isPlaceOver.tameGenerator = 1)

omit [Nonempty n] [V.IsStd] [WeilData E] in
/-- Testing on eigenvectors. Let ρ(Γ) consist of operators at w, g = f(· − k) − i·f, W = ∑_γ
g(c(γ))ρ(γ), b = B∘W. If r(x)z = s(x)Bz via ι for all nonzero z of a system x on which Γ
acts by ψ∘c, ψ(k) ≠ i, then W·r = b·s. -/
lemma BaseLevel.weightedSum_ext {j} {r s : D.heckeAlgebra Q.w} {Γ} [Group Γ] [Fintype Γ] {ρ :
  Γ →* D.integralEnd Q.w} {c g b} k i (B : _ →ₗ[ℂ] _) (hρ : ∀ g, ρ g ∈ D.localOps Q j) (hb : ∀ y,
  b.1 y = B ((weightedSum ρ c g).1 y)) (f : ZMod (ℓ ^ ν) → ℂ) (h : ∀ x (ψ : AddChar _ ℂ) z,
  z.1 ∈ x.1.1 → (∀ g, (ρ g).1 z = ψ (c g).toAdd • z) → z.1 ≠ 0 → ψ k ≠ i → ιℓ.symm (r.1 x) • z.1 =
  ιℓ.symm (s.1 x) • B z) (e : ∀ x, f (x - k) - i * f x = g x := by simp) :
  weightedSum ρ c g * heckeAction r = b * heckeAction s := Subtype.ext (formEnd_ext fun x y hy ↦ by
  let T := ∑ g, (.proj ((c g).toAdd - k) - i • .proj (c g).toAdd : (_ → ℂ) →ₗ[ℂ] ℂ).smulRight
    ((ρ g).1 y)
  have hWsum (z : D.formsOfLevel Q.w) :
      (weightedSum ρ c g).1 z = ∑ a, g (c a).toAdd • (ρ a).1 z := by
    change ((D.integralEnd Q.w).val (∑ a, g (c a).toAdd • ρ a)) z = _
    rw [map_sum, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_zsmul]
    rfl
  have hLeft (z : D.formsOfLevel Q.w) :
      (weightedSum ρ c g * heckeAction r).1 z =
        (weightedSum ρ c g).1 ((heckeAction r).1 z) := rfl
  have hRight (z : D.formsOfLevel Q.w) :
      (b * heckeAction s).1 z = b.1 ((heckeAction s).1 z) := rfl
  have hEigen (t : D.heckeAlgebra Q.w) :
      (heckeAction t).1 y = ιℓ.symm (t.1 x) • y := by
    apply Subtype.ext
    exact diagOp_apply t.1 x hy
  have hTf : T f = (weightedSum ρ c g).1 y := by
    rw [hWsum]
    simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, e]
    apply Finset.sum_congr rfl
    intro a _
    letI : AddCommGroup ↥(D.formsOfLevel Q.w) := Submodule.addCommGroup _
    exact Int.cast_smul_eq_zsmul ℂ (M := ↥(D.formsOfLevel Q.w)) (g (c a).toAdd) ((ρ a).1 y)
  have hBasis : ιℓ.symm (r.1 x) • (formsOfLevel Q.w).subtype ∘ₗ T =
      ιℓ.symm (s.1 x) • B ∘ₗ T :=
    (AddChar.complexBasis _).ext fun ψ ↦ dite _ _root_.id fun o ↦ h x ψ⁻¹ _
    (by choose a q using hρ; simp [T, q, sum_mem, smul_mem, Isotypic.map_mem (a _).2 hy]) (fun
    g ↦ by simpa [T, Finset.smul_sum] using sum_equiv (.mulLeft g) _ _ (by simp [← ψ.map_add_eq_mul,
    smul_smul, mul_left_comm, mul_sub, add_sub])) (o ∘ by simp +contextual) (o <| by simp [← ·, T,
    sub_eq_neg_add, ψ.map_add_eq_mul])
  have hAt := congrArg (fun L ↦ L f) hBasis
  apply Subtype.ext
  rw [hLeft, hRight, hEigen r, hEigen s, map_smul, map_smul]
  simp only [Submodule.coe_smul, hb]
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, hTf,
    Submodule.subtype_apply, Submodule.coe_smul] using hAt)

include hN

/-- Let N_x(g) be a(g) times the Galois representation of x, for a character a with values in O.
Each coefficient of the characteristic polynomial of N_x(g), as a function of the system x,
lies in the Hecke algebra of level L. -/
lemma BaseLevel.charpoly_mem_heckeAlgebra g i :
  (N ·.1 g |>.1.charpoly.coeff i) ∈ D.heckeAlgebra L := by
  simp_rw [hN, charpoly_smul_coeff]
  refine mul_mem (pow_mem (algebraMap_mem _ (a g)) _) (isClosed_heckeAlgebra.mem_of_tendsto
    (tendsto_pi_nhds.2 (·.2.elim fun _ ⟨m, h⟩ ↦ (Isotypic.attached_galRep m.1
    h).tendsto_charpoly_coeff ..)) (Filter.mem_inf_of_left (eventually_mostFrobenii
    (D.eventually_isOffLevel (L := L)) fun w ⟨_, _, k, h⟩ ↦ ?_)))
  simp [-Int.cast_ite]
  exact mul_mem (intCast_mem ..) fun y e ↦ (formsOfLevel_le_of_eigensystem (N :=
    (heckeSplit (V.formTranslation κ) (isSplit_of_q_prime w.prime_q) _).eqLocus (diagOp _))
    (fun x f m ↦ by simp [diagOp_apply _ x m.1, by simpa [eigenformsAt] using h _ x.2 m]; rfl)
    y.2).subst (localGroupAlgebra_le_endPreserving k (heckeFun_mem_localGroupAlgebra _ (.id _)) _ e)

/-- The member x ↦ tr(P(N_x(h)) N_x(g)) of the Hecke algebra, where N_x is the Galois
representation of the system x twisted by the O-valued character a. -/
noncomputable def BaseLevel.traceElem (P : EllAdicIntegers[X]) (h g : Gal(Ω/E)) :
  D.heckeAlgebra L := ⟨fun x ↦ (aeval (N x h).1 P *
  (N x g).1).trace, by simpa [aeval_eq_sum_range, Finset.sum_mul, Finset.sum_fn, neg_def, ←
  Matrix.trace_eq_neg_charpoly_coeff] using (sum_mem fun k _ ↦ (heckeAlgebra L).smul_mem
  (neg_mem (charpoly_mem_heckeAlgebra hN (h ^ k * g) (card n - 1))) (P.coeff k))⟩

private def submoduleImageOverRange {K R A : Type*} [CommSemiring K] [CommSemiring R]
    [CommSemiring A] [Algebra K R] [Algebra K A] (rangeMap : R →ₐ[K] A)
    (I : Submodule R R) : Submodule rangeMap.range A :=
  ⟨I.toAddSubmonoid.map rangeMap.toAddMonoidHom, by
    intro a b hb
    obtain ⟨a₀, ha₀⟩ : ∃ x : R, rangeMap x = (a : A) := a.property
    obtain ⟨b₀, hb₀, hEq⟩ : ∃ x : R, x ∈ I ∧ rangeMap x = b := hb
    refine ⟨a₀ * b₀, I.smul_mem a₀ hb₀, ?_⟩
    change rangeMap (a₀ * b₀) = (a : A) * b
    rw [map_mul, ha₀, hEq]⟩

include hQ ha

seal weightedSum in
attribute [-instance] Subalgebra.toCommRing in
/-- Modulo ℓ^ν (after σ), with N the sum over GL_n(k_{w_j}), k = 2·n!, and e containing the Hecke
polynomials off the string where T ≠ 0: some F at w_j has cF(g − 1) = NZ, T·(full sum)·Z = 0; and
r = tr((τ_j − 1)g) has Nr = 0, kFr = kN·tr((φ_j − 1)e(φ_j)g).

Ties hold on forms and weak lifts do not move. -/
lemma BaseLevel.exists_tie j {e t} (ht : t ≠ 0) T (H : ∀ x, x.1 ∈ D.Eigensystem ![] → T.1
    x ≠ 0 → HasRootString (x.1.heckePolyAt (Q.w j)) (e.map (algebraMap EllAdicIntegers ℂ)) (Q.w j).q
  (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t) {R} [Ring R] (σ : _ →+* R) (hm :
  ((ℓ ^ ν : ℕ) : R) = 0) : let ρ := (D.residueRep Q).comp (.mulSingle _ j); let N := ∑ g, ρ g; ∃ F ∈
      D.localOps Q j, (∀ g, ∃ Z, σ (c • (F * (ρ g - 1))) = σ (N * Z) ∧ heckeAction T * (∑ g,
      D.residueRep Q g) * Z = 0) ∧ ∀ g, let r := σ (heckeAction (traceElem hN (X - 1) (Q.frobData
        j).isPlaceOver.tameGenerator g)); σ N * r = 0 ∧ (2 * (card n)!) • (σ F * r) = (2 * (card
        n)!) • (σ N * σ (heckeAction (traceElem hN ((X - 1) * e) (Q.frobData j).frob g))) := by
  intro ρ
  set θ := Q.frobData j
  obtain ⟨⟨ε, _, q, A, U⟩, ⟨_, _, l, W⟩, ϖ, vϖ, s⟩ :=
    θ.isPlaceOver.exists_localArtin_eq_tameGenerator, hQ j,
    θ.isPlaceOver.exists_localArtin_eq θ.isFrob 1
  let p := X * e - (Q.w j).q ^ t.pred • e
  choose K b lg d γ hK hu hγ bu using exists_line_stabilizer_log (card n) (Q.dvd_q_sub_one j) A
  let π := localFormRep V κ (Q.apart.2 j j); let ρ' := ρ.comp K.subtype; let G :=
    p.comp (C (a θ.frob) * X)
  have act {k} (m : k ∈ blockParahoric _) y : π k _ = (ρ' ⟨_, (hK ⟨k, m.1⟩).1.2 m⟩).1 y :=
    (residueRep_mulSingle hQ ⟨k, _⟩ y).symm
  have k0 y (h : ∀ p, b p = 1 → b.transfer p = 1 → (ρ' p).1 y = y) :
    ↑y ∈ levelSpace π.ρ proIwahori :=
    fun g ↦ by simp [act (proIwahori_le_blockParahoric (by omega) g.2), h, (hK _).2.2.2]
  have k1 f y := k0 _ fun p h _ ↦ congr($(mul_weightedSum ρ' b f p).1 y).trans (by simp [h])
  choose B hB eB using (exists_localOps_aeval_hecke hQ (by simp [weightedSum, ρ', ρ, sum_mem,
    mul_mem, residueRep_mem_localOps hQ]) (diagGL (Pi.mulSingle 0 ϖ)) G <| k1 ·)
  refine (one_prime_first_order ρ σ hm b (.mk' B fun _ _ ↦ by ext; simp [eB]) (fun _ p ↦ by
    ext; simpa [eB, weightedSum, -zsmul_eq_mul] using sum_equiv (.mulRight p) _ _ (by simp [ρ']))
    (D.localOps Q j).toSubring (residueRep_mem_localOps hQ) hB localOps.commute_heckeAction
    (exists_higman_operator hQ (.comp (.mulSingle _ j) K.subtype)
    fun _ ↦ by simp).choose_spec (reduceGL_surjective.forall.2 fun k m ↦ by
    ext y : 3; simpa [eB, ρ, residueRep_mulSingle hQ k] using! (aeval_apply_smul_mem_of_le_comap (by
      use k1 1 y, fun c m ↦ by simpa [act m] using! congr($(mul_weightedSum ρ' b 1 _).1 y)) (G.map
      (algebraMap ..)) _ (heckeCoset_mem_parahoricEigenspace π vϖ (χ := 1))).2 _ ((hK _).1.1 m)) ?_
    (by simp [ρ, mul_assoc,
    ← map_mul, Finset.sum_mul, (mulRight_bijective _).sum_comp]) (fun _ _ h ↦ Subtype.ext
    (smul_right_injective _ card_ne_zero congr($h))) bu).imp fun F ↦ .imp_right (.imp_right ?_)
  · -- `u = T N B y = N B T y` (with `N = ∑ g, residueRep g`) is a sum of base-level eigenforms `w`
    obtain ⟨F, hF, hF'⟩ := V.exists_isUnitary_formTranslation κ; ext y : 3
    refine by_contra (hF _ · |>.ne' (congr(F _ ($((Commute.sum_right _ _ _ fun g _ ↦
      Submonoid.pi_mem_of_mulSingle_mem (H := (Submonoid.centralizer {_}).comap _) g (fun
      _ ↦ forall_eq.2 (localOps.commute_heckeAction (residueRep_mem_localOps hQ _) T)) _
      rfl).mul_right (localOps.commute_heckeAction (hB _) _)).1
      y).1).trans (formsOfLevel_le_of_eigensystem (N := (F.flip _ ∘ₛₗ diagOp _).ker) (fun x w m ↦
      by_contra fun h ↦ ?_) (mem_baseLevel_iff_residueRep_fixed.2
      fun g ↦ by simpa using sum_equiv (.mulLeft g) _ _ (by simp)))))
    let ξ : Eigensystem Q.w := ⟨x.1, x.2.imp fun _ ↦
      .imp_left (.imp_right (formsOfLevel_base_le _ ·))⟩
    simp [diagOp_apply _ ξ m.1, ← Finset.mul_sum] at h
    obtain ⟨hK, _, i, o⟩ :=
      hasHeckePolyAt_iff_localFormRep.1 (hasHeckePolyAt_of_mem_eigenformsAt (W _ x.2 m) _)
    -- `w` is orthogonal to the image of `B` by the chain lemma, hence to `u`
    refine h.2 (sum_eq_zero _ fun g ↦ congr(F $(mem_baseLevel_iff_residueRep_fixed (y := ⟨_,
      formsOfLevel_base_le _ m.2⟩).1 m.2 g).1 _).symm.trans ((hF' ..).trans ?_))
    erw [coe_subtype, eB, ← aeval_map_algebraMap ℂ]
    simpa [G, p, e.map_comp] using (chain_lemma ⟨hF, by tauto⟩ hK (h.2 <| by simp [·]) i o vϖ).2 _
      (((isUnit _).map a).map _).ne_zero _ _ (succ_pred ht ▸ H ξ x.2 h.1 :) _ (k1 1 _)
  intro h g u
  let P g : _ →+ D.heckeAlgebra Q.w := .mk' (traceElem hN · θ.frob g) (by simp [traceElem, add_mul,
    add_def])
  let r := P (θ.isPlaceOver.tameGenerator * g) - P g
  rw [(congr(σ (heckeAction $(by ext; simp [r, P, traceElem, sub_mul]))) : u =
    σ (heckeAction (r 1)))]
  -- where `GL n` acts through `det`, the tame generator is the diamond operator
  have hS p f : weightedSum ρ b.transfer f * heckeAction (r p) =
    (ρ γ - 1) * _ * heckeAction (P g p) := weightedSum_ext Q 0 0
    ((formsOfLevel _).subtype ∘ₗ (ρ γ - 1).1) (residueRep_mem_localOps hQ) (by tauto) (f ·) fun x ψ
    z m h o _ ↦ by
    have hAct : ((formsOfLevel Q.w).subtype ∘ₗ (ρ γ - 1).1) z =
        (ψ (d ε).toAdd - 1) • z.1 := by
      letI : AddCommGroup ↥(D.formsOfLevel Q.w) := Submodule.addCommGroup _
      change (formsOfLevel Q.w).subtype ((ρ γ).1 z - z) = _
      calc
        _ = (formsOfLevel Q.w).subtype ((ρ γ).1 z) - (formsOfLevel Q.w).subtype z :=
          rfl
        _ = _ := by
          have hρZ := congrArg (fun z : ↥(D.formsOfLevel Q.w) ↦ (z : V.forms κ)) (h γ)
          simp only [Submodule.coe_smul] at hρZ
          change (((ρ γ).1 z : ↥(D.formsOfLevel Q.w)) : V.forms κ) - (z : V.forms κ) = _
          rw [hρZ, hγ]
          have hs := sub_smul (ψ (d ε).toAdd) (1 : ℂ) (z : V.forms κ)
          simpa only [one_smul] using hs.symm
    rw [hAct]
    simp [r, P, traceElem, hN _ θ.isPlaceOver.tameGenerator, ha,
    hγ, by simpa [← Units.coe_prod] using ((galRep_of_parahoric_type
    θ.isPlaceOver vϖ s θ.isFrob U q (by simp) l m o 0 ⟨k0 z (by simp +contextual [h, ρ']), fun k m ↦
    by simpa [hK] using (residueRep_mulSingle hQ ⟨k, m.1⟩ _).symm.trans congr($(h _))⟩ (by simp)).1
    (X - ιℓ (ψ (d ε).toAdd) • 1) :)]; module
  exact ⟨by simpa [↓sub_mul, ↓mul_weightedSum, weightedSum] using congr(σ $(hS 1 1)), (h (fun f ↦
    .symm (weightedSum_ext Q (card n)! 1 (ρ :=
    ρ') (.domRestrict ..) (residueRep_mem_localOps hQ ·.1) (eB _) (f ·) fun x ψ z m h _ o ↦ by
    simpa [r, P, traceElem, G, ha, hN _ θ.isPlaceOver.tameGenerator, hN _ θ.frob, mul_sub, sub_mul,
      mul_assoc, aeval_comp, ← Algebra.smul_def, map_map, (RingHom.ext iota_ell_algebraMap :
      ιℓ.toRingHom.comp _ = _),
    -RingEquiv.toRingHom_eq_coe] using (hecke_eq_frob_on_parahoricEigenspace θ.isPlaceOver vϖ s
      θ.isFrob U q (by simp) l m (ψ <| lg · |>.toAdd) (ψ.val_isUnit _).ne_zero (by simp [*,
      ← ψ.map_nsmul_eq_pow]) (G.map (algebraMap ..)) ⟨k0 z (by simp +contextual [h]), fun k o ↦
      (act o z).trans (by simp [h, hK])⟩).symm)) (hS p)).trans congr(_ • (_ * $(show _ =
    σ (heckeAction (P g _)) by simp [↓p, ↓sub_mul, -nsmul_eq_mul, ↓nsmul_eq_mul _
    (σ _), -map_smul, by simpa using hm.symm.dvd.trans (Q.dvd_q_sub_one j).natCast])))⟩

attribute [-instance] Ideal.Quotient.isScalarTower IsScalarTower.to_smulCommClass
  Module.End.instDivisionRing Subalgebra.seminormedCommRing Subalgebra.smulCommClass_left

attribute [-simp] CompTriple.comp_eq map_pow map_smul _root_.mul_eq_zero smul_eq_zero

set_option maxHeartbeats 9000000 in
/-- Given the string condition, the divisibility of ℓ^ν and Ribet's element with v(md) ≤ γ, some
eigenvalues s have v(m s(π)) ≤ γ and make c·s(y) integral for base forms y supported on 𝓧 agreeing
with an integral base form where p(b) ≠ 0.

Deformed trace at one auxiliary level bounds the denominator. -/
lemma BaseLevel.exists_diagOp_mem_ellIntegralForms (b : D.Eigensystem Q.w → PadicAlgCl ℓ) (p :
  EllAdicIntegers[X]) (𝓧 : Set (D.Eigensystem Q.w)) (π : 𝓧) e {t} (ht : t ≠ 0) (he :
  ∀ j (x : D.Eigensystem Q.w), x.1 ∈ D.Eigensystem ![] → aeval (b x) p ≠ 0 → (∀ u : D.heckeAlgebra
  Q.w, u.1 x = 0 → ‖u.1 π‖ < 1) → HasRootString (x.1.heckePolyAt (Q.w j)) ((e j).map (algebraMap
  EllAdicIntegers ℂ)) (Q.w j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ t) (hν :
  (2 * (card n)! : ℕ) * (p.coeff 0 * c ^ 2) ^ (card J + 1) ∣ ℓ ^ ν) {m γ} (rib : ∀ S 𝒥,
  IsTraceIdeal (S := S) (Y := D.Eigensystem Q.w) 𝒥 (N ·.1 · |>.1) (ℓ ^ ν : EllAdicIntegers)
  (Q.frobData · |>.isPlaceOver.tameGenerator) (Q.frobData · |>.frob) (·) e → ∃ d,
  IsRibetElement 𝒥 b π d ∧ ellVal (m * d) ≤ γ) : ∃ s, ellVal (m * s π.1) ≤
  γ ∧ ∀ l ∈ D.formsOfLevel ![], ∀ d : ℕ, d • l ∈ ellIntegralForms → ∀ y ∈ D.formsOfLevel ![],
  (∀ s, (∀ x ∈ 𝓧, s x = 0) → diagOp s y = 0) → (∀ s, (∀ x, aeval (b x) p = 0 → s x = 0) →
  diagOp s l = diagOp s y) → d • c • diagOp s y ∈ ellIntegralForms := by
  let I := {x : D.Eigensystem Q.w // ∃ u : D.heckeAlgebra Q.w, u.1 x = 0 ∧ 1 ≤ ‖u.1 π.1‖}
  choose u u₀ u₁ using fun x : I ↦ x.property
  let k : ℕ := card J + 1
  let ψ : MvPolynomial J (D.heckeAlgebra Q.w) →ₐ[EllAdicIntegers]
      (D.Eigensystem Q.w → MvPolynomial J (PadicAlgCl ℓ)) :=
    AlgHom.pi fun x : D.Eigensystem Q.w ↦ MvPolynomial.mapAlgHom (σ := J)
      ((evalAlgHom _ _ x).comp (D.heckeAlgebra Q.w).val)
  let R := MvPolynomial J (D.heckeAlgebra Q.w)
  let generators : Set R := {z | ∃ g,
    z = ℓ ^ ν • .C (traceElem hN 1 1 g) ∨ ∃ j,
      z = .C (traceElem hN (X - 1) (Q.frobData j).isPlaceOver.tameGenerator g) -
        .X j * .C (traceElem hN ((X - 1) * e j) (Q.frobData j).frob g)}
  let input : Submodule R R := Submodule.span R generators
  let 𝓘 := submoduleImageOverRange ψ input
  have hTrace : IsTraceIdeal (S := ψ.range) 𝓘
      (fun x g ↦ (N x.1 g).1) (ℓ ^ ν : EllAdicIntegers)
      (fun j ↦ (Q.frobData j).isPlaceOver.tameGenerator) (fun j ↦ (Q.frobData j).frob)
      (fun j ↦ j) e := by
    refine ⟨(⟨.X ·, ?_⟩), (⟨.C ⟨_, charpoly_mem_heckeAlgebra hN · ·⟩, ?_⟩), fun g ↦
      ⟨⟨_, subset_span ⟨g, .inl rfl⟩, ?_⟩, (⟨_, subset_span ⟨g, .inr ⟨·, rfl⟩⟩, ?_⟩)⟩⟩
    all_goals simp [ψ, traceElem, map_pow, Algebra.smul_def, funext_iff]
  obtain ⟨_, ⟨⟨β, hβ⟩, ⟨_, f, rfl⟩, ⟨F, hI, hf⟩, h₅, rfl⟩, hP⟩ := rib ψ.range 𝓘 hTrace
  lift b to D.heckeAlgebra Q.w using (funext
    (by simpa [ψ] using congr($hβ · |>.constantCoeff))).subst β.constantCoeff.2
  obtain rfl : F = .C b * f := by ext; simpa [ψ, mul_comm (f.map _)] using! congr(($hf _).coeff _)
  set o : J →₀ ℕ := Finset.sum ..
  let A := ∏ x, u x; let T := A * aeval b p; let P := c ^ 2 • T
  refine ⟨(A ^ k * f.coeff o :), (ellVal_le_ellVal (by
    simp [A]; grw [← u₁]; simp; rfl)).trans hP, fun l hl d il y hy m ey ↦ ?_⟩
  obtain ⟨⟨w, hw⟩, ⟨Ψ, hΨ⟩, v, hv⟩ := hν, exists_higman_operator hQ (.id _) injective_id,
    (Ideal.Quotient.eq_zero_iff_dvd b (P ^ k - (p.coeff 0 * c ^ 2) ^ k • A ^ k)).1 (by
    simp [P, T, map_pow, aeval_def, hom_eval₂, Algebra.smul_def]
    ring)
  lift l to D.formsOfLevel Q.w using formsOfLevel_base_le _ hl; lift y to D.formsOfLevel Q.w using
    formsOfLevel_base_le _ hy
  -- the module that l spans over the integral operators, modulo ℓ ^ ν
  obtain ⟨B, σ, z, hm, ker⟩ : ∃ (B : ModuleCat EllAdicIntegers) (σ : _ →ₐ[EllAdicIntegers] End
    EllAdicIntegers B), ∃ z, ((ℓ ^ ν : ℕ) : End EllAdicIntegers B) = 0 ∧ ∀ s, T ∣ s →
    (σ (heckeAction s) (σ (∑ g, D.residueRep Q g) z) = 0 ↔ ∃ V : integralEnd _, ℓ ^ ν • V.1 l =
    c • (heckeAction s).1 y) := let := Module.compHom (D.formsOfLevel Q.w) (D.integralEnd Q.w).val.1
    let e := LinearMap.toSpanSingleton ..
    ⟨.of EllAdicIntegers (_ ⧸ (ℓ ^ ν • e).range.comap e), lsmul .., mkQ _ Ψ, LinearMap.ext
      (Quot.ind ((Quotient.mk_eq_zero _).2 ⟨·, rfl⟩)), fun s ⟨_, h⟩ ↦ (Quotient.mk_eq_zero _).trans
      (exists_congr fun _ ↦ Eq.congr_right ((congrArg (heckeAction s).1 (by
      simpa [← Equiv.sum_comp (.inv _) (D.residueRep Q), mem_baseLevel_iff_residueRep_fixed.1 hl]
        using congr(($hΨ).1 l) : _ = c • l)).trans ((map_nsmul ..).trans
      (congrArg _ (Subtype.ext (ey _ (by simp +contextual [h, T, aeval_eq_sum_range])))))))⟩
  choose F hF h hu using fun j ↦ exists_tie Q hQ hN ha j ht T (fun x h ↦ by
    simpa [T, A, _root_.mul_eq_zero, Finset.prod_eq_zero_iff, aeval_eq_sum_range, -not_exists,
      -Subtype.exists] using fun e f ↦ he j x h f fun v a ↦ not_le.1 (e ⟨_, u₀ ⟨x, v, a, ·⟩⟩)) σ hm
  generalize 2 * _ = κ at hw hu
  -- Θ d is the coefficient complementary to d of the family ∏ (M j + α j F j)
  let Φ := noncommPiCoprod (fun j ↦ (σ.comp (D.localOps Q j).val).toMonoidHom) fun i j h ⟨_, p,
    a⟩ ⟨_, q, b⟩ ↦ .map (by
    ext y : 3; simpa [*] using congr($(commute_of_mem_adjoin_of_forall_mem_commute q.2 fun _
      ⟨_, m, e⟩ ↦ e ▸ (commute_of_mem_localGroupAlgebra p.2 (by simp [Gf.mem_supportedOn.1 m,
      Q.apart.1.ne h, Q.apart.2])).symm) y)) σ
  have U j x : Φ x = _ * σ (x j) :=
    (by simpa [Φ, ← Pi.mulSingle.eq_1] using congr(Φ $(update_mul x 1 j 1 (x j))))
  let M j : D.localOps Q j := ∑ g, ⟨_, residueRep_mem_localOps hQ g⟩
  let S (d : J →₀ ℕ) j := [⟨_, hF j⟩, M j].getD (d j) 0
  let Θ := Φ ∘ S
  have cm t d z := by simpa using congr($(Commute.eq (b := Θ d) (commute_noncommPiCoprod _
    (fun _ ⟨_, x⟩ ↦ (localOps.commute_heckeAction x t).map σ) _)) z)
  have top : Θ o = ∑ g, σ (D.residueRep Q g) := by
    let Fm : MultilinearMap (RingHom.id EllAdicIntegers) (fun j ↦ D.localOps Q j)
        (End EllAdicIntegers B) := MultilinearMap.mk' Φ
      (by intro _ i _ _; simp [U i, mul_add])
      (by intro _ i _ _; simp [U i, σ.map_smul_of_tower, mul_smul_comm])
    refine .trans congr(Φ $(by simp [o, M])) ((Fm.map_sum fun _ g ↦ ⟨_,
      residueRep_mem_localOps hQ g⟩).trans congr(∑ g, $(noncommPiCoprodEquiv.4 (σ.toMonoidHom.comp
      (D.residueRep Q))) g))
  have zero d (hd : ¬d ≤ o) : Θ d = 0 := (not_forall.1 hd).rec (by simp +contextual [Θ, U ·, S, o])
  have step {j t r d} : σ (F j) * t = σ (M j) * r → σ (M j) * t = 0 → Θ d * t = Θ (d + .single j
      1) * r := by rcases h : d j with _ | _ | n <;> simp +contextual +unfoldPartialApp
      [Θ, S, U j, Function.update, mul_assoc, h]
  -- the lifts do not move (kernel form)
  have F2 n d z (e : k ≤ d.degree + n) (H : Θ o (σ (heckeAction T) z) = 0) :
    σ (heckeAction (P ^ n)) (Θ d z) = 0 := by
    induction' n with n ih generalizing d z
    · simp [zero d (mt (Finsupp.degree_mono ·) (by simpa [o]))]
    let W := σ (heckeAction (P ^ n)) * Θ d * c
    have inv g : _ = _ := Submonoid.pi_mem_of_mulSingle_mem (H :=
      Submonoid.mk ⟨{g | W * σ (D.residueRep
      Q g) = W}, by simp +contextual [← mul_assoc]⟩ (by simp)) g fun j ↦ sub_eq_zero.1 (by
      obtain ⟨Z, k, l⟩ := h j (g j)
      rw [← _root_.mul_sub_one, mul_assoc, mul_assoc, step (by simpa [M, ← nsmul_eq_mul] using k)
        (by simp [M, mul_sub, Finset.sum_mul, ← map_mul, ← mulSingle_mul, ↓← nsmul_eq_mul,
        (mulRight_bijective _).sum_comp fun g ↦ σ (D.residueRep Q _)])]
      ext; exact ih _ _ (by simpa [add_right_comm]) (by simpa [← top, cm] using congr(σ $l _)))
    simpa [W, H, P, pow_succ, cm] using congr($(show W * σ c = W * σ Ψ * Θ o by
      simp [← hΨ, *, Finset.mul_sum, ← mul_assoc]) (σ (heckeAction T) z))
  let L := ∑ d ≤ o,
    Θ d • (σ.comp heckeAction).toAddMonoidHom.comp (MvPolynomial.coeffAddMonoidHom d)
  have Lm e s : L (.monomial e s) =
    Θ e * σ (heckeAction s) := by simp +contextual [L, apply_ite, zero]
  -- the family kills the ideal
  simp [sub_mul] at hu
  have K := closure_induction (p := fun F _ ↦ κ • L F = 0) (by simp) (by simp +contextual)
    (·.induction_on' (by
    rintro e s _ ⟨g, rfl | ⟨j, rfl⟩⟩
    · simp [← MvPolynomial.monomial_zero', hm, Lm, MvPolynomial.monomial_mul_monomial,
        mul_assoc, mul_comm s, ↓nsmul_eq_mul' (_ : End ..), -nsmul_eq_mul]
    have distribute (a b c : MvPolynomial J (D.heckeAlgebra Q.w)) :
        a * (b - c) = a * b - a * c := _root_.mul_sub a b c
    rw [smul_eq_mul, distribute, map_sub, smul_sub, sub_eq_zero]
    simp only [← MvPolynomial.monomial_zero', MvPolynomial.X, ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, add_zero, Lm, map_mul, mul_one, one_mul]
    simp only [nsmul_eq_mul', mul_assoc]
    have swap (t : D.heckeAlgebra Q.w) :
        σ (heckeAction s) * σ (heckeAction t) =
          σ (heckeAction t) * σ (heckeAction s) := by
      simpa only [map_mul] using congrArg (fun z ↦ σ (heckeAction z)) (mul_comm s t)
    apply step <;> simp [M, ↓hu, ← κ.cast_comm, ↓← mul_assoc]
    · simpa only [mul_assoc, swap, sub_mul, one_mul] using
        congrArg (fun z ↦ z * σ (heckeAction s)) (hu j g).2
    · have hz := congrArg (fun z : End EllAdicIntegers B ↦ ((κ : ℕ) : End EllAdicIntegers B) * z *
          σ (heckeAction s)) (hu j g).1
      simpa only [mul_assoc, swap, mul_zero, zero_mul] using hz) (by simp +contextual [add_mul, -Set.mem_ofPred_eq])) (smul_mem _ (.C v) hI)
  have mx s h : (heckeAction s).1 y = 0 := Subtype.ext (m s h)
  have hScalar : w * (↑κ * (p.coeff 0 * ↑c ^ 2) ^ k) = (ℓ : EllAdicIntegers) ^ ν := by
    rw [hw]
    simp only [k]
    ring
  have hKill (b : B) : (w * (↑κ * (p.coeff 0 * ↑c ^ 2) ^ k)) • b = 0 := by
    rw [hScalar, ← Nat.cast_pow, cast_smul_eq_nsmul EllAdicIntegers,
      ← natCast_apply_eq_smul (F := End EllAdicIntegers B), hm, LinearMap.zero_apply]
  obtain ⟨V, e⟩ := (ker (P ^ k * w • κ • f.coeff o) (.mul_right (by simp [P, dvd_pow]) _)).1 (by
    simpa [↓L, ↓← top, ↓cm, ↓by simpa [cm] using
      (Finset.sum_eq_single_of_mem o (Finset.mem_Iic.2 le_rfl) fun d h e ↦
      F2 k d _ le_add_self (by simpa [← top, cm] using (ker _ ⟨f.coeff d, rfl⟩).2 ⟨0, by
      simp [mx (f.coeff d) (h₅ ⟨·, ·⟩ |>.2 d ((Finset.mem_Iic.1 h).lt_of_ne e))]⟩)), ↓← mul_assoc v,
      ↓mul_comm v b, ↓← hv, ↓← Finset.smul_sum, smul_sub, AlgHom.map_smul_of_tower, by
      simpa [hw, mul_comm _ w, ← cast_smul_eq_nsmul EllAdicIntegers, ↓End.natCast_apply] using
        (congr($hm ·)), smul_smul, hKill, ← cast_smul_eq_nsmul EllAdicIntegers] using congr(w • $K z))
  simpa [-map_mul, show _ = c • (heckeAction (A ^ k * f.coeff o)).1 y from smul_right_injective _
    NeZero.out (e.trans (by simp [eq_add_of_sub_eq hv, add_mul, mul_rotate b, mx _ (h₅ ⟨·, ·⟩ |>.1),
    AlgHom.map_smul_of_tower, ↓← cast_smul_eq_nsmul EllAdicIntegers, hw]; module))] using!
    V.2 (d • l) il
