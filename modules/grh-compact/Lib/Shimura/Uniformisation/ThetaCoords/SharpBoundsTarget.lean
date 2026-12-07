import Lib.Shimura.GoodReduction.ThetaOrthogonality
import Lib.Shimura.AbelianScheme.ThetaFamily

set_option maxHeartbeats 4000000

/-! Part of: Complex uniformisation of PEL abelian varieties; Appell–Humbert; finite class number
(known result; see Lib.Shimura.Uniformisation.AppellHumbert).

This file: Rigid objects: theta coordinates span sections; theta law over local rings.
Multiplication by nonzero a is an isogeny; counting torsion points over C. Line bundles with theta
coordinates: pull-back, product, translation, uniqueness in Appell-Humbert. -/

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} {R : Type} [CommRing R]

/-- On every pull-back of x to a noetherian local ring B, global functions on the abelian scheme
are constant and the coordinates span H⁰(N) over B. -/
def ThetaObject.IsRigid (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩)) := ∀ ⦃B⦄ [CommRing B]
  [IsLocalRing B] [IsNoetherianRing B] ⦃y : ThetaObject X (AlgebraicGeometry.Spec ⟨B⟩)⦄ ⦃b⦄,
  y.IsPullbackAlong b x → HasConstFunctions y.groupScheme.hom ∧
  Submodule.span B (.range (coordSection y.isProjEmbedding.1)) = ⊤

lemma ThetaObject.obj_isThetaStructure (x : ThetaObject X (AlgebraicGeometry.Spec ⟨R⟩))
  [IsLocalRing R] : IsThetaStructure (D.lagrangian.addSubgroupOf _)
  (.comp x.levelPoints (AddSubgroup.inclusion D.T_le_levelTorsion)) x.isProjEmbedding.1
  (X.theta_law _ x.isGroupBaseChange).choose := Exists.choose_spec _

open Nat AddSubgroup AlgebraicGeometry CategoryTheory FractionalIdeal LinearMap NumberField
  Submodule MonoidalCategory Complex Finset LineBundle
section

variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n]

/-- For a non-zero ideal I of O_E, the submodule of (𝔸_f / Ô)ⁿ killed by I has N(I)^|n|
elements, where N(I) is the absolute norm and |n| the size of the index set. -/
lemma card_torsionBySet_adelicTorsion {I : Ideal (𝓞 E)} (hI : I ≠ ⊥) :
    .card (torsionBySet (𝓞 E) (_root_.AdelicTorsion E n) I) = I.absNorm ^ Fintype.card n := by
  let I₀ : FractionalIdeal (nonZeroDivisors (𝓞 E)) E := coeIdealHom (nonZeroDivisors _) E I
  let J := I₀⁻¹.coeToSubmodule.subtype
  have hI₀ : I₀ ≠ 0 := by simpa [I₀] using hI
  have hle : I₀ ≤ 1 := coeIdeal_le_one
  have hinv : 1 ≤ I₀⁻¹ :=
    le_inv_of_le_inv₀ (by simpa [pos_iff_ne_zero] using hI₀) (by simpa using hle)
  have hinv₀ : I₀⁻¹ ≠ 0 := by
    intro hz
    have hprod : I₀⁻¹ * I₀ = 1 := by simp [hI₀]
    simp [hz] at hprod
  have q := FractionalIdeal.quotientEquiv I₀⁻¹ 1 1 I₀ (by simp [hI₀]) hinv hle hI₀ hinv₀
  let A := (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E).coeToSubmodule
  let K := I₀.coeToSubmodule.comap A.subtype
  have hq : (Submodule.comap J 1).toAddSubgroup.index = K.toAddSubgroup.index := by
    have hONE : (↑(1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Submodule (𝓞 E) E) = 1 :=
      FractionalIdeal.coeToSubmodule_one
    rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card, ← hONE]
    exact Nat.card_congr q.toEquiv
  have hright : K.toAddSubgroup.index = I.absNorm := by
    have hA : A.subtype.toAddMonoidHom.range = A.toAddSubgroup := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    have hK : K.toAddSubgroup = I₀.coeToSubmodule.toAddSubgroup.comap A.subtype.toAddMonoidHom := rfl
    have hNorm : I.toAddSubgroup.index = I.absNorm := by
      rw [AddSubgroup.index_eq_card, Ideal.absNorm_apply, Submodule.cardQuot_apply] <;> rfl
    rw [hK, AddSubgroup.index_comap, hA, ← hNorm, ← AddSubgroup.relIndex_top_right]
    let f := (algebraMap (𝓞 E) E).toAddMonoidHom
    have hf : I₀.coeToSubmodule.toAddSubgroup = I.toAddSubgroup.map f := rfl
    have htop : A.toAddSubgroup = (⊤ : AddSubgroup (𝓞 E)).map f := by
      dsimp only [A]
      rw [FractionalIdeal.coeToSubmodule_one_eq_coeSubmodule_top]
      rfl
    rw [hf, htop]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ (FaithfulSMul.algebraMap_injective _ _)
  rw [← (torsionBySet ..).map_comap_eq_of_surjective frameTorsionClass_surjective,
    (_ : .comap .. = (J.compLeft n).range), ← range_comp,
    ← card_congr (quotKerEquivRange _).toEquiv, ker_comp, ker_frameTorsionClass_one]
  exact (index_pi fun _ ↦ (Submodule.comap J 1).toAddSubgroup).trans
    (Finset.prod_eq_pow_card fun _ _ => hq.trans hright)
  ext; simp [← map_smul_of_tower, ← mem_ker, ker_frameTorsionClass_one, J, I₀, range_compLeft,
    mem_inv_iff, *, Algebra.smul_def, mul_comm, @forall_comm n, -map_smul, -LinearMap.map_smulₛₗ]

end

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : CommRingCat}
  {Z : AlgebraicGeometry.Scheme}
  {τ : Z ⟶ AlgebraicGeometry.Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {X : ThetaFamily D Z τ} (y : ThetaObject X (Spec R)) [IsLocalRing R]

/-- On the abelian scheme of an object y over a local ring, multiplication by a non-zero element
a of O_E is finite, flat and surjective. -/
lemma ThetaObject.finite_flat_surjective_smul {a : 𝓞 E} (ha : a ≠ 0) :
  IsIsogeny (a • 𝟙 y.groupScheme) := by
  choose c e using Ideal.mem_span_singleton'.1 (Ideal.span {a}).absNorm_mem
  refine finite_flat_of_quasiFinite _ (@.of_comp _ _ _ _ (c • 𝟙 y.groupScheme).1 ?_) (@.of_comp _ _
    _ (c • 𝟙 y.groupScheme).1 _ ?_) <;> simp_all [← Over.comp_left, smul_smul, mul_comm,
    cast_smul_eq_nsmul,
    -cast_natAbs, IsAbelianScheme.nsmul_surjective, locallyQuasiFinite_of_pull_picClass
    y.isProjEmbedding _ (pull_nsmul_eq_sq_smul y.hasClassLaws.1 _)]

/-- Let A be the abelian variety of an object of the family over ℂ. Every injective O_E-linear
map (𝔸_f / Ô)ⁿ → A(ℂ) has all torsion points of A(ℂ) in its image. -/
lemma ThetaObject.exists_apply_eq_of_torsion (x : ThetaObject X (Spec ⟨ℂ⟩)) {f :
  _root_.AdelicTorsion E D.Index →ₗ[𝓞 E] 𝟙_ _ ⟶ x.groupScheme} (i : (⇑f).Injective) y : (∃ m ≠ 0,
  m • y = 0) → ∃ l, f l = y | ⟨m, hm, h⟩ => have c :=
    (x.isProjEmbedding.nonempty_uniformisation x.smoothOfRelativeDimension).some.card_torsion hm
  have := finite_of_card_ne_zero (c.trans_ne (by aesop))
  (((Subtype.map_injective (by simp_all [← map_nsmul, cast_smul_eq_nsmul])
    i).bijective_of_nat_card_le
    ((card_torsionBySet_adelicTorsion (I := Ideal.span {↑m}) (by simpa)).trans_ge (c.trans (by
    simp [↓Ideal.absNorm_span_natCast, finrank_eq_two_mul_card_infinitePlace, RingOfIntegers.rank,
      abelianDim, ↓Module.finrank_fin_fun]; ring)).le)).2 ⟨y, h⟩).rec (⟨·, congr($(·))⟩)

variable {O : Type} [CommRing O] [ValuativeArc O]
  {X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of O))} {ι κ V V' : Type}
  [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V} {B : LatticeForm L}
  {B' : LatticeForm L} {χ : V → ℂ} {χ' : V → ℂ} {θ : V → ι → ℂ} {θ' : V → κ → ℂ}
  {S : AlgebraicGeometry.Scheme} {e : V → (AlgebraicGeometry.Spec (CommRingCat.of ℂ) ⟶ S)}
  {N : LineBundle S ι} {M : LineBundle S κ} [AddObj X] (u : Uniformisation (O := O) X V)
  (h : @HasThetaCoords S ι V _ L e N B χ θ) (h' : HasThetaCoords (ι := κ) L e M B' χ' θ')

attribute [local simp, local grind] ofLinearComb IsHomogCoords atGeneric IsSection IsFrame

lemma Uniformisation.atGeneric_add a z : atGeneric u.expMap (z + a) =
  atGeneric u.expMap z ≫ (translation (u.expMap a)).1 := by simp [← Over.comp_left]

namespace HasThetaCoords

include h

lemma pull {S' L' e' f} F (he : ∀ z, e (F z) = e' z ≫ f) (hF : ∀ l ∈ L', F l ∈ L := by aesop) :
    @HasThetaCoords S' _ V' _ L' e' (N.pull f) (B.pullForm F) (χ ∘ F) (θ ∘ F) :=
  ⟨h.1.pull f, h.rec (by simp_all [isAppellHumbert_iff, riemannForm]),
  (h.3 · |>.imp (by fun_prop) (by aesop)), (he · ▸ h.4 _ :)⟩

/-- If θ gives theta coordinates of type (B, χ) for N along e, then the monomials of degree m in
θ give theta coordinates of type (mB, χ^m) for the m-th power of N. -/
lemma pow m : HasThetaCoords L e (N.pow m) (m • B) (χ ^ m) fun z i ↦ ∏ a, θ z (i a) := by
  refine ⟨IsLinearSystem.pi (fun _ : Fin m => h.1), ?_, ?_, ?_⟩
  · letI := h.2
    exact inferInstance
  · intro i
    have hd (s : Finset (Fin m)) : Differentiable ℂ (fun z : V => ∏ a ∈ s, θ z (i a)) := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have he : (fun z : V => ∏ j ∈ Finset.cons a s ha, θ z (i j)) =
            (fun z : V => θ z (i a) * ∏ j ∈ s, θ z (i j)) := by
          funext z
          simp only [Finset.prod_cons]
        rw [he]
        exact (h.3 (i a)).1.mul ih
    refine ⟨hd Finset.univ, ?_⟩
    intro l hl z
    have hθ (a : Fin m) := (h.3 (i a)).2 l hl z
    have he : (m • B) l z + (m • B) l l / 2 = m • (B l z + B l l / 2) := by
      change m • B l z + (m • B l l) / 2 = _
      simp only [nsmul_eq_mul]
      ring
    change (∏ a, θ (z+l) (i a)) = (χ l)^m * exp ((m • B) l z + (m • B) l l / 2) * ∏ a, θ z (i a)
    simp_rw [hθ]
    rw [he, exp_nsmul]
    simp [Finset.prod_mul_distrib, mul_pow, mul_assoc]
  · intro z i
    have hc := h.4 z
    refine ⟨?_, ?_⟩
    · simpa [LineBundle.pow, LineBundle.pi, landsIn_iInf, isUnit_iff_ne_zero,
        Finset.prod_ne_zero_iff] using (forall_congr' fun a => (hc (i a)).1)
    · intro j hj
      have hi (a : Fin m) : IsUnit (θ z (i a)) := by
        rw [isUnit_iff_ne_zero] at hj ⊢
        exact (Finset.prod_ne_zero_iff.mp hj) a (Finset.mem_univ _)
      have ht (a : Fin m) := (hc (i a)).2 (j a) (hi a)
      simp [LineBundle.pow, LineBundle.pi, ht, Ring.inverse_eq_inv,
        Finset.prod_mul_distrib, Finset.prod_inv_distrib]

lemma pull_translate {f a} (he : ∀ z, e (z + a) = e z ≫ f) : HasThetaCoords L e (N.pull f) B
  (fun l ↦ χ l * B.riemannPhase l a) fun z i ↦ B.thetaShift a (θ · i) z := ⟨h.1.pull f,
  h.2.shift a, by simp [↓h.2.thetaShift_mem, h.3], (he · ▸ h.4 _ |>.smul (by simp))⟩

include h'

lemma mul : HasThetaCoords L e (N.mul M) (B + B') (χ * χ') fun z p ↦ θ z p.1 * θ' z p.2 := ⟨h.1.mul
  h'.1, h.2.add h'.2, fun _ ↦ thetaSpace.mul (h.3 _) (h'.3 _), fun _ ↦ (h.4 _).mul (h'.4 _)⟩

/-- Let e be holomorphic, and let θ, θ' be theta coordinates along e of N, M, of types (B, χ),
(B', χ') for L. A section w of N ⊗ M⁻¹, L-periodic along e, pulls back to Gθ'_a/θ_i where
θ_iθ'_a ≠ 0, for a theta function G of type (B − B', χ/χ'). -/
lemma exists_theta_of_isSection {w} (hw : (N.mul M.inv).IsSection w) (he : ∀ z,
  HolomorphicAt e z) (hL : ∀ᵉ (l ∈ L) (z) (i), w i
  _ (e (z + l)) = w i _ (e z) := by grind [atGeneric]) : ∃ G ∈ (B + -B').thetaSpace (χ * χ'⁻¹), ∀ i
  a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = G z * θ' z a / θ z i := by
  choose p hp using (exists_landsIn _ <| e ·)
  let G (z : V) : ℂ := w (p z) _ (e z) * θ z (p z).1 / θ' z (p z).2
  have hChart (z : V) (j : ι × κ) : LandsIn (e z) ((N.mul M.inv).opens j) ↔
      θ z j.1 ≠ 0 ∧ θ' z j.2 ≠ 0 := by
    rw [mul_opens, inv_opens, landsIn_inf, (h.4 z j.1).1, (h'.4 z j.2).1]
    simp [isUnit_iff_ne_zero]
  have hrep (z : V) (j : ι × κ) (hj : LandsIn (e z) ((N.mul M.inv).opens j)) :
      w j _ (e z) * θ z j.1 / θ' z j.2 = G z := by
    obtain ⟨hn, hm⟩ := (hChart z j).mp hj
    obtain ⟨hpn, hpm⟩ := (hChart z (p z)).mp (hp z)
    have ht₁ := (h.4 z j.1).2 (p z).1 (isUnit_iff_ne_zero.mpr hn)
    have ht₂ := (h'.4 z (p z).2).2 j.2 (isUnit_iff_ne_zero.mpr hpm)
    have hw' := hw.2 j (p z) _ (e z) hj (hp z)
    simp only [mul_transition, inv_transition, Pi.mul_apply, ht₁, ht₂,
      Ring.inverse_eq_inv] at hw'
    rw [hw']
    dsimp only [G]
    field_simp
  refine ⟨G, ?_, ?_⟩
  · change Differentiable ℂ G ∧ _
    constructor
    · intro z
      obtain ⟨a, b⟩ := he z (hw.1 _) (hp z)
      have hwz : DifferentiableAt ℂ (fun v : V => w (p z) _ (e v)) z := b.differentiableAt
      have hnz : DifferentiableAt ℂ (fun v : V => θ v (p z).1) z := (h.3 (p z).1).1 z
      have hmz : DifferentiableAt ℂ (fun v : V => θ' v (p z).2) z := (h'.3 (p z).2).1 z
      have hnum : DifferentiableAt ℂ (fun v : V => w (p z) _ (e v) * θ v (p z).1) z :=
        DifferentiableAt.mul hwz hnz
      have hdiv : DifferentiableAt ℂ
          (fun v : V => w (p z) _ (e v) * θ v (p z).1 / θ' v (p z).2) z := by
          simp only [div_eq_mul_inv]
          exact hnum.mul (hmz.inv ((hChart z (p z)).mp (hp z)).2)
      exact hdiv.congr_of_eventuallyEq (a.mono (fun z' hz' => (hrep z' (p z) hz').symm))
    · intro l hl z
      let j := p z
      have hj : LandsIn (e z) ((N.mul M.inv).opens j) := hp z
      obtain ⟨hn, hm⟩ := (hChart z j).mp hj
      have hχ : χ l ≠ 0 := by
        intro hz
        simpa [hz] using h.2.norm_eq_one l hl
      have hχ' : χ' l ≠ 0 := by
        intro hz
        simpa [hz] using h'.2.norm_eq_one l hl
      have hθ := (h.3 j.1).2 l hl z
      have hθ' := (h'.3 j.2).2 l hl z
      dsimp only at hθ hθ'
      have hj' : LandsIn (e (z + l)) ((N.mul M.inv).opens j) := by
        apply (hChart (z + l) j).mpr
        rw [hθ, hθ']
        exact ⟨mul_ne_zero (mul_ne_zero hχ (Complex.exp_ne_zero _)) hn,
          mul_ne_zero (mul_ne_zero hχ' (Complex.exp_ne_zero _)) hm⟩
      rw [← hrep (z + l) j hj', ← hrep z j hj, hL l hl z j, hθ, hθ']
      have hExp : (B + -B') l z + (B + -B') l l / 2 =
          (B l z + B l l / 2) - (B' l z + B' l l / 2) := by
        change B l z + -(B' l z) + (B l l + -(B' l l)) / 2 = _
        ring
      rw [hExp, Complex.exp_sub]
      change _ = (χ l * (χ' l)⁻¹) * _ * _
      field_simp [Complex.exp_ne_zero]
  · intro i a z hi ha
    have hG := hrep z (i, a) ((hChart z (i, a)).mpr ⟨hi, ha⟩)
    rw [← hG]
    field_simp

set_option synthInstance.maxHeartbeats 200000 in
/-- Let N, M have theta coordinates θ, θ' of types (B, χ), (B', χ') for a full lattice L along a
holomorphic L-periodic e, and w trivialise N ⊗ M⁻¹. Then Riemann forms agree, χ = χ' on L,
and w_{ia}(e z) = c·exp((B(z,z) − B'(z,z))/2)·θ'_a(z)/θ_i(z) where both are non-zero, c
constant. -/
lemma riemannForm_eq_of_isFrame [IsFullRankLattice L] {w} (r : (N.mul M.inv).IsFrame w) (o : ∀ z,
  HolomorphicAt e z := by intro; apply (Uniformisation.immersive ..).1) (k : ∀ l ∈ L, ∀ z,
  e (z + l) = e z := by grind [atGeneric]) : B.riemannForm = B'.riemannForm ∧ (∀ l ∈ L, χ l =
  χ' l) ∧ ∃ c, ∀ i a z, θ z i ≠ 0 → θ' z a ≠ 0 → w (i, a) _ (e z) = c * exp ((B z z - B' z z) / 2) *
  θ' z a / θ z i := by
  have hp : ∀ᵉ (l ∈ L) (z) (i), w i _ (e (z + l)) = w i _ (e z) := by
    intro l hl z i
    rw [k l hl z]
  obtain ⟨G, hG, hcoord⟩ := h.exists_theta_of_isSection h' r.1 o hp
  have hG₀ (z : V) : G z ≠ 0 := by
    obtain ⟨⟨i, a⟩, hj⟩ := (N.mul M.inv).exists_landsIn (e z)
    have hu := isUnit_iff_ne_zero.mp (r.2 (i, a) _ (e z) hj)
    rw [mul_opens, inv_opens, landsIn_inf] at hj
    have hn := isUnit_iff_ne_zero.mp ((h.4 z i).1.mp hj.1)
    have hm := isUnit_iff_ne_zero.mp ((h'.4 z a).1.mp hj.2)
    intro hz
    exact hu (by simpa [hz] using hcoord i a z hn hm)
  have hAH : IsAppellHumbert (B + -B') (χ * χ'⁻¹) := h.2.add h'.2.neg
  obtain ⟨hR, hχ, hForm⟩ := hAH.eq_exp_of_ne_zero hG hG₀
  refine ⟨?_, ?_, G 0, ?_⟩
  · have hneg : (-B').riemannForm = -B'.riemannForm := by
      apply LinearMap.ext₂
      intro u v
      rw [riemannForm_def]
      change (-B' u v - -B' v u).im / (2 * Real.pi) = -B'.riemannForm u v
      rw [riemannForm_def]
      simp only [Complex.sub_im, Complex.neg_im]
      ring
    apply sub_eq_zero.mp
    simpa only [map_add, hneg, sub_eq_add_neg] using hR
  · intro l hl
    have hc : χ' l ≠ 0 := by
      intro hz
      simpa [hz] using h'.2.norm_eq_one l hl
    have he := hχ l hl
    change χ l * (χ' l)⁻¹ = 1 at he
    simpa using (mul_inv_eq_iff_eq_mul₀ hc).mp he
  · intro i a z hi ha
    rw [hcoord i a z hi ha, hForm z]
    change cexp ((B z z + -(B' z z)) / 2) * G 0 * θ' z a / θ z i = _
    rw [← sub_eq_add_neg, mul_comm (cexp _) (G 0)]
