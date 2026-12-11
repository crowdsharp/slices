import Lib.LocalGL.TaylorWiles.HeckeAlgebra
import New.Trace.LabelRigidity
import New.Selmer.LabelledColumns

/-! Set-up for this proof: records of the data and parameters of this proof, names for its objects.

This file: An auxiliary pair with apt labels c gives a `BaseLevel` of forms containing the image of
the idempotent of c. -/
seal Finset.univ Finset.sum Finset.prod

set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 150000

open Space

attribute [-simp] Set.Sum.elim_range

attribute [local simp] Finsupp.sum MonoidAlgebra.lift_apply Representation.asAlgebraHom_def
  twistedLabel

open Classical in
private theorem local_idempotent_ne_zero {I W : Type} [Fintype I]
    {G : I → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (∀ i, G i) W) (q : ∀ i, MonoidAlgebra ℂ (G i)) (u : W)
    (hu : u ≠ 0) (h : ρ.asAlgebraHom (piTensorElem q) u = u) (i : I) :
    Representation.asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) (q i) u ≠ 0 := by
  intro hzero
  exact hu (h.symm.trans (piTensorElem_apply_eq_zero (ρ := ρ) (x := q) (v := u) i hzero))

open Classical in
private theorem chosen_local_idempotent_ne_zero {P} {D : Data P} {r n : Type}
    [Fintype r] [Fintype n] (O : AuxPair D.E r n)
    (c : ∀ i, Polynomial (ResField (O.chosenPlace i)))
    (π : Representation ℂ (Gf D.E n) ↥((stdSpace D.E n).forms (O.κ, O.detExp)))
    (u : levelSpace π (levelOf O.placeAt (auxLevel O.toLevelPlaces O.incl)) O.levelChar)
    (hu : u ≠ 0) (h : (O.chosenGLRep π).asAlgebraHom (tupleIdem r c) u = u)
    (i : O.ChosenIndex) :
    Representation.asAlgebraHom ((O.chosenGLRep π).comp (MonoidHom.mulSingle
      (fun j : O.ChosenIndex ↦ GL r (ResField (O.chosenPlace j))) i))
      (labelIdem r (c i)) u ≠ 0 := by
  let W := levelSpace π (levelOf O.placeAt (auxLevel O.toLevelPlaces O.incl)) O.levelChar
  let G (j : O.ChosenIndex) := GL r (ResField (O.chosenPlace j))
  let ρG : Representation ℂ (∀ i, G i) ↥W := O.chosenGLRep π
  let q (j : O.ChosenIndex) : MonoidAlgebra ℂ (G j) := labelIdem r (c j)
  letI finiteChosenGroup (j : O.ChosenIndex) : Finite (G j) :=
    Finite.of_injective (fun g : G j ↦ g.1) Units.val_injective
  have hq : (piTensorElem q : MonoidAlgebra ℂ (∀ i, G i)) = tupleIdem r c := rfl
  have hAction := congrArg
    (fun a : MonoidAlgebra ℂ (∀ i, G i) ↦ ρG.asAlgebraHom a u) hq
  have hFixed : ρG.asAlgebraHom (piTensorElem q) u = u := hAction.trans h
  let groupChosen (j : O.ChosenIndex) : Group (G j) :=
    inferInstanceAs (Group (GL r (ResField (O.chosenPlace j))))
  let additiveW : AddCommGroup (↥W) := W.addCommGroup
  let moduleW : Module ℂ (↥W) := W.module
  have hAbstract := @local_idempotent_ne_zero O.ChosenIndex (↥W)
    inferInstance G groupChosen finiteChosenGroup additiveW moduleW ρG q u hu hFixed i
  exact hAbstract

private theorem local_product_label_one_block {E n r M V : Type}
    [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n] [Fintype r]
    [AddCommGroup V] [Module ℂ V]
    {w : FinPlace E} {hw : star w ≠ w} {e : r ↪ n} {b : n → Fin 2}
    {f : Gf E n → M → ℂ} {ψ : MulChar (ResField w) ℂ} {c : Polynomial (ResField w)}
    (σ : Representation ℂ (GL r (ResField w)) V) (u : V)
    (L : V →ₗ[ℂ] Gf E n → M → ℂ) (hL : Function.Injective L)
    (hIdem : σ.asAlgebraHom (labelIdem r c) u ≠ 0)
    (hType : HasParahoricType f hw e b ψ (1 : Fin 1 → MulChar (ResField w) ℂ)
      (fun g ↦ L (σ g u)))
    (hRoot : ¬ (c.scaleRoots (charName (faithfulChar (ResField w)) ψ).1).IsRoot 1) :
    HasProductLabel f hw (faithfulChar (ResField w)) (Fintype.card r)
      (c.scaleRoots (charName (faithfulChar (ResField w)) ψ).1)
      (1 : Fin 1 → MulChar (ResField w) ℂ) (fun j ↦ Fintype.card {i // b i = j.succ}) := by
  refine HasParahoricType.hasProductLabel (σ := σ) (y := u) (c := c) L hL hIdem hType
    (fun a b _ ↦ Subsingleton.elim a b) ?_
  intro j
  simpa only [Pi.one_apply, map_one, Units.val_one] using hRoot

/-- For apt c and auxiliary Q, some `BaseLevel` over the integers of ℚ̄_ℓ contains im e_c, with
Mk·e_c preserving integrality (Mk = `Data.chosenGroupOrder`, e_c = `tupleProj`);
its eigensystems at finite levels u off `badPlaces` D ℓ give
normalised representations R that are `IsLabelledColumn` of one jump type, with (R − a)(R − 1) = 0
on inertia above Q ∪ Q̄, a the avatar of ϑ⁻¹. -/
lemma exists_baseLevel {ℓ} [ThePrime ℓ] [PadicIso ℓ] {P} {D : Data P} {r n} [Fintype r] [Fintype n]
  {O : AuxPair _ r n} [Nonempty n] {ϑ c} (h : IsApt O c ϑ) (hQ : IsAuxiliary (badPlaces D ℓ) ϑ.Q) :
  ∃ J, ∃ B : BaseLevel _ _ D.chosenGroupOrder, (∀ y ∈ (tupleProj O c).range, y.toSmoothForm ∈
  B.formsOfLevel ![]) ∧ (∀ y, y.toSmoothForm ∈ BaseLevel.ellIntegralForms → D.chosenGroupOrder •
  (tupleProj O c y).toSmoothForm ∈ BaseLevel.ellIntegralForms) ∧ ∀ K [Finite K] u,
  (∀ k, u k ∉ badPlaces D ℓ) → ∀ x ∈ B.Eigensystem (J := K) u, let R := normalisedRep O x.galRep;
    IsLabelledColumn O O.rankDiff J (twistedLabel O c · * (.X - 1) ^ O.rankDiff) (.conjClosure ϑ.Q ∪
    (Set.range u).conjClosure) R ∧ ∀ g ∈ inertiaAbove (.conjClosure ϑ.Q),
    ((R g).1 - ϑ.invAvatar g • 1) * ((R g).1 - 1) = 0 := let π :=
    ((stdSpace _ n).formTranslation (O.κ, O.detExp)).comp (Gf.componentOn n O.places.toFinset)
  have hπ {k} (h : k ∈ Gf.supportedOn n O.places) : π k = formTranslation _ _ k :=
    congrArg (formTranslation ..) (Gf.ext (by simp_all))
  let ρ := (O.chosenGLRep π).asAlgebraHom (tupleIdem r c)
  have hρ (u : levelSpace π (levelOf O.placeAt (auxLevel O.toLevelPlaces O.incl)) O.levelChar) :
      (ρ u).1 = ∑ x ∈ (tupleIdem r c).coeff.support,
        (tupleIdem r c).coeff x •
          (∏ i, O.ψ (O.chosenPlace i) (x i).1.det) •
            π (liftResidue ((firstBlockHom O.toLevelPlaces O.incl) x)).1 u.1 := by
    simp [ρ, AuxPair.chosenGLRep, levelRep] <;> rfl
  let j (y : O.FormV) : levelSpace π _ O.levelChar := ⟨y.toSmoothForm, fun k ↦
    congr(⟨$(levelSpace_levelOf_apply y.2 ⟨_, Gf.componentOn_mem_Kf (levelOf_le_Kf k.2)⟩ _ (funext
    fun j ↦ (Kf.reduceAt _).div_mem_ker_iff.1 (Kf.reduceAt_eq_one_of_atPlace (by simp)))), _⟩)⟩
  have hj y : (ρ (j y)).1 = (tupleProj O c y).toSmoothForm := by
    simp [hρ, tupleProj, AuxPair.groupAlgAction, hπ (liftResidue_mem_supportedOn _)]; rfl
  ⟨_, (⟨_, (ρ.eqLocus 1).map (Submodule.subtype _), fun T hT _ ⟨u, e, a⟩ ↦
    a ▸ ⟨⟨_, map_mem_levelSpace_of_commute u.2 (hT ⟨_, levelOf_le_Kf ·.2⟩)⟩, Subtype.ext (by
    have hComm (v : O.ChosenGL r) :
        T (π (liftResidue ((firstBlockHom O.toLevelPlaces O.incl) v)).1 u.1) =
          π (liftResidue ((firstBlockHom O.toLevelPlaces O.incl) v)).1 (T u.1) := by
      simpa only [π, MonoidHom.comp_apply, _root_.mul_apply_eq_comp] using
        DFunLike.congr_fun (hT (liftResidue ((firstBlockHom O.toLevelPlaces O.incl) v))).eq.symm u.1
    simpa [hρ, hComm, -Set.coe_toFinset, -Set.toFinset_range] using congr(T $e)), rfl⟩, ⟨_, _, isOpen_levelOf, Submodule.map_subtype_le ..⟩,
    D.card_classAut_dvd_chosenGroupOrder h.card_le le_rfl⟩ : BaseLevel ..), fun y m ↦ ⟨⟨j y,
    Subtype.ext ((hj y).trans congr($(IsApt.tupleProj_eq_self_of_mem_range m).toSmoothForm)), rfl⟩,
    fun k ↦ .trans congr(⟨$(y.algFormRep_eq_self_of_mem
    (inf_trivialOn_le_levelOf ⟨Gf.componentOn_mem_Kf (levelOf_le_Kf k.2), by simp_all⟩)), _⟩)
    (one_smul ..).symm⟩, fun y hy x m ↦ (h.1 ▸ D.card_GL_dvd_chosenGroupOrder (h.rank_le.1.trans
    (D.nat_le_of_hasLogBound (e := by
        clear_aux_decl
        clear * - D
        obtain ⟨hc, hN, hd, _⟩ := Data.c_ge (P := P)
        obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.scale
        have hX : 0 < D.logX := by linarith only [hc, h₁, h₂]
        have hX₁ : 0 < D.logX₁ := by linarith only [hX, h₃]
        have hB : 0 < D.logB := by linarith only [hX₁, h₄]
        have hLog := Real.log_le_self hB.le
        norm_num [max_def]
        first
        | (try split_ifs) <;> linarith
        | left; (try split_ifs) <;> linarith
        | right; (try split_ifs) <;> linarith))) : .card (O.ChosenGL r) ∣ D.chosenGroupOrder).elim fun t e
    i ↦ by simpa [← hj, hρ, e, Finset.mul_sum, mul_assoc, mul_left_comm _ (t :
    ℂ)] using! (sum_mem fun g _ ↦ mul_mem (by simp) (mul_mem (norm_le_one_of_isIntegral ιℓ.toRingHom
    ((isCentralProj_tupleIdem c).isChar.isIntegral g)) (mul_mem
    (ιℓ.toRingHom.isOfFinOrder (O.isOfFinOrder_prod_psi_det g)).norm_eq_one.le
    (hy _ (mul_mem m (Kf_le_localLevel (Gf.componentOn_mem_Kf (by simp)))) i)))), by
  rintro _ _ U hX x ⟨_, ⟨b, hf⟩, h₀⟩
  obtain ⟨⟨u, a, rfl⟩, he, hR⟩ := hf.1, x.isEigenform b h₀, x.attached_galRep b h₀
  have A j k := hπ (Gf.supportedOn_mono (by simp) (atSplit_mem_supportedOn (O.apart.2 j j) k))
  have hType i := D.hasParahoricType_chosenGLRep (O := O) (π := π) (u := u) (i := i)
    (v := O.isConjApart_chosenPlace.2 i i) (f := u.1.1) (fun k ↦ by
      let a := atSplit (O.isConjApart_chosenPlace.2 i i) k
      have hAt : a ∈ Gf.supportedOn n O.places :=
        Gf.supportedOn_mono (by simp) (atSplit_mem_supportedOn (O.apart.2 (.inl i) (.inl i)) k)
      change (π a u.1).1 = rightRegular ℂ _ _ a u.1.1
      exact congrArg (fun T ↦ (T u.1).1) (hπ hAt))
  let F := (stdSpace D.E n).forms (O.κ, O.detExp)
  let V := levelSpace π (levelOf O.placeAt (auxLevel O.toLevelPlaces O.incl)) O.levelChar
  let L : ↥V →ₗ[ℂ] (Gf D.E n → WeylIndex n O.κ → ℂ) := F.subtype ∘ₗ V.subtype
  have hL : Function.Injective L := F.subtype_injective.comp V.subtype_injective
  set_option maxHeartbeats 1200000 in
  let ρG : Representation ℂ (O.ChosenGL r) ↥V := O.chosenGLRep π
  set_option maxHeartbeats 1200000 in
  let put (i : O.ChosenIndex) : GL r (ResField (O.chosenPlace i)) →* O.ChosenGL r :=
    MonoidHom.mulSingle (fun j : O.ChosenIndex ↦ GL r (ResField (O.chosenPlace j))) i
  set_option maxHeartbeats 1200000 in
  let ρi (i : O.ChosenIndex) : Representation ℂ (GL r (ResField (O.chosenPlace i))) ↥V :=
    ρG.comp (put i)
  have hEq : ρ u = (1 : Module.End ℂ ↥V) u :=
    (LinearMap.mem_eqLocus (x := u) (f := ρ) (g := (1 : Module.End ℂ ↥V))).1 a
  have ha : ρG.asAlgebraHom (tupleIdem r c) u = u := hEq.trans rfl
  have hu : u ≠ 0 := fun e ↦ h₀ (congrArg V.subtype e)
  have hElem (i : O.ChosenIndex) : Representation.asAlgebraHom (ρi i) (labelIdem r (c i)) u ≠ 0 :=
    chosen_local_idempotent_ne_zero (P := P) (D := D) (r := r) (n := n) O c π u hu ha i
  let blocks (t : n) : Fin 2 := if t ∈ Set.range O.incl then 0 else 1
  have hProduct (i : O.ChosenIndex) :
      HasProductLabel u.1.1 (O.isConjApart_chosenPlace.2 i i)
        (faithfulChar (ResField (O.chosenPlace i))) (Fintype.card r) (twistedLabel O c i)
        (1 : Fin 1 → MulChar (ResField (O.chosenPlace i)) ℂ)
        (fun j ↦ Fintype.card {t // blocks t = j.succ}) := by
    have hRoot : ¬ (twistedLabel O c i).IsRoot 1 := h.isLabel_twistedLabel i
    exact local_product_label_one_block
      (E := D.E) (n := n) (r := r) (M := WeylIndex n O.κ) (V := ↥V)
      (w := O.chosenPlace i) (hw := O.isConjApart_chosenPlace.2 i i) (e := O.incl)
      (b := blocks) (f := u.1.1) (ψ := (O.ψ (O.chosenPlace i))⁻¹) (c := c i)
      (ρi i) u L hL (hElem i) (hType i) hRoot
  let S : Set (FinPlace D.E) := (↑ϑ.Q : Set _).conjClosure ∪ (Set.range U).conjClosure
  have hColumn := isLabelledColumn_of_hasProductLabel (S := S) (s := 1)
    (c := twistedLabel O c) h u.1.2 he hR (fun v m k g ↦
      congr($(And.elim levelSpace_le_sphericalAt
        (by simp; clear * - m k hX h hQ; grind [(h.1 ▸
          Subtype.range_coe : Set.range O.twistPlace = ϑ.Q)])
        (BaseLevel.formsOfLevel_le_levelSpace hf) g))) hProduct
  have hTwisted := hColumn.twist_avatar (b := O.rankDiff) (.inv (μ := O.a))
    (-(Fintype.card r : ℤ)) 0 (by clear * -; grind only [O.rank_lt]) h (by simp)
  refine ⟨?_, ?_⟩
  · simpa [S] using! hTwisted
  · set_option backward.isDefEq.respectTransparency false in
      refine normalisedRep_quadratic_on_inertia h hQ he hR fun i ↦
        ⟨?_, fun k _ a _ ↦ congr($(A _ _ ▸ levelSpace_levelOf_apply u.2 _ ⟨_,
          (Subgroup.mulSingle_mem_pi ..).2 fun _ ↦ (mem_rangeParabolic_iff _).2 fun _ _ _ ↦
          a ?_⟩ (reduceFamily_atSplit ..)).1).trans ?_⟩ <;> open Calc in simp +contextual [*,
        AuxPair.auxLevelChar, Fintype.prod_eq_single i, MulChar.one_apply, ite_eq_iff]
      rw [← Matrix.det_submatrix_equiv_self (O.incl.toEquivRange.trans (.subtypeEquivProp
        (by open Calc in simp)))]; rfl⟩
