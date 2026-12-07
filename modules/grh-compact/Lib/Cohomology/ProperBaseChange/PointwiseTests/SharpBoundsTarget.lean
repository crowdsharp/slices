import Lib.Cohomology.ProjectiveLine.LineChernClass
import Lib.Cohomology.ProperBaseChange.FieldExtension

set_option maxHeartbeats 4000000

/-! Part of: Proper base change; invariance under extension of algebraically closed fields (known
result; see Lib.Cohomology.ProperBaseChange.ProperBaseChange).

This file: Proper base change with supports: classes detected on geometric points, field-extension
invariance. -/

open AddEquiv CategoryTheory CommRingCat Function Ideal projLine MonoidalCategory

lemma isProperOver_projLinePow ι :
  IsProperOver ((zIsInitial.op.isTerminalObj uliftCoyoneda _).from (projLinePow ι)) := ⟨fun _ x y ↦
  ⟨⨆ i, span {HSub.hSub.uncurry (unimodularRow (x i) * (unimodularRow (y i)).swap)}, fun _ f ↦
  funext_iff.trans ((forall_congr' fun i ↦ ULift.up_inj.trans ((x i).1.out_eq ▸ (y i).1.out_eq ▸ by
  simp [Quotient.eq, projLineSetoid, unimodularRow])).trans iSup_le_iff.symm)⟩,
  of (FreeCommRing _), fun i ↦ ⟨⟦⟨.of (Sum.inl i), .of (.inr i)⟩⟧⟩, fun O x _ ↦ by
  choose u v e using fun i ↦ (x i).1.ind (motive := (∃ u v : O, ⟦⟨u, v⟩⟧ = ·)) fun a ↦ by
    obtain ⟨c, _⟩ | ⟨c, _⟩ := le_total (O.valuation a.2) ⟦_⟧ <;>
      [use 0, c; use c - 1, 1] <;> simp [Quotient.eq, projLineSetoid] <;> tauto
  use ofHom (FreeCommRing.lift (Sum.elim u v)), congr((⟨$(e · ▸ by simp)⟩))⟩

variable {A} [CommRing A] {D} [Category D] (g : D ⥤ TestOver A) {X} (I :
  IdealFamily (elementsProj (X ⊗ reprBy (of A)))) {ℓ : ℕ}

/-- For a test c over A and a prime P of c, the map of tests over A from c to its residue field
at P, as an object under c. -/
def residueTest (c : TestOver A) (P : PrimeSpectrum c.1) : Under c :=
  .mk (Y := ⟨.of A P.1.ResidueField, have := (c.2.exists_valuationSubring_atPrime
    P).1; isTest_of_preValuationRing⟩) ⟨CommAlg.homOfRingHom (algebraMap ..) (by tauto)⟩

/-- Each class in Extⁿ(ℤ[Hom(c, g(−))], F), c a test, vanishes at the residue fields of an open
set of primes, all primes only if zero; and maps of field tests induce bijections on these
groups. -/
def IsDetectedAtPoints F := (∀ c n x, let z := {P | H.map F (freeAb.map
    (g.whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}; IsOpen z ∧ (z = .univ → x = 0)) ∧ ∀ V
  k (φ : V ⟶ k), IsField V.1 → IsField k.1 → IsCohomEquiv F (freeAb.map (g.whiskerLeft (reprMap φ)))

/-- From ideals I indexed by the points of X × Spec A in rings, the family assigning to a test B
over A and x ∈ X(B) the ideal of I at x and the structure map A → B. -/
def IdealFamily.pullToTests : IdealFamily (ringOf (testOfPoint A X)) :=
  I.whisker (sectionLift (ringOf (testOfPoint A X))
  ⟨(·.2, ⟨ofHom _⟩), fun f ↦ congr(⟨$(f.2), ⟨ofHom $(f.1.1.1.comp_algebraMap)⟩⟩)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Proper base change: ℓ invertible in A, X proper over ℤ. On pairs (test over A, point of X),
if β from locally constant ℤ/ℓ-valued functions to F is bijective where I vanishes, and this
locus is dense for F, then F satisfies `IsDetectedAtPoints`. -/
lemma IdealFamily.isDetectedAtPoints_of_proper (I : IdealFamily _) [InvertsPrime A ℓ] {p} (hX :
  @IsProperOver X ⟨ℤ⟩ p) {F} (β : locConstAlong (testOfPoint A X) ⟶ F) (hβ : ∀ a,
  I.pullToTests.I a = ⊥ → Bijective (β a)) (hΓ : IsCohomDense F I.pullToTests.botLocus) :
  IsDetectedAtPoints (testOfPoint A X) F := let W : Subfunctor (baseChangeOf p (zIsInitial.to (of A))) :=
    ⟨fun C ↦ {x | I.I (.mk (obj := C) x.1) = ⊥}, by
      intro C D f x hx
      let a : (X ⊗ reprBy (of A)).Elements := .mk (obj := C) x.1
      let b : (X ⊗ reprBy (of A)).Elements :=
        .mk (obj := D) ((baseChangeOf p (zIsInitial.to (of A))).map f x).1
      let j : a ⟶ b := ⟨f, rfl⟩
      change I.I b = ⊥
      rw [← I.2 j, show I.I a = ⊥ from hx, Ideal.map_bot]⟩
  have ⟨h, T, a, ha⟩ := hX.baseChange _
  let s := W.ι ≫ fibreProd.snd ..
  have k {C} f := @I.2 ⟨a.1⟩ (.mk (obj := C) ((baseChangeOf ..).map f a).1) ⟨f, rfl⟩
  have hs : IsProperOver s := ⟨(by convert h · ·.1 ·.1; exact Subtype.ext_iff), _, ⟨_, (k (ofHom
    _)).symm.trans (map_quotient_self _)⟩, fun O z i ↦ (ha O z.1 i).elim fun u e ↦ ⟨ofHom
    (Ideal.Quotient.lift _ _ fun _ b ↦ Subtype.ext (((k _).trans (e ▸ z.2)).le (le_comap_map b))),
    Subtype.ext ((Functor.map_comp_apply ..).symm.trans e)⟩⟩
  let κ : Comparison (locConstCoeff _) F := ⟨_ ⋙ TestOver.toTest A, β⟩
  let u c : (I.pullToTests.botLocus.preimage (toUnit (testOfPoint A X ⋙ reprBy c))).toFunctor ⟶ κ.φ
    ⋙ testIncl ⋙ baseChangeOf s (ofHom (algebraMap A c.1)) := ⟨fun d ↦ ↾fun x ↦ by
      let q : (baseChangeOf p (zIsInitial.to (of A))).obj (testIncl.obj (κ.φ.obj d)) :=
        ⟨(d.2, ⟨ofHom (algebraMap A d.1.1)⟩), ULift.up_inj.2 (zIsInitial.hom_ext _ _)⟩
      have hq : q ∈ W (testIncl.obj (κ.φ.obj d)) := by
        change I.pullToTests.I d = ⊥
        exact x.2
      refine ⟨(⟨q, hq⟩, ⟨ofHom x.1.1.1.1.toRingHom⟩), ?_⟩
      exact ULift.up_inj.2 (congrArg CommRingCat.ofHom x.1.1.1.1.comp_algebraMap.symm), fun _ _ f ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    symm
    apply baseChangeOf.ext
    · exact Subtype.ext (baseChangeOf.ext f.2 f.1.1.1.2)
    · intro r
      rfl⟩
  have t c := Comparison.HasUnivPoints.isBijective (u :=
    u c) fun T y ↦ let : Algebra A T.1 := y.1.1.1.1.2.1.1.toAlgebra
    ⟨.mk (obj := (⟨CommAlgCat.of A T.1, T.2⟩ : TestOver A)) y.1.1.1.1.1, ⟨⟨⟨CommAlgCat.ofHom ⟨_, (congr($(y.2).1.1 ·).symm)⟩⟩⟩, y.1.1.2⟩,
      𝟙 T, .symm
      (Functor.map_id_apply ..), (fun d z f k ↦ by
        let j : (⟨CommAlgCat.of A T.1, T.2⟩ : TestOver A) ⟶ d.obj :=
          ⟨CommAlg.homOfRingHom (testIncl.map f).hom (congr($k.1.1.1.1.2.1.1 ·).symm)⟩
        refine ⟨⟨j, ?_⟩, ⟨?_, rfl⟩, ?_⟩
        · change X.map (testIncl.map f) y.1.1.1.1.1 = d.val
          exact congr($k.1.1.1.1.1).symm
        · apply Subtype.ext
          apply ULift.up_inj.2
          change (_ : _ ⟶ (testOfPoint A X).obj d) = _
          ext a
          exact congr($k.symm.1.2.1.1 a)
        · intro g e
          ext a
          exact congr($(e.2) a)), .comp (hβ _ y.1.1.2) bijective_id⟩
  let e {c n} := (ofBijective _ ((hΓ.preimage _).isCohomEquiv n)).trans (ofBijective _ (t c n)).symm
  have w {c k : TestOver A} (φ : c ⟶ k) (n : ℕ) x :
      HV.map _ (baseChangeTransition s ((ringOf (𝟭 _)).map φ)
        (a := ofHom (algebraMap A c.1)) (b := ofHom (algebraMap A k.1))
        (hom_ext φ.1.1.comp_algebraMap)) n (e x) = e _ := by
    apply (t k n).1
    refine (κ.map_pull_eq_pull_map (a := freeAbMap (u c)) (a' := freeAb.map
      (Subfunctor.fromPreimage _ (Functor.whiskerLeft _ (reprMap φ)))) (w := ?_) n _).symm.trans ?_
    · exact freeAb.hom_ext (fun _ _ ↦ rfl)
    · simp [e, H.map_map, -Functor.map_comp]
      rfl
  ⟨(fun c n x ↦ by
    have hZ := hs.isOpen_zero_set_and_eq_zero InvertsPrime.isUnit_prime ⟨of c.1, c.2⟩
      (a := ofHom (algebraMap A c.1)) (n := n) (x := e x)
    let Z : Set (PrimeSpectrum c.1) := {P |
      HV.map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom (algebraMap c.1 P.1.ResidueField))
        (a := ofHom (algebraMap A c.1)) rfl) n (e x) = 0}
    change IsOpen Z ∧ (Z = Set.univ → e x = 0) at hZ
    let Y : Set (PrimeSpectrum c.1) := {P | H.map F (freeAb.map
      ((testOfPoint A X).whiskerLeft (reprMap (residueTest c P).hom))) n x = 0}
    change IsOpen Y ∧ (Y = Set.univ → x = 0)
    have hYZ : Y = Z := Set.ext fun P ↦ by
      change _ = 0 ↔ _
      rw [← e.map_eq_zero_iff]
      have hP := w (residueTest c P).hom n x
      change HV.map ⟨ZMod ℓ⟩ (baseChangeTransition s (ofHom (algebraMap c.1 P.1.ResidueField))
        (a := ofHom (algebraMap A c.1)) rfl) n (e x) = _ at hP
      simpa only [Z, Set.mem_setOf_eq, hP]
    rw [hYZ]
    exact ⟨hZ.1, fun h ↦ e.map_eq_zero_iff.1 (hZ.2 h)⟩), fun V k φ a b n ↦
    (Comparison.bijective_iff_of_comm_sq (w φ n) e.bijective e.bijective).2
    (hs.isCohomEquiv_field_extension InvertsPrime.isUnit_prime _ a b V.2.1 k.2.1 n)⟩
