import DedekindArtinHolomorphyDag.Specs
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace DedekindArtinHolomorphyDag.DegreeOneRationalFieldDedekindEliminator

open Specs NumberField
open scoped NumberField

private theorem absNorm_preserved {A B : Type*} [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain B] [Infinite A] [Infinite B]
    (e : A ≃+* B) (I : Ideal A) :
    Ideal.absNorm (I.map e) = Ideal.absNorm I := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map e) e rfl).symm.toEquiv

private theorem norm_fiber_card_one (K : Type*) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 1) (n : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} = 1 := by
  let E : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K)
    (Module.Free.bijective_algebraMap_of_finrank_eq_one h)
  let e := (RingOfIntegers.mapRingEquiv E.symm).trans Rat.ringOfIntegersEquiv
  let eI := e.idealComapOrderIso.symm
  have hnorm (I : Ideal (𝓞 K)) : Ideal.absNorm (eI I) = Ideal.absNorm I :=
    absNorm_preserved e I
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · refine ⟨fun I J => Subtype.ext (eI.injective ?_)⟩
    have hI := Int.ideal_span_absNorm_eq_self (eI I.val)
    have hJ := Int.ideal_span_absNorm_eq_self (eI J.val)
    rw [hnorm I.val, I.property] at hI
    rw [hnorm J.val, J.property] at hJ
    exact hI.symm.trans hJ
  · let I := eI.symm (Ideal.span ({(n : ℤ)} : Set ℤ))
    have hI := hnorm I
    rw [eI.apply_symm_apply] at hI
    exact ⟨⟨I, by simpa using hI.symm⟩⟩

theorem deg1_rat_dedekind_quot_ok : DegreeOneRationalFieldDedekindEliminatorSpec := by
  intro K _ _ hK
  refine ⟨fun _ => 1, differentiable_const _, ?_⟩
  intro s hs
  rw [mul_one, ← LSeries_one_eq_riemannZeta hs, NumberField.dedekindZeta]
  symm
  apply LSeries_congr
  intro n _
  rw [norm_fiber_card_one K hK n]
  rfl

#print axioms deg1_rat_dedekind_quot_ok

end DedekindArtinHolomorphyDag.DegreeOneRationalFieldDedekindEliminator
