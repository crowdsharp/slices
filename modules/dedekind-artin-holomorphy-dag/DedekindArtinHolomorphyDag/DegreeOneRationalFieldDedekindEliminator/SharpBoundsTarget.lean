import DedekindArtinHolomorphyDag.Specs
import Mathlib.NumberTheory.LSeries.Dirichlet

namespace DedekindArtinHolomorphyDag.DegreeOneRationalFieldDedekindEliminator

open NumberField

private theorem card_ideal_norm (K : Type) [Field K] [NumberField K]
    (h : Module.finrank ℚ K = 1) (n : ℕ) :
    Nat.card {I : Ideal (RingOfIntegers K) // Ideal.absNorm I = n} = 1 := by
  classical
  let e := AlgEquiv.ofBijective (Algebra.ofId ℚ K)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h)
  let eZ : ℤ ≃+* RingOfIntegers K :=
    Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  have hcast : Function.Surjective (Int.castRingHom (RingOfIntegers K)) := by
    intro x
    obtain ⟨z, hz⟩ := eZ.surjective x
    refine ⟨z, ?_⟩
    change (z : RingOfIntegers K) = x
    exact (map_intCast eZ z).symm.trans hz
  let : IsPrincipalIdealRing (RingOfIntegers K) :=
    IsPrincipalIdealRing.of_surjective _ hcast
  have hnorm (k : ℕ) : (Ideal.span {(k : RingOfIntegers K)}).absNorm = k := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h, pow_one]
  let J : {I : Ideal (RingOfIntegers K) // Ideal.absNorm I = n} :=
    ⟨Ideal.span {(n : RingOfIntegers K)}, hnorm n⟩
  let : Unique {I : Ideal (RingOfIntegers K) // Ideal.absNorm I = n} := by
    refine ⟨⟨J⟩, ?_⟩
    intro I
    apply Subtype.ext
    change I.val = Ideal.span {(n : RingOfIntegers K)}
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I.val
    obtain ⟨z, hz⟩ := hcast a
    change (z : RingOfIntegers K) = a at hz
    have hspan : I.val = Ideal.span {(z.natAbs : RingOfIntegers K)} := by
      rw [ha, ← hz]
      change Ideal.span {(z : RingOfIntegers K)} = Ideal.span {(z.natAbs : RingOfIntegers K)}
      rcases Int.natAbs_eq z with hz' | hz'
      · have hz'' := congrArg (fun k : ℤ => (k : RingOfIntegers K)) hz'
        rw [Int.cast_natCast] at hz''
        rw [hz'']
      · have hz'' := congrArg (fun k : ℤ => (k : RingOfIntegers K)) hz'
        rw [Int.cast_neg, Int.cast_natCast] at hz''
        rw [hz'', Ideal.span_singleton_neg]
    have hsize := I.property
    rw [hspan, hnorm] at hsize
    rw [hspan, hsize]
  exact Nat.card_unique

theorem deg1_rat_dedekind_quot_ok : Specs.DegreeOneRationalFieldDedekindEliminatorSpec := by
  intro K _ _ h
  refine ⟨fun _ => 1, differentiable_const _, ?_⟩
  intro s hs
  rw [mul_one, ← LSeries_one_eq_riemannZeta hs, NumberField.dedekindZeta]
  apply LSeries_congr _ s
  intro n _
  simp [card_ideal_norm K h n]

end DedekindArtinHolomorphyDag.DegreeOneRationalFieldDedekindEliminator
