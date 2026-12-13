import DedekindArtinHolomorphyDag.Specs

open scoped Classical

namespace DedekindArtinHolomorphyDag.RingEquivDedekindQuotientInvarianceAdapter


theorem ring_equiv_dedekind_inv_ok : DedekindArtinHolomorphyDag.Specs.RingEquivDedekindQuotientInvarianceAdapterSpec := by
  intro K L _ _ _ _ ⟨e⟩ ⟨F, hF, hK⟩
  let r := NumberField.RingOfIntegers.mapRingEquiv e
  let a := r.idealComapOrderIso.symm
  have hn (I : Ideal (NumberField.RingOfIntegers K)) :
      Ideal.absNorm (a I) = Ideal.absNorm I := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I (a I) r rfl).toEquiv).symm
  have hz (s : ℂ) : NumberField.dedekindZeta K s = NumberField.dedekindZeta L s := by
    unfold NumberField.dedekindZeta
    congr 1
    funext n
    let iso : {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = n} ≃
        {J : Ideal (NumberField.RingOfIntegers L) // Ideal.absNorm J = n} :=
      a.toEquiv.subtypeEquiv (fun I => by change (Ideal.absNorm I = n) ↔ (Ideal.absNorm (a I) = n); rw [hn])
    exact_mod_cast Nat.card_congr iso
  exact ⟨F, hF, fun s hs => (hK s hs).trans (hz s)⟩

end DedekindArtinHolomorphyDag.RingEquivDedekindQuotientInvarianceAdapter
