import FermatCompositesDag.Specs

open scoped Classical

namespace FermatCompositesDag.F7AndF8ExplicitFactorWitness


theorem f7_f8_explicit_factors_ok : FermatCompositesDag.Specs.F7AndF8ExplicitFactorWitnessSpec := by
  have h7 : 59649589127497217 ∣ Specs.fermatNum 7 := ⟨5704689200685129054721, rfl⟩
  have h8 : 1238926361552897 ∣ Specs.fermatNum 8 := ⟨93461639715357977769163558199606896584051237541638188580280321, rfl⟩
  refine ⟨h7, ?_, h8, ?_⟩
  · intro hp
    exact (hp.eq_one_or_self_of_dvd 59649589127497217 h7).elim (by decide) (by decide)
  · intro hp
    exact (hp.eq_one_or_self_of_dvd 1238926361552897 h8).elim (by decide) (by decide)

end FermatCompositesDag.F7AndF8ExplicitFactorWitness
