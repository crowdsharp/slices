import FermatCompositesDag.Specs

open scoped Classical

namespace FermatCompositesDag.EulerF5AndLandryF6CompositeWitness


theorem euler_f5_landry_f6_ok : FermatCompositesDag.Specs.EulerF5AndLandryF6CompositeWitnessSpec := by
  have h5 : 641 ∣ Specs.fermatNum 5 := ⟨6700417, rfl⟩
  have h6 : 274177 ∣ Specs.fermatNum 6 := ⟨67280421310721, rfl⟩
  refine ⟨h5, ?_, h6, ?_⟩
  · intro hp
    exact (hp.eq_one_or_self_of_dvd 641 h5).elim (by decide) (by decide)
  · intro hp
    exact (hp.eq_one_or_self_of_dvd 274177 h6).elim (by decide) (by decide)

end FermatCompositesDag.EulerF5AndLandryF6CompositeWitness
