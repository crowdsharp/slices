import FkgLatticeCorrelationDag.Specs
import Mathlib.Data.Fin.Tuple.Basic

open scoped Classical

namespace FkgLatticeCorrelationDag.SliceAndAverageMonotonicityAdapter


theorem slice_avg_mono_ok : FkgLatticeCorrelationDag.Specs.SliceAndAverageMonotonicityAdapterSpec := by
  intro m f monotone
  have hslice (b : Bool) (u v : Fin m → Bool)
      (huv : ∀ j, u j = true → v j = true) : f (Fin.cons b u) ≤ f (Fin.cons b v) := by
    apply monotone
    intro i
    refine Fin.cases (by simp) (fun j => ?_) i
    simpa only [Fin.cons_succ] using huv j
  refine ⟨fun z => monotone _ _ (fun i => ?_), fun u v h => ?_⟩
  · refine Fin.cases (by simp) (fun j => by simp) i
  · exact add_le_add (hslice false u v h) (hslice true u v h)

end FkgLatticeCorrelationDag.SliceAndAverageMonotonicityAdapter
