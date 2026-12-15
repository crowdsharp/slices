import CramerRaoFisherDag.Specs

open scoped Classical

namespace CramerRaoFisherDag.ScoreDivisionCancellationAdapter


theorem score_div_cancel_ok : CramerRaoFisherDag.Specs.ScoreDivisionCancellationAdapterSpec := by
  intro px dpx tx mu hp
  rw [mul_assoc, div_mul_cancel₀ _ hp.ne']

end CramerRaoFisherDag.ScoreDivisionCancellationAdapter
