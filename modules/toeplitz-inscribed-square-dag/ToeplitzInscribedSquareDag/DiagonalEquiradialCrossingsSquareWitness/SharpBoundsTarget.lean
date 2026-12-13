import ToeplitzInscribedSquareDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ToeplitzInscribedSquareDag.DiagonalEquiradialCrossingsSquareWitness


theorem equiradial_axes_square_ok : ToeplitzInscribedSquareDag.Specs.DiagonalEquiradialCrossingsSquareWitnessSpec := by
  intro γ _ h
  obtain ⟨r,a,b,c,d,hr,ha,ha',hb,hb',hc,hc',hd,hd',haγ,hbγ,hcγ,hdγ⟩ := h
  refine ⟨a,b,c,d,ha,ha',hb,hb',hc,hc',hd,hd',?_,?_⟩
  · intro e
    have h0 := congrFun e 0
    rw [haγ.1,hbγ.1] at h0
    exact hr h0
  · dsimp
    rw [haγ.1,haγ.2,hbγ.1,hbγ.2,hcγ.1,hcγ.2,hdγ.1,hdγ.2]
    constructor <;> constructor <;> linarith

end ToeplitzInscribedSquareDag.DiagonalEquiradialCrossingsSquareWitness
