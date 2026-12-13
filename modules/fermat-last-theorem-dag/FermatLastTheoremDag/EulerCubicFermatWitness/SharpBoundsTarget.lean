import FermatLastTheoremDag.Specs
import Mathlib.NumberTheory.FLT.Three

open scoped Classical

namespace FermatLastTheoremDag.EulerCubicFermatWitness


theorem euler_cubic_fermat_ok : FermatLastTheoremDag.Specs.EulerCubicFermatWitnessSpec := by
  intro a b c ha hb hc
  exact fermatLastTheoremThree a b c (Nat.ne_of_gt ha) (Nat.ne_of_gt hb) (Nat.ne_of_gt hc)

end FermatLastTheoremDag.EulerCubicFermatWitness
