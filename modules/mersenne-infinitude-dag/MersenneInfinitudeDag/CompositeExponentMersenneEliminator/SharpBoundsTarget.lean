import MersenneInfinitudeDag.Specs
import Mathlib.NumberTheory.LucasLehmer

open scoped Classical

namespace MersenneInfinitudeDag.CompositeExponentMersenneEliminator


theorem composite_exp_mersenne_ok : MersenneInfinitudeDag.Specs.CompositeExponentMersenneEliminatorSpec := by
  intro n h
  exact Nat.Prime.of_mersenne h

end MersenneInfinitudeDag.CompositeExponentMersenneEliminator
