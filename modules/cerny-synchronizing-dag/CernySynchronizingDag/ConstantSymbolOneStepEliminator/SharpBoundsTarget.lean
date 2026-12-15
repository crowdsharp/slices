import CernySynchronizingDag.Specs

namespace CernySynchronizingDag.ConstantSymbolOneStepEliminator

open Specs

theorem constant_symbol_cerny_ok : ConstantSymbolOneStepEliminatorSpec := by
  rintro n k δ hn ⟨a, qstar, ha⟩
  refine ⟨1, fun _ => a, qstar, ?_, ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · intro q
    simpa [List.ofFn_succ] using ha q

#print axioms constant_symbol_cerny_ok

end CernySynchronizingDag.ConstantSymbolOneStepEliminator
