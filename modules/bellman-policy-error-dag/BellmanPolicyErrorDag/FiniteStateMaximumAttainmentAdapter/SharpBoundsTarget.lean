import BellmanPolicyErrorDag.Specs
import Mathlib.Data.Finset.Max

namespace BellmanPolicyErrorDag.FiniteStateMaximumAttainmentAdapter

theorem fin_state_max_attain_ok : Specs.FiniteStateMaximumAttainmentAdapterSpec := by
  intro S Δ hS
  have hnonempty : (Finset.univ : Finset (Fin S)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image Finset.univ Δ hnonempty
  exact ⟨s, fun t => hs t (Finset.mem_univ _)⟩

end BellmanPolicyErrorDag.FiniteStateMaximumAttainmentAdapter

#print axioms BellmanPolicyErrorDag.FiniteStateMaximumAttainmentAdapter.fin_state_max_attain_ok
