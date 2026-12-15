import RyserHypergraphDag.Specs

open scoped Classical

namespace RyserHypergraphDag.NonemptyHypergraphMatchingPositivityAdapter


theorem nonempty_matching_pos_ryser_ok : RyserHypergraphDag.Specs.NonemptyHypergraphMatchingPositivityAdapterSpec := by
  intro r m E edge ν hE h
  let e : Fin E := ⟨0, by omega⟩
  have hmatch : ∀ a ∈ ({e} : Finset (Fin E)), ∀ b ∈ ({e} : Finset (Fin E)),
      a ≠ b → ∀ i, edge a i ≠ edge b i := by
    intro a ha b hb hne
    obtain rfl : a = e := Finset.mem_singleton.mp ha
    obtain rfl : b = e := Finset.mem_singleton.mp hb
    exact (hne rfl).elim
  simpa using h {e} hmatch

end RyserHypergraphDag.NonemptyHypergraphMatchingPositivityAdapter
