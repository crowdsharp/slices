import UlamKellyReconstrDag.Specs

namespace UlamKellyReconstrDag.SixPlusNonRegularKellyUlamGate

open UlamKellyReconstrDag.Specs

theorem six_plus_nonreg_kelly_gate_ok : SixPlusNonRegularKellyUlamGateSpec := by
  classical
  intro degree regular small large n G H hn hdiag hsymm hdeck
  by_cases hsmall : n ≤ 5
  · exact small n G H hn hsmall hdiag hsymm hdeck
  by_cases hnon : ∃ u₁ u₂ : Fin n,
      (Finset.univ.filter (fun v => G u₁ v = true)).card ≠
      (Finset.univ.filter (fun v => G u₂ v = true)).card
  · exact large n G H (by omega) hnon hdiag hsymm hdeck
  · let zero : Fin n := ⟨0, by omega⟩
    refine regular degree n (Finset.univ.filter (fun v => G zero v = true)).card
      G H hn hdiag hsymm (fun u => ?_) hdeck
    by_contra h
    exact hnon ⟨u, zero, h⟩

#print axioms six_plus_nonreg_kelly_gate_ok

end UlamKellyReconstrDag.SixPlusNonRegularKellyUlamGate
