import GallaiPathDecompDag.Specs

namespace GallaiPathDecompDag.SixPlusWithEvenVertexGallaiGate

open Specs

theorem six_plus_even_gallai_gate_ok : SixPlusWithEvenVertexGallaiGateSpec := by
  intro allOdd _ small evenLarge n adj hn hdiag hsym hconn
  by_cases hsmall : n ≤ 5
  · exact small n adj hn hsmall hdiag hsym hconn
  by_cases heven : ∃ u : Fin n, (Finset.univ.filter (fun v : Fin n =>
      adj u v = true)).card % 2 = 0
  · exact evenLarge n adj (by omega) heven hdiag hsym hconn
  · apply allOdd n adj hn hdiag hsym
    intro u
    have hne : (Finset.univ.filter (fun v : Fin n => adj u v = true)).card % 2 ≠ 0 :=
      fun hu => heven ⟨u, hu⟩
    omega

#print axioms six_plus_even_gallai_gate_ok

end GallaiPathDecompDag.SixPlusWithEvenVertexGallaiGate
