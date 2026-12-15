import CongruentTunnellDag.Specs

open scoped Classical

namespace CongruentTunnellDag.ReverseBsdTunnellCongruentGate


theorem reverse_bsd_tunnell_gate_ok : CongruentTunnellDag.Specs.ReverseBsdTunnellCongruentGateSpec := by
  intro hone _ hforward hreverse n hn hodd hsf
  change Specs.IsOddCongruentNumber n ↔ Specs.tunnellPredOdd n
  refine ⟨hforward n hn hodd hsf,?_⟩
  intro ht
  by_cases he : n = 1
  · subst n
    exact (hone.2 ht).elim
  · apply hreverse n _ hodd hsf ht
    omega

end CongruentTunnellDag.ReverseBsdTunnellCongruentGate
