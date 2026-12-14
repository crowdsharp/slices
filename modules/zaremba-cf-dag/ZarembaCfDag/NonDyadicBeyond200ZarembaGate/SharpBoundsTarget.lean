import ZarembaCfDag.Specs

open scoped Classical

namespace ZarembaCfDag.NonDyadicBeyond200ZarembaGate


theorem non_dyadic_zaremba_gate_ok : ZarembaCfDag.Specs.NonDyadicBeyond200ZarembaGateSpec := by

  intro _coprime powers pre tail q hq
  by_cases hs : q ≤ 200
  · exact pre q hq hs
  by_cases hd : ∃ m : ℕ, 1 ≤ m ∧ q=2^m
  · obtain ⟨m,hm,rfl⟩ := hd
    exact powers m hm
  · exact tail q (by omega) hd


end ZarembaCfDag.NonDyadicBeyond200ZarembaGate
