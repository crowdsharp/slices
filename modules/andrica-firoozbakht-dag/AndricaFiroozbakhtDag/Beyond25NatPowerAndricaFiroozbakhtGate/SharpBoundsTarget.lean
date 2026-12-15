import AndricaFiroozbakhtDag.Specs
import Mathlib.NumberTheory.PrimeCounting

namespace AndricaFiroozbakhtDag.Beyond25NatPowerAndricaFiroozbakhtGate

open Specs

theorem beyond_25_andrica_firoozbakht_gate_ok : Beyond25NatPowerAndricaFiroozbakhtGateSpec := by
  intro hAndrica hFiroozbakht hsmall hlarge n hn
  by_cases h : n ≤ 25
  · exact hsmall n hn h
  · have hp := (Nat.prime_nth_prime (n - 1)).two_le
    have hpq : Nat.nth Nat.Prime (n - 1) < Nat.nth Nat.Prime n :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    obtain ⟨ha, hf⟩ := hlarge n (by omega)
    exact ⟨(hAndrica _ _ hp hpq).mpr ha, (hFiroozbakht n _ _ hn hp hpq).mpr hf⟩

#print axioms beyond_25_andrica_firoozbakht_gate_ok

end AndricaFiroozbakhtDag.Beyond25NatPowerAndricaFiroozbakhtGate
