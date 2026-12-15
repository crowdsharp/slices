import RotasBasisDag.Specs

namespace RotasBasisDag.DimThreePlusNormalizedRotasBasisGate

open Specs

theorem dim3_norm_rota_gate_ok : RotasBasisDag.Specs.DimThreePlusNormalizedRotasBasisGateSpec := by
  intro hsmall _ hnormalize hcore n B hn hdet
  by_cases h : n ≤ 2
  · exact hsmall n B hn h hdet
  exact hnormalize n hn (fun B₀ => hcore n B₀ (by omega)) B hdet

#print axioms dim3_norm_rota_gate_ok

end RotasBasisDag.DimThreePlusNormalizedRotasBasisGate
