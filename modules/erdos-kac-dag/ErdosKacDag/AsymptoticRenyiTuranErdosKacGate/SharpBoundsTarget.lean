import ErdosKacDag.Specs

open scoped Classical

namespace ErdosKacDag.AsymptoticRenyiTuranErdosKacGate


theorem asymptotic_erdos_kac_gate_ok : ErdosKacDag.Specs.AsymptoticRenyiTuranErdosKacGateSpec := by
  intro gaussian moderate _ tail
  obtain ⟨C, hC, htail⟩ := tail
  refine ⟨C, lt_of_lt_of_le (zero_lt_two : (0 : ℝ) < 2) hC, ?_⟩
  intro N z hN
  change |Specs.erdosKacEmpCdf N z - Specs.stdNormalHalfLineCdf z| ≤ _
  by_cases hcut : N ≤ 65536
  · exact (moderate gaussian N z hN hcut).trans
      (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _))
  · exact htail N z (lt_of_not_ge hcut)

end ErdosKacDag.AsymptoticRenyiTuranErdosKacGate
