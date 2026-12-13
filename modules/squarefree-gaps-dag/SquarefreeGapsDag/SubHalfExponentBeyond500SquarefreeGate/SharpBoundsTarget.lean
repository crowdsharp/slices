import SquarefreeGapsDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SquarefreeGapsDag.SubHalfExponentBeyond500SquarefreeGate


theorem sub_half_sqfree_gate_ok : SquarefreeGapsDag.Specs.SubHalfExponentBeyond500SquarefreeGateSpec := by
  intro small large _ tail ε hε
  by_cases hlarge : (1 / 2 : ℝ) ≤ ε
  · obtain ⟨C, hC, hc⟩ := large
    exact ⟨C, by linarith, hc ε hlarge⟩
  · obtain ⟨C, hC, hc⟩ := tail ε hε (lt_of_not_ge hlarge)
    refine ⟨C, by linarith, ?_⟩
    intro N hN
    by_cases hn : 500 < N
    · exact hc N hn
    · obtain ⟨n, hn, hsf⟩ := small N hN (by omega)
      have hb : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hp : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hb hε.le
      have hmul : (4 : ℝ) ≤ C * (N : ℝ) ^ ε := by
        have hprod := mul_le_mul_of_nonneg_left hp (show 0 ≤ C by linarith)
        linarith
      have hceil : 4 ≤ Nat.ceil (C * (N : ℝ) ^ ε) := by
        exact_mod_cast hmul.trans (Nat.le_ceil _)
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
      exact ⟨n, Finset.mem_Icc.mpr ⟨hlo, by omega⟩, hsf⟩

end SquarefreeGapsDag.SubHalfExponentBeyond500SquarefreeGate
