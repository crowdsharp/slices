import Gl3SubconvexityDag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace Gl3SubconvexityDag.LargeAnalyticConductorHybridSubconvexityGate


theorem large_qt_hybrid_subconv_gate_ok : Gl3SubconvexityDag.Specs.LargeAnalyticConductorHybridSubconvexityGateSpec := by
  intro hmod hmono hbox htail ε hε
  let δ := min (ε/2) (1/8 : ℝ)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδε : δ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hδlim : δ < (1/4 : ℝ) := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Q, C₁, hQ, hC₁, hlarge⟩ := htail δ hδ hδlim
  obtain ⟨B, hB, hbounded⟩ := hbox Q hQ
  let C := max B C₁
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨C, hC, hmono δ ε C hδ hδε hC ?_⟩
  intro q _ χ t hq hχ ht
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hbase : 1 ≤ (q : ℝ) * |t| := one_le_mul_of_one_le_of_one_le hq₁ ht
  by_cases hq₃ : 3 ≤ q
  · by_cases h : (q : ℝ) * |t| ≤ Q
    · exact (hbounded q χ t hq₃ hχ ht h).trans
        ((le_max_left B C₁).trans (le_mul_of_one_le_right hC.le (Real.one_le_rpow hbase hδ.le)))
    · exact (hlarge q χ t hq₃ hχ ht (lt_of_not_ge h)).trans
        (mul_le_mul_of_nonneg_right (le_max_right B C₁) (Real.rpow_nonneg (by linarith) _))
  · have he : q = 2 := by omega
    subst q
    exact (hmod χ hχ).elim

end Gl3SubconvexityDag.LargeAnalyticConductorHybridSubconvexityGate
