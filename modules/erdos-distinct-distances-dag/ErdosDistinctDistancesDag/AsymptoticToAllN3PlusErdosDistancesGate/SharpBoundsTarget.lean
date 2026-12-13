import ErdosDistinctDistancesDag.Specs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ErdosDistinctDistancesDag.AsymptoticToAllN3PlusErdosDistancesGate

open Specs

theorem asymptotic_to_all_erdos_dist_gate_ok : AsymptoticToAllN3PlusErdosDistancesGateSpec := by
  intro hpos htail
  obtain ⟨N, c, hN, hc, htail⟩ := htail
  let s := Real.sqrt (Real.log 3)
  have hs : 0 < s := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨min c (s / N), lt_min hc (div_pos hs hN'), ?_⟩
  intro n P hn hP
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : s ≤ Real.sqrt (Real.log n) := Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) h3)
  by_cases h : N < n
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (htail n P h hP)
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_gt h)
    have count : (1 : ℝ) ≤
        ((P.offDiag.image (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2)).card : ℝ) := by
      exact_mod_cast hpos n P hn hP
    refine le_trans ?_ count
    calc
      _ ≤ (s / N) * (n / Real.sqrt (Real.log n)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (n / N) * (s / Real.sqrt (Real.log n)) := by ring
      _ ≤ 1 * 1 := mul_le_mul ((div_le_one hN').mpr hnN)
        ((div_le_one (hs.trans_le hs')).mpr hs') (by positivity) zero_le_one
      _ = 1 := one_mul _

#print axioms asymptotic_to_all_erdos_dist_gate_ok

end ErdosDistinctDistancesDag.AsymptoticToAllN3PlusErdosDistancesGate
