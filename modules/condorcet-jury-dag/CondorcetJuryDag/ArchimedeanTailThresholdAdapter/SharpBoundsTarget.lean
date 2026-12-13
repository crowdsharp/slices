import CondorcetJuryDag.Specs
import Mathlib.Tactic.Linarith
namespace CondorcetJuryDag.ArchimedeanTailThresholdAdapter
open CondorcetJuryDag.Specs
theorem archimedean_tail_threshold_ok : ArchimedeanTailThresholdAdapterSpec := by
  intro p ε hp _ hε
  have hsq : 0 < (p - 1 / 2) ^ 2 := pow_pos (sub_pos.mpr hp) 2
  obtain ⟨M, hM⟩ := exists_nat_gt ((p * (1 - p)) / (ε * (p - 1 / 2) ^ 2))
  refine ⟨M, fun m hm => ?_⟩
  have hcast : (M : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show M ≤ 2 * m + 1 by omega)
  have hden : 0 < (((2 * m + 1 : ℕ) : ℝ)) * (p - 1 / 2) ^ 2 := by
    apply mul_pos _ hsq
    exact_mod_cast (Nat.succ_pos (2 * m))
  apply (div_le_iff₀ hden).2
  have hbound := (div_lt_iff₀ (mul_pos hε hsq)).1 (hM.trans_le hcast)
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hbound.le
#print axioms archimedean_tail_threshold_ok
end CondorcetJuryDag.ArchimedeanTailThresholdAdapter
