import EckartYoungSvdDag.Specs

namespace EckartYoungSvdDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro leverage projection tail n k σ U V hk hσ hmono hU
  obtain ⟨hunit, htotal⟩ := leverage n k U hU
  let q (i : Fin n) := (1 : ℝ) - ∑ r : Fin k, (U i r) ^ 2
  have hq (i : Fin n) : 0 ≤ (σ i)^2 ∧ 0 ≤ q i ∧ q i ≤ 1 :=
    ⟨sq_nonneg _, sub_nonneg.mpr (hunit i).2, sub_le_self _ (hunit i).1⟩
  have hmass : ∑ i : Fin n, q i = (n : ℝ) - (k : ℝ) := by
    simp [q, Finset.sum_sub_distrib, htotal]
  have hsq (i j : Fin n) (hij : i ≤ j) : (σ j)^2 ≤ (σ i)^2 :=
    pow_le_pow_left₀ (hσ j) (hmono i j hij) _
  exact (tail n k (fun i => (σ i)^2) q hk hq hsq hmass).trans (projection n k σ U V hU)

#print axioms reduction_gate_ok
end EckartYoungSvdDag.ReductionGate
