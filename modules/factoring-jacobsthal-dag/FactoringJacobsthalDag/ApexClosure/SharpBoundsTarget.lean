import FactoringJacobsthalDag.Specs
import FactoringJacobsthalDag.ThetaShard1
import FactoringJacobsthalDag.ThetaShard2
import FactoringJacobsthalDag.ThetaShard3
import FactoringJacobsthalDag.ThetaShard4
import FactoringJacobsthalDag.ThetaShard5
import FactoringJacobsthalDag.ThetaShard6
import FactoringJacobsthalDag.DusartThetaTail
import FactoringJacobsthalDag.IwaniecSieveBridge
import FactoringJacobsthalDag.ReductionGate

namespace SharpBounds

open FactoringJacobsthalDag.Specs

def target_conjecture : Prop := FactoringJacobsthalDag.Specs.ApexTargetSpec

theorem target_theorem : ApexTargetSpec := by
  obtain ⟨C, hC, sieve⟩ := FactoringJacobsthalDag.IwaniecSieveBridge.iwaniec_sieve_bridge_ok
  refine ⟨C * (4 : ℝ) ^ 2, mul_pos hC (pow_pos (by norm_num) 2), ?_⟩
  intro m hm a
  obtain ⟨k, hk, hSize, hCoprime⟩ := sieve m hm a
  refine ⟨k, hk, hSize.trans ?_, hCoprime⟩
  have hCard : 0 ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hLog : 0 ≤ Real.log ((m.primeFactors.card : ℝ) + 2) :=
    Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_left hCard))
  have hPow := pow_le_pow_left₀ (mul_nonneg hCard hLog)
    (FactoringJacobsthalDag.DusartThetaTail.prime_factor_log_bound m hm) 2
  simpa only [mul_pow, ← mul_assoc] using mul_le_mul_of_nonneg_left hPow hC.le

#print axioms target_theorem

end SharpBounds
