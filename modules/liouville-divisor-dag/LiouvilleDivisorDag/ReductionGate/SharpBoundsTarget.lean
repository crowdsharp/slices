import LiouvilleDivisorDag.Specs
import Mathlib.Data.Nat.Factorization.Induction
namespace LiouvilleDivisorDag.ReductionGate
open LiouvilleDivisorDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro primePower cubes multiply n _
  refine Nat.recOnPrimeCoprime (motive := fun n =>
    (∑ d ∈ n.divisors, (tauNat d) ^ 3) = (∑ d ∈ n.divisors, tauNat d) ^ 2) ?_ ?_ ?_ n
  · simp
  · intro p e hp
    obtain ⟨h₁, h₂⟩ := primePower p e hp
    rw [h₁, h₂]
    exact cubes (e + 1)
  · intro a b ha hb hcop ih₁ ih₂
    obtain ⟨h₁, h₂⟩ := multiply a b (by omega) (by omega) hcop
    rw [h₁, h₂, ih₁, ih₂, mul_pow]
#print axioms reduction_gate_ok
end LiouvilleDivisorDag.ReductionGate
