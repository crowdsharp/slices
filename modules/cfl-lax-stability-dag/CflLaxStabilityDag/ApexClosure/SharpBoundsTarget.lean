import CflLaxStabilityDag.Specs
import CflLaxStabilityDag.ConvexStencilMaxPrincipleAdapter
import CflLaxStabilityDag.AlternatingSawtoothWitness
import CflLaxStabilityDag.EuclideanMinkowskiStepWitness
import CflLaxStabilityDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (m : ℕ) (r : ℝ), (hm : 1 ≤ m) → 0 ≤ r →
    ((∀ u : Fin (2 * m) → ℝ, ∀ B : ℝ, 0 ≤ B → (∀ i : Fin (2 * m), |u i| ≤ B) →
      ∀ i : Fin (2 * m),
        let left : Fin (2 * m) := ⟨(i.val + 2 * m - 1) % (2 * m), Nat.mod_lt (i.val + 2 * m - 1) (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))⟩
        let right : Fin (2 * m) := ⟨(i.val + 1) % (2 * m), Nat.mod_lt (i.val + 1) (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))⟩
        |(1 - 2 * r) * u i + r * u left + r * u right| ≤ B) ↔ r ≤ (1 / 2 : ℝ))) ∧
  (∀ (N : ℕ) (S : (Fin N → ℝ) → (Fin N → ℝ)) (e τ : ℕ → (Fin N → ℝ)) (δ : ℝ),
    0 ≤ δ →
    (∀ u : Fin N → ℝ, Real.sqrt (∑ i : Fin N, (S u i) ^ 2) ≤ Real.sqrt (∑ i : Fin N, (u i) ^ 2)) →
    (∀ i : Fin N, e 0 i = 0) →
    (∀ (k : ℕ) (i : Fin N), e (k + 1) i = S (e k) i + τ k i) →
    (∀ k : ℕ, Real.sqrt (∑ i : Fin N, (τ k i) ^ 2) ≤ δ) →
    ∀ n : ℕ, Real.sqrt (∑ i : Fin N, (e n i) ^ 2) ≤ (n : ℝ) * δ)

example : target_conjecture = CflLaxStabilityDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  CflLaxStabilityDag.ReductionGate.reduction_gate_ok
    CflLaxStabilityDag.ConvexStencilMaxPrincipleAdapter.convex_stencil_max_principle_ok
    CflLaxStabilityDag.AlternatingSawtoothWitness.alternating_sawtooth_instability_ok
    CflLaxStabilityDag.EuclideanMinkowskiStepWitness.euclidean_minkowski_step_ok

end SharpBounds
