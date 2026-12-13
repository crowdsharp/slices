/- CrowdSharp Constructive Sub-DAG Sink Module: `ShamirSecretDag.ApexClosure`
   Role: Top-level .olean assembly sink importing ShamirSecretDag building blocks to close summit-shamir-secret-sharing-perfect
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry, 0 native_decide)
   Required Export: `theorem target_theorem : target_conjecture` inside `namespace SharpBounds` -/

import ShamirSecretDag.Specs
import ShamirSecretDag.LagrangeVanishingAdapter
import ShamirSecretDag.NonzeroVandermondeWitness
import ShamirSecretDag.BijectionFiberCardAdapter
import ShamirSecretDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (p t : ℕ) [Fact (Nat.Prime p)],
    (ht : 1 ≤ t) →
    (∀ (c₁ c₂ : Fin t → ZMod p) (x : Fin t → ZMod p),
      Function.Injective x →
      (∀ i : Fin t, (∑ k : Fin t, c₁ k * (x i) ^ k.val) = (∑ k : Fin t, c₂ k * (x i) ^ k.val)) →
      c₁ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one ht⟩ = c₂ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one ht⟩) ∧
    (∀ (x : Fin (t - 1) → ZMod p) (y : Fin (t - 1) → ZMod p) (s₀ s₁ : ZMod p),
      (∀ i : Fin (t - 1), x i ≠ 0) →
      Function.Injective x →
      ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
        ∀ i : Fin (t - 1), s₀ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card) =
      ((Finset.univ.filter (fun a : (Fin (t - 1) → ZMod p) =>
        ∀ i : Fin (t - 1), s₁ + (∑ k : Fin (t - 1), a k * (x i) ^ (k.val + 1)) = y i)).card))

theorem target_theorem : target_conjecture :=
  ShamirSecretDag.ReductionGate.reduction_gate_ok
    ShamirSecretDag.LagrangeVanishingAdapter.lagrange_vanishing_ok
    ShamirSecretDag.NonzeroVandermondeWitness.nonzero_vandermonde_bijective_ok
    ShamirSecretDag.BijectionFiberCardAdapter.bijection_fiber_card_ok

#print axioms target_theorem

end SharpBounds
