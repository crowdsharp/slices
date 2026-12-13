import MengerDualityDag.Specs
import MengerDualityDag.SinglePathReachabilityAdapter
import MengerDualityDag.SeparatorMonotonicityAdapter
import MengerDualityDag.AugmentingPathOrSeparatorWitness
import MengerDualityDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (arc : Fin n → Fin n → Bool) (s t : Fin n) (k : ℕ),
    s ≠ t → arc s t = false →
    ((¬ ∃ S : Finset (Fin n),
        s ∉ S ∧ t ∉ S ∧ S.card < k ∧
        ∀ (L : ℕ) (p : Fin (L + 1) → Fin n),
          p 0 = s → p (Fin.last L) = t →
          (∀ j : Fin L, arc (p j.castSucc) (p j.succ) = true) →
          ∃ i : Fin (L + 1), p i ∈ S) →
     (∃ (len : Fin k → ℕ) (path : (r : Fin k) → Fin (len r + 2) → Fin n),
        (∀ r : Fin k, path r 0 = s ∧ path r (Fin.last (len r + 1)) = t) ∧
        (∀ r : Fin k, ∀ j : Fin (len r + 1), arc (path r j.castSucc) (path r j.succ) = true) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ →
          ∀ (i₁ : Fin (len r₁)) (i₂ : Fin (len r₂)),
            path r₁ i₁.succ.castSucc ≠ path r₂ i₂.succ.castSucc)))

example : target_conjecture = MengerDualityDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  MengerDualityDag.ReductionGate.reduction_gate_ok
    MengerDualityDag.SinglePathReachabilityAdapter.single_path_reachability_ok
    MengerDualityDag.SeparatorMonotonicityAdapter.separator_monotonicity_ok
    MengerDualityDag.AugmentingPathOrSeparatorWitness.augmenting_path_separator_ok

end SharpBounds
