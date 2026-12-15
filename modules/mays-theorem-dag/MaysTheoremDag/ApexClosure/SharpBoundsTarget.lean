import MaysTheoremDag.Specs
import MaysTheoremDag.ProfileCountPermAdapter
import MaysTheoremDag.BalancedTieZeroWitness
import MaysTheoremDag.PositiveMajorityWitness
import MaysTheoremDag.ReductionGate

open scoped Classical

namespace SharpBounds

def voteSgn (s : ℤ) : ℤ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

def target_conjecture : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℤ) → ℤ),
    (∀ v : Fin n → ℤ, (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) → f v ∈ ({-1, 0, 1} : Finset ℤ)) →
    (∀ (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)),
      (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) → f (v ∘ σ) = f v) →
    (∀ v : Fin n → ℤ, (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) → f (fun i => -(v i)) = -(f v)) →
    (∀ v w : Fin n → ℤ,
      (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) →
      (∀ i, w i ∈ ({-1, 0, 1} : Finset ℤ)) →
      (∀ i, v i ≤ w i) → (∃ i, v i < w i) → 0 ≤ f v → f w = 1) →
    ∀ v : Fin n → ℤ, (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) →
      f v = voteSgn (∑ i : Fin n, v i)

theorem target_theorem : target_conjecture :=
  MaysTheoremDag.ReductionGate.reduction_gate_ok
    MaysTheoremDag.ProfileCountPermAdapter.profile_count_perm_ok
    MaysTheoremDag.BalancedTieZeroWitness.balanced_tie_zero_ok
    MaysTheoremDag.PositiveMajorityWitness.positive_majority_ok

#print axioms target_theorem

end SharpBounds
