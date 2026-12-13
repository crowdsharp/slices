import BulowKlempererDag.Specs
import BulowKlempererDag.ZeroMeanConvexMaxLowerWitness
import BulowKlempererDag.MaxImageLastBidderSplitAdapter
import BulowKlempererDag.ProductProfileTowerSumAdapter
import BulowKlempererDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (N m : ℕ), (hN : 1 ≤ N) → 1 ≤ m →
    ∀ (φ p : Fin m → ℝ),
      (∀ t : Fin m, 0 ≤ p t) →
      (∑ t : Fin m, p t = 1) →
      (∑ t : Fin m, p t * φ t = 0) →
      (Finset.univ.sum (fun prof : Fin (N + 1) → Fin m =>
        (∏ i : Fin (N + 1), p (prof i)) *
        (Finset.univ.image (fun i : Fin (N + 1) => φ (prof i))).max' (Finset.image_nonempty.mpr (Exists.intro (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) (Finset.mem_univ _))))) ≥
      (Finset.univ.sum (fun profN : Fin N → Fin m =>
        (∏ i : Fin N, p (profN i)) *
        max 0 ((Finset.univ.image (fun i : Fin N => φ (profN i))).max' (Finset.image_nonempty.mpr (Exists.intro (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩ : Fin N) (Finset.mem_univ _))))))

example : target_conjecture = BulowKlempererDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  BulowKlempererDag.ReductionGate.reduction_gate_ok
    BulowKlempererDag.ZeroMeanConvexMaxLowerWitness.zero_mean_convex_max_ok
    BulowKlempererDag.MaxImageLastBidderSplitAdapter.max_image_last_bidder_split_ok
    BulowKlempererDag.ProductProfileTowerSumAdapter.product_profile_tower_sum_ok

end SharpBounds
