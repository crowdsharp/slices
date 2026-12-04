import TwinJacobsthal.RoughPairSieve
open scoped BigOperators
namespace TwinJacobsthal
noncomputable section
theorem roughPairResidues_card_of_dvd (a h p : ℕ) (hp : 0 < p) (hd : p ∣ 2 * h) :
    (roughPairResidues a h p).card = 1 := by
  have hem (t : ℕ) : (t + (a + 2 * h)) % p = (t + a) % p := by
    rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
  have he : affineResiduePreimage 1 (a + 2 * h) p {0} = affineResiduePreimage 1 a p {0} := by
    ext t
    simp only [affineResiduePreimage, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      one_mul, hem]
  rw [roughPairResidues, he, Finset.union_self,
    affineResiduePreimage_card 1 a p hp (Nat.coprime_one_left p) {0} (by simpa using hp)]
  simp
theorem roughPairResidues_card_of_not_dvd (a h p : ℕ) (hp : 0 < p) (hd : ¬ p ∣ 2 * h) :
    (roughPairResidues a h p).card = 2 := by
  have hdis : Disjoint (affineResiduePreimage 1 a p {0})
      (affineResiduePreimage 1 (a + 2 * h) p {0}) := by
    apply Finset.disjoint_left.mpr
    intro t ht hs
    have ht0 : p ∣ t + a := by
      simpa only [Finset.mem_singleton, one_mul, ← Nat.dvd_iff_mod_eq_zero] using
        (Finset.mem_filter.mp ht).2
    have hs0 : p ∣ t + a + 2 * h := by
      simpa only [Finset.mem_singleton, one_mul, ← Nat.dvd_iff_mod_eq_zero, Nat.add_assoc] using
        (Finset.mem_filter.mp hs).2
    exact hd ((Nat.dvd_add_iff_right ht0).mpr hs0)
  rw [roughPairResidues, Finset.card_union_of_disjoint hdis,
    affineResiduePreimage_card 1 a p hp (Nat.coprime_one_left p) {0} (by simpa using hp),
    affineResiduePreimage_card 1 (a + 2 * h) p hp (Nat.coprime_one_left p) {0} (by simpa using hp)]
  simp

/-- Exact local multiplicity, independent of the translated interval origin. -/
theorem roughPairResidues_card_eq (a h p : ℕ) (hp : 0 < p) :
    (roughPairResidues a h p).card = if p ∣ 2 * h then 1 else 2 := by
  split_ifs with hd
  · exact roughPairResidues_card_of_dvd a h p hp hd
  · exact roughPairResidues_card_of_not_dvd a h p hp hd

theorem roughPairSieveMain_eq_collision_formula {z : ℝ} (hz : 0 ≤ z)
    (h a : ℕ) (lam : Finset ℕ → ℚ) :
    roughPairSieveMain z h a lam = sieveMain (roughSievePrimes z) lam
      (fun p => ((if p ∣ 2 * h then 1 else 2 : ℕ) : ℚ) / p) := by
  unfold roughPairSieveMain sieveMain
  apply Finset.sum_congr rfl
  intro D hD
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := (Finset.mem_powerset.mp hD) hp
  dsimp only
  rw [roughPairResidues_card_eq a h p ((mem_roughSievePrimes hz p).mp hpp).1.pos]

theorem roughPairSieveMain_origin_invariant {z : ℝ} (hz : 0 ≤ z)
    (h a b : ℕ) (lam : Finset ℕ → ℚ) :
    roughPairSieveMain z h a lam = roughPairSieveMain z h b lam := by
  rw [roughPairSieveMain_eq_collision_formula hz, roughPairSieveMain_eq_collision_formula hz]

end
end TwinJacobsthal
