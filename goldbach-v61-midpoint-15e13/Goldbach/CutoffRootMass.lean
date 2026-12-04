import Goldbach.FullLevelSelberg

/-! Retain the level cutoff in the Selberg remainder. All finite mass
certificates are natural-number sums and are checked by the kernel. -/
set_option Elab.async false
open scoped BigOperators
namespace Goldbach
namespace ArithmeticSupports

def levelRootMass (P : Finset ℕ) (W : ℕ) : ℕ :=
  ∑ d ∈ sieveSupport P W, 2^d.card

theorem levelRootMass_mono (P : Finset ℕ) {V W : ℕ} (h : V≤W) :
    levelRootMass P V≤levelRootMass P W := by
  apply Finset.sum_le_sum_of_subset
  intro d hd
  simp only [sieveSupport,Finset.mem_filter] at hd ⊢
  exact ⟨hd.1,hd.2.trans h⟩

noncomputable section

theorem levelRootMass_cast (P : Finset ℕ) (W : ℕ) :
    (levelRootMass P W : ℝ)=∑ d ∈ realSieveSupport P W, (2 : ℝ)^d.card := by
  rw [realSieveSupport_nat]
  simp only [levelRootMass,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]

theorem goldbachUpsilon_le_cutoff_root_mass (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5≤p) {W : ℝ} (hW : 1≤W) :
    goldbachUpsilon M P W≤∑ d ∈ realSieveSupport P W, (2 : ℝ)^d.card := by
  rw [goldbachUpsilon_eq_support M (fun p hp => (hP p hp).1)]
  apply Finset.sum_le_sum
  intro d hd
  calc
    _ ≤ ∏ p ∈ d, (nu M p : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (real_goldbach_signedWeight_abs_le_one M (mem_realSieveSupport.mp hd).1 hP hW)
        (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _))
    _ ≤ ∏ _p ∈ d, (2 : ℝ) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact Nat.cast_nonneg _
      · intro p hp
        exact_mod_cast (nu_bounds M p).2
    _ = _ := by simp

theorem goldbachUpsilon_le_levelRootMass (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5≤p) {W : ℕ} (hW : 1≤W) :
    goldbachUpsilon M P W≤(levelRootMass P W : ℝ) := by
  rw [levelRootMass_cast]
  exact goldbachUpsilon_le_cutoff_root_mass M hP (by exact_mod_cast hW)

theorem cutoff_root_mass_le_three_pow (P : Finset ℕ) (W : ℝ) :
    (∑ d ∈ realSieveSupport P W, (2 : ℝ)^d.card)≤(3 : ℝ)^P.card := by
  calc
    _ ≤ ∑ d ∈ P.powerset, (2 : ℝ)^d.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    _ = ∏ _p ∈ P, (1+(2 : ℝ)) := by
      simpa [LogDP.eulerMass] using LogDP.powerset_weight_sum P (fun _ => (2 : ℝ))
    _ = _ := by norm_num

theorem levelRootMass_le_three_pow (P : Finset ℕ) (W : ℕ) :
    levelRootMass P W≤3^P.card := by
  have h := cutoff_root_mass_le_three_pow P W
  rw [← levelRootMass_cast] at h
  exact_mod_cast h

end
end ArithmeticSupports
end Goldbach
