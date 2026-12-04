import Goldbach.WeightedSubsetLayers

/-! Exact cardinality layers of higherJ0Sum and a fourth-order Cartesian lower
bound. All finite diagonal corrections are proved; a logarithmic first-moment
estimate or a prime-sum-to-integral approximation remains separate work. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

def j0SubsetLayer (B : Finset ℕ) (W : ℝ) (k : ℕ) : ℝ :=
  weightedSubsetLayer B LogDP.jWeight (fun p => (p : ℝ)) (fun x => J0Inclusive (W/x)) k

theorem j0SubsetLayer_eq_sum (B : Finset ℕ) (W : ℝ) (k : ℕ) :
    j0SubsetLayer B W k = ∑ D ∈ B.powersetCard k,
      (∏ p ∈ D, LogDP.jWeight p) * J0Inclusive (W/(primeProduct D : ℝ)) := by
  simp only [j0SubsetLayer, weightedSubsetLayer, primeProduct, Nat.cast_prod]

theorem j0SubsetLayer_full (B : Finset ℕ) (W : ℝ) :
    j0SubsetLayer B W B.card = (∏ p ∈ B, LogDP.jWeight p) * J0Inclusive (W/(primeProduct B : ℝ)) := by
  rw [j0SubsetLayer_eq_sum, Finset.powersetCard_self, Finset.sum_singleton]

theorem j0SubsetLayer_zero (B : Finset ℕ) (W : ℝ) :
    j0SubsetLayer B W 0 = J0Inclusive W := by
  simp only [j0SubsetLayer, weightedSubsetLayer_zero, div_one]

theorem j0SubsetLayer_one (B : Finset ℕ) (W : ℝ) :
    j0SubsetLayer B W 1 = ∑ p ∈ B, LogDP.jWeight p*J0Inclusive (W/p) :=
  weightedSubsetLayer_one _ _ _ _

theorem j0SubsetLayer_nonneg {B : Finset ℕ} (hB : ∀ p ∈ B, 3 ≤ p) (W : ℝ) (k : ℕ) :
    0 ≤ j0SubsetLayer B W k :=
  weightedSubsetLayer_nonneg (fun p hp => LogDP.jWeight_nonneg (hB p hp))
    (fun _ _ => J0Inclusive_nonneg _)

theorem j0PairDistinct_eq_layer (B : Finset ℕ) (W : ℝ) :
    j0PairDistinct B W = j0SubsetLayer B W 2 :=
  pairDistinct_eq_layer B LogDP.jWeight (fun p => (p : ℝ)) (fun x => J0Inclusive (W/x))

theorem j0QuadDistinct_eq_layer (B : Finset ℕ) (W : ℝ) :
    j0QuadDistinct B W = j0SubsetLayer B W 4 :=
  quadDistinct_eq_layer B LogDP.jWeight (fun p => (p : ℝ)) (fun x => J0Inclusive (W/x))

def j0TripleCartesian (B : Finset ℕ) (W : ℝ) : ℝ :=
  tripleCartesian B LogDP.jWeight (fun p q r => J0Inclusive (W/((p : ℝ)*q*r)))

theorem j0SubsetLayer_three_le_cartesian {B : Finset ℕ}
    (hB : ∀ p ∈ B, 3 ≤ p) (W : ℝ) : j0SubsetLayer B W 3 ≤ j0TripleCartesian B W :=
  triple_layer_le_cartesian (fun p hp => LogDP.jWeight_nonneg (hB p hp))
    (fun _ _ _ _ _ _ => J0Inclusive_nonneg _)

theorem j0SubsetLayer_eq_zero_of_card_lt {B : Finset ℕ} {k : ℕ}
    (hk : B.card < k) (W : ℝ) : j0SubsetLayer B W k = 0 := by
  rw [j0SubsetLayer_eq_sum, Finset.powersetCard_eq_empty.mpr hk, Finset.sum_empty]

/-- At a fixed depth the strict product cutoff eliminates the entire subset layer. -/
theorem j0SubsetLayer_vanishes {B : Finset ℕ} {W z : ℝ} {k : ℕ}
    (hz : 0 < z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^k) :
    j0SubsetLayer B W k = 0 := by
  rw [j0SubsetLayer_eq_sum]
  apply Finset.sum_eq_zero
  intro D hD
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hD
  have hprod : z^k ≤ (primeProduct D : ℝ) := by
    rw [primeProduct, Nat.cast_prod, ← hcard]
    calc
      _ = ∏ _p ∈ D, z := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => le_of_lt hz) (fun p hp => hBz p (hsub hp))
  have hpos : 0 < (primeProduct D : ℝ) := (pow_pos hz k).trans_le hprod
  rw [J0Inclusive_eq_zero_of_lt_one ((div_lt_one hpos).mpr (hcut.trans_le hprod)), mul_zero]

/-- Decomposing the actual higher-order denominator by subset cardinality is exact. -/
theorem higherJ0Sum_eq_layers (P : Finset ℕ) (W : ℝ) :
    higherJ0Sum P W = ∑ k ∈ Finset.range ((missingPrimes P W).card+1),
      (-1 : ℝ)^k * j0SubsetLayer (missingPrimes P W) W k := by
  unfold higherJ0Sum
  rw [Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro k _
  rw [j0SubsetLayer_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [(Finset.mem_powersetCard.mp hD).2]
  ring

/-- This truncation works also when the support has fewer than R elements. -/
theorem higherJ0Sum_layers_cutoff {P : Finset ℕ} {W z : ℝ} {R : ℕ}
    (hz : 1 ≤ z) (hBz : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ))
    (hcut : W < z^(R+1)) :
    higherJ0Sum P W = ∑ k ∈ Finset.range (R+1),
      (-1 : ℝ)^k * j0SubsetLayer (missingPrimes P W) W k := by
  rw [higherJ0Sum_eq_layers]
  by_cases hR : R ≤ (missingPrimes P W).card
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hR 1))
    intro k _ hk
    have hkR : R+1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [j0SubsetLayer_vanishes (by linarith : 0 < z) hBz
      (hcut.trans_le (pow_le_pow_right₀ hz hkR)), mul_zero]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    have hcard : (missingPrimes P W).card < k := by
      simp only [Finset.mem_range] at hk
      omega
    rw [j0SubsetLayer_eq_zero_of_card_lt hcard, mul_zero]

theorem higherJ0Sum_two_layers {P : Finset ℕ} {W z : ℝ}
    (hz : 1 ≤ z) (hBz : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^3) :
    higherJ0Sum P W = firstOrderJ0Sum P W + j0SubsetLayer (missingPrimes P W) W 2 := by
  rw [higherJ0Sum_layers_cutoff (R := 2) hz hBz hcut]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [j0SubsetLayer_zero, j0SubsetLayer_one]
  unfold firstOrderJ0Sum
  ring

theorem higherJ0Sum_four_layers {P : Finset ℕ} {W z : ℝ}
    (hz : 1 ≤ z) (hBz : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ)) (hcut : W < z^5) :
    higherJ0Sum P W = firstOrderJ0Sum P W + j0SubsetLayer (missingPrimes P W) W 2 -
      j0SubsetLayer (missingPrimes P W) W 3 + j0SubsetLayer (missingPrimes P W) W 4 := by
  rw [higherJ0Sum_layers_cutoff (R := 4) hz hBz hcut]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [j0SubsetLayer_zero, j0SubsetLayer_one]
  unfold firstOrderJ0Sum
  ring

/-- A finite Cartesian expression with exactly the two even-layer corrections.
The odd triple layer is replaced by its larger nonnegative Cartesian sum. -/
def j0CartesianFourLower (P : Finset ℕ) (W z w : ℝ) : ℝ :=
  firstOrderJ0Sum P W + j0PairCartesian (missingPrimes P W) W -
    j0TripleCartesian (missingPrimes P W) W + j0QuadCartesian (missingPrimes P W) W -
    (1/2 : ℝ)*(4/((⌈z⌉₊ : ℝ)-3))*j0CofactorCap W z 2 -
    (1/4 : ℝ)*(4/((⌈z⌉₊ : ℝ)-3))*w^2*j0CofactorCap W z 4

theorem j0CartesianFourLower_le {P : Finset ℕ} {W z w : ℝ}
    (hW : 0 ≤ W) (hz : 4 ≤ z) (hBz : ∀ p ∈ missingPrimes P W, z ≤ (p : ℝ))
    (hcut : W < z^5) (hw : firstMass (missingPrimes P W) LogDP.jWeight ≤ w) :
    j0CartesianFourLower P W z w ≤ higherJ0Sum P W := by
  have h2 := (j0_pair_diagonal_bound hW hz hBz).2
  have h4 := (j0_quad_diagonal_bound hW hz hBz hw).2
  rw [j0PairDistinct_eq_layer] at h2
  rw [j0QuadDistinct_eq_layer] at h4
  have h3 := j0SubsetLayer_three_le_cartesian
    (fun p hp => by have := (missingPrimes_valid P W p hp).2; omega) W
  rw [higherJ0Sum_four_layers (by linarith : 1 ≤ z) hBz hcut]
  unfold j0CartesianFourLower
  linarith

/-- The finite Cartesian candidate reaches the actual normalized denominator,
including the previously proved repeated-prime overlap correction. -/
theorem normalizedJ_cartesianFour_lower {P : Finset ℕ} {W w : ℝ} {z : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hW : 0 ≤ W) (hz : 8 ≤ z)
    (hBz : ∀ p ∈ missingPrimes P W, z ≤ p) (hcut : W < (z : ℝ)^5)
    (hw : firstMass (missingPrimes P W) LogDP.jWeight ≤ w) :
    LogDP.sieveDensity P * j0CartesianFourLower P W z w - 4/((z : ℝ)-7) ≤
      LogDP.normalizedJ P W := by
  have hE := higherJ0Sum_normalized_error hP hW hz hBz
  have hz4 : (4 : ℝ) ≤ z := by exact_mod_cast (show 4 ≤ z by omega)
  have hL := j0CartesianFourLower_le hW hz4 (fun p hp => by exact_mod_cast hBz p hp) hcut hw
  have hd := le_of_lt (LogDP.sieveDensity_pos (fun p hp => by have := (hP p hp).2; omega))
  have hm := mul_le_mul_of_nonneg_left hL hd
  have he := (abs_le.mp hE).1
  linarith

end ArithmeticSupports
end Goldbach
