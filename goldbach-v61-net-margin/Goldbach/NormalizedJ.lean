import Goldbach.CorrectedCertificates

/-! Finite Euler normalization bounds J by one. The normalized correction
therefore needs no independent analytic upper envelope for J. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

def jWeight (p : ℕ) : ℝ := 2/((p : ℝ)-2)
def sieveDensity (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-2/(p : ℝ))
def normalizedJ (P : Finset ℕ) (W : ℝ) : ℝ := sieveDensity P * supportSum P jWeight W

theorem jWeight_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ jWeight p := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by norm_num) (by linarith)

theorem density_factor_pos {p : ℕ} (hp : 3 ≤ p) : 0 < 1-2/(p : ℝ) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hm : 2/(p : ℝ) < 1 := (div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith)
  linarith

theorem sieveDensity_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) : 0 < sieveDensity P :=
  Finset.prod_pos (fun p hp => density_factor_pos (hP p hp))

theorem density_euler_identity {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) :
    sieveDensity P * eulerMass P jWeight = 1 := by
  unfold sieveDensity eulerMass
  rw [← Finset.prod_mul_distrib]
  have he : ∀ p ∈ P, (1-2/(p : ℝ))*(1+jWeight p) = 1 := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ)-2 ≠ 0 := by linarith
    unfold jWeight
    field_simp
  simp_rw [Finset.prod_congr rfl he]
  simp

theorem supportSum_le_euler {P : Finset ℕ} {h : ℕ → ℝ}
    (hh : ∀ p ∈ P, 0 ≤ h p) (W : ℝ) : supportSum P h W ≤ eulerMass P h := by
  rw [← powerset_weight_sum]
  unfold supportSum
  apply Finset.sum_le_sum
  intro d hd
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hd hp))

/-- This finite bound holds for every cutoff, including cutoffs below one. -/
theorem normalizedJ_bounds {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (W : ℝ) :
    0 ≤ normalizedJ P W ∧ normalizedJ P W ≤ 1 := by
  have hh : ∀ p ∈ P, 0 ≤ jWeight p := fun p hp => jWeight_nonneg (hP p hp)
  constructor
  · exact mul_nonneg (sieveDensity_pos hP).le (supportSum_nonneg hh W)
  · have hm := mul_le_mul_of_nonneg_left (supportSum_le_euler hh W) (sieveDensity_pos hP).le
    simpa only [density_euler_identity hP] using hm

theorem normalizedJ_mono_cutoff {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {U W : ℝ} (hUW : U ≤ W) : normalizedJ P U ≤ normalizedJ P W :=
  mul_le_mul_of_nonneg_left (supportSum_mono_cutoff (fun p hp => jWeight_nonneg (hP p hp)) hUW)
    (sieveDensity_pos hP).le

theorem sieveDensity_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) :
    sieveDensity (insert p P) = (1-2/(p : ℝ))*sieveDensity P := Finset.prod_insert hp

/-- Adding a prime takes a convex combination of two cutoff sums. -/
theorem normalizedJ_insert {P : Finset ℕ} {p : ℕ} (hp : p ∉ P) (hp3 : 3 ≤ p) (W : ℝ) :
    normalizedJ (insert p P) W = sieveDensity P *
      ((1-2/(p : ℝ))*supportSum P jWeight W + (2/(p : ℝ))*supportSum P jWeight (W/(p : ℝ))) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp2 : (p : ℝ)-2 ≠ 0 := by linarith
  have he : (1-2/(p : ℝ))*jWeight p = 2/(p : ℝ) := by
    unfold jWeight
    field_simp
    ring
  unfold normalizedJ
  rw [sieveDensity_insert hp, supportSum_insert hp (by omega)]
  rw [mul_add]
  calc
    _ = sieveDensity P*((1-2/(p : ℝ))*supportSum P jWeight W +
      ((1-2/(p : ℝ))*jWeight p)*supportSum P jWeight (W/(p : ℝ))) := by ring
    _ = _ := by rw [he]

theorem normalizedJ_insert_le {P : Finset ℕ} {p : ℕ} (hp : p ∉ P)
    (hP : ∀ q ∈ P, 3 ≤ q) (hp3 : 3 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    normalizedJ (insert p P) W ≤ normalizedJ P W := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hcut : W/(p : ℝ) ≤ W := div_le_self hW (by linarith)
  have hm := supportSum_mono_cutoff (fun q hq => jWeight_nonneg (hP q hq)) hcut
  have hc : 0 ≤ 2/(p : ℝ) := by positivity
  have ht := mul_le_mul_of_nonneg_left hm hc
  rw [normalizedJ_insert hp hp3]
  unfold normalizedJ
  apply mul_le_mul_of_nonneg_left _ (sieveDensity_pos hP).le
  nlinarith

/-- Monotonicity in the prime set, with its normalization changed consistently. -/
theorem normalizedJ_union_le (P B : Finset ℕ) (hP : ∀ p ∈ P ∪ B, 3 ≤ p)
    {W : ℝ} (hW : 0 ≤ W) : normalizedJ (P ∪ B) W ≤ normalizedJ P W := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hPB : ∀ q ∈ P ∪ B, 3 ≤ q := by
      intro q hq
      exact hP q ((Finset.union_subset_union (Finset.Subset.refl P) (Finset.subset_insert p B)) hq)
    have hi := ih hPB
    by_cases hpin : p ∈ P
    · have he : P ∪ insert p B = P ∪ B := by ext q; simp [Finset.mem_union]; aesop
      simpa only [he] using hi
    · have hpPB : p ∉ P ∪ B := by simp [hpin,hp]
      rw [Finset.union_insert]
      exact (normalizedJ_insert_le hpPB hPB (hP p (by simp)) hW).trans hi

theorem normalizedJ_antitone {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ p ∈ Q, 3 ≤ p) {W : ℝ} (hW : 0 ≤ W) : normalizedJ Q W ≤ normalizedJ P W := by
  have he : P ∪ Q = Q := Finset.union_eq_right.mpr hPQ
  have hi := normalizedJ_union_le P Q (by simpa only [he] using hQ) hW
  simpa only [he] using hi

/-- The largest prime set and smallest nonnegative cutoff give the lower corner. -/
theorem normalizedJ_corner_bound {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (hQ : ∀ p ∈ Q, 3 ≤ p) {U W : ℝ} (hU : 0 ≤ U) (hUW : U ≤ W) :
    normalizedJ Q U ≤ normalizedJ P W :=
  (normalizedJ_antitone hPQ hQ hU).trans
    (normalizedJ_mono_cutoff (fun p hp => hQ p (hPQ hp)) hUW)

/-- Uniform normalized rational error: the upper-envelope parameter A is eliminated. -/
theorem normalized_overlap_rational {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {W : ℝ} (hW : 0 ≤ W) :
    |normalizedJ (P \ B) W - sieveDensity (P \ B)*unrestrictedIE P B jWeight W| ≤
      4/((z : ℝ)-7) := by
  have hPB : ∀ p ∈ P \ B, 3 ≤ p := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hD := (sieveDensity_pos hPB).le
  have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
  have hδ : 0 ≤ 4/((z : ℝ)-7) := div_nonneg (by norm_num) (by linarith)
  have he := sharp_j_overlap_rational hB hP hz hBz hW (le_refl
    (supportSum (P \ B) jWeight (W/(z : ℝ)^2)))
  change |supportSum (P \ B) jWeight W - unrestrictedIE P B jWeight W| ≤
    supportSum (P \ B) jWeight (W/(z : ℝ)^2)*(4/((z : ℝ)-7)) at he
  have hs := mul_le_mul_of_nonneg_left he hD
  have hnorm := (normalizedJ_bounds hPB (W/(z : ℝ)^2)).2
  have hu := mul_le_mul_of_nonneg_right hnorm hδ
  unfold normalizedJ at hu ⊢
  rw [← mul_sub, abs_mul, abs_of_nonneg hD]
  nlinarith

/-- A lower approximation at any smaller cutoff gives a corrected lower bound. -/
theorem normalized_lower_from_candidate {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {U W L : ℝ} (hU : 0 ≤ U) (hUW : U ≤ W)
    (hL : L ≤ sieveDensity (P \ B)*unrestrictedIE P B jWeight U) :
    L-4/((z : ℝ)-7) ≤ normalizedJ (P \ B) W := by
  have he := normalized_overlap_rational hB hP hz hBz hU
  have hlo := (abs_le.mp he).1
  have hm := normalizedJ_mono_cutoff (P := P \ B) (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) hUW
  linarith

theorem normalized_inverse_from_candidate {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {U W L : ℝ} (hU : 0 ≤ U) (hUW : U ≤ W)
    (hL : L ≤ sieveDensity (P \ B)*unrestrictedIE P B jWeight U)
    (hmargin : 4/((z : ℝ)-7) < L) :
    0 < normalizedJ (P \ B) W ∧ 1/normalizedJ (P \ B) W ≤ 1/(L-4/((z : ℝ)-7)) := by
  have hlo := normalized_lower_from_candidate hB hP hz hBz hU hUW hL
  have hpos : 0 < L-4/((z : ℝ)-7) := by linarith
  exact ⟨hpos.trans_le hlo, one_div_le_one_div_of_le hpos hlo⟩

end LogDP
end Goldbach
