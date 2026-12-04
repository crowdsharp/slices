import Goldbach.SquareCorrection

/-! A second-moment overlap bound, obtained after exact cancellation.
It avoids the first-moment Euler product from CompactOverlap. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem dilationSum_sub_empty (B : Finset ℕ) (w t : ℕ → ℝ) (F : ℝ → ℝ) (W : ℝ) :
    dilationSum B w t F W - F W =
      ∑ d ∈ B.powerset.erase ∅, (∏ p ∈ d, w p) * F (W/(∏ p ∈ d, t p)) := by
  have he := Finset.sum_erase_add (s := B.powerset)
    (f := fun d => (∏ p ∈ d, w p) * F (W/(∏ p ∈ d, t p)))
    (a := ∅) (by simp)
  simp only [Finset.prod_empty, div_one, one_mul] at he
  unfold dilationSum
  linarith

theorem nonempty_square_mass (B : Finset ℕ) (h : ℕ → ℝ) :
    (∑ d ∈ B.powerset.erase ∅, ∏ p ∈ d, (h p)^2) =
      eulerMass B (fun p => (h p)^2) - 1 := by
  have he := Finset.sum_erase_add (s := B.powerset)
    (f := fun d => ∏ p ∈ d, (h p)^2) (a := ∅) (by simp)
  dsimp only at he
  rw [Finset.prod_empty, powerset_weight_sum] at he
  linarith

/-- The omitted empty-support term leaves only a squared-weight Euler mass. -/
theorem square_dilation_error_bound (B : Finset ℕ) (h t : ℕ → ℝ)
    (F : ℝ → ℝ) (W A : ℝ)
    (hF : ∀ d ∈ B.powerset.erase ∅, 0 ≤ F (W/(∏ p ∈ d, t p)) ∧
      F (W/(∏ p ∈ d, t p)) ≤ A) :
    |F W - dilationSum B (fun p => -(h p)^2) t F W| ≤
      A * (eulerMass B (fun p => (h p)^2)-1) := by
  rw [abs_sub_comm, dilationSum_sub_empty]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ B.powerset.erase ∅, (∏ p ∈ d, (h p)^2)*A := by
      apply Finset.sum_le_sum
      intro d hd
      have hn : 0 ≤ ∏ p ∈ d, (h p)^2 := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
      rw [Finset.prod_neg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg hn, abs_of_nonneg (hF d hd).1]
      exact mul_le_mul_of_nonneg_left (hF d hd).2 hn
    _ = _ := by rw [← Finset.sum_mul, nonempty_square_mass, mul_comm]

/-- Every nonempty square dilation has scale at least z^2. -/
theorem square_scale_ge {B d : Finset ℕ} (hd : d ⊆ B) (hne : d.Nonempty)
    {z : ℝ} (hz : 1 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) :
    z^2 ≤ ∏ p ∈ d, (p : ℝ)^2 := by
  have hz0 : 0 ≤ z := by linarith
  have hprod : z^d.card ≤ ∏ p ∈ d, (p : ℝ) := by
    calc
      z^d.card = ∏ p ∈ d, z := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hz0) (fun p hp => hBz p (hd hp))
  have hpow : z ≤ z^d.card := by
    simpa using pow_le_pow_right₀ hz (show 1 ≤ d.card from Finset.card_pos.mpr hne)
  rw [Finset.prod_pow]
  nlinarith

/-- Exact cancellation replaces product(1+h) by product(1+h^2)-1. -/
theorem sharp_overlap_bound {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {z W : ℝ} (hz : 1 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hW : 0 ≤ W) :
    |supportSum (P \ B) h W - unrestrictedIE P B h W| ≤
      supportSum (P \ B) h (W/z^2) * (eulerMass B (fun p => (h p)^2)-1) := by
  rw [unrestrictedIE_square_identity hB (fun p hp => lt_of_lt_of_le Nat.zero_lt_one (hP p hp))]
  apply square_dilation_error_bound
  intro d hd
  have hdB := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hd)
  have hne : d.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hd).1
  have hh' : ∀ p ∈ P \ B, 0 ≤ h p := fun p hp => hh p (Finset.mem_sdiff.mp hp).1
  refine ⟨supportSum_nonneg hh' _, ?_⟩
  apply supportSum_mono_cutoff hh'
  apply div_le_div_of_nonneg_left hW (sq_pos_of_pos (by linarith : 0 < z))
  exact square_scale_ge hdB hne hz hBz

/-- Explicit second-moment envelopes suffice; no first-moment bound is needed. -/
theorem sharp_overlap_of_envelopes {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {z W A K : ℝ} (hz : 1 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hW : 0 ≤ W)
    (hA : supportSum (P \ B) h (W/z^2) ≤ A) (hK : (∑ p ∈ B, (h p)^2) ≤ K) :
    |supportSum (P \ B) h W - unrestrictedIE P B h W| ≤ A*(Real.exp K-1) := by
  have hJ := supportSum_nonneg (P := P \ B) (fun p hp => hh p (Finset.mem_sdiff.mp hp).1) (W/z^2)
  have hmass : 0 ≤ eulerMass B (fun p => (h p)^2)-1 := by
    rw [← nonempty_square_mass]
    exact Finset.sum_nonneg (fun d _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
  have hE : eulerMass B (fun p => (h p)^2)-1 ≤ Real.exp K-1 := by
    apply sub_le_sub_right _ 1
    exact (eulerMass_le_exp (fun _ _ => sq_nonneg _)).trans (Real.exp_le_exp.mpr hK)
  exact (sharp_overlap_bound hB hP hh hz hBz hW).trans (mul_le_mul hA hE hmass (hJ.trans hA))

/-- The J-weight correction is uniformly small as z grows, with one J-envelope. -/
theorem sharp_j_overlap {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {W A : ℝ} (hW : 0 ≤ W)
    (hA : supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) (W/(z : ℝ)^2) ≤ A) :
    |supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W -
      unrestrictedIE P B (fun p => 2/((p : ℝ)-2)) W| ≤
      A * (Real.exp (4/((z : ℝ)-3))-1) := by
  have hh : ∀ p ∈ P, 0 ≤ 2/((p : ℝ)-2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP p hp
    exact div_nonneg (by norm_num) (by linarith)
  exact sharp_overlap_of_envelopes (z := (z : ℝ)) hB
    (fun p hp => le_trans (by norm_num : 1 ≤ 3) (hP p hp)) hh
    (by exact_mod_cast (show 1 ≤ z by omega))
    (fun p hp => by exact_mod_cast hBz p hp) hW hA (square_weight_sum_le B z hz hBz)

/-- A finite geometric majorant, valid even before imposing a small-mass cutoff. -/
theorem eulerMass_complement_le_one {B : Finset ℕ} {h : ℕ → ℝ}
    (hh : ∀ p ∈ B, 0 ≤ h p) : eulerMass B h * (1-∑ p ∈ B, h p) ≤ 1 := by
  induction B using Finset.induction_on with
  | empty => simp [eulerMass]
  | @insert p B hp ih =>
    have hp0 := hh p (by simp)
    have hhB : ∀ q ∈ B, 0 ≤ h q := fun q hq => hh q (by simp [hq])
    have hi := ih hhB
    have hE := eulerMass_nonneg hhB
    have hS : 0 ≤ ∑ q ∈ B, h q := Finset.sum_nonneg hhB
    have he : eulerMass (insert p B) h = (1+h p)*eulerMass B h := Finset.prod_insert hp
    rw [he, Finset.sum_insert hp]
    have h1 := mul_nonneg hE (sq_nonneg (h p))
    have h2 := mul_nonneg (mul_nonneg hE hp0) hS
    nlinarith

theorem squareMass_le_ratio (B : Finset ℕ) (h : ℕ → ℝ) {K : ℝ}
    (hK : (∑ p ∈ B, (h p)^2) ≤ K) (hK1 : K < 1) :
    eulerMass B (fun p => (h p)^2)-1 ≤ K/(1-K) := by
  have hE := eulerMass_nonneg (B := B) (h := fun p => (h p)^2) (fun _ _ => sq_nonneg _)
  have hc := eulerMass_complement_le_one (B := B) (h := fun p => (h p)^2) (fun _ _ => sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (show 1-K ≤ 1-∑ p ∈ B, (h p)^2 by linarith) hE
  apply (le_div_iff₀ (show 0 < 1-K by linarith)).mpr
  nlinarith

/-- Rational alternative to the exponential bound when the second moment is <1. -/
theorem sharp_overlap_rational {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 1 ≤ p) {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {z W A K : ℝ} (hz : 1 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hW : 0 ≤ W)
    (hA : supportSum (P \ B) h (W/z^2) ≤ A)
    (hK : (∑ p ∈ B, (h p)^2) ≤ K) (hK1 : K < 1) :
    |supportSum (P \ B) h W - unrestrictedIE P B h W| ≤ A*(K/(1-K)) := by
  have hJ := supportSum_nonneg (P := P \ B) (fun p hp => hh p (Finset.mem_sdiff.mp hp).1) (W/z^2)
  have hmass : 0 ≤ eulerMass B (fun p => (h p)^2)-1 := by
    rw [← nonempty_square_mass]
    exact Finset.sum_nonneg (fun d _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
  exact (sharp_overlap_bound hB hP hh hz hBz hW).trans
    (mul_le_mul hA (squareMass_le_ratio B h hK hK1) hmass (hJ.trans hA))

/-- Purely rational J correction: no exponential or first-moment oracle. -/
theorem sharp_j_overlap_rational {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, 3 ≤ p) {z : ℕ} (hz : 8 ≤ z) (hBz : ∀ p ∈ B, z ≤ p)
    {W A : ℝ} (hW : 0 ≤ W)
    (hA : supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) (W/(z : ℝ)^2) ≤ A) :
    |supportSum (P \ B) (fun p => 2/((p : ℝ)-2)) W -
      unrestrictedIE P B (fun p => 2/((p : ℝ)-2)) W| ≤ A*(4/((z : ℝ)-7)) := by
  have hz8 : (8 : ℝ) ≤ z := by exact_mod_cast hz
  have hz3 : 0 < (z : ℝ)-3 := by linarith
  have hz7 : 0 < (z : ℝ)-7 := by linarith
  have hh : ∀ p ∈ P, 0 ≤ 2/((p : ℝ)-2) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hP p hp
    exact div_nonneg (by norm_num) (by linarith)
  have hK1 : 4/((z : ℝ)-3) < 1 := (div_lt_one hz3).mpr (by linarith)
  have he : (4/((z : ℝ)-3))/(1-4/((z : ℝ)-3)) = 4/((z : ℝ)-7) := by
    have hden : 1-4/((z : ℝ)-3) = ((z : ℝ)-7)/((z : ℝ)-3) := by
      field_simp
      ring
    rw [hden]
    field_simp
  have hr := sharp_overlap_rational (z := (z : ℝ)) hB
    (fun p hp => le_trans (by norm_num : 1 ≤ 3) (hP p hp)) hh
    (by exact_mod_cast (show 1 ≤ z by omega)) (fun p hp => by exact_mod_cast hBz p hp)
    hW hA (square_weight_sum_le B z (by omega) hBz) hK1
  simpa only [he] using hr

end LogDP
end Goldbach
