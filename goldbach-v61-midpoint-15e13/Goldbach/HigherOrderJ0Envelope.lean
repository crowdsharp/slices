import Goldbach.HigherOrderJ0

/-! Certified signed cofactor envelopes. Odd layers use upper bounds;
even layers use lower bounds. The new candidate preserves the earlier bound. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def signedCofactorLower (k : ℕ) (L U : ℝ) : ℝ := if Even k then L else -U
def signedCofactorUpper (k : ℕ) (L U : ℝ) : ℝ := if Even k then U else -L

theorem signedCofactor_bounds (k : ℕ) {L X U : ℝ} (hL : L ≤ X) (hU : X ≤ U) :
    signedCofactorLower k L U ≤ (-1 : ℝ)^k*X ∧
      (-1 : ℝ)^k*X ≤ signedCofactorUpper k L U := by
  unfold signedCofactorLower signedCofactorUpper
  rw [neg_one_pow_eq_ite]
  split_ifs <;> constructor <;> nlinarith

theorem signedCofactor_exact (k : ℕ) (X : ℝ) :
    signedCofactorLower k X X = (-1 : ℝ)^k*X ∧
      signedCofactorUpper k X X = (-1 : ℝ)^k*X := by
  unfold signedCofactorLower signedCofactorUpper
  rw [neg_one_pow_eq_ite]
  split_ifs <;> constructor <;> ring

def higherJ0Lower (P : Finset ℕ) (W : ℝ) : ℝ :=
  ∑ d ∈ activeRemovalSupports P W, (∏ p ∈ d, LogDP.jWeight p)*
    signedCofactorLower d.card (j0HybridLower (W/(primeProduct d : ℝ)))
      (j0HybridUpper (W/(primeProduct d : ℝ)))

def higherJ0Upper (P : Finset ℕ) (W : ℝ) : ℝ :=
  ∑ d ∈ activeRemovalSupports P W, (∏ p ∈ d, LogDP.jWeight p)*
    signedCofactorUpper d.card (j0HybridLower (W/(primeProduct d : ℝ)))
      (j0HybridUpper (W/(primeProduct d : ℝ)))

theorem higherJ0_envelope (P : Finset ℕ) (W : ℝ) :
    higherJ0Lower P W ≤ higherJ0Sum P W ∧ higherJ0Sum P W ≤ higherJ0Upper P W := by
  have hw (d : Finset ℕ) (hd : d ∈ activeRemovalSupports P W) :
      0 ≤ ∏ p ∈ d, LogDP.jWeight p := by
    apply Finset.prod_nonneg
    intro p hp
    have h5 := (missingPrimes_valid P W p (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hp)).2
    exact LogDP.jWeight_nonneg (by omega)
  rw [higherJ0Sum_eq_active]
  constructor
  · apply Finset.sum_le_sum
    intro d hd
    have hb := j0Hybrid_bounds (activeRemovalSupports_cofactor_ge_one hd)
    have h := mul_le_mul_of_nonneg_left (signedCofactor_bounds d.card hb.1 hb.2).1 (hw d hd)
    simpa only [mul_left_comm, mul_assoc] using h
  · apply Finset.sum_le_sum
    intro d hd
    have hb := j0Hybrid_bounds (activeRemovalSupports_cofactor_ge_one hd)
    have h := mul_le_mul_of_nonneg_left (signedCofactor_bounds d.card hb.1 hb.2).2 (hw d hd)
    simpa only [mul_left_comm, mul_assoc] using h

theorem higherJ0_envelope_exact_small (P : Finset ℕ) {W : ℝ} (hW : 0 ≤ W) (hsmall : W < 200) :
    higherJ0Lower P W = higherJ0Sum P W ∧ higherJ0Upper P W = higherJ0Sum P W := by
  have he (d : Finset ℕ) (hd : d ∈ activeRemovalSupports P W) :
      j0HybridLower (W/(primeProduct d : ℝ)) = J0Inclusive (W/(primeProduct d : ℝ)) ∧
      j0HybridUpper (W/(primeProduct d : ℝ)) = J0Inclusive (W/(primeProduct d : ℝ)) := by
    have hd1 : (1 : ℝ) ≤ primeProduct d := by
      exact_mod_cast removalProduct_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1)
    exact j0Hybrid_exact ((div_le_self hW hd1).trans_lt hsmall)
  rw [higherJ0Sum_eq_active]
  constructor
  · apply Finset.sum_congr rfl
    intro d hd
    rw [(he d hd).1, (he d hd).2, (signedCofactor_exact _ _).1]
    ring
  · apply Finset.sum_congr rfl
    intro d hd
    rw [(he d hd).1, (he d hd).2, (signedCofactor_exact _ _).2]
    ring

/-- At the fourth-power boundary the rational correction is needed.
If z<8 and this branch is reached, zero is a safe fallback candidate. -/
def higherJ0Candidate (P : Finset ℕ) (z : ℕ) (W : ℝ) : ℝ :=
  if W < (z : ℝ)^4 then LogDP.sieveDensity P*higherJ0Lower P W
  else if 8 ≤ z then LogDP.sieveDensity P*higherJ0Lower P W-4/((z : ℝ)-7)
  else 0

def improvedNormalizedJLower (P : Finset ℕ) (z : ℕ) (W : ℝ) : ℝ :=
  max (relaxedNormalizedJLower P W) (higherJ0Candidate P z W)

theorem higherJ0Candidate_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) {z : ℕ} (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ p) :
    higherJ0Candidate P z W ≤ LogDP.normalizedJ P W := by
  have hD := (LogDP.sieveDensity_pos (fun p hp => by have := (hP p hp).2; omega)).le
  have hlow := mul_le_mul_of_nonneg_left (higherJ0_envelope P W).1 hD
  unfold higherJ0Candidate
  split_ifs with hcut hz8
  · have hb := mul_le_mul_of_nonneg_left (higherJ0Sum_le_J_below_fourth hP hW
      (by exact_mod_cast hz) (fun p hp => by exact_mod_cast hmissing p hp) hcut) hD
    have he : LogDP.sieveDensity P*J P W = LogDP.normalizedJ P W := by
      rw [LogDP.normalizedJ, supportSum_eq_divisorSum (fun p hp => (hP p hp).1)]
      rfl
    exact hlow.trans (hb.trans_eq he)
  · have he := (abs_le.mp (higherJ0Sum_normalized_error hP hW hz8 hmissing)).1
    linarith
  · exact (LogDP.normalizedJ_bounds (fun p hp => by have := (hP p hp).2; omega) W).1

theorem improvedNormalizedJLower_ge_first_order (P : Finset ℕ) (z : ℕ) (W : ℝ) :
    relaxedNormalizedJLower P W ≤ improvedNormalizedJLower P z W := le_max_left _ _

theorem improvedNormalizedJLower_pos {P : Finset ℕ}
    (hP : ∀ p ∈ P, 5 ≤ p) (z : ℕ) (W : ℝ) : 0 < improvedNormalizedJLower P z W :=
  (relaxedNormalizedJLower_pos hP W).trans_le (improvedNormalizedJLower_ge_first_order P z W)

theorem improvedNormalizedJLower_le {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) {z : ℕ} (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ p) :
    improvedNormalizedJLower P z W ≤ LogDP.normalizedJ P W :=
  max_le (relaxedNormalizedJLower_le hP hW) (higherJ0Candidate_le hP (by linarith) hz hmissing)

theorem improvedNormalizedJLower_bounds {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) {z : ℕ} (hz : 1 ≤ z)
    (hmissing : ∀ p ∈ missingPrimes P W, z ≤ p) :
    0 < improvedNormalizedJLower P z W ∧ improvedNormalizedJLower P z W ≤ 1 :=
  ⟨improvedNormalizedJLower_pos (fun p hp => (hP p hp).2) z W,
    (improvedNormalizedJLower_le hP hW hz hmissing).trans
      (LogDP.normalizedJ_bounds (fun p hp => by have := (hP p hp).2; omega) W).2⟩

theorem improvedNormalizedJLower_rough_le {z : ℕ} (hz : 1 ≤ z) {W : ℝ} (hW : 1 ≤ W) :
    improvedNormalizedJLower (roughPrimes z) z W ≤ LogDP.normalizedJ (roughPrimes z) W :=
  improvedNormalizedJLower_le (roughPrimes_valid z) hW hz
    (fun p hp => ((mem_missing_roughPrimes (by linarith : 0 ≤ W)).mp hp).2.2.1)

end ArithmeticSupports
end Goldbach
