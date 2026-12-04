import Goldbach.CartesianDiagonal

/-! The Cartesian diagonal corrections for the actual unrestricted J0 cofactors.
The first prime-weight moment remains an explicit input; no reciprocal-prime
or simplex-integral estimate is assumed without a hypothesis. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian

/-- A real lower cutoff gives exactly the ceiling in the second-moment bound. -/
theorem jWeight_secondMass_real_cutoff {B : Finset ℕ} {z : ℝ}
    (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) :
    secondMass B LogDP.jWeight ≤ 4 / ((⌈z⌉₊ : ℝ) - 3) := by
  have hceil : (4 : ℕ) ≤ ⌈z⌉₊ := by
    have h : (4 : ℝ) ≤ (⌈z⌉₊ : ℝ) := hz.trans (Nat.le_ceil z)
    exact_mod_cast h
  exact LogDP.square_weight_sum_le B ⌈z⌉₊ hceil (fun p hp => Nat.ceil_le.mpr (hBz p hp))

theorem jWeight_nonneg_real_cutoff {B : Finset ℕ} {z : ℝ}
    (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) :
    ∀ p ∈ B, 0 ≤ LogDP.jWeight p := by
  intro p hp
  apply LogDP.jWeight_nonneg
  have : (3 : ℝ) ≤ p := by linarith [hBz p hp]
  exact_mod_cast this

/-- The even pair coefficient is 1/(2(2-2)!) = 1/2. -/
theorem jWeight_pair_diagonal_bound {B : Finset ℕ} {z M : ℝ} {F : ℕ → ℕ → ℝ}
    (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hM : 0 ≤ M)
    (hF : ∀ p ∈ B, 0 ≤ F p p ∧ F p p ≤ M) :
    0 ≤ pairCartesian B LogDP.jWeight F - pairDistinct B LogDP.jWeight F ∧
    pairCartesian B LogDP.jWeight F - pairDistinct B LogDP.jWeight F ≤
      (1/2 : ℝ) * (4 / ((⌈z⌉₊ : ℝ)-3)) * M := by
  have h := pair_diagonal_bounds hF (a := LogDP.jWeight)
  refine ⟨h.1, h.2.trans ?_⟩
  have hm := mul_le_mul_of_nonneg_right (jWeight_secondMass_real_cutoff hz hBz) hM
  linarith

/-- The even quadruple coefficient is 1/(2(4-2)!) = 1/4. -/
theorem jWeight_quad_diagonal_bound {B : Finset ℕ} {z M w : ℝ}
    {F : ℕ → ℕ → ℕ → ℕ → ℝ}
    (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hM : 0 ≤ M)
    (hF : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B,
      0 ≤ F p q r s ∧ F p q r s ≤ M)
    (hw : firstMass B LogDP.jWeight ≤ w) :
    0 ≤ quadCartesian B LogDP.jWeight F - quadDistinct B LogDP.jWeight F ∧
    quadCartesian B LogDP.jWeight F - quadDistinct B LogDP.jWeight F ≤
      (1/4 : ℝ) * (4 / ((⌈z⌉₊ : ℝ)-3)) * w^2 * M := by
  have h := quad_diagonal_of_moments (jWeight_nonneg_real_cutoff hz hBz) hM hF
    (jWeight_secondMass_real_cutoff hz hBz) hw
  constructor
  · exact h.1
  · calc
      _ ≤ _ := h.2
      _ = _ := by ring

/-- A safe numerical cap, including the case when W/z^k is below one. -/
def j0CofactorCap (W z : ℝ) (k : ℕ) : ℝ :=
  j0HybridUpper (max 1 (W/z^k))

theorem j0CofactorCap_nonneg (W z : ℝ) (k : ℕ) : 0 ≤ j0CofactorCap W z k :=
  (J0Inclusive_nonneg _).trans (j0Hybrid_bounds (le_max_left _ _)).2

theorem J0_cofactor_cap {W z D : ℝ} {k : ℕ}
    (hW : 0 ≤ W) (hz : 0 < z) (hD : z^k ≤ D) :
    0 ≤ J0Inclusive (W/D) ∧ J0Inclusive (W/D) ≤ j0CofactorCap W z k := by
  refine ⟨J0Inclusive_nonneg _, ?_⟩
  apply (J0Inclusive_monotone (div_le_div_of_nonneg_left hW (pow_pos hz _) hD)).trans
  exact (J0Inclusive_monotone (le_max_right _ _)).trans
    (j0Hybrid_bounds (le_max_left _ _)).2

theorem J0_pair_cofactor_cap {W z : ℝ} {p q : ℕ}
    (hW : 0 ≤ W) (hz : 0 < z) (hp : z ≤ (p : ℝ)) (hq : z ≤ (q : ℝ)) :
    0 ≤ J0Inclusive (W/((p : ℝ)*q)) ∧
    J0Inclusive (W/((p : ℝ)*q)) ≤ j0CofactorCap W z 2 := by
  apply J0_cofactor_cap hW hz
  simpa only [sq] using mul_le_mul hp hq (le_of_lt hz) (Nat.cast_nonneg p)

theorem J0_quad_cofactor_cap {W z : ℝ} {p q r s : ℕ}
    (hW : 0 ≤ W) (hz : 0 < z) (hp : z ≤ (p : ℝ)) (hq : z ≤ (q : ℝ))
    (hr : z ≤ (r : ℝ)) (hs : z ≤ (s : ℝ)) :
    0 ≤ J0Inclusive (W/((p : ℝ)*q*r*s)) ∧
    J0Inclusive (W/((p : ℝ)*q*r*s)) ≤ j0CofactorCap W z 4 := by
  apply J0_cofactor_cap hW hz
  have hpq : z*z ≤ (p : ℝ)*q := mul_le_mul hp hq (le_of_lt hz) (Nat.cast_nonneg p)
  have hrs : z*z ≤ (r : ℝ)*s := mul_le_mul hr hs (le_of_lt hz) (Nat.cast_nonneg r)
  have h := mul_le_mul hpq hrs (mul_nonneg (le_of_lt hz) (le_of_lt hz))
    (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q))
  convert h using 1 <;> ring

def j0PairCartesian (B : Finset ℕ) (W : ℝ) :=
  pairCartesian B LogDP.jWeight (fun p q => J0Inclusive (W/((p : ℝ)*q)))

def j0PairDistinct (B : Finset ℕ) (W : ℝ) :=
  pairDistinct B LogDP.jWeight (fun p q => J0Inclusive (W/((p : ℝ)*q)))

def j0QuadCartesian (B : Finset ℕ) (W : ℝ) :=
  quadCartesian B LogDP.jWeight (fun p q r s => J0Inclusive (W/((p : ℝ)*q*r*s)))

def j0QuadDistinct (B : Finset ℕ) (W : ℝ) :=
  quadDistinct B LogDP.jWeight (fun p q r s => J0Inclusive (W/((p : ℝ)*q*r*s)))

theorem j0_pair_diagonal_exact (B : Finset ℕ) (W : ℝ) :
    j0PairCartesian B W - j0PairDistinct B W =
      (∑ p ∈ B, (LogDP.jWeight p)^2 * J0Inclusive (W/(p : ℝ)^2)) / 2 := by
  simpa only [j0PairCartesian, j0PairDistinct, sq] using
    pair_diagonal_identity B LogDP.jWeight (fun p q => J0Inclusive (W/((p : ℝ)*q)))

/-- An unconditional finite J0 pair correction once the cutoff is at least four. -/
theorem j0_pair_diagonal_bound {B : Finset ℕ} {W z : ℝ}
    (hW : 0 ≤ W) (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) :
    0 ≤ j0PairCartesian B W - j0PairDistinct B W ∧
    j0PairCartesian B W - j0PairDistinct B W ≤
      (1/2 : ℝ) * (4 / ((⌈z⌉₊ : ℝ)-3)) * j0CofactorCap W z 2 :=
  jWeight_pair_diagonal_bound hz hBz (j0CofactorCap_nonneg W z 2)
    (fun p hp => J0_pair_cofactor_cap hW (by linarith) (hBz p hp) (hBz p hp))

/-- The first moment can be supplied by a later analytic estimate or a finite check. -/
theorem j0_quad_diagonal_bound {B : Finset ℕ} {W z w : ℝ}
    (hW : 0 ≤ W) (hz : 4 ≤ z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ))
    (hw : firstMass B LogDP.jWeight ≤ w) :
    0 ≤ j0QuadCartesian B W - j0QuadDistinct B W ∧
    j0QuadCartesian B W - j0QuadDistinct B W ≤
      (1/4 : ℝ) * (4 / ((⌈z⌉₊ : ℝ)-3)) * w^2 * j0CofactorCap W z 4 :=
  jWeight_quad_diagonal_bound hz hBz (j0CofactorCap_nonneg W z 4)
    (fun p hp q hq r hr s hs => J0_quad_cofactor_cap hW (by linarith)
      (hBz p hp) (hBz q hq) (hBz r hr) (hBz s hs)) hw

/-- Below the pair-product cutoff there is no diagonal cofactor at all. -/
theorem j0_pair_diagonal_vanishes {B : Finset ℕ} {W z : ℝ}
    (hz : 0 < z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^2) :
    j0PairCartesian B W = j0PairDistinct B W := by
  apply sub_eq_zero.mp
  rw [j0_pair_diagonal_exact]
  have hsum : (∑ p ∈ B, (LogDP.jWeight p)^2 * J0Inclusive (W/(p : ℝ)^2)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp0 : 0 < (p : ℝ) := hz.trans_le (hBz p hp)
    have hprod : z^2 ≤ (p : ℝ)^2 := by nlinarith [hBz p hp]
    rw [J0Inclusive_eq_zero_of_lt_one ((div_lt_one (sq_pos_of_pos hp0)).mpr (hcut.trans_le hprod)), mul_zero]
  rw [hsum, zero_div]

/-- Strictly below z^4 every ordered quadruple cofactor vanishes, repeated or not. -/
theorem j0_quad_below_cutoff {B : Finset ℕ} {W z : ℝ}
    (hz : 0 < z) (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^4) :
    j0QuadCartesian B W = 0 ∧ j0QuadDistinct B W = 0 := by
  have hzero : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, ∀ s ∈ B,
      J0Inclusive (W/((p : ℝ)*q*r*s)) = 0 := by
    intro p hp q hq r hr s hs
    have hpq := mul_le_mul (hBz p hp) (hBz q hq) (le_of_lt hz) (Nat.cast_nonneg p)
    have hrs := mul_le_mul (hBz r hr) (hBz s hs) (le_of_lt hz) (Nat.cast_nonneg r)
    have hh := mul_le_mul hpq hrs (mul_nonneg (le_of_lt hz) (le_of_lt hz))
      (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q))
    have hprod : z^4 ≤ (p : ℝ)*q*r*s := by convert hh using 1 <;> ring
    have hpos : 0 < (p : ℝ)*q*r*s := (pow_pos hz 4).trans_le hprod
    exact J0Inclusive_eq_zero_of_lt_one ((div_lt_one hpos).mpr (hcut.trans_le hprod))
  constructor <;>
    dsimp only [j0QuadCartesian, j0QuadDistinct, quadCartesian, quadDistinct, sum4] <;>
    apply (div_eq_zero_iff).mpr <;> left <;>
    apply Finset.sum_eq_zero <;> intro p hp <;>
    apply Finset.sum_eq_zero <;> intro q hq <;>
    apply Finset.sum_eq_zero <;> intro r hr <;>
    apply Finset.sum_eq_zero <;> intro s hs <;>
    simp [hzero p hp q hq r hr s hs]

end ArithmeticSupports
end Goldbach
