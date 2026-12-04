import Goldbach.EinEvaluator

/-! Certified power and coefficient recurrences for the finite Rankin
correction. Logarithmic ratio intervals are explicit inputs. -/
open scoped BigOperators
namespace Goldbach
namespace RankinSeries
namespace Evaluation
open FixedPoint

/-- The interval returned before max(0, coefficient.hi). -/
def coefficient (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval) (k : ℕ) : Interval :=
  sub (sumInterval P (fun p => divInt (mulCode s (exact s 2) (power s (Y p) k)) p))
    (divInt (exact s 2) k)

def clippedUnits (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval) (k : ℕ) : ℤ :=
  max 0 (coefficient s P Y k).hi

theorem coefficient_sound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {Y : ℕ → Interval} {y : ℕ → ℝ}
    (hY : ∀ p ∈ P, Contains s (Y p) (y p)) {k : ℕ} (hk : 0 < k) :
    Contains s (coefficient s P Y k) (correctionCoefficient P smallWeight y k) := by
  have hsum := sumInterval_sound P
    (fun p => divInt (mulCode s (exact s 2) (power s (Y p) k)) p)
    (fun p => 2*(y p)^k/(p : ℝ)) (fun p hp => by
      have hh := divInt_sound (by exact_mod_cast hP p hp : (0 : ℤ) < p)
        (mulCode_sound hs (exact_sound s 2) (power_sound hs (hY p hp) k))
      simpa only [Int.cast_ofNat, Int.cast_natCast] using hh)
  have hbase := divInt_sound (by exact_mod_cast hk : (0 : ℤ) < k) (exact_sound s 2)
  simpa only [coefficient, correctionCoefficient, smallWeight, Int.cast_natCast,
    Int.cast_ofNat, div_mul_eq_mul_div] using sub_sound hsum hbase

theorem clippedUnits_nonneg (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval) (k : ℕ) :
    0 ≤ clippedUnits s P Y k := le_max_left _ _

theorem clippedUnits_bound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {Y : ℕ → Interval} {y : ℕ → ℝ}
    (hY : ∀ p ∈ P, Contains s (Y p) (y p)) {k : ℕ} (hk : 0 < k) :
    (s : ℝ)*max (correctionCoefficient P smallWeight y k) 0 ≤ (clippedUnits s P Y k : ℝ) := by
  have hc := (coefficient_sound hs hP hY hk).2
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  rw [mul_max_of_nonneg _ _ hsR, mul_zero]
  change max _ 0 ≤ ((max 0 (coefficient s P Y k).hi : ℤ) : ℝ)
  push_cast
  exact max_le (hc.trans (le_max_right _ _)) (le_max_left _ _)

/-- The zero coefficient is skipped exactly as in precompute_rr_above. -/
def correctionTermUnits (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval) (X : Interval) (k : ℕ) : ℤ :=
  let c := clippedUnits s P Y k
  if 0 < c then (mulCode s (point c) (term s X k)).hi else 0

theorem correctionTermUnits_eq (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval) (X : Interval) (k : ℕ) :
    correctionTermUnits s P Y X k =
      (mulCode s (point (clippedUnits s P Y k)) (term s X k)).hi := by
  unfold correctionTermUnits
  dsimp only
  split_ifs with h
  · rfl
  · have hc : clippedUnits s P Y k = 0 := by
      have hn := clippedUnits_nonneg s P Y k
      omega
    rw [hc, mulCode_zero_left]
    rfl

theorem correctionTermUnits_bound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {Y : ℕ → Interval} {y : ℕ → ℝ}
    (hY : ∀ p ∈ P, Contains s (Y p) (y p)) {X : Interval} {x : ℝ}
    (hX : Contains s X x) (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    (s : ℝ)*(max (correctionCoefficient P smallWeight y k) 0*expTerm x k) ≤
      (correctionTermUnits s P Y X k : ℝ) := by
  rw [correctionTermUnits_eq]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hc := clippedUnits_bound hs hP hY hk
  have hm := (mulCode_sound hs (point_sound hs (clippedUnits s P Y k))
    (term_sound hs hX k)).2
  have hc' : max (correctionCoefficient P smallWeight y k) 0 ≤
      (clippedUnits s P Y k : ℝ)/(s : ℝ) :=
    (le_div_iff₀ hsR).mpr (by simpa only [mul_comm] using hc)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc' (expTerm_nonneg hx k)) hsR.le).trans hm

def correctionUnits (s : ℤ) (P : Finset ℕ) (Y : ℕ → Interval) (X : Interval) : ℤ :=
  ∑ k ∈ Finset.range 23, correctionTermUnits s P Y X (k+1)

theorem correctionUnits_bound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {Y : ℕ → Interval} {y : ℕ → ℝ}
    (hY : ∀ p ∈ P, Contains s (Y p) (y p)) {X : Interval} {x : ℝ}
    (hX : Contains s X x) (hx : 0 ≤ x) :
    (s : ℝ)*correctionPolynomial P smallWeight y x ≤ (correctionUnits s P Y X : ℝ) := by
  unfold correctionPolynomial correctionUnits
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => correctionTermUnits_bound hs hP hY hX hx (by omega))

def tail24 (s : ℤ) (X : Interval) : Interval := mulCode s (exact s 24) (term s X 24)

theorem tail24_sound {s : ℤ} (hs : 0 < s) {X : Interval} {x : ℝ} (hX : Contains s X x) :
    Contains s (tail24 s X) (24*expTerm x 24) := by
  simpa only [tail24, Int.cast_ofNat] using mulCode_sound hs (exact_sound s 24) (term_sound hs hX 24)

theorem finiteCorrection_bound {s : ℤ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 0 < p) {Y : ℕ → Interval} {y : ℕ → ℝ}
    (hY : ∀ p ∈ P, Contains s (Y p) (y p)) {X : Interval} {x : ℝ}
    (hX : Contains s X x) (hx : 0 ≤ x) :
    (s : ℝ)*(correctionPolynomial P smallWeight y x+24*expTerm x 24) ≤
      ((correctionUnits s P Y X+(tail24 s X).hi : ℤ) : ℝ) := by
  have hc := correctionUnits_bound hs hP hY hX hx
  have ht := (tail24_sound hs hX).2
  push_cast
  nlinarith

end Evaluation
end RankinSeries
end Goldbach
