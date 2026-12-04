import Pass44TrigTaylor
import Pass43ScaledIntervals

namespace TwinBrunSieve.Certificate44
open Certificate43

/-- Add the next alternating term, in the generator's operation order. -/
def altAdd (n : ℕ) (A B : Box) : Box :=
  if n % 2 = 0 then add A B else sub A B

def oddPower (S : ℤ) (X : Box) : ℕ → Box
  | 0 => X
  | n+1 => mul S (oddPower S X n) (mul S X X)

def evenPower (S : ℤ) (X : Box) : ℕ → Box
  | 0 => mul S X X
  | n+1 => mul S (evenPower S X n) (mul S X X)

def sinPartial (S : ℤ) (X : Box) : ℕ → Box
  | 0 => point S 0
  | n+1 => altAdd n (sinPartial S X n)
      (divide S (oddPower S X n) (point S ((2*n+1).factorial : ℤ)))

def cosPartial (S : ℤ) (X : Box) : ℕ → Box
  | 0 => point S 1
  | n+1 => altAdd (n+1) (cosPartial S X n)
      (divide S (evenPower S X n) (point S ((2*n+2).factorial : ℤ)))

/-- An upper bound on the absolute value of any member, in integer units. -/
def radius (I : Box) : ℤ := max |I.lo| |I.hi|

def inflateClip (S : ℤ) (A : Box) (r : ℤ) : Box :=
  ⟨max (-S) (A.lo-r), min S (A.hi+r)⟩

def sinEval15 (S : ℤ) (X : Box) : Box :=
  inflateClip S (sinPartial S X 15)
    (ceilDiv (radius (oddPower S X 15)) ((31 : ℕ).factorial : ℤ))

def cosEval15 (S : ℤ) (X : Box) : Box :=
  inflateClip S (cosPartial S X 15)
    (ceilDiv (radius (evenPower S X 15)) ((32 : ℕ).factorial : ℤ))

theorem altAdd_contains {S : ℤ} {A B : Box} {a b : ℝ} (n : ℕ)
    (ha : Contains S A a) (hb : Contains S B b) :
    Contains S (altAdd n A B) (a + (-1 : ℝ)^n*b) := by
  unfold altAdd
  rw [neg_one_pow_eq_pow_mod_two]
  split_ifs with h
  · simpa [h] using add_contains ha hb
  · have hn : n % 2 = 1 := by omega
    simpa [hn, sub_eq_add_neg] using sub_contains ha hb

theorem oddPower_contains {S : ℤ} (hS : 0 < S) {X : Box} {x : ℝ}
    (hx : Contains S X x) (n : ℕ) :
    Contains S (oddPower S X n) (x^(2*n+1)) := by
  induction n with
  | zero => simpa [oddPower] using hx
  | succ n ih =>
    have h := mul_contains hS ih (mul_contains hS hx hx)
    convert h using 1
    ring

theorem evenPower_contains {S : ℤ} (hS : 0 < S) {X : Box} {x : ℝ}
    (hx : Contains S X x) (n : ℕ) :
    Contains S (evenPower S X n) (x^(2*n+2)) := by
  induction n with
  | zero => simpa [evenPower, pow_two] using mul_contains hS hx hx
  | succ n ih =>
    have h := mul_contains hS ih (mul_contains hS hx hx)
    convert h using 1
    ring

theorem factorialPoint_positive {S : ℤ} (hS : 0 < S) (n : ℕ) :
    0 < (point S (n.factorial : ℤ)).lo := by
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n) hS

theorem sinPartial_contains {S : ℤ} (hS : 0 < S) {X : Box} {x : ℝ}
    (hx : Contains S X x) (n : ℕ) :
    Contains S (sinPartial S X n)
      (∑ k ∈ Finset.range n, (-1 : ℝ)^k * x^(2*k+1)/(2*k+1).factorial) := by
  induction n with
  | zero => simpa [sinPartial] using point_contains hS 0
  | succ n ih =>
    have ht := divide_contains hS (oddPower_contains hS hx n)
      (point_contains hS ((2*n+1).factorial : ℤ))
      (Or.inl (factorialPoint_positive hS (2*n+1)))
    have h := altAdd_contains n ih ht
    simpa only [sinPartial, Finset.sum_range_succ, Int.cast_natCast, mul_div_assoc] using h

theorem cosPartial_contains {S : ℤ} (hS : 0 < S) {X : Box} {x : ℝ}
    (hx : Contains S X x) (n : ℕ) :
    Contains S (cosPartial S X n)
      (∑ k ∈ Finset.range (n+1), (-1 : ℝ)^k * x^(2*k)/(2*k).factorial) := by
  induction n with
  | zero => simpa [cosPartial] using point_contains hS 1
  | succ n ih =>
    have ht := divide_contains hS (evenPower_contains hS hx n)
      (point_contains hS ((2*n+2).factorial : ℤ))
      (Or.inl (factorialPoint_positive hS (2*n+2)))
    have h := altAdd_contains (n+1) ih ht
    simpa only [cosPartial, Finset.sum_range_succ, Int.cast_natCast, mul_div_assoc,
      Nat.mul_add, Nat.mul_one] using h

theorem abs_le_radius {S : ℤ} (hS : 0 < S) {I : Box} {x : ℝ}
    (hx : Contains S I x) : |x| ≤ (radius I : ℝ)/S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hl : -(radius I : ℝ) ≤ (I.lo : ℝ) := by
    exact_mod_cast (neg_le_of_abs_le (le_max_left |I.lo| |I.hi|))
  have hu : (I.hi : ℝ) ≤ (radius I : ℝ) := by
    exact_mod_cast ((le_abs_self I.hi).trans (le_max_right |I.lo| |I.hi|))
  apply abs_le.mpr
  constructor
  · simpa only [neg_div] using (div_le_div_of_nonneg_right hl hs.le).trans hx.1
  · exact hx.2.trans (div_le_div_of_nonneg_right hu hs.le)

/-- Round the Taylor remainder outwards, with the same signed ceiling as the generator. -/
theorem rounded_remainder {S : ℤ} (hS : 0 < S) {I : Box} {y : ℝ}
    (hy : Contains S I y) (d : ℕ) (hd : 0 < d) :
    |y|/(d : ℝ) ≤ (ceilDiv (radius I) (d : ℤ) : ℝ)/S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Certificate40.ceil_div_upper (radius I) (d : ℤ) (by exact_mod_cast hd)
  have ha := div_le_div_of_nonneg_right (abs_le_radius hS hy) hdR.le
  have hb := div_le_div_of_nonneg_right h hs.le
  exact ha.trans (by simpa only [ceilDiv, div_right_comm] using hb)

/-- Inflate a polynomial enclosure by a proved error, then intersect with [-1,1]. -/
theorem inflateClip_contains {S : ℤ} (hS : 0 < S) {A : Box} {r : ℤ} {p y : ℝ}
    (hp : Contains S A p) (he : |y-p| ≤ (r : ℝ)/S) (hy : |y| ≤ 1) :
    Contains S (inflateClip S A r) y := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hy' := abs_le.mp hy
  have he' := abs_le.mp he
  change (max (-S) (A.lo-r) : ℤ) / (S : ℝ) ≤ y ∧
    y ≤ (min S (A.hi+r) : ℤ) / (S : ℝ)
  push_cast
  rw [← max_div_div_right hs.le, ← min_div_div_right hs.le]
  simp only [neg_div, div_self (ne_of_gt hs), max_le_iff, le_min_iff, sub_div, add_div]
  constructor
  · exact ⟨hy'.1, by linarith [hp.1]⟩
  · exact ⟨hy'.2, by linarith [hp.2]⟩

/-- Complete soundness of the generator's 15-term sine interval on nonnegative inputs. -/
theorem sinEval15_contains {S : ℤ} (hS : 0 < S) {X : Box} {x : ℝ}
    (hx : Contains S X x) (hx0 : 0 ≤ x) : Contains S (sinEval15 S X) (Real.sin x) := by
  apply inflateClip_contains hS (sinPartial_contains hS hx 15) _ (Real.abs_sin_le_one x)
  have h := rounded_remainder hS (oddPower_contains hS hx 15) (31 : ℕ).factorial
    (Nat.factorial_pos 31)
  have hp : |x^31| = x^31 := abs_of_nonneg (pow_nonneg hx0 _)
  exact (sin_poly15_error hx0).trans (by simpa only [hp] using h)

/-- Complete soundness of the generator's 15-term cosine interval on nonnegative inputs. -/
theorem cosEval15_contains {S : ℤ} (hS : 0 < S) {X : Box} {x : ℝ}
    (hx : Contains S X x) (hx0 : 0 ≤ x) : Contains S (cosEval15 S X) (Real.cos x) := by
  apply inflateClip_contains hS (cosPartial_contains hS hx 15) _ (Real.abs_cos_le_one x)
  have h := rounded_remainder hS (evenPower_contains hS hx 15) (32 : ℕ).factorial
    (Nat.factorial_pos 32)
  have hp : |x^32| = x^32 := abs_of_nonneg (pow_nonneg hx0 _)
  exact (cos_poly15_error hx0).trans (by simpa only [hp] using h)

end TwinBrunSieve.Certificate44
