import Goldbach.LogInterval

/-! Direct, single-rounded interval division matching IVal.__truediv__.
The zero-spanning exception is modeled by an Option wrapper. -/
namespace Goldbach
namespace FixedPoint

def divPositiveCode (s : ℤ) (I J : Interval) : Interval :=
  if 0 ≤ I.lo then ⟨I.lo*s/J.hi,ceilDiv (I.hi*s) J.lo⟩
  else if I.hi ≤ 0 then ⟨I.lo*s/J.lo,ceilDiv (I.hi*s) J.hi⟩
  else ⟨I.lo*s/J.lo,ceilDiv (I.hi*s) J.lo⟩

def divCode (s : ℤ) (I J : Interval) : Interval :=
  if 0 < J.lo then divPositiveCode s I J else divPositiveCode s (neg I) (neg J)

def ZeroFree (J : Interval) : Prop := 0 < J.lo ∨ J.hi < 0

def divChecked (s : ℤ) (I J : Interval) : Option Interval :=
  if J.lo ≤ 0 ∧ 0 ≤ J.hi then none else some (divCode s I J)

theorem divChecked_none_iff (s : ℤ) (I J : Interval) :
    divChecked s I J = none ↔ J.lo ≤ 0 ∧ 0 ≤ J.hi := by
  simp [divChecked]

theorem divChecked_some {s : ℤ} {I J : Interval} (hJ : ZeroFree J) :
    divChecked s I J = some (divCode s I J) := by
  have hz : ¬(J.lo ≤ 0 ∧ 0 ≤ J.hi) := by rcases hJ with h | h <;> omega
  simp [divChecked, hz]

theorem div_le_div_nonpos_numerator {a c d : ℝ}
    (ha : a ≤ 0) (hc : 0 < c) (hcd : c ≤ d) : a/c ≤ a/d := by
  have h := div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hc hcd
  simpa only [neg_div, neg_le_neg_iff] using h

theorem quotient_nonneg_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (ha : 0 ≤ a) (hc : 0 < c) :
    a/d ≤ x/y ∧ x/y ≤ b/c := by
  have hy0 : 0 < y := hc.trans_le hy.1
  have hb : 0 ≤ b := ha.trans (hx.1.trans hx.2)
  constructor
  · exact (div_le_div_of_nonneg_left ha hy0 hy.2).trans
      (div_le_div_of_nonneg_right hx.1 hy0.le)
  · exact (div_le_div_of_nonneg_right hx.2 hy0.le).trans
      (div_le_div_of_nonneg_left hb hc hy.1)

theorem quotient_nonpos_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) (hb : b ≤ 0) (hc : 0 < c) :
    a/c ≤ x/y ∧ x/y ≤ b/d := by
  have hy0 : 0 < y := hc.trans_le hy.1
  have ha : a ≤ 0 := (hx.1.trans hx.2).trans hb
  constructor
  · exact (div_le_div_nonpos_numerator ha hc hy.1).trans
      (div_le_div_of_nonneg_right hx.1 hy0.le)
  · exact (div_le_div_of_nonneg_right hx.2 hy0.le).trans
      (div_le_div_nonpos_numerator hb hy0 hy.2)

theorem quotient_cross_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : 0 < c) : a/c ≤ x/y ∧ x/y ≤ b/c := by
  have hy0 : 0 < y := hc.trans_le hy.1
  constructor
  · exact (div_le_div_nonpos_numerator ha hc hy.1).trans
      (div_le_div_of_nonneg_right hx.1 hy0.le)
  · exact (div_le_div_of_nonneg_right hx.2 hy0.le).trans
      (div_le_div_of_nonneg_left hb hc hy.1)

/-- One floor/ceiling operation after multiplication by the common scale. -/
theorem roundedQuotient_sound {s l u dl du : ℤ} (hs : 0 < s)
    (hdl : 0 < dl) (hdu : 0 < du) {x : ℝ}
    (hx : (l : ℝ)/(dl : ℝ) ≤ x ∧ x ≤ (u : ℝ)/(du : ℝ)) :
    Contains s ⟨l*s/dl,ceilDiv (u*s) du⟩ x := by
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  have hl := (rational_sound s l hdl).1.trans (mul_le_mul_of_nonneg_left hx.1 hsR)
  have hu := (mul_le_mul_of_nonneg_left hx.2 hsR).trans (rational_sound s u hdu).2
  simpa only [Contains, rational, mul_comm] using And.intro hl hu

theorem divPositiveCode_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hJ : 0 < J.lo) (hx : Contains s I x) (hy : Contains s J y) :
    Contains s (divPositiveCode s I J) (x/y) := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  have hJhi : 0 < J.hi := hJ.trans_le (contains_ordered hy)
  have hJR : (0 : ℝ) < J.lo := by exact_mod_cast hJ
  unfold divPositiveCode
  split_ifs with hpos hneg
  · have hb := quotient_nonneg_bounds hx hy (by exact_mod_cast hpos) hJR
    rw [mul_div_mul_left _ _ hsR] at hb
    exact roundedQuotient_sound hs hJhi hJ hb
  · have hb := quotient_nonpos_bounds hx hy (by exact_mod_cast hneg) hJR
    rw [mul_div_mul_left _ _ hsR] at hb
    exact roundedQuotient_sound hs hJ hJhi hb
  · have hb := quotient_cross_bounds hx hy (by exact_mod_cast (le_of_not_ge hpos))
      (by exact_mod_cast (le_of_not_ge hneg)) hJR
    rw [mul_div_mul_left _ _ hsR] at hb
    exact roundedQuotient_sound hs hJ hJ hb

theorem divCode_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hJ : ZeroFree J) (hx : Contains s I x) (hy : Contains s J y) :
    Contains s (divCode s I J) (x/y) := by
  unfold divCode
  split_ifs with hpos
  · exact divPositiveCode_sound hs hpos hx hy
  · have hneg : J.hi < 0 := hJ.resolve_left hpos
    have hh := divPositiveCode_sound hs (by change 0 < -J.hi; omega) (neg_sound hx) (neg_sound hy)
    simpa only [neg_div_neg_eq] using hh

theorem zeroFree_value_ne_zero {s : ℤ} (hs : 0 < s) {J : Interval} {y : ℝ}
    (hJ : ZeroFree J) (hy : Contains s J y) : y ≠ 0 := by
  rcases hJ with h | h
  · exact ne_of_gt (Logarithm.contained_pos hs h hy)
  · have hn : 0 < -y := Logarithm.contained_pos hs
      (by change 0 < -J.hi; omega) (neg_sound hy)
    linarith

theorem divCode_ordered {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hJ : ZeroFree J) (hx : Contains s I x) (hy : Contains s J y) :
    (divCode s I J).lo ≤ (divCode s I J).hi := contains_ordered (divCode_sound hs hJ hx hy)

theorem divChecked_sound {s : ℤ} (hs : 0 < s) {I J K : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) (hK : divChecked s I J = some K) :
    Contains s K (x/y) := by
  have hJ : ZeroFree J := by
    by_contra h
    have hz : J.lo ≤ 0 ∧ 0 ≤ J.hi := by unfold ZeroFree at h; omega
    simp [divChecked, hz] at hK
  rw [divChecked_some hJ] at hK
  cases Option.some.inj hK
  exact divCode_sound hs hJ hx hy

/-- Exact positive integer denominators recover the previously proved divInt
model, including all numerator-sign branches. -/
theorem divCode_exact_den {s n : ℤ} (hs : 0 < s) (hn : 0 < n) (I : Interval) :
    divCode s I (exact s n) = divInt I n := by
  have hd : 0 < (exact s n).lo := mul_pos hs hn
  rw [divCode, if_pos hd]
  have he : divPositiveCode s I (exact s n) =
      ⟨I.lo*s/(n*s),ceilDiv (I.hi*s) (n*s)⟩ := by
    unfold divPositiveCode
    split_ifs <;> simp only [exact, mul_comm s n]
  rw [he]
  exact divInt_scaled_eq hs I n

end FixedPoint
end Goldbach
