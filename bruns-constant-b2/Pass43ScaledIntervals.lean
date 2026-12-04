import Pass42ScaledProducts

namespace TwinBrunSieve.Certificate43

/-- Integer endpoints at a shared scale. Soundness is tracked by Contains. -/
structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def Contains (S : ℤ) (I : Box) (x : ℝ) : Prop :=
  (I.lo : ℝ)/S ≤ x ∧ x ≤ (I.hi : ℝ)/S

def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)
def min4 (a b c d : ℤ) : ℤ := min (min a b) (min c d)
def max4 (a b c d : ℤ) : ℤ := max (max a b) (max c d)
def point (S n : ℤ) : Box := ⟨n*S,n*S⟩
def fracPos (S p q : ℤ) : Box := ⟨p*S/q,ceilDiv (p*S) q⟩
def neg (I : Box) : Box := ⟨-I.hi,-I.lo⟩
def add (I J : Box) : Box := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : Box) : Box := ⟨I.lo-J.hi,I.hi-J.lo⟩
def mul (S : ℤ) (I J : Box) : Box :=
  ⟨min4 (I.lo*J.lo) (I.lo*J.hi) (I.hi*J.lo) (I.hi*J.hi)/S,
    ceilDiv (max4 (I.lo*J.lo) (I.lo*J.hi) (I.hi*J.lo) (I.hi*J.hi)) S⟩
def divPos (S : ℤ) (I J : Box) : Box :=
  ⟨min4 (I.lo*S/J.lo) (I.lo*S/J.hi) (I.hi*S/J.lo) (I.hi*S/J.hi),
    max4 (ceilDiv (I.lo*S) J.lo) (ceilDiv (I.lo*S) J.hi)
      (ceilDiv (I.hi*S) J.lo) (ceilDiv (I.hi*S) J.hi)⟩
def divide (S : ℤ) (I J : Box) : Box :=
  if 0 < J.lo then divPos S I J else divPos S (neg I) (neg J)

theorem point_contains {S : ℤ} (hS : 0 < S) (n : ℤ) : Contains S (point S n) n := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  simp [Contains,point,Int.cast_mul,hs]

theorem fracPos_contains {S q : ℤ} (hS : 0 < S) (hq : 0 < q) (p : ℤ) :
    Contains S (fracPos S p q) ((p : ℝ)/q) := by
  have hs : (S : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hS
  have h := Certificate41.scaled_rounding (A := p*S) (C := p*S) hq
    (by exact_mod_cast hS : (0 : ℝ) < S) ⟨le_rfl,le_rfl⟩
  simp only [Int.cast_mul,mul_div_mul_right _ _ hs] at h
  exact h

theorem neg_contains {S : ℤ} {I : Box} {x : ℝ} (hx : Contains S I x) :
    Contains S (neg I) (-x) := by
  change ((-I.hi : ℤ) : ℝ)/S ≤ -x ∧ -x ≤ ((-I.lo : ℤ) : ℝ)/S
  push_cast
  simp only [neg_div]
  exact ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem add_contains {S : ℤ} {I J : Box} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (add I J) (x+y) :=
  Certificate41.scaled_add_bounds hx hy

theorem sub_contains {S : ℤ} {I J : Box} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (sub I J) (x-y) := by
  simpa only [sub_eq_add_neg] using add_contains hx (neg_contains hy)

theorem mul_contains {S : ℤ} (hS : 0 < S) {I J : Box} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (mul S I J) (x*y) :=
  Certificate42.rounded_product_minmax hS hx hy

theorem min4_bounds (a b c d : ℤ) :
    min4 a b c d ≤ a ∧ min4 a b c d ≤ b ∧ min4 a b c d ≤ c ∧ min4 a b c d ≤ d :=
  ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
   (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

theorem max4_bounds (a b c d : ℤ) :
    a ≤ max4 a b c d ∧ b ≤ max4 a b c d ∧ c ≤ max4 a b c d ∧ d ≤ max4 a b c d :=
  ⟨(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
   (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩

/-- An integer endpoint comparison remains valid after casting and positive scaling. -/
theorem scaled_le {S a b : ℤ} (hS : 0 < S) (h : a ≤ b) : (a : ℝ)/S ≤ (b : ℝ)/S :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by exact_mod_cast hS.le)

/-- The implemented four rounded quotient candidates bound actual division. -/
theorem divPos_contains {S : ℤ} (hS : 0 < S) {I J : Box} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) (hj : 0 < J.lo) :
    Contains S (divPos S I J) (x/y) := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hc : (0 : ℝ) < (J.lo : ℝ)/S := div_pos (by exact_mod_cast hj) hs
  have hd : (0 : ℝ) < (J.hi : ℝ)/S := (hc.trans_le hy.1).trans_le hy.2
  have hjhi : 0 < J.hi := by
    have h : (0 : ℝ) < J.hi := (div_pos_iff.mp hd).resolve_right (by intro h; linarith [h.2]) |>.1
    exact_mod_cast h
  have lower (u v : ℤ) (hv : 0 < v) :
      ((u*S/v : ℤ) : ℝ)/S ≤ ((u : ℝ)/S)/((v : ℝ)/S) := by
    have h := (fracPos_contains hS hv u).1
    simpa only [div_div_div_cancel_right₀ (ne_of_gt hs) _ _] using h
  have upper (u v : ℤ) (hv : 0 < v) :
      ((u : ℝ)/S)/((v : ℝ)/S) ≤ ((ceilDiv (u*S) v : ℤ) : ℝ)/S := by
    have h := (fracPos_contains hS hv u).2
    simpa only [div_div_div_cancel_right₀ (ne_of_gt hs) _ _] using h
  have ml := min4_bounds (I.lo*S/J.lo) (I.lo*S/J.hi) (I.hi*S/J.lo) (I.hi*S/J.hi)
  have mu := max4_bounds (ceilDiv (I.lo*S) J.lo) (ceilDiv (I.lo*S) J.hi)
    (ceilDiv (I.hi*S) J.lo) (ceilDiv (I.hi*S) J.hi)
  exact Certificate41.div_four_corners hx hc hy
    ⟨(scaled_le hS ml.2.1).trans (lower I.lo J.hi hjhi),
      (scaled_le hS ml.1).trans (lower I.lo J.lo hj),
      (scaled_le hS ml.2.2.2).trans (lower I.hi J.hi hjhi),
      (scaled_le hS ml.2.2.1).trans (lower I.hi J.lo hj)⟩
    ⟨(upper I.lo J.hi hjhi).trans (scaled_le hS mu.2.1),
      (upper I.lo J.lo hj).trans (scaled_le hS mu.1),
      (upper I.hi J.hi hjhi).trans (scaled_le hS mu.2.2.2),
      (upper I.hi J.lo hj).trans (scaled_le hS mu.2.2.1)⟩

/-- Division is sound on either side of zero; intervals spanning zero are excluded. -/
theorem divide_contains {S : ℤ} (hS : 0 < S) {I J : Box} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) (hj : 0 < J.lo ∨ J.hi < 0) :
    Contains S (divide S I J) (x/y) := by
  unfold divide
  split_ifs with h
  · exact divPos_contains hS hx hy h
  · have hn : 0 < (neg J).lo := by obtain hpos | hneg := hj; contradiction; exact neg_pos.mpr hneg
    simpa only [neg_div_neg_eq] using divPos_contains hS (neg_contains hx) (neg_contains hy) hn

end TwinBrunSieve.Certificate43
