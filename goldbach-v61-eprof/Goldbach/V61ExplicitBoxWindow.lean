import Goldbach.V61ExplicitScale
import Goldbach.V61ThreePrimeTail

noncomputable section
namespace Goldbach.ExplicitP2P3
open Goldbach.Audit5C

def sieveCutoff (M : ℝ) : ℝ := M ^ (5 / 34 : ℝ)

/-- The grid upper endpoints and the exact simplex both bound the sum of the
three logarithmic coordinates. -/
def boxSumUpper (i j k : ℕ) : ℝ :=
  min (node (i+1)+node (j+1)+node (k+1)) (min (1-node k) (3/4))

def boxWindowExponent (M : ℝ) (i j k : ℕ) : ℝ :=
  (34 / 5 : ℝ) * (theta M - boxSumUpper i j k) / 2

def mixedWindow (M : ℝ) (q₁ q₂ q₃ : ℕ) : ℝ :=
  Real.sqrt (level M / ((q₁ : ℝ) * q₂ * q₃))

private theorem level_pos_le_self {M : ℝ} (hM : 10^2300 ≤ M) :
    0 < level M ∧ level M ≤ M := by
  have hM0 : 0 < M := (by positivity : (0 : ℝ) < 10^2300).trans_le hM
  have hL := log_ge_at_threshold hM
  have hL0 : 0 < Real.log M := by linarith only [hL]
  have hlog : 1 ≤ Real.log (Real.log M) := by
    apply (Real.le_log_iff_exp_le hL0).mpr
    linarith only [Real.exp_one_lt_d9, hL]
  have hden : (1 : ℝ) ≤ 25000000 * Real.log (Real.log M) := by linarith only [hlog]
  have hden0 : 0 < 25000000 * Real.log (Real.log M) := zero_lt_one.trans_le hden
  exact ⟨div_pos hM0 hden0, div_le_self hM0.le hden⟩

theorem theta_le_one_at_threshold {M : ℝ} (hM : 10^2300 ≤ M) : theta M ≤ 1 := by
  obtain ⟨hD, hDM⟩ := level_pos_le_self hM
  have hL : 0 < Real.log M := by linarith only [log_ge_at_threshold hM]
  exact (div_le_iff₀ hL).mpr (by simpa using Real.log_le_log hD hDM)

private theorem simplex_sum_le_three_quarters {x y z : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+2*z ≤ 1) :
    x+y+z ≤ 3/4 := by
  linarith only [hxy, hyz, hs]

theorem coordinates_le_boxSumUpper {x y z : ℝ}
    (hx : 5/34 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+2*z ≤ 1) :
    x+y+z ≤ boxSumUpper (cell x) (cell y) (cell z) := by
  have h := capped_sum hx hxy hyz hs
  exact le_min ((le_min_iff.mp h).1) (le_min (le_min_iff.mp h).2
    (simplex_sum_le_three_quarters hxy hyz hs))

theorem boxSumUpper_bounds {i j k : ℕ} (h : admitted i j k) :
    (309/680 : ℝ) ≤ boxSumUpper i j k ∧ boxSumUpper i j k ≤ 3/4 := by
  have hk : (k : ℝ) < 80 := by exact_mod_cast h.2.2.1
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · refine le_min ?_ (le_min ?_ (by norm_num))
    · unfold node
      push_cast
      linarith only [hi₀, hj₀, hk₀]
    · unfold node
      linarith only [hk]
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- The exact simplex cap certifies the mixed-profile range on every box. -/
theorem boxWindowExponent_bounds {M : ℝ} (hM : 10^2300 ≤ M) {i j k : ℕ}
    (h : (i,j,k) ∈ indices.toFinset) :
    0.8364 ≤ boxWindowExponent M i j k ∧ boxWindowExponent M i j k ≤ 1.855 := by
  have hu := boxSumUpper_bounds (index_iff_admitted.mp h)
  have hlow := theta_ge_at_threshold hM
  have hhigh := theta_le_one_at_threshold hM
  unfold boxWindowExponent
  constructor <;> linarith only [hu.1, hu.2, hlow, hhigh]

theorem boxWindowExponent_in_printed_range {M : ℝ} (hM : 10^2300 ≤ M) {i j k : ℕ}
    (h : (i,j,k) ∈ indices.toFinset) :
    0.8334 ≤ boxWindowExponent M i j k ∧ boxWindowExponent M i j k < 1.8866 :=
  let hh := boxWindowExponent_bounds hM h
  ⟨(by norm_num : (0.8334 : ℝ) ≤ 0.8364).trans hh.1,
    hh.2.trans_lt (by norm_num)⟩

/-- The physical product inequality gives the canonical mixed window. -/
theorem mixedWindow_in_box_of_ordered_product {q₁ q₂ q₃ : ℕ} {M : ℝ}
    (h₁ : 0 < q₁) (h₁₂ : q₁ ≤ q₂) (h₂₃ : q₂ ≤ q₃)
    (hprod : (q₁ : ℝ)*q₂*(q₃ : ℝ)^2 ≤ M)
    (hM : 10^2300 ≤ M) (hfloor : sieveCutoff M ≤ (q₁ : ℝ)) :
    let x := logCoordinate M q₁
    let y := logCoordinate M q₂
    let z := logCoordinate M q₃
    (cell x, cell y, cell z) ∈ indices.toFinset ∧
    sieveCutoff M ^ boxWindowExponent M (cell x) (cell y) (cell z) ≤ mixedWindow M q₁ q₂ q₃ ∧
    mixedWindow M q₁ q₂ q₃ < sieveCutoff M ^ (2 : ℕ) := by
  dsimp only
  let x := logCoordinate M q₁
  let y := logCoordinate M q₂
  let z := logCoordinate M q₃
  let L := Real.log M
  have hL : 0 < L := by dsimp [L]; linarith only [log_ge_at_threshold hM]
  have hM0 : 0 < M := (by positivity : (0 : ℝ)<10^2300).trans_le hM
  have hs0 : 0 < sieveCutoff M := by unfold sieveCutoff; positivity
  have h1 : 0 < (q₁ : ℝ) := by exact_mod_cast h₁
  have h2 : 0 < (q₂ : ℝ) := by exact_mod_cast (h₁.trans_le h₁₂)
  have h3 : 0 < (q₃ : ℝ) := by exact_mod_cast (h₁.trans_le (h₁₂.trans h₂₃))
  have hlogz : Real.log (sieveCutoff M) = (5/34 : ℝ)*L := Real.log_rpow hM0 _
  have hx : 5/34 ≤ x := by
    apply (le_div_iff₀ hL).mpr
    exact hlogz ▸ Real.log_le_log hs0 hfloor
  have hxy : x ≤ y := div_le_div_of_nonneg_right
    (Real.log_le_log h1 (by exact_mod_cast h₁₂)) hL.le
  have hyz : y ≤ z := div_le_div_of_nonneg_right
    (Real.log_le_log h2 (by exact_mod_cast h₂₃)) hL.le

  have hlogs := Real.log_le_log (by positivity) hprod
  rw [Real.log_mul (mul_ne_zero h1.ne' h2.ne') (pow_ne_zero _ h3.ne'),
    Real.log_mul h1.ne' h2.ne', Real.log_pow] at hlogs
  have hsum : x+y+2*z ≤ 1 := by
    unfold x y z logCoordinate
    rw [← add_div, ← mul_div_assoc, ← add_div, div_le_iff₀ hL, one_mul]
    exact_mod_cast hlogs
  have hsumBox := coordinates_le_boxSumUpper hx hxy hyz hsum
  have hsumLower : (3 * (5/34) : ℝ) ≤ x+y+z := by linarith only [hx, hxy, hyz]
  have hlogD : Real.log (level M) = theta M*L := by
    unfold theta L
    rw [div_mul_cancel₀ _ hL.ne']
  obtain ⟨hD, _⟩ := level_pos_le_self hM
  have hW0 : 0 < mixedWindow M q₁ q₂ q₃ := by unfold mixedWindow; positivity
  have hlogW : Real.log (mixedWindow M q₁ q₂ q₃) = (theta M-(x+y+z))*L/2 := by
    unfold mixedWindow
    rw [Real.log_sqrt (by positivity), Real.log_div hD.ne' (by positivity),
      Real.log_mul (mul_ne_zero h1.ne' h2.ne') h3.ne',
      Real.log_mul h1.ne' h2.ne', hlogD]
    have hxL : x*L = Real.log q₁ := div_mul_cancel₀ _ hL.ne'
    have hyL : y*L = Real.log q₂ := div_mul_cancel₀ _ hL.ne'
    have hzL : z*L = Real.log q₃ := div_mul_cancel₀ _ hL.ne'
    nlinarith only [hxL, hyL, hzL]
  refine ⟨point_in_enumerated_box hx hxy hyz hsum, ?_, ?_⟩
  · apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hs0 _) hW0).mp
    rw [Real.log_rpow hs0, hlogz, hlogW]
    change boxWindowExponent M (cell x) (cell y) (cell z) * ((5/34 : ℝ)*L) ≤ _
    unfold boxWindowExponent
    have h := mul_le_mul_of_nonneg_right hsumBox hL.le
    linarith only [h]
  · apply (Real.log_lt_log_iff hW0 (pow_pos hs0 _)).mp
    rw [hlogW, Real.log_pow, hlogz]
    have h := mul_le_mul_of_nonneg_right
      (show theta M-(x+y+z) ≤ (1-3*(5/34) : ℝ) by
        linarith only [theta_le_one_at_threshold hM, hsumLower]) hL.le
    norm_num
    linarith only [h, hL]

/-- The canonical cofactor's actual Selberg window is at least the box lower
window and lies strictly below z². -/
theorem ThreePrimeTail.mixedWindow_in_box {b q₁ q₂ q₃ m : ℕ} {M : ℝ}
    (h : ThreePrimeTail b q₁ q₂ q₃ m) (hM : 10^2300 ≤ M) (hb : (b : ℝ) ≤ M)
    (hfloor : sieveCutoff M ≤ (q₁ : ℝ)) :
    let x := logCoordinate M q₁
    let y := logCoordinate M q₂
    let z := logCoordinate M q₃
    (cell x, cell y, cell z) ∈ indices.toFinset ∧
    sieveCutoff M ^ boxWindowExponent M (cell x) (cell y) (cell z) ≤ mixedWindow M q₁ q₂ q₃ ∧
    mixedWindow M q₁ q₂ q₃ < sieveCutoff M ^ (2 : ℕ) := by
  apply mixedWindow_in_box_of_ordered_product h.prime₁.pos h.lt₁₂.le h.lt₂₃.le _ hM hfloor
  exact (show (q₁ : ℝ)*q₂*(q₃ : ℝ)^2 ≤ (b : ℝ) by exact_mod_cast h.small_product.le).trans hb

end Goldbach.ExplicitP2P3
