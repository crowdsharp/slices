import Oppermann.Window1Powers
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Real.Pi.Bounds

/-! Rational Taylor certificates for the elementary constants in Table 2.
The finite sums and error comparisons are proved using exact arithmetic. -/
namespace Oppermann
open scoped BigOperators

theorem log_bounds_from_series {x L U : ℝ} (n : ℕ) (hx : |1-x⁻¹| < 1)
    (hL : L < (∑ i ∈ Finset.range n, (1-x⁻¹)^(i+1)/((i+1 : ℕ) : ℝ)) -
      |1-x⁻¹|^(n+1)/(1-|1-x⁻¹|))
    (hU : (∑ i ∈ Finset.range n, (1-x⁻¹)^(i+1)/((i+1 : ℕ) : ℝ)) +
      |1-x⁻¹|^(n+1)/(1-|1-x⁻¹|) < U) :
    L < Real.log x ∧ Real.log x < U := by
  simp only [Nat.cast_add, Nat.cast_one] at hL hU
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [show 1-(1-x⁻¹) = x⁻¹ by ring, Real.log_inv] at h
  obtain ⟨ha,hb⟩ := abs_le.mp h
  constructor <;> linarith

theorem exp_bounds_from_series {x L U : ℝ} (n : ℕ) (hx : |x| ≤ 1) (hn : 0 < n)
    (hL : L < (∑ i ∈ Finset.range n, x^i/(i.factorial : ℝ)) -
      |x|^n*((n+1 : ℕ) : ℝ)/((n.factorial : ℝ)*n))
    (hU : (∑ i ∈ Finset.range n, x^i/(i.factorial : ℝ)) +
      |x|^n*((n+1 : ℕ) : ℝ)/((n.factorial : ℝ)*n) < U) :
    L < Real.exp x ∧ Real.exp x < U := by
  have h := Real.exp_bound hx hn
  obtain ⟨ha,hb⟩ := abs_le.mp h
  simp only [mul_div_assoc] at hL hU
  constructor <;> linarith

end Oppermann
namespace Oppermann.Window1
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem log_five_four_bounds :
    (22314355130/10^11 : ℝ) < Real.log (5/4) ∧ Real.log (5/4) < 22314355133/10^11 := by
  apply log_bounds_from_series 16 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_257_200_bounds :
    (250758718/10^9 : ℝ) < Real.log (257/200) ∧ Real.log (257/200) < 250758720/10^9 := by
  apply log_bounds_from_series 16 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_145_104_bounds :
    (332342843/10^9 : ℝ) < Real.log (145/104) ∧ Real.log (145/104) < 332342845/10^9 := by
  apply log_bounds_from_series 18 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem log_inner_scaled_bounds :
    (363833739/10^9 : ℝ) < Real.log (130616/90779) ∧ Real.log (130616/90779) < 363833741/10^9 := by
  apply log_bounds_from_series 18 <;> norm_num [Finset.sum_range_succ] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)

theorem exp_half_error_bounds :
    (45611970/10^8 : ℝ) < Real.exp (-157/200) ∧ Real.exp (-157/200) < 45611971/10^8 := by
  apply exp_bounds_from_series 14 <;> norm_num [Finset.sum_range_succ, Nat.factorial] <;> (rw [abs_of_pos (by norm_num)] <;> norm_num)


theorem log_base_identity : Real.log (N₀ : ℝ) = 101*Real.log 2 + 32*Real.log (5/4) := by
  have he : (N₀ : ℝ) = (2 : ℝ)^101*(5/4)^32 := by norm_num [N₀]
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num

theorem log_base_enclosure :
    (77148458/10^6 : ℝ) < Real.log (N₀ : ℝ) ∧ Real.log (N₀ : ℝ) < 77148459/10^6 := by
  rw [log_base_identity]
  have h := log_five_four_bounds
  have h2 := Real.log_two_near_10
  obtain ⟨ha,hb⟩ := abs_le.mp h2
  constructor <;> linarith

theorem log_s_enclosure :
    (943905/10^6 : ℝ) < Real.log (257/100) ∧ Real.log (257/100) < 943906/10^6 := by
  have he : Real.log (257/100) = Real.log 2 + Real.log (257/200) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [he]
  have h := log_257_200_bounds
  have h2 := Real.log_two_near_10
  obtain ⟨ha,hb⟩ := abs_le.mp h2
  constructor <;> linarith

theorem log_ratio_enclosure :
    (1025490/10^6 : ℝ) < Real.log (145/52) ∧ Real.log (145/52) < 1025491/10^6 := by
  have he : Real.log (145/52) = Real.log 2 + Real.log (145/104) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  rw [he]
  have h := log_145_104_bounds
  have h2 := Real.log_two_near_10
  obtain ⟨ha,hb⟩ := abs_le.mp h2
  constructor <;> linarith

theorem log_inner_enclosure :
    (-1022461/10^6 : ℝ) < Real.log (32654/90779) ∧ Real.log (32654/90779) < -1022460/10^6 := by
  have he : Real.log (32654/90779) = Real.log (130616/90779) - 2*Real.log 2 := by
    have h := Real.log_div (by norm_num : (130616/90779 : ℝ) ≠ 0) (by norm_num : (2 : ℝ)^2 ≠ 0)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  rw [he]
  have h := log_inner_scaled_bounds
  have h2 := Real.log_two_near_10
  obtain ⟨ha,hb⟩ := abs_le.mp h2
  constructor <;> linarith

theorem exp_error_enclosure :
    (208045/10^6 : ℝ) < Real.exp (-157/100) ∧ Real.exp (-157/100) < 208046/10^6 := by
  have he : Real.exp (-157/100) = (Real.exp (-157/200))^2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [he]
  have h := exp_half_error_bounds
  constructor <;> nlinarith

theorem squarefree_density_enclosure :
    (1215854/10^6 : ℝ) < 12/Real.pi^2 ∧ 12/Real.pi^2 < 1215855/10^6 := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have hpos := pow_pos Real.pi_pos 2
  constructor
  · apply (lt_div_iff₀ hpos).mpr
    nlinarith
  · apply (div_lt_iff₀ hpos).mpr
    nlinarith

theorem log_cutoff_uniform {X : ℝ} (hX : (N₀ : ℝ) ≤ X) :
    (8867638/10^6 : ℝ) < Real.log (X^(1/(87/10 : ℝ))) := by
  have hXpos : 0 < X := lt_of_lt_of_le (by exact_mod_cast base_pos) hX
  rw [Real.log_rpow hXpos]
  have hlog := Real.log_le_log (by exact_mod_cast base_pos) hX
  have hN := log_base_enclosure.1
  norm_num
  linarith

end Oppermann.Window1
