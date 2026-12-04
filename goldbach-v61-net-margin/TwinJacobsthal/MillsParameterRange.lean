import TwinJacobsthal.PowerLogComparison

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

def millsSieveThreshold (r : ℕ) : ℝ := 64 * ((r : ℝ) + 1) / (64 * (r : ℝ) - 213)

def millsCorrectedThreshold (r : ℕ) : ℝ := max (3 / 2) (millsSieveThreshold r)

theorem mills_denominator_pos {r : ℕ} (hr : 4 ≤ r) : 0 < 64 * (r : ℝ) - 213 := by
  have h : (4 : ℝ) ≤ r := by exact_mod_cast hr
  linarith

theorem millsSieveThreshold_gt_one {r : ℕ} (hr : 4 ≤ r) : 1 < millsSieveThreshold r := by
  unfold millsSieveThreshold
  rw [lt_div_iff₀ (mills_denominator_pos hr)]
  linarith

theorem mills_sieve_exponent_gap_iff {r : ℕ} (hr : 4 ≤ r) (β : ℝ) :
    277 * β / (64 * ((r : ℝ) + 1)) < β - 1 ↔ millsSieveThreshold r < β := by
  have hd := mills_denominator_pos hr
  have ht : 0 < 64 * ((r : ℝ) + 1) := by positivity
  unfold millsSieveThreshold
  rw [div_lt_iff₀ ht, div_lt_iff₀ hd]
  constructor <;> intro h <;> nlinarith

theorem mills_sieve_power_isLittleO_iff {r : ℕ} (hr : 4 ≤ r) (β : ℝ) :
    ((fun x : ℝ => x ^ (277 * β / (64 * ((r : ℝ) + 1)))) =o[atTop]
      powerLogScale (β - 1)) ↔ millsSieveThreshold r < β := by
  rw [power_isLittleO_powerLogScale_iff, mills_sieve_exponent_gap_iff hr]

theorem mills_squarefree_exponent_gap_iff (β : ℝ) : β / 3 < β - 1 ↔ 3 / 2 < β := by
  constructor <;> intro h <;> linarith

theorem mills_squarefree_power_isLittleO_iff (β : ℝ) :
    ((fun x : ℝ => x ^ (β / 3)) =o[atTop] powerLogScale (β - 1)) ↔ 3 / 2 < β := by
  rw [power_isLittleO_powerLogScale_iff, mills_squarefree_exponent_gap_iff]

theorem mills_combined_power_conditions_iff {r : ℕ} (hr : 4 ≤ r) (β : ℝ) :
    (((fun x : ℝ => x ^ (277 * β / (64 * ((r : ℝ) + 1)))) =o[atTop]
        powerLogScale (β - 1)) ∧
      ((fun x : ℝ => x ^ (β / 3)) =o[atTop] powerLogScale (β - 1))) ↔
      millsCorrectedThreshold r < β := by
  rw [mills_sieve_power_isLittleO_iff hr, mills_squarefree_power_isLittleO_iff,
    millsCorrectedThreshold, max_lt_iff]
  exact and_comm

/-- The manuscript's threshold first falls below 3/2 at integer r=12. -/
theorem millsSieveThreshold_lt_three_halves_iff {r : ℕ} (hr : 4 ≤ r) :
    millsSieveThreshold r < 3 / 2 ↔ 12 ≤ r := by
  unfold millsSieveThreshold
  rw [div_lt_iff₀ (mills_denominator_pos hr)]
  constructor
  · intro h
    by_contra hn
    have h11 : r ≤ 11 := by omega
    have h11r : (r : ℝ) ≤ 11 := by exact_mod_cast h11
    nlinarith
  · intro h
    have h12 : (12 : ℝ) ≤ r := by exact_mod_cast h
    nlinarith

theorem millsCorrectedThreshold_small {r : ℕ} (hr : 4 ≤ r) (hsmall : r ≤ 11) :
    millsCorrectedThreshold r = millsSieveThreshold r := by
  apply max_eq_right
  apply le_of_not_gt
  intro h
  have h12 := (millsSieveThreshold_lt_three_halves_iff hr).mp h
  omega

theorem millsCorrectedThreshold_large {r : ℕ} (hr : 12 ≤ r) :
    millsCorrectedThreshold r = 3 / 2 := by
  apply max_eq_left
  exact ((millsSieveThreshold_lt_three_halves_iff (by omega)).mpr hr).le

theorem millsSieveThreshold_twelve : millsSieveThreshold 12 = 832 / 555 := by
  norm_num [millsSieveThreshold]

theorem mills_original_condition_twelve : millsSieveThreshold 12 < 3 / 2 := by
  rw [millsSieveThreshold_twelve]
  norm_num

theorem mills_squarefree_endpoint_not_littleO :
    ¬ (fun x : ℝ => x ^ (((3 / 2 : ℝ)) / 3)) =o[atTop]
      powerLogScale ((3 / 2 : ℝ) - 1) := by
  rw [mills_squarefree_power_isLittleO_iff]
  norm_num

/-- This disproves the implication from the stated parameter condition to
negligibility of the displayed error term, not the existence of squarefree pairs. -/
theorem mills_original_condition_insufficient {r : ℕ} (hr : 12 ≤ r) :
    ∃ β : ℝ, millsSieveThreshold r < β ∧
      ¬ (fun x : ℝ => x ^ (β / 3)) =o[atTop] powerLogScale (β - 1) := by
  exact ⟨3 / 2, (millsSieveThreshold_lt_three_halves_iff (by omega)).mpr hr,
    mills_squarefree_endpoint_not_littleO⟩

theorem mills_original_condition_small_suffices {r : ℕ} (hr : 4 ≤ r) (hsmall : r ≤ 11)
    {β : ℝ} (hβ : millsSieveThreshold r < β) :
    (fun x : ℝ => x ^ (β / 3)) =o[atTop] powerLogScale (β - 1) := by
  apply (mills_squarefree_power_isLittleO_iff β).mpr
  have h : 3 / 2 ≤ millsSieveThreshold r := by
    rw [← millsCorrectedThreshold_small hr hsmall]
    exact le_max_left _ _
  exact h.trans_lt hβ

end
end TwinJacobsthal
