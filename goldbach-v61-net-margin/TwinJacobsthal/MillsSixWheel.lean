import TwinJacobsthal.MillsSieveExamples

open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- One odd class modulo six on which both members avoid 2 and 3. -/
def millsSixResidue (h : ℕ) : ℕ := if h % 3 = 1 then 5 else 1

def millsSixOffset (a h : ℕ) : ℕ := (millsSixResidue h + 6 - a % 6) % 6

def millsSixPoint (a h t : ℕ) : ℕ := a + millsSixOffset a h + 6 * t

theorem millsSixResidue_bounds (h : ℕ) : 1 ≤ millsSixResidue h ∧ millsSixResidue h < 6 := by
  unfold millsSixResidue
  split <;> omega

theorem millsSixOffset_lt (a h : ℕ) : millsSixOffset a h < 6 := Nat.mod_lt _ (by decide)

theorem millsSixPoint_mod (a h t : ℕ) : millsSixPoint a h t % 6 = millsSixResidue h := by
  have hr := millsSixResidue_bounds h
  unfold millsSixPoint millsSixOffset
  omega

theorem millsSixPoint_small_primes (a h t : ℕ) :
    ¬ 2 ∣ millsSixPoint a h t ∧ ¬ 3 ∣ millsSixPoint a h t ∧
      ¬ 2 ∣ millsSixPoint a h t + 2 * h ∧ ¬ 3 ∣ millsSixPoint a h t + 2 * h := by
  have hm := millsSixPoint_mod a h t
  simp only [Nat.dvd_iff_mod_eq_zero]
  unfold millsSixResidue at hm
  split_ifs at hm <;> omega

/-- Each complete block of six contributes one chosen starting point. -/
theorem millsSixPoint_in_interval (a h L t : ℕ) (ht : t < L / 6) :
    a ≤ millsSixPoint a h t ∧ millsSixPoint a h t < a + L := by
  have ho := millsSixOffset_lt a h
  unfold millsSixPoint
  omega

theorem millsSixPoint_injective (a h : ℕ) : Function.Injective (millsSixPoint a h) := by
  intro s t he
  unfold millsSixPoint at he
  omega

def millsSixLength (β : ℝ) (h : ℕ) (x : ℝ) : ℕ := millsPairLength β h x / 6

theorem millsSixPoint_in_power_interval {β x : ℝ} (hx : 0 ≤ x) (h t : ℕ)
    (ht : t < millsSixLength β h x) :
    PowerPairInInterval β h x (millsSixPoint (millsIntervalFirst β x) h t) := by
  rw [powerPairInInterval_iff_indices hx]
  have hi := millsSixPoint_in_interval (millsIntervalFirst β x) h (millsPairLength β h x) t ht
  refine ⟨hi.1, ?_⟩
  unfold millsPairLength at hi
  omega

/-- The complete-block choice has a fixed explicit loss, including all
integer endpoint rounding and the fixed translate. -/
theorem millsSixLength_lower {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) (h : ℕ) :
    β * x ^ (β - 1) - (2 * h + 7) ≤ 6 * (millsSixLength β h x : ℝ) := by
  have hn : millsPairLength β h x ≤ 6 * millsSixLength β h x + 5 := by
    unfold millsSixLength
    omega
  have hn' : (millsPairLength β h x : ℝ) ≤ 6 * (millsSixLength β h x : ℝ) + 5 := by
    exact_mod_cast hn
  linarith [millsPairLength_lower hβ hx h]

theorem millsSixLength_eventually_lower {β : ℝ} (hβ : 1 < β) (h : ℕ) :
    ∀ᶠ x : ℝ in atTop, (β / 12) * x ^ (β - 1) ≤ (millsSixLength β h x : ℝ) := by
  have hg := (tendsto_rpow_atTop (by linarith : 0 < β - 1)).eventually
    (eventually_ge_atTop ((2 * h + 7) / (β / 2) : ℝ))
  filter_upwards [hg, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hb : 2 * (h : ℝ) + 7 ≤ (β / 2) * x ^ (β - 1) := by
    exact (div_le_iff₀ (by linarith : 0 < β / 2)).mp hx |>.trans_eq (mul_comm _ _)
  linarith [millsSixLength_lower hβ.le hx0 h]

end
end TwinJacobsthal
