import TwinJacobsthal.MillsParameterRange

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- The cutoff and quotient-enumeration power costs for Q*=x^α. -/
def millsSquarefreeSplitCost (β α x : ℝ) : ℝ := x ^ α + x ^ (β - 2 * α)

theorem millsSquarefreeSplitCost_isLittleO_iff (β α : ℝ) :
    (millsSquarefreeSplitCost β α =o[atTop] powerLogScale (β - 1)) ↔
      1 / 2 < α ∧ α < β - 1 := by
  unfold millsSquarefreeSplitCost
  rw [powerAdd_isLittleO_powerLogScale_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem mills_squarefree_cutoff_exists_iff (β : ℝ) :
    (∃ α : ℝ, millsSquarefreeSplitCost β α =o[atTop] powerLogScale (β - 1)) ↔
      3 / 2 < β := by
  constructor
  · rintro ⟨α, hα⟩
    rcases (millsSquarefreeSplitCost_isLittleO_iff β α).mp hα with ⟨h₁, h₂⟩
    linarith
  · intro hβ
    refine ⟨β / 3, (millsSquarefreeSplitCost_isLittleO_iff β _).mpr ?_⟩
    constructor <;> linarith

theorem mills_squarefree_split_obstruction (β α : ℝ) (hβ : β ≤ 3 / 2) :
    ¬ millsSquarefreeSplitCost β α =o[atTop] powerLogScale (β - 1) := by
  intro h
  have hb := (mills_squarefree_cutoff_exists_iff β).mp ⟨α, h⟩
  linarith

theorem mills_balanced_cutoff_minimax (β α : ℝ) : β / 3 ≤ max α (β - 2 * α) := by
  have h₁ := le_max_left α (β - 2 * α)
  have h₂ := le_max_right α (β - 2 * α)
  linarith

theorem mills_balanced_cutoff_exponent (β : ℝ) :
    max (β / 3) (β - 2 * (β / 3)) = β / 3 := by
  have h : β - 2 * (β / 3) = β / 3 := by ring
  rw [h, max_self]

theorem millsSquarefreeSplitCost_balanced (β x : ℝ) :
    millsSquarefreeSplitCost β (β / 3) x = 2 * x ^ (β / 3) := by
  have h : β - 2 * (β / 3) = β / 3 := by ring
  simp only [millsSquarefreeSplitCost, h]
  ring

/-- Include the interval-length-over-roughness term when z is at least a positive power. -/
def millsSquarefreeErrorScale (β δ α x : ℝ) : ℝ :=
  x ^ (β - 1 - δ) + millsSquarefreeSplitCost β α x

theorem millsSquarefreeErrorScale_isLittleO_iff (β α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (millsSquarefreeErrorScale β δ α =o[atTop] powerLogScale (β - 1)) ↔
      1 / 2 < α ∧ α < β - 1 := by
  have hs := power_isLittleO_powerLogScale (β - 1 - δ) (β - 1) (by linarith)
  change ((fun x : ℝ => x ^ (β - 1 - δ) + millsSquarefreeSplitCost β α x) =o[atTop]
    powerLogScale (β - 1)) ↔ _
  exact hs.add_iff_right.trans (millsSquarefreeSplitCost_isLittleO_iff β α)

theorem millsSquarefreeErrorScale_balanced_isLittleO_iff (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (millsSquarefreeErrorScale β δ (β / 3) =o[atTop] powerLogScale (β - 1)) ↔ 3 / 2 < β := by
  rw [millsSquarefreeErrorScale_isLittleO_iff β _ hδ]
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · intro h
    constructor <;> linarith

theorem mills_squarefree_bigO_transfer {E : ℝ → ℝ} (β α : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hα : 1 / 2 < α ∧ α < β - 1) (hE : E =O[atTop] millsSquarefreeErrorScale β δ α) :
    E =o[atTop] powerLogScale (β - 1) := by
  exact hE.trans_isLittleO ((millsSquarefreeErrorScale_isLittleO_iff β α hδ).mpr hα)

theorem mills_squarefree_balanced_bigO_transfer {E : ℝ → ℝ} {β δ : ℝ}
    (hβ : 3 / 2 < β) (hδ : 0 < δ)
    (hE : E =O[atTop] millsSquarefreeErrorScale β δ (β / 3)) :
    E =o[atTop] powerLogScale (β - 1) := by
  exact hE.trans_isLittleO ((millsSquarefreeErrorScale_balanced_isLittleO_iff β hδ).mpr hβ)

/-- The original parameter condition does not justify any power cutoff at this endpoint. -/
theorem mills_twelve_no_power_cutoff : millsSieveThreshold 12 < 3 / 2 ∧
    ¬ ∃ α : ℝ, millsSquarefreeSplitCost (3 / 2) α =o[atTop] powerLogScale (1 / 2) := by
  refine ⟨mills_original_condition_twelve, ?_⟩
  have h := mills_squarefree_cutoff_exists_iff (3 / 2)
  norm_num at h
  simpa only [not_exists] using h

/-- Below the threshold, the stated big-O scale alone cannot imply little-o. -/
theorem mills_squarefree_bigO_alone_insufficient (β α : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hβ : β ≤ 3 / 2) :
    ∃ E : ℝ → ℝ, E =O[atTop] millsSquarefreeErrorScale β δ α ∧
      ¬ E =o[atTop] powerLogScale (β - 1) := by
  refine ⟨millsSquarefreeErrorScale β δ α, isBigO_refl _ _, ?_⟩
  intro h
  rcases (millsSquarefreeErrorScale_isLittleO_iff β α hδ).mp h with ⟨h₁, h₂⟩
  linarith

end
end TwinJacobsthal
