import TwinJacobsthal.MillsSquarefreeSplit

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- A negligible discarded subset preserves half of any positive main-term constant. -/
theorem eventually_card_sdiff_powerLog_lower {ι : Type*} [DecidableEq ι]
    (S B : ℝ → Finset ι) (b : ℝ) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale b x ≤ ((S x).card : ℝ))
    (hB : (fun x : ℝ => ((S x ∩ B x).card : ℝ)) =o[atTop] powerLogScale b) :
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale b x ≤ ((S x \ B x).card : ℝ) := by
  have hc2 : 0 < c / 2 := by linarith
  filter_upwards [hS, hB.bound hc2, eventually_gt_atTop (1 : ℝ)] with x hs hb hx
  have hm := powerLogScale_pos b hx
  have hn : (0 : ℝ) ≤ (S x ∩ B x).card := Nat.cast_nonneg _
  simp only [Real.norm_eq_abs, abs_of_nonneg hn, abs_of_pos hm] at hb
  have hid : ((S x \ B x).card : ℝ) + ((S x ∩ B x).card : ℝ) = ((S x).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter (S x) (B x)
  linarith

theorem eventually_nonempty_sdiff_of_powerLog_lower {ι : Type*} [DecidableEq ι]
    (S B : ℝ → Finset ι) (b : ℝ) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale b x ≤ ((S x).card : ℝ))
    (hB : (fun x : ℝ => ((S x ∩ B x).card : ℝ)) =o[atTop] powerLogScale b) :
    ∀ᶠ x : ℝ in atTop, (S x \ B x).Nonempty := by
  have h := eventually_card_sdiff_powerLog_lower S B b hc hS hB
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx h1
  have hp : (0 : ℝ) < (S x \ B x).card :=
    (mul_pos (by linarith : 0 < c / 2) (powerLogScale_pos b h1)).trans_le hx
  apply Finset.card_pos.mp
  exact_mod_cast hp

def millsSquarefreeBad (h : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter (fun a => ¬ (Squarefree a ∧ Squarefree (a + 2 * h)))

theorem millsSquarefreeBad_subset (h : ℕ) (S : Finset ℕ) : millsSquarefreeBad h S ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem millsSquarefreeBad_inter (h : ℕ) (S : Finset ℕ) : S ∩ millsSquarefreeBad h S =
    millsSquarefreeBad h S := by
  exact Finset.inter_eq_right.mpr (millsSquarefreeBad_subset h S)

theorem millsSquarefreeBad_complement (h : ℕ) (S : Finset ℕ) :
    S \ millsSquarefreeBad h S = S.filter (fun a => Squarefree a ∧ Squarefree (a + 2 * h)) := by
  classical
  ext a
  simp only [millsSquarefreeBad, Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- Actual squarefree pairs remain, conditional on a proved bound for the discarded count. -/
theorem mills_squarefree_pair_count_transfer (S : ℝ → Finset ℕ) (h : ℕ) (β α : ℝ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hα : 1 / 2 < α ∧ α < β - 1)
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤ ((S x).card : ℝ))
    (hB : (fun x : ℝ => ((millsSquarefreeBad h (S x)).card : ℝ)) =O[atTop]
      millsSquarefreeErrorScale β δ α) :
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale (β - 1) x ≤
      (((S x).filter (fun a => Squarefree a ∧ Squarefree (a + 2 * h))).card : ℝ) := by
  classical
  have hb := mills_squarefree_bigO_transfer β α hδ hα hB
  have hi : (fun x : ℝ => ((S x ∩ millsSquarefreeBad h (S x)).card : ℝ)) =o[atTop]
      powerLogScale (β - 1) := by simpa only [millsSquarefreeBad_inter] using hb
  have hr := eventually_card_sdiff_powerLog_lower S (fun x => millsSquarefreeBad h (S x))
    (β - 1) hc hS hi
  simpa only [millsSquarefreeBad_complement] using hr

theorem mills_squarefree_pair_eventually_exists (S : ℝ → Finset ℕ) (h : ℕ) (β α : ℝ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hα : 1 / 2 < α ∧ α < β - 1)
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤ ((S x).card : ℝ))
    (hB : (fun x : ℝ => ((millsSquarefreeBad h (S x)).card : ℝ)) =O[atTop]
      millsSquarefreeErrorScale β δ α) :
    ∀ᶠ x : ℝ in atTop, ∃ a ∈ S x, Squarefree a ∧ Squarefree (a + 2 * h) := by
  classical
  have hr := mills_squarefree_pair_count_transfer S h β α hδ hc hα hS hB
  filter_upwards [hr, eventually_gt_atTop (1 : ℝ)] with x hx h1
  have hp : (0 : ℝ) < ((S x).filter (fun a => Squarefree a ∧ Squarefree (a + 2 * h))).card :=
    (mul_pos (by linarith : 0 < c / 2) (powerLogScale_pos (β - 1) h1)).trans_le hx
  have hn : 0 < ((S x).filter (fun a => Squarefree a ∧ Squarefree (a + 2 * h))).card := by
    exact_mod_cast hp
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hn
  exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩

/-- The repaired parameter range suffices for removal, provided the actual counting
and sieve estimates are supplied. It does not prove those estimates or Mills nesting. -/
theorem mills_corrected_range_count_transfer {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (S : ℝ → Finset ℕ) (h : ℕ)
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤ ((S x).card : ℝ))
    (hB : (fun x : ℝ => ((millsSquarefreeBad h (S x)).card : ℝ)) =O[atTop]
      millsSquarefreeErrorScale β (β / ((r : ℝ) + 1)) (β / 3)) :
    ((fun x : ℝ => x ^ (277 * β / (64 * ((r : ℝ) + 1)))) =o[atTop]
      powerLogScale (β - 1)) ∧
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale (β - 1) x ≤
      (((S x).filter (fun a => Squarefree a ∧ Squarefree (a + 2 * h))).card : ℝ) := by
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hδ : 0 < β / ((r : ℝ) + 1) := div_pos (by linarith) hrpos
  have hα : 1 / 2 < β / 3 ∧ β / 3 < β - 1 := by constructor <;> linarith
  have hsieve := (mills_sieve_power_isLittleO_iff hr β).mpr ((le_max_right _ _).trans_lt hβ)
  exact ⟨hsieve, mills_squarefree_pair_count_transfer S h β (β / 3) hδ hc hα hS hB⟩

end
end TwinJacobsthal
