import TwinJacobsthal.IntegerDeletionAsymptotics
import Mathlib.Analysis.MeanInequalitiesPow

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

/-- Real prime cutoff, with strict roughness matching the manuscript. -/
def RoughAtReal (z : ℝ) (n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → z < (p : ℝ)

theorem roughAtReal_mono {s t : ℝ} {n : ℕ} (hst : s ≤ t) (hr : RoughAtReal t n) :
    RoughAtReal s n := fun p hp hd => hst.trans_lt (hr p hp hd)

theorem roughAbove_floor_of_real {t : ℝ} {n : ℕ} (ht : 0 ≤ t) (hr : RoughAtReal t n) :
    RoughAbove ⌊t⌋₊ n := by
  intro p hp hd
  exact (Nat.floor_lt ht).mpr (hr p hp hd)

def millsPaperRoughCutoff (β : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  max (Real.log x) (((x + 1) ^ β - 1) ^ (1 / ((r : ℝ) + 1)))

theorem millsPaperRoughCutoff_ge_power {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) (r : ℕ) :
    x ^ (β / ((r : ℝ) + 1)) ≤ millsPaperRoughCutoff β r x := by
  have hbase : x ^ β ≤ (x + 1) ^ β - 1 := by
    have hs := Real.add_rpow_le_rpow_add hx (by norm_num : (0 : ℝ) ≤ 1) hβ
    rw [Real.one_rpow] at hs
    linarith
  have ht := Real.rpow_le_rpow (Real.rpow_nonneg hx β) hbase
    (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1))
  rw [← Real.rpow_mul hx, mul_one_div] at ht
  exact ht.trans (le_max_right _ _)

theorem millsPaperRoughCutoff_implies_floor {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x)
    (r : ℕ) {n : ℕ} (hr : RoughAtReal (millsPaperRoughCutoff β r x) n) :
    RoughAbove ⌊x ^ (β / ((r : ℝ) + 1))⌋₊ n :=
  roughAbove_floor_of_real (Real.rpow_nonneg hx _)
    (roughAtReal_mono (millsPaperRoughCutoff_ge_power hβ hx r) hr)

/-- The actual bad count in the manuscript's open power interval is negligible.
Only interval membership and prime roughness are assumed about S. -/
theorem mills_actual_discard_isLittleO (S : ℝ → Finset ℕ) (h : ℕ) {β δ α : ℝ}
    (hδ : 0 < δ) (hα : 1 / 2 < α ∧ α < β - 1)
    (hdata : ∀ᶠ x : ℝ in atTop, ∀ n ∈ S x,
      (x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1) ∧
      RoughAbove ⌊x ^ δ⌋₊ n ∧ RoughAbove ⌊x ^ δ⌋₊ (n + 2 * h)) :
    (fun x : ℝ => ((millsSquarefreeBad h (S x)).card : ℝ)) =o[atTop] powerLogScale (β - 1) := by
  have hβ : 0 < β := by linarith [hα.1, hα.2]
  have hapos : 0 < α := by linarith [hα.1]
  have hlim := (millsIntegerDeletionBound_isLittleO hδ hα h).const_mul_left (2 : ℝ)
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hdata, powerIntervalStart_eventually_pos hβ,
    eventually_rpow_floor_bounds hδ, eventually_rpow_ceil_bounds hapos,
    eventually_ge_atTop (1 : ℝ), hlim.bound hε] with x hd ha hz hQ hx he
  have hx0 : 0 ≤ x := by linarith
  have hi : ∀ n ∈ S x, powerIntervalStart β x ≤ n ∧
      n ≤ powerIntervalStart β x + powerIntervalSpan β x :=
    fun n hn => powerInterval_contains hβ.le hx0 (hd n hn).1
  have hX : powerIntervalStart β x + powerIntervalSpan β x + 2 * h ≤
      powerIntervalShiftedTop β h x := by
    rw [powerIntervalStart_add_span hβ.le hx0]
    exact le_rfl
  have hb := millsSquarefreeBad_card_le_log (S x) h (powerIntervalSpan β x) ha hz.1 hQ.1 hX hi
    (fun n hn => (hd n hn).2)
  change ((millsSquarefreeBad h (S x)).card : ℝ) ≤ 2 * millsIntegerDeletionBound β δ α h x at hb
  simp only [Real.norm_eq_abs] at he ⊢
  rw [abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (millsSquarefreeBad h (S x)).card)]
  exact hb.trans ((le_abs_self _).trans he)

theorem mills_power_interval_squarefree_count (S : ℝ → Finset ℕ) (h : ℕ) {β δ α c : ℝ}
    (hδ : 0 < δ) (hα : 1 / 2 < α ∧ α < β - 1) (hc : 0 < c)
    (hdata : ∀ᶠ x : ℝ in atTop, ∀ n ∈ S x,
      (x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1) ∧
      RoughAbove ⌊x ^ δ⌋₊ n ∧ RoughAbove ⌊x ^ δ⌋₊ (n + 2 * h))
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤ ((S x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale (β - 1) x ≤
      (((S x).filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card : ℝ) := by
  classical
  have hb := mills_actual_discard_isLittleO S h hδ hα hdata
  have hi : (fun x : ℝ => ((S x ∩ millsSquarefreeBad h (S x)).card : ℝ)) =o[atTop]
      powerLogScale (β - 1) := by simpa only [millsSquarefreeBad_inter] using hb
  have hg := eventually_card_sdiff_powerLog_lower S (fun x => millsSquarefreeBad h (S x))
    (β - 1) hc hS hi
  simpa only [millsSquarefreeBad_complement] using hg

theorem mills_power_interval_squarefree_exists (S : ℝ → Finset ℕ) (h : ℕ) {β δ α c : ℝ}
    (hδ : 0 < δ) (hα : 1 / 2 < α ∧ α < β - 1) (hc : 0 < c)
    (hdata : ∀ᶠ x : ℝ in atTop, ∀ n ∈ S x,
      (x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1) ∧
      RoughAbove ⌊x ^ δ⌋₊ n ∧ RoughAbove ⌊x ^ δ⌋₊ (n + 2 * h))
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤ ((S x).card : ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∃ n ∈ S x, Squarefree n ∧ Squarefree (n + 2 * h) := by
  classical
  have hg := mills_power_interval_squarefree_count S h hδ hα hc hdata hS
  filter_upwards [hg, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hp : (0 : ℝ) < ((S x).filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card :=
    (mul_pos (by linarith : 0 < c / 2) (powerLogScale_pos (β - 1) hx1)).trans_le hx
  have hp' : 0 < ((S x).filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card := by exact_mod_cast hp
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hp'
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- At the paper's own roughness cutoff, the corrected range gives squarefree
survivors from the raw sieve count. No bad-count premise remains. -/
theorem mills_paper_cutoff_squarefree_count {r : ℕ} (hr : 4 ≤ r) {β c : ℝ}
    (hβ : millsCorrectedThreshold r < β) (hc : 0 < c) (S : ℝ → Finset ℕ) (h : ℕ)
    (hdata : ∀ᶠ x : ℝ in atTop, ∀ n ∈ S x,
      (x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1) ∧
      RoughAtReal (millsPaperRoughCutoff β r x) n ∧
      RoughAtReal (millsPaperRoughCutoff β r x) (n + 2 * h))
    (hS : ∀ᶠ x : ℝ in atTop, c * powerLogScale (β - 1) x ≤ ((S x).card : ℝ)) :
    ((fun x : ℝ => x ^ (277 * β / (64 * ((r : ℝ) + 1)))) =o[atTop] powerLogScale (β - 1)) ∧
    ∀ᶠ x : ℝ in atTop, (c / 2) * powerLogScale (β - 1) x ≤
      (((S x).filter (fun n => Squarefree n ∧ Squarefree (n + 2 * h))).card : ℝ) := by
  have hb : 3 / 2 < β := (le_max_left _ _).trans_lt hβ
  have hsieve := (mills_sieve_power_isLittleO_iff hr β).mpr ((le_max_right _ _).trans_lt hβ)
  refine ⟨hsieve, mills_power_interval_squarefree_count S h (δ := β / ((r : ℝ) + 1))
    (α := β / 3) (by positivity) (by constructor <;> linarith) hc ?_ hS⟩
  filter_upwards [hdata, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  intro n hn
  exact ⟨(hx n hn).1,
    millsPaperRoughCutoff_implies_floor (by linarith) hx0 r (hx n hn).2.1,
    millsPaperRoughCutoff_implies_floor (by linarith) hx0 r (hx n hn).2.2⟩

end
end TwinJacobsthal
