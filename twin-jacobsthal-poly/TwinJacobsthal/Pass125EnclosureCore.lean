import TwinJacobsthal.Pass124Sweeps

/-! Rational enclosures of signed candidates, retaining full divisor norms. -/
namespace TwinJacobsthal.Pass125
open Pass124
noncomputable section
set_option maxHeartbeats 2000000

structure Row where
  lo : ℚ
  hi : ℚ
  loCost : ℚ
  hiCost : ℚ
  lo_nonneg : 0 ≤ lo
  hi_nonneg : 0 ≤ hi

structure Valid {Q : Finset ℕ} (r : Row) (a : SignedPair Q) : Prop where
  lower : r.lo ≤ a.lower.main
  upper : a.upper.main ≤ r.hi
  lowerCost : a.lower.budget ≤ r.loCost
  upperCost : a.upper.budget ≤ r.hiCost

theorem select_main_eq {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) :
    (BuchstabCandidate.select cap a b).main =
      if a.score < b.score ∧ b.budget < cap then b.main else a.main := by
  unfold BuchstabCandidate.select
  split_ifs <;> rfl

theorem select_budget_eq {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) :
    (BuchstabCandidate.select cap a b).budget =
      if a.score < b.score ∧ b.budget < cap then b.budget else a.budget := by
  unfold BuchstabCandidate.select
  split_ifs <;> rfl

theorem select_budget_bound {upper : Bool} {Q : Finset ℕ} (cap A B : ℚ)
    (a b : BuchstabCandidate upper Q) (ha : a.budget ≤ A) (hb : b.budget ≤ B) :
    (BuchstabCandidate.select cap a b).budget ≤ max A (min B cap) := by
  unfold BuchstabCandidate.select
  split_ifs with h
  · exact (le_min hb h.2.le).trans (le_max_right _ _)
  · exact ha.trans (le_max_left _ _)

theorem lowerExtend_budget_bound {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q)
    (a : BuchstabCandidate false Q) (b : BuchstabCandidate true Q) :
    (lowerExtend hp a b).budget ≤ a.budget + 2 * b.budget := by
  unfold lowerExtend
  split_ifs
  · exact le_rfl
  · change 0 ≤ a.budget + 2 * b.budget
    exact add_nonneg a.budget_nonneg (mul_nonneg (by norm_num) b.budget_nonneg)

/-- Positivity of the proposed lower enclosure certifies the anchor's root.
The zero fallback is therefore harmless without pretending it is normalized. -/
theorem lowerExtend_main_bound {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q)
    (a : BuchstabCandidate false Q) (b : BuchstabCandidate true Q)
    (l u : ℚ) (hl : l ≤ a.main) (hu : b.main ≤ u) (hu0 : 0 ≤ u)
    (hpos : 0 < l - (2 / (p : ℚ)) * u) :
    l - (2 / (p : ℚ)) * u ≤ (lowerExtend hp a b).main := by
  have hc : 0 ≤ (2 / (p : ℚ)) := by positivity
  have hm : 0 < a.main := by
    have := mul_nonneg hc hu0
    linarith
  have hn := (a.normalized_of_main_pos hm).normalized
  rw [lowerExtend_of_normalized hp a b hn]
  exact sub_le_sub hl (mul_le_mul_of_nonneg_left hu hc)

def stepRow (cap : ℚ) (p : ℕ) (i a b : Row) : Row where
  lo := if a.loCost + 2 * b.hiCost < cap then
      max i.lo (max 0 (a.lo - (2 / (p : ℚ)) * b.hi)) else i.lo
  hi := if a.hiCost + 2 * b.loCost < cap then
      max 0 (min i.hi (a.hi - (2 / (p : ℚ)) * b.lo)) else i.hi
  loCost := max i.loCost (min (a.loCost + 2 * b.hiCost) cap)
  hiCost := max i.hiCost (min (a.hiCost + 2 * b.loCost) cap)
  lo_nonneg := by split_ifs; exact i.lo_nonneg.trans (le_max_left _ _); exact i.lo_nonneg
  hi_nonneg := by split_ifs; exact le_max_left _ _; exact i.hi_nonneg

noncomputable def stepPair {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) (cap : ℚ)
    (i : SignedPair (insert p Q)) (a b : SignedPair Q) : SignedPair (insert p Q) :=
  ⟨BuchstabCandidate.select cap i.lower (lowerExtend hp a.lower b.upper),
   BuchstabCandidate.select cap i.upper (upperStep hp a.upper b.lower)⟩

theorem stepRow_valid {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) (cap : ℚ)
    (i a b : Row) (ip : SignedPair (insert p Q)) (ap bp : SignedPair Q)
    (hi : Valid i ip) (ha : Valid a ap) (hb : Valid b bp) :
    Valid (stepRow cap p i a b) (stepPair hp cap ip ap bp) := by
  have hc : 0 ≤ (2 / (p : ℚ)) := by positivity
  have hcl : (lowerExtend hp ap.lower bp.upper).budget ≤ a.loCost + 2 * b.hiCost :=
    (lowerExtend_budget_bound hp ap.lower bp.upper).trans
      (add_le_add ha.lowerCost (mul_le_mul_of_nonneg_left hb.upperCost (by norm_num)))
  have hcu : (upperStep hp ap.upper bp.lower).budget ≤ a.hiCost + 2 * b.loCost :=
    add_le_add ha.upperCost (mul_le_mul_of_nonneg_left hb.lowerCost (by norm_num))
  have hil : i.lo ≤ (stepPair hp cap ip ap bp).lower.main :=
    hi.lower.trans (select_lower_main cap _ _)
  have hil0 : 0 ≤ (stepPair hp cap ip ap bp).lower.main := i.lo_nonneg.trans hil
  have hiu : (stepPair hp cap ip ap bp).upper.main ≤ i.hi :=
    (select_upper_main cap _ _).trans hi.upper
  constructor
  · change (if _ then _ else _) ≤ _
    split_ifs with hel
    · apply max_le hil
      apply max_le hil0
      by_cases hx : a.lo - (2 / (p : ℚ)) * b.hi ≤ 0
      · exact hx.trans hil0
      · have hmain := lowerExtend_main_bound hp ap.lower bp.upper a.lo b.hi
          ha.lower hb.upper b.hi_nonneg (lt_of_not_ge hx)
        have hs := BuchstabCandidate.select_dominates_eligible cap ip.lower
          (lowerExtend hp ap.lower bp.upper) (hcl.trans_lt hel)
        exact hmain.trans (by simpa [BuchstabCandidate.score, stepPair] using hs)
    · exact hil
  · change _ ≤ (if _ then _ else _)
    split_ifs with heu
    · have hs := BuchstabCandidate.select_dominates_eligible cap ip.upper
        (upperStep hp ap.upper bp.lower) (hcu.trans_lt heu)
      have hmain : (stepPair hp cap ip ap bp).upper.main ≤
          a.hi - (2 / (p : ℚ)) * b.lo := by
        apply le_trans (b := (upperStep hp ap.upper bp.lower).main)
        · simpa [BuchstabCandidate.score, stepPair] using hs
        · exact sub_le_sub ha.upper (mul_le_mul_of_nonneg_left hb.lower hc)
      exact (le_min hiu hmain).trans (le_max_right _ _)
    · exact hiu
  · exact select_budget_bound cap _ _ ip.lower _ hi.lowerCost hcl
  · exact select_budget_bound cap _ _ ip.upper _ hi.upperCost hcu

end
end TwinJacobsthal.Pass125
