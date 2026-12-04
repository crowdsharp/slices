import TwinJacobsthal.BuchstabFallbackCorrection

namespace TwinJacobsthal

/-- A candidate retains its weights, main-term enclosure, and full budget together. -/
structure BuchstabCandidate (upper : Bool) (Q : Finset ℕ) where
  weights : Finset ℕ → ℚ
  main : ℚ
  budget : ℚ
  certificate : if upper then BuchstabExtendedBudget true Q weights budget
    else BuchstabLowerBranch Q weights budget
  main_bound : if upper then sieveMain Q weights (fun p => 2 / (p : ℚ)) ≤ main
    else main ≤ sieveMain Q weights (fun p => 2 / (p : ℚ))

def BuchstabCandidate.rootError {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) : ℚ := c.budget - |c.weights ∅|

/-- Larger score is preferable for either sign. -/
def BuchstabCandidate.score {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) : ℚ := if upper then -c.main else c.main

def BuchstabCandidate.zero (Q : Finset ℕ) : BuchstabCandidate false Q where
  weights := fun _ => 0
  main := 0
  budget := 0
  certificate := BuchstabLowerBranch.zero Q
  main_bound := by simp [sieveMain_zero]

theorem BuchstabCandidate.remainder_le {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) : sieveRemainder Q c.weights (fun _ => 2) ≤ c.budget := by
  cases upper
  · exact (show BuchstabLowerBranch Q c.weights c.budget from c.certificate).remainder_le
  · exact (show BuchstabExtendedBudget true Q c.weights c.budget from c.certificate).remainder_le

theorem BuchstabCandidate.nontrivial_remainder_le {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) :
    nontrivialSieveRemainder Q c.weights (fun _ => 2) ≤ c.rootError := by
  have h := c.remainder_le
  rw [sieveRemainder_eq_nontrivial] at h
  dsimp [rootError]
  linarith

theorem BuchstabCandidate.rootError_nonneg {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) : 0 ≤ c.rootError := by
  exact (nontrivialSieveRemainder_nonneg Q c.weights (fun _ => 2)
    (by intros; norm_num)).trans c.nontrivial_remainder_le

theorem BuchstabCandidate.budget_nonneg {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) : 0 ≤ c.budget := by
  have h := c.rootError_nonneg
  have ha := abs_nonneg (c.weights ∅)
  dsimp [rootError] at h
  linarith

theorem BuchstabCandidate.normalized_of_main_pos {Q : Finset ℕ}
    (c : BuchstabCandidate false Q) (hm : 0 < c.main) :
    BuchstabExtendedBudget false Q c.weights c.budget := by
  have hc : BuchstabLowerBranch Q c.weights c.budget := c.certificate
  exact hc.certified_of_main_pos _ (hm.trans_le c.main_bound)

theorem BuchstabCandidate.interval_bound {upper : Bool} {Q : Finset ℕ}
    (c : BuchstabCandidate upper Q) (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ) :
    if upper then
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) ≤
        (L : ℚ) * c.main + c.rootError
    else (L : ℚ) * c.main - c.rootError ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  cases upper
  · have hcert : BuchstabLowerBranch Q c.weights c.budget := c.certificate
    have h := hcert.interval_lower hprime A hc hcard L
    have hm := mul_le_mul_of_nonneg_left (show c.main ≤ _ from c.main_bound) hL
    dsimp [rootError]
    linarith
  · have hcert : BuchstabExtendedBudget true Q c.weights c.budget := c.certificate
    have h := hcert.interval_upper hprime A hc hcard L
    have hm := mul_le_mul_of_nonneg_left (show _ ≤ c.main from c.main_bound) hL
    simp only [Bool.true_eq, ↓reduceIte, rootError, hcert.normalized, abs_one]
    linarith

/-- Replace all fields together only on a strict main-term improvement under the budget cap. -/
def BuchstabCandidate.select {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (incumbent challenger : BuchstabCandidate upper Q) : BuchstabCandidate upper Q :=
  if incumbent.score < challenger.score ∧ challenger.budget < cap then challenger else incumbent

theorem BuchstabCandidate.select_is_input {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) : select cap a b = a ∨ select cap a b = b := by
  unfold select
  split <;> simp

theorem BuchstabCandidate.select_score_mono {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) : a.score ≤ (select cap a b).score := by
  unfold select
  split_ifs with h
  · exact le_of_lt h.1
  · exact le_rfl

theorem BuchstabCandidate.select_dominates_eligible {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) (hb : b.budget < cap) : b.score ≤ (select cap a b).score := by
  unfold select
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_gt (fun ht => h ⟨ht, hb⟩)

theorem BuchstabCandidate.select_budget_lt {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) (ha : a.budget < cap) : (select cap a b).budget < cap := by
  unfold select
  split_ifs with h
  · exact h.2
  · exact ha

theorem BuchstabCandidate.select_tie {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) (h : a.score = b.score) : select cap a b = a := by
  simp [select, h]

theorem BuchstabCandidate.select_rejects_budget {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (a b : BuchstabCandidate upper Q) (h : cap ≤ b.budget) : select cap a b = a := by
  simp [select, not_lt.mpr h]

def BuchstabCandidate.choose {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (initial : BuchstabCandidate upper Q) (candidates : List (BuchstabCandidate upper Q)) :
    BuchstabCandidate upper Q := candidates.foldl (select cap) initial

theorem BuchstabCandidate.choose_is_input {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (initial : BuchstabCandidate upper Q) (cs : List (BuchstabCandidate upper Q)) :
    choose cap initial cs = initial ∨ choose cap initial cs ∈ cs := by
  induction cs generalizing initial with
  | nil => exact Or.inl rfl
  | cons c cs ih =>
    change choose cap (select cap initial c) cs = initial ∨
      choose cap (select cap initial c) cs ∈ c :: cs
    rcases ih (select cap initial c) with h | h
    · rw [h]
      rcases select_is_input cap initial c with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · exact Or.inr (List.mem_cons_of_mem c h)

theorem BuchstabCandidate.choose_score_mono {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (initial : BuchstabCandidate upper Q) (cs : List (BuchstabCandidate upper Q)) :
    initial.score ≤ (choose cap initial cs).score := by
  induction cs generalizing initial with
  | nil => exact le_rfl
  | cons c cs ih => exact (select_score_mono cap initial c).trans (ih _)

theorem BuchstabCandidate.choose_dominates_eligible {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (initial : BuchstabCandidate upper Q) (cs : List (BuchstabCandidate upper Q))
    (c : BuchstabCandidate upper Q) (hc : c ∈ cs) (hcap : c.budget < cap) :
    c.score ≤ (choose cap initial cs).score := by
  induction cs generalizing initial with
  | nil => simp at hc
  | cons b bs ih =>
    rcases List.mem_cons.mp hc with he | he
    · subst c
      exact (select_dominates_eligible cap initial b hcap).trans (choose_score_mono cap _ bs)
    · exact ih (select cap initial b) he

theorem BuchstabCandidate.choose_budget_lt {upper : Bool} {Q : Finset ℕ} (cap : ℚ)
    (initial : BuchstabCandidate upper Q) (cs : List (BuchstabCandidate upper Q))
    (hi : initial.budget < cap) : (choose cap initial cs).budget < cap := by
  induction cs generalizing initial with
  | nil => exact hi
  | cons c cs ih => exact ih _ (select_budget_lt cap initial c hi)

end TwinJacobsthal
