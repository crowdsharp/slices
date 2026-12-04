import TwinJacobsthal.BuchstabExtendedBudget

namespace TwinJacobsthal

/-- A lower branch is either the trivial zero counting bound or a normalized
certificate. Keeping these cases distinct prevents subtracting a nonexistent
empty coefficient from the fallback budget. -/
inductive BuchstabLowerBranch : Finset ℕ → (Finset ℕ → ℚ) → ℚ → Prop
  | zero (Q : Finset ℕ) : BuchstabLowerBranch Q (fun _ => 0) 0
  | certified {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
      (h : BuchstabExtendedBudget false Q lam r) : BuchstabLowerBranch Q lam r

theorem BuchstabLowerBranch.remainder_le {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabLowerBranch Q lam r) : sieveRemainder Q lam (fun _ => 2) ≤ r := by
  cases h with
  | zero => simp [sieveRemainder_zero]
  | certified h => exact h.remainder_le

theorem BuchstabLowerBranch.root_coefficient {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabLowerBranch Q lam r) : lam ∅ = 0 ∨ lam ∅ = 1 := by
  cases h with
  | zero => exact Or.inl rfl
  | certified h => exact Or.inr h.normalized

theorem BuchstabLowerBranch.nontrivial_remainder_le {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r) :
    nontrivialSieveRemainder Q lam (fun _ => 2) ≤ r - |lam ∅| := by
  have hr := h.remainder_le
  rw [sieveRemainder_eq_nontrivial] at hr
  linarith

theorem BuchstabLowerBranch.root_error_nonneg {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r) : 0 ≤ r - |lam ∅| := by
  exact (nontrivialSieveRemainder_nonneg Q lam (fun _ => 2)
    (by intros; norm_num)).trans h.nontrivial_remainder_le

theorem BuchstabLowerBranch.budget_nonneg {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r) : 0 ≤ r := by
  have he := h.root_error_nonneg
  have ha := abs_nonneg (lam ∅)
  linarith

theorem BuchstabLowerBranch.interval_lower {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabLowerBranch Q lam r) (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ) :
    (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) - (r - |lam ∅|) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  cases h with
  | zero => simp [sieveMain_zero]
  | certified h => simpa [h.normalized] using h.interval_lower hprime A hc hcard L

/-- Positive main mass rules out the trivial fallback. -/
theorem BuchstabLowerBranch.certified_of_main_pos {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r)
    (g : ℕ → ℚ) (hm : 0 < sieveMain Q lam g) : BuchstabExtendedBudget false Q lam r := by
  cases h with
  | zero => simp [sieveMain_zero] at hm
  | certified h => exact h

theorem BuchstabLowerBranch.certified_of_root_one {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r)
    (hz : lam ∅ = 1) : BuchstabExtendedBudget false Q lam r := by
  cases h with
  | zero => norm_num at hz
  | certified h => exact h

theorem BuchstabLowerBranch.zero_of_root_zero {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r)
    (hz : lam ∅ = 0) : lam = (fun _ => 0) ∧ r = 0 := by
  cases h with
  | zero => exact ⟨rfl, rfl⟩
  | certified h => have he := h.normalized; linarith

/-- A zero lower branch is valid precisely in this upper transition. Its full
norm contribution is zero; a certified lower branch contributes its full norm. -/
theorem BuchstabExtendedBudget.upperStep_with_fallback {Q : Finset ℕ} {p : ℕ}
    (hp : p ∉ Q) {a b : Finset ℕ → ℚ} {ra rb : ℚ}
    (ha : BuchstabExtendedBudget true Q a ra) (hb : BuchstabLowerBranch Q b rb) :
    BuchstabExtendedBudget true (insert p Q) (buchstabStep p a b) (ra + 2 * rb) := by
  cases hb with
  | zero => simpa using BuchstabExtendedBudget.upperSkip Q p hp a ra ha
  | certified hb => exact BuchstabExtendedBudget.upperStep Q p hp a b ra rb ha hb

theorem BuchstabLowerBranch.normalized_root_error {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabLowerBranch Q lam r)
    (s : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    buchstabNormalizedError s z (nontrivialSieveRemainder Q lam (fun _ => 2) : ℝ) ≤
      buchstabNormalizedError s z ((r : ℝ) - |(lam ∅ : ℝ)|) := by
  apply buchstabNormalizedError_mono s hz
  exact_mod_cast h.nontrivial_remainder_le

end TwinJacobsthal
