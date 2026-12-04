import TwinJacobsthal.BuchstabZeroBranch

namespace TwinJacobsthal

/-- Normalized finite certificates, including omission of a zero lower subbranch.
Budgets are full norms; only the root error subtracts the empty coefficient. -/
inductive BuchstabExtendedBudget : Bool → Finset ℕ → (Finset ℕ → ℚ) → ℚ → Prop
  | base {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
      (h : BuchstabBudget upper Q lam r) : BuchstabExtendedBudget upper Q lam r
  | lowerStep (Q : Finset ℕ) (p : ℕ) (hp : p ∉ Q)
      (a b : Finset ℕ → ℚ) (ra rb : ℚ)
      (ha : BuchstabExtendedBudget false Q a ra) (hb : BuchstabExtendedBudget true Q b rb) :
      BuchstabExtendedBudget false (insert p Q) (buchstabStep p a b) (ra + 2 * rb)
  | upperStep (Q : Finset ℕ) (p : ℕ) (hp : p ∉ Q)
      (a b : Finset ℕ → ℚ) (ra rb : ℚ)
      (ha : BuchstabExtendedBudget true Q a ra) (hb : BuchstabExtendedBudget false Q b rb) :
      BuchstabExtendedBudget true (insert p Q) (buchstabStep p a b) (ra + 2 * rb)
  | upperSkip (Q : Finset ℕ) (p : ℕ) (hp : p ∉ Q) (a : Finset ℕ → ℚ) (ra : ℚ)
      (ha : BuchstabExtendedBudget true Q a ra) :
      BuchstabExtendedBudget true (insert p Q) (buchstabStep p a (fun _ => 0)) ra
  | weaken {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r R : ℚ}
      (h : BuchstabExtendedBudget upper Q lam r) (hr : r ≤ R) :
      BuchstabExtendedBudget upper Q lam R

theorem BuchstabExtendedBudget.sign {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabExtendedBudget upper Q lam r) :
    if upper then SieveUpper Q lam else SieveLower Q lam := by
  induction h with
  | base h => exact h.weight.sign
  | lowerStep Q p hp a b ra rb _ _ ia ib => exact buchstabStep_lower Q p hp a b ia ib
  | upperStep Q p hp a b ra rb _ _ ia ib => exact buchstabStep_upper Q p hp a b ia ib
  | upperSkip Q p hp a ra _ ia => exact buchstabStep_upper_zero Q p a ia
  | weaken _ _ ih => exact ih

theorem BuchstabExtendedBudget.lower {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabExtendedBudget false Q lam r) : SieveLower Q lam := h.sign

theorem BuchstabExtendedBudget.upper {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabExtendedBudget true Q lam r) : SieveUpper Q lam := h.sign

theorem BuchstabExtendedBudget.normalized {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabExtendedBudget upper Q lam r) : lam ∅ = 1 := by
  have hs := h.sign
  cases upper <;> exact hs.1

theorem BuchstabExtendedBudget.remainder_le {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabExtendedBudget upper Q lam r) :
    sieveRemainder Q lam (fun _ => 2) ≤ r := by
  induction h with
  | base h => exact h.remainder_le
  | lowerStep Q p hp a b ra rb _ _ ia ib =>
    rw [sieveRemainder_buchstabStep Q p hp]
    linarith
  | upperStep Q p hp a b ra rb _ _ ia ib =>
    rw [sieveRemainder_buchstabStep Q p hp]
    linarith
  | upperSkip Q p hp a ra _ ia =>
    rw [buchstabStep_zero_sub_remainder Q p hp]
    exact ia
  | weaken _ hr ih => exact ih.trans hr

theorem BuchstabExtendedBudget.nontrivial_remainder_le {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabExtendedBudget upper Q lam r) :
    nontrivialSieveRemainder Q lam (fun _ => 2) ≤ r - 1 := by
  have hr := h.remainder_le
  rw [sieveRemainder_eq_nontrivial_add_one Q lam _ h.normalized] at hr
  linarith

theorem BuchstabExtendedBudget.one_le {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabExtendedBudget upper Q lam r) : 1 ≤ r := by
  have hn := nontrivialSieveRemainder_nonneg Q lam (fun _ => 2) (by intros; norm_num)
  have hr := h.nontrivial_remainder_le
  linarith

theorem BuchstabExtendedBudget.interval_lower {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabExtendedBudget false Q lam r) (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ) :
    (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) - (r - 1) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have hl := buchstab_interval_lower hprime A hc hcard L lam h.lower
  have hr := h.nontrivial_remainder_le
  linarith

theorem BuchstabExtendedBudget.interval_upper {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabExtendedBudget true Q lam r) (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ) :
    (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) ≤
      (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) + (r - 1) := by
  have hu := buchstab_interval_upper hprime A hc hcard L lam h.upper
  have hr := h.nontrivial_remainder_le
  linarith

theorem BuchstabExtendedBudget.normalized_root_error {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabExtendedBudget upper Q lam r)
    (s : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    buchstabNormalizedError s z (nontrivialSieveRemainder Q lam (fun _ => 2) : ℝ) ≤
      buchstabNormalizedError s z ((r : ℝ) - 1) := by
  apply buchstabNormalizedError_mono s hz
  exact_mod_cast h.nontrivial_remainder_le

end TwinJacobsthal
