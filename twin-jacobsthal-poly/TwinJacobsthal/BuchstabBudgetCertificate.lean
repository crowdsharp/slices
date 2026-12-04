import TwinJacobsthal.BuchstabCorrectionNormalized
import TwinJacobsthal.BuchstabNormObstructions

namespace TwinJacobsthal

/-- Finite certificates carry a full norm budget. The empty leaf therefore costs 1.
Only after a tree has been certified may its exact root term be subtracted. -/
inductive BuchstabBudget : Bool → Finset ℕ → (Finset ℕ → ℚ) → ℚ → Prop
  | empty (upper : Bool) : BuchstabBudget upper ∅ (fun _ => 1) 1
  | selberg (Q : Finset ℕ) (x : ℝ) (hx : 1 < x) (hQ : ∀ p ∈ Q, 5 ≤ p) :
      BuchstabBudget true Q (selbergSquare Q (selbergPrimeWeight Q x))
        ((selbergQ6 Q x / selbergG2 Q x)^2)
  | lowerStep (Q : Finset ℕ) (p : ℕ) (hp : p ∉ Q)
      (a b : Finset ℕ → ℚ) (ra rb : ℚ)
      (ha : BuchstabBudget false Q a ra) (hb : BuchstabBudget true Q b rb) :
      BuchstabBudget false (insert p Q) (buchstabStep p a b) (ra + 2 * rb)
  | upperStep (Q : Finset ℕ) (p : ℕ) (hp : p ∉ Q)
      (a b : Finset ℕ → ℚ) (ra rb : ℚ)
      (ha : BuchstabBudget true Q a ra) (hb : BuchstabBudget false Q b rb) :
      BuchstabBudget true (insert p Q) (buchstabStep p a b) (ra + 2 * rb)
  | weaken {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r R : ℚ}
      (h : BuchstabBudget upper Q lam r) (hr : r ≤ R) : BuchstabBudget upper Q lam R

theorem BuchstabBudget.weight {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabBudget upper Q lam r) : BuchstabWeight upper Q lam := by
  induction h with
  | empty u => exact BuchstabWeight.empty u
  | selberg Q x hx hQ => exact BuchstabWeight.square Q _ (selbergPrimeWeight_empty hQ hx)
  | lowerStep Q p hp a b ra rb _ _ ia ib => exact BuchstabWeight.lowerStep Q p hp a b ia ib
  | upperStep Q p hp a b ra rb _ _ ia ib => exact BuchstabWeight.upperStep Q p hp a b ia ib
  | weaken _ _ ih => exact ih

theorem BuchstabBudget.normalized {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabBudget upper Q lam r) : lam ∅ = 1 := by
  have hs := h.weight.sign
  cases upper <;> exact hs.1

theorem BuchstabBudget.remainder_le {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabBudget upper Q lam r) : sieveRemainder Q lam (fun _ => 2) ≤ r := by
  induction h with
  | empty u => norm_num [sieveRemainder_empty]
  | selberg Q x hx hQ => exact selbergPrimeSquare_remainder hQ hx
  | lowerStep Q p hp a b ra rb _ _ ia ib =>
    rw [sieveRemainder_buchstabStep Q p hp]
    linarith
  | upperStep Q p hp a b ra rb _ _ ia ib =>
    rw [sieveRemainder_buchstabStep Q p hp]
    linarith
  | weaken _ hr ih => exact ih.trans hr

theorem BuchstabBudget.nontrivial_remainder_le {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabBudget upper Q lam r) :
    nontrivialSieveRemainder Q lam (fun _ => 2) ≤ r - 1 := by
  have hr := h.remainder_le
  rw [sieveRemainder_eq_nontrivial_add_one Q lam _ h.normalized] at hr
  linarith

theorem BuchstabBudget.one_le {upper : Bool} {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabBudget upper Q lam r) : 1 ≤ r := by
  have hn := nontrivialSieveRemainder_nonneg Q lam (fun _ => 2) (by intros; norm_num)
  have hr := h.nontrivial_remainder_le
  linarith

theorem BuchstabBudget.interval_lower {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabBudget false Q lam r) (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ) :
    (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) - (r - 1) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have hl := buchstab_interval_lower hprime A hc hcard L lam h.weight.lower
  have hr := h.nontrivial_remainder_le
  linarith

theorem BuchstabBudget.interval_upper {Q : Finset ℕ} {lam : Finset ℕ → ℚ} {r : ℚ}
    (h : BuchstabBudget true Q lam r) (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ) :
    (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) ≤
      (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) + (r - 1) := by
  have hu := buchstab_interval_upper hprime A hc hcard L lam h.weight.upper
  have hr := h.nontrivial_remainder_le
  linarith

theorem BuchstabBudget.refined_lower_step {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q)
    {a b : Finset ℕ → ℚ} {ra rb : ℚ}
    (ha : BuchstabBudget false Q a (ra + 1)) (hb : BuchstabBudget true Q b (rb + 1)) :
    BuchstabBudget false (insert p Q) (buchstabStep p a b) ((ra + 2 * rb + 2) + 1) := by
  convert BuchstabBudget.lowerStep Q p hp a b (ra + 1) (rb + 1) ha hb using 1
  ring

theorem BuchstabBudget.refined_upper_step {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q)
    {a b : Finset ℕ → ℚ} {ra rb : ℚ}
    (ha : BuchstabBudget true Q a (ra + 1)) (hb : BuchstabBudget false Q b (rb + 1)) :
    BuchstabBudget true (insert p Q) (buchstabStep p a b) ((ra + 2 * rb + 2) + 1) := by
  convert BuchstabBudget.upperStep Q p hp a b (ra + 1) (rb + 1) ha hb using 1
  ring

theorem BuchstabBudget.normalized_root_error {upper : Bool} {Q : Finset ℕ}
    {lam : Finset ℕ → ℚ} {r : ℚ} (h : BuchstabBudget upper Q lam r)
    (s : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    buchstabNormalizedError s z (nontrivialSieveRemainder Q lam (fun _ => 2) : ℝ) ≤
      buchstabNormalizedError s z ((r : ℝ) - 1) := by
  apply buchstabNormalizedError_mono s hz
  exact_mod_cast h.nontrivial_remainder_le

end TwinJacobsthal
