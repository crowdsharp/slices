import TwinJacobsthal.BuchstabIntervalAnchor

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem buchstab_singleton_powerset (p : ι) :
    ({p} : Finset ι).powerset = {∅, {p}} := by
  change (insert p (∅ : Finset ι)).powerset = _
  rw [Finset.powerset_insert]
  simp
  ext D
  simp

theorem sieveLower_singleton_coefficient {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : SieveLower Q lam) {p : ι} (hp : p ∈ Q) : lam {p} ≤ -1 := by
  have ht := h.2 {p} (by simpa using hp) (Finset.singleton_nonempty p)
  have he : (∅ : Finset ι) ≠ {p} := Ne.symm (Finset.singleton_nonempty p).ne_empty
  rw [sieveTheta, buchstab_singleton_powerset,
    Finset.sum_insert (by simpa only [Finset.mem_singleton] using he), Finset.sum_singleton, h.1] at ht
  linarith

theorem sieveLower_singleton_abs {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : SieveLower Q lam) {p : ι} (hp : p ∈ Q) : 1 ≤ |lam {p}| := by
  have hc := sieveLower_singleton_coefficient h hp
  have ha := neg_le_abs (lam {p})
  linarith

/-- Singleton coefficients alone impose a necessary lower bound on any lower-sieve norm. -/
theorem sieveLower_nontrivialRemainder_lower {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : SieveLower Q lam) (w : ι → ℚ) (hw : ∀ p ∈ Q, 0 ≤ w p) :
    (∑ p ∈ Q, w p) ≤ nontrivialSieveRemainder Q lam w := by
  have hs : Q.image (fun p => ({p} : Finset ι)) ⊆ Q.powerset.erase ∅ := by
    intro D hD
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hD
    simp [hp]
  have he : (∑ D ∈ Q.image (fun p => ({p} : Finset ι)), |lam D| * ∏ p ∈ D, w p) =
      ∑ p ∈ Q, |lam {p}| * w p := by
    rw [Finset.sum_image]
    · simp
    · intro p _ q _ he
      simpa using he
  calc
    (∑ p ∈ Q, w p) ≤ ∑ p ∈ Q, |lam {p}| * w p := by
      apply Finset.sum_le_sum
      intro p hp
      simpa using mul_le_mul_of_nonneg_right (sieveLower_singleton_abs h hp) (hw p hp)
    _ = ∑ D ∈ Q.image (fun p => ({p} : Finset ι)), |lam D| * ∏ p ∈ D, w p := he.symm
    _ ≤ nontrivialSieveRemainder Q lam w := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro D hD _
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (fun p hp =>
        hw p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD) hp)))

theorem sieveLower_fullRemainder_lower {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : SieveLower Q lam) (w : ι → ℚ) (hw : ∀ p ∈ Q, 0 ≤ w p) :
    1 + (∑ p ∈ Q, w p) ≤ sieveRemainder Q lam w := by
  have hn := sieveLower_nontrivialRemainder_lower h w hw
  rw [sieveRemainder_eq_nontrivial, h.1, abs_one]
  linarith

theorem sieveLower_fullRemainder_two_lower {Q : Finset ι} {lam : Finset ι → ℚ}
    (h : SieveLower Q lam) :
    1 + 2 * (Q.card : ℚ) ≤ sieveRemainder Q lam (fun _ => 2) := by
  simpa [mul_comm] using sieveLower_fullRemainder_lower h (fun _ => 2) (by intros; norm_num)

theorem sieveLower_singleton_fullRemainder {p : ι} {lam : Finset ι → ℚ}
    (h : SieveLower {p} lam) : 3 ≤ sieveRemainder {p} lam (fun _ => 2) := by
  have hh := sieveLower_fullRemainder_two_lower h
  norm_num at hh
  exact hh

theorem no_singleton_lower_budget_below_three (p : ι) (r : ℚ) (hr : r < 3) :
    ¬ ∃ lam : Finset ι → ℚ, SieveLower {p} lam ∧ sieveRemainder {p} lam (fun _ => 2) ≤ r := by
  rintro ⟨lam, hl, he⟩
  have h := sieveLower_singleton_fullRemainder hl
  linarith

/-- Exact rational enclosing the diagnostic value near 2, with no floating-point premise. -/
theorem no_prime_five_lower_budget_201 :
    ¬ ∃ lam : Finset ℕ → ℚ, SieveLower {5} lam ∧
      sieveRemainder {5} lam (fun _ => 2) ≤ 201 / 100 :=
  no_singleton_lower_budget_below_three 5 (201 / 100) (by norm_num)

theorem sieveMain_five_seven (lam : Finset ℕ → ℚ) :
    sieveMain {5, 7} lam (fun p => 2 / (p : ℚ)) =
      lam ∅ + (2 / 5) * lam {5} + (2 / 7) * lam {7} + (4 / 35) * lam {5, 7} := by
  have hps : ({5, 7} : Finset ℕ).powerset = {∅, {5}, {7}, {5, 7}} := by decide
  rw [sieveMain, hps, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  ring

theorem sieveRemainder_five_seven (lam : Finset ℕ → ℚ) :
    sieveRemainder {5, 7} lam (fun _ => 2) =
      |lam ∅| + 2 * |lam {5}| + 2 * |lam {7}| + 4 * |lam {5, 7}| := by
  have hps : ({5, 7} : Finset ℕ).powerset = {∅, {5}, {7}, {5, 7}} := by decide
  rw [sieveRemainder, hps, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  ring

/-- A two-prime dual bound constrains the norm even when the lower weight is unspecified. -/
theorem sieveLower_five_seven_fullRemainder {lam : Finset ℕ → ℚ}
    (h : SieveLower {5, 7} lam) :
    35 * sieveMain {5, 7} lam (fun p => 2 / (p : ℚ)) - 6 ≤
      sieveRemainder {5, 7} lam (fun _ => 2) := by
  have h5 := sieveLower_singleton_coefficient h (by simp : 5 ∈ ({5, 7} : Finset ℕ))
  have h7 := sieveLower_singleton_coefficient h (by simp : 7 ∈ ({5, 7} : Finset ℕ))
  rw [sieveMain_five_seven, sieveRemainder_five_seven, h.1, abs_one]
  linarith [neg_le_abs (lam {5}), neg_le_abs (lam {7}), le_abs_self (lam {5, 7})]

theorem sieveLower_five_seven_nontrivialRemainder {lam : Finset ℕ → ℚ}
    (h : SieveLower {5, 7} lam) :
    35 * sieveMain {5, 7} lam (fun p => 2 / (p : ℚ)) - 7 ≤
      nontrivialSieveRemainder {5, 7} lam (fun _ => 2) := by
  have ht := sieveLower_five_seven_fullRemainder h
  rw [sieveRemainder_eq_nontrivial, h.1, abs_one] at ht
  linarith

theorem sieveLower_five_seven_refined_lower_1597_200 {lam : Finset ℕ → ℚ}
    (h : SieveLower {5, 7} lam)
    (hm : (999 / 1000) * (3 / 7) ≤ sieveMain {5, 7} lam (fun p => 2 / (p : ℚ))) :
    1597 / 200 ≤ nontrivialSieveRemainder {5, 7} lam (fun _ => 2) := by
  have ht := sieveLower_five_seven_nontrivialRemainder h
  linarith

/-- A near-exact two-prime main term cannot coexist with the recorded small norm budget. -/
theorem no_five_seven_refined_budget_near_six :
    ¬ ∃ lam : Finset ℕ → ℚ, SieveLower {5, 7} lam ∧
      (999 / 1000) * (3 / 7) ≤ sieveMain {5, 7} lam (fun p => 2 / (p : ℚ)) ∧
      nontrivialSieveRemainder {5, 7} lam (fun _ => 2) ≤ 61 / 10 := by
  rintro ⟨lam, hl, hm, he⟩
  have ht := sieveLower_five_seven_refined_lower_1597_200 hl hm
  linarith

end TwinJacobsthal
