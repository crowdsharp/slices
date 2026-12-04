import Goldbach.GridRemainderCode
import Goldbach.BuchstabNormalizedLower

/-! Exact empty-seed and full-product branches retain the minimum of the
linear and squared Selberg errors without adding an artificial seed error. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
open ArithmeticSupports SelbergCounting

theorem phasePairCost_le_linear_full (M c d r L q : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    phasePairCost M c d r P L q 1 W ≤
      (nu M q : ℝ)*(((L : ℝ)/q)*goldbachDensity M P+∏ p ∈ P, (1+(nu M p : ℝ))) := by
  have h := phasePairCost_le_previous M c d r P L q 1 W
  have hnu : (if q^1 ∣ M then (1 : ℝ) else 2) = (nu M q : ℝ) := by
    simp only [pow_one,nu]
    split_ifs <;> norm_num
  rw [hnu] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (min_le_left _ _).trans
  rw [primePowerDeletionBound_full_level M hP L q 1 hW]
  simp only [pow_one,le_refl]

theorem phasePairCost_normalized_min (M c d r L q : ℕ) {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, 5 ≤ p)
    {W A B : ℝ} (hW : (primeProduct P : ℝ) ≤ W)
    (hA : (nu M q : ℝ)*(∏ p ∈ P, (1+(nu M p : ℝ)))/goldbachDensity M T ≤ A)
    (hB : (nu M q : ℝ)*(goldbachUpsilon M P W)^2/goldbachDensity M T ≤ B) :
    phasePairCost M c d r P L q 1 W/goldbachDensity M T ≤
      ((nu M q : ℝ)*(((L : ℝ)/q)/divisorSum P (goldbachH M) W))/goldbachDensity M T+min A B := by
  have hD := goldbachDensity_pos M hT
  have hl := div_le_div_of_nonneg_right (phasePairCost_le_linear_full M c d r L q hP hW) hD.le
  have hs := div_le_div_of_nonneg_right (phasePairCost_le_selberg M c d r L q P W) hD.le
  rw [goldbachDensity_eq_inv_J_full_level M hP hW,mul_one_div,mul_add,add_div] at hl
  rw [mul_add,add_div] at hs
  rw [add_min]
  exact le_min (hl.trans (add_le_add_left hA _)) (hs.trans (add_le_add_left hB _))

def linearBuchstabError (M : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ q ∈ Q, (nu M q : ℝ)*(∏ p ∈ buchstabPrefix ∅ Q q, (1+(nu M p : ℝ)))

theorem empty_seed_linear_lower (M c d r L : ℕ) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, (primeProduct (buchstabPrefix ∅ Q q) : ℝ) ≤ W q) :
    (L : ℝ)*goldbachDensity M Q-linearBuchstabError M Q ≤ buchstabPhaseLower M c d r L ∅ Q W := by
  have hmain := goldbachDensity_buchstab M ∅ Q (Finset.disjoint_empty_left _)
  simp only [goldbachDensity,Finset.prod_empty,Finset.empty_union] at hmain
  change (1 : ℝ) = goldbachDensity M Q+
    ∑ q ∈ Q, ((nu M q : ℝ)/q)*goldbachDensity M (buchstabPrefix ∅ Q q) at hmain
  have hleaf : (∑ q ∈ Q, phasePairCost M c d r (buchstabPrefix ∅ Q q) L q 1 (W q)) ≤
      (L : ℝ)*(∑ q ∈ Q, ((nu M q : ℝ)/q)*goldbachDensity M (buchstabPrefix ∅ Q q))+
      linearBuchstabError M Q := by
    rw [Finset.mul_sum,linearBuchstabError,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have hp : ∀ p ∈ buchstabPrefix ∅ Q q, p.Prime ∧ 5 ≤ p := by
      intro p hp
      exact hQ p (by simpa using buchstabPrefix_subset ∅ Q q hp)
    convert phasePairCost_le_linear_full M c d r L q hp (hW q hq) using 1
    ring
  simp only [buchstabPhaseLower,buchstabSeed,if_true]
  nlinarith

theorem empty_seed_survivor_lower (M c d r L : ℕ) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p) (W : ℕ → ℝ)
    (hW : ∀ q ∈ Q, (primeProduct (buchstabPrefix ∅ Q q) : ℝ) ≤ W q)
    (hc : ∀ p ∈ Q, c.Coprime p) (hd : ∀ p ∈ Q, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ M) :
    (L : ℝ)*goldbachDensity M Q-linearBuchstabError M Q ≤
      (survivorCount (Finset.range L) Q (fun _ => True) (productBad M c d r) : ℝ) := by
  apply (empty_seed_linear_lower M c d r L hQ W hW).trans
  have hW1 : ∀ q ∈ Q, 1 ≤ W q := by
    intro q hq
    apply le_trans _ (hW q hq)
    exact_mod_cast primeProduct_pos (fun p hp => (hQ p (by simpa using buchstabPrefix_subset ∅ Q q hp)).1)
  simpa only [Finset.empty_union] using buchstab_phase_lower M c d r L (P := ∅)
    (by simpa using hQ) (Finset.disjoint_empty_left _) W hW1 (by simpa using hc) (by simpa using hd) hw

end LogGridDP
end Goldbach
