import Goldbach.BuchstabSelberg

/-! Density telescoping and the explicit finite Selberg loss form of the
Buchstab lower sieve. The loss and CRT remainder are displayed separately. -/
set_option Elab.async false
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

theorem goldbachDensity_buchstab (N : ℕ) (P Q : Finset ℕ) (hPQ : Disjoint P Q) :
    goldbachDensity N P = goldbachDensity N (P ∪ Q)+
      ∑ q ∈ Q, ((nu N q : ℝ)/q)*goldbachDensity N (buchstabPrefix P Q q) := by
  induction Q using Finset.induction_on_max with
  | h0 => simp
  | @step q Q hq ih =>
    have hqQ : q ∉ Q := fun h => lt_irrefl q (hq q h)
    have hdis : Disjoint P Q := Finset.disjoint_left.mpr
      (fun p hp hQ => Finset.disjoint_left.mp hPQ hp (Finset.mem_insert_of_mem hQ))
    have hqP : q ∉ P := fun h => Finset.disjoint_left.mp hPQ h (Finset.mem_insert_self _ _)
    have hn : q ∉ P ∪ Q := by simp [hqP,hqQ]
    rw [Finset.sum_insert hqQ, buchstabPrefix_insert_max P Q hq]
    have hs : (∑ p ∈ Q, ((nu N p : ℝ)/p)*goldbachDensity N (buchstabPrefix P (insert q Q) p)) =
        ∑ p ∈ Q, ((nu N p : ℝ)/p)*goldbachDensity N (buchstabPrefix P Q p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [buchstabPrefix_insert_of_le P Q (hq p hp).le]
    rw [hs, Finset.union_insert]
    have hv : goldbachDensity N (insert q (P ∪ Q)) =
        (1-(nu N q : ℝ)/q)*goldbachDensity N (P ∪ Q) := by
      exact Finset.prod_insert hn
    rw [hv, ih hdis]
    ring


def buchstabMainLoss (N : ℕ) (P Q : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ((nu N q : ℝ)/q)*
    (1/divisorSum (buchstabPrefix P Q q) (goldbachH N) (W q)-
      goldbachDensity N (buchstabPrefix P Q q))

def buchstabRemainder (N : ℕ) (P Q : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  (∏ p ∈ P, (1+(nu N p : ℝ)))+
    ∑ q ∈ Q, (nu N q : ℝ)*(goldbachUpsilon N (buchstabPrefix P Q q) (W q))^2

def buchstabSelbergLower (N L : ℕ) (P Q : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  (L : ℝ)*(goldbachDensity N (P ∪ Q)-buchstabMainLoss N P Q W)-
    buchstabRemainder N P Q W

theorem buchstabSelbergLower_eq (N L : ℕ) (P Q : Finset ℕ) (hPQ : Disjoint P Q)
    (W : ℕ → ℝ) :
    buchstabSelbergLower N L P Q W =
      (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ)))-
        ∑ q ∈ Q, (nu N q : ℝ)*
          (((L : ℝ)/q)/divisorSum (buchstabPrefix P Q q) (goldbachH N) (W q)+
            (goldbachUpsilon N (buchstabPrefix P Q q) (W q))^2) := by
  rw [goldbachDensity_buchstab N P Q hPQ]
  unfold buchstabSelbergLower buchstabMainLoss buchstabRemainder
  simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have he : (∑ q ∈ Q, (L : ℝ)*((nu N q : ℝ)/q)*
      (1/divisorSum (buchstabPrefix P Q q) (goldbachH N) (W q))) =
      ∑ q ∈ Q, (nu N q : ℝ)*(((L : ℝ)/q)/
        divisorSum (buchstabPrefix P Q q) (goldbachH N) (W q)) := by
    apply Finset.sum_congr rfl
    intro q hq
    ring
  simp_rw [← mul_assoc]
  rw [he]
  ring


theorem phasePairCost_le_selberg (N c d r L q : ℕ) (P : Finset ℕ) (W : ℝ) :
    phasePairCost N c d r P L q 1 W ≤
      (nu N q : ℝ)*(((L : ℝ)/q)/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2) := by
  have he : (if q^1 ∣ N then (1 : ℝ) else 2) = (nu N q : ℝ) := by
    simp only [pow_one, nu]
    split_ifs <;> norm_num
  apply (phasePairCost_le_previous N c d r P L q 1 W).trans
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (min_le_left (primePowerDeletionBound N P L q 1 W) ((L : ℝ)/(q^1 : ℕ)+1)).trans
  unfold primePowerDeletionBound
  simp only [pow_one]
  exact min_le_left _ _


theorem buchstabSelbergLower_le_phase (N c d r L : ℕ) (P Q : Finset ℕ)
    (hPQ : Disjoint P Q) (W : ℕ → ℝ) :
    buchstabSelbergLower N L P Q W ≤ buchstabPhaseLower N c d r L P Q W := by
  rw [buchstabSelbergLower_eq N L P Q hPQ W]
  exact sub_le_sub (buchstabSeed_ge_linear N L P)
    (Finset.sum_le_sum (fun q _ => phasePairCost_le_selberg N c d r L q _ (W q)))

/-- The displayed density/loss expression bounds the actual arithmetic count.
All Selberg and CRT leaf estimates have been discharged. -/
theorem buchstab_selberg_lower (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (hPQ : Disjoint P Q)
    (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hc : ∀ p ∈ P ∪ Q, c.Coprime p) (hd : ∀ p ∈ P ∪ Q, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    buchstabSelbergLower N L P Q W ≤
      (survivorCount (Finset.range L) (P ∪ Q) (fun _ => True) (productBad N c d r) : ℝ) :=
  (buchstabSelbergLower_le_phase N c d r L P Q hPQ W).trans
    (buchstab_phase_lower N c d r L hP hPQ W hW hc hd hw)

end SelbergCounting
end Goldbach
