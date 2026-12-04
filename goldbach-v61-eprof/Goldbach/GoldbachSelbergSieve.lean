import Goldbach.SelbergWeightedCounting
import Goldbach.PrimePowerDeletionCounts
import Goldbach.RankinGoldbachWeightBounds

/-! The exact main term and full squared remainder for Goldbach's actual
Selberg weights, with ordinary CRT hypotheses discharged for both scalings. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def goldbachSquareSum (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop)
    (N : ℕ) (P : Finset ℕ) (W : ℝ) : ℝ :=
  squareSum T C B (realSieveSupport P W)
    (selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N))

def productBad (N c d r p t : ℕ) : Prop := p ∣ (d*t+r)*(N-c*(d*t+r))

theorem goldbachSquareSum_discrepancy (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop)
    (X : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hr : ∀ s ⊆ P,
      |(intersectionCount T C B s : ℝ)-X*(∏ p ∈ s, (nu N p : ℝ)/p)| ≤
        E*(∏ p ∈ s, (nu N p : ℝ))) :
    |goldbachSquareSum T C B N P W-X/divisorSum P (goldbachH N) W| ≤
      E*(goldbachUpsilon N P W)^2 := by
  have h := squareSum_discrepancy N T C B (realSieveSupport P W)
    (selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N)) X hE
    (fun d hd e he => hr (d ∪ e) (Finset.union_subset
      (mem_realSieveSupport.mp hd).1 (mem_realSieveSupport.mp he).1))
  rw [real_goldbach_quadratic_main N hP hW,
    ← goldbachUpsilon_eq_support N (fun p hp => (hP p hp).1)] at h
  simpa only [goldbachSquareSum, mul_one_div] using h

theorem goldbach_survivor_bound (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (T : Finset ℕ) (C : ℕ → Prop) (B : ℕ → ℕ → Prop)
    (X : ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hr : ∀ s ⊆ P,
      |(intersectionCount T C B s : ℝ)-X*(∏ p ∈ s, (nu N p : ℝ)/p)| ≤
        E*(∏ p ∈ s, (nu N p : ℝ))) :
    (survivorCount T P C B : ℝ) ≤ X/divisorSum P (goldbachH N) W +
      E*(goldbachUpsilon N P W)^2 := by
  have hs := survivorCount_le_squareSum T P C B (realSieveSupport P W)
    (selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N))
    (fun d hd => (mem_realSieveSupport.mp hd).1) (empty_mem_realSieveSupport P hW)
    (SelbergKernel.signedWeight_empty _ _ _ (real_goldbachJ_pos N P hW).ne')
  have hb := (abs_le.mp (goldbachSquareSum_discrepancy N hP hW T C B X hE hr)).2
  change (survivorCount T P C B : ℝ) ≤ goldbachSquareSum T C B N P W at hs
  linarith

theorem product_intersection_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, c.Coprime p)
    (hd : ∀ p ∈ P, d.Coprime p) (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |(intersectionCount (Finset.range L) (fun _ => True) (productBad N c d r) P : ℝ)-
      (L : ℝ)*(∏ p ∈ P, (nu N p : ℝ)/p)| ≤ ∏ p ∈ P, (nu N p : ℝ) := by
  have h := (scaled_affine_product_discrepancy P hP N c d r L hc hd hwindow).le
  simp only [intersectionCount, productBad, true_and]
  have hR := (Rat.cast_le (K := ℝ)).2 h
  push_cast at hR
  exact hR

theorem scaled_product_square_discrepancy (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    |goldbachSquareSum (Finset.range L) (fun _ => True) (productBad N c d r) N P W-
      (L : ℝ)/divisorSum P (goldbachH N) W| ≤ (goldbachUpsilon N P W)^2 := by
  refine (goldbachSquareSum_discrepancy N hP hW _ _ _ (L : ℝ) (E:=1) (by norm_num) ?_).trans_eq ?_
  · intro s hs
    simpa only [one_mul] using product_intersection_discrepancy N c d r L
      (fun p hp => (hP p (hs hp)).1) (fun p hp => hc p (hs hp))
      (fun p hp => hd p (hs hp)) hwindow
  · ring

theorem scaled_product_survivor_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun _ => True) (productBad N c d r) : ℝ) ≤
      (L : ℝ)/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2 := by
  refine (goldbach_survivor_bound N hP hW _ _ _ (L : ℝ) (E:=1) (by norm_num) ?_).trans_eq ?_
  · intro s hs
    simpa only [one_mul] using product_intersection_discrepancy N c d r L
      (fun p hp => (hP p (hs hp)).1) (fun p hp => hc p (hs hp))
      (fun p hp => hd p (hs hp)) hwindow
  · ring

theorem even_wheel_survivor_bound (N r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hwindow : ∀ t < L, 6*t+r ≤ N) :
    (survivorCount (Finset.range L) P (fun _ => True) (productBad N 1 6 r) : ℝ) ≤
      (L : ℝ)/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2 := by
  apply scaled_product_survivor_bound N 1 6 r L hP hW (fun p _ => Nat.coprime_one_left p)
    (fun p hp => six_coprime_prime (hP p hp).1 (hP p hp).2)
  simpa only [one_mul] using hwindow

theorem odd_wheel_survivor_bound (N r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hwindow : ∀ t < L, 2*(6*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun _ => True) (productBad N 2 6 r) : ℝ) ≤
      (L : ℝ)/divisorSum P (goldbachH N) W+(goldbachUpsilon N P W)^2 :=
  scaled_product_survivor_bound N 2 6 r L hP hW
    (fun p hp => two_coprime_prime_of_ge_five (hP p hp).1 (hP p hp).2)
    (fun p hp => six_coprime_prime (hP p hp).1 (hP p hp).2) hwindow

theorem scaled_product_survivor_numerical_bound (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    (hc : ∀ p ∈ P, c.Coprime p) (hd : ∀ p ∈ P, d.Coprime p)
    (hwindow : ∀ t < L, c*(d*t+r) ≤ N) :
    (survivorCount (Finset.range L) P (fun _ => True) (productBad N c d r) : ℝ) ≤
      (L : ℝ)/divisorSum P (goldbachH N) W+
        (W*BQSharp W/divisorSum P (goldbachH N) W)^2 := by
  apply (scaled_product_survivor_bound N c d r L hP hW hc hd hwindow).trans
  have h := goldbachUpsilon_sharp_numerical_bound N hP hW
  have hn := goldbachUpsilon_nonneg N P W
  nlinarith

end SelbergCounting
end Goldbach
