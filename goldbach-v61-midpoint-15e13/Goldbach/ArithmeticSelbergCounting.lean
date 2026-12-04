import Goldbach.ConditionedSelbergSieve

/-! Identify the finite support square with the literal arithmetic divisor
square used in the manuscript, including zero values of the sieved product. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem primeProduct_dvd_iff_all {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    primeProduct P ∣ n ↔ ∀ p ∈ P, p ∣ n := by
  constructor
  · intro h p hp
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp).trans h
  · intro h
    induction P using Finset.induction_on with
    | empty => simp [primeProduct]
    | @insert p P hp ih =>
      have hpp := hP p (by simp)
      have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (by simp [hq])
      have hcop : p.Coprime (primeProduct P) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        apply (Nat.coprime_primes hpp (hP' q hq)).mpr
        intro he
        exact hp (he.symm ▸ hq)
      have hd := ih hP' (fun q hq => h q (by simp [hq]))
      simpa only [primeProduct, Finset.prod_insert hp] using
        hcop.mul_dvd_of_dvd_of_dvd (h p (by simp)) hd

theorem goldbach_divisor_weight_sum (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (W : ℝ) (n : ℕ) :
    (∑ d ∈ realSieveSupport P W,
      if ∀ p ∈ d, p ∣ n then
        selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N) d else 0) =
      ∑ a ∈ levelDivisors P W, if a ∣ n then goldbachLambda N P W a else 0 := by
  rw [← sum_realSieveSupport_eq_divisors hP]
  apply Finset.sum_congr rfl
  intro d hd
  have hdP := (mem_realSieveSupport.mp hd).1
  simp only [primeProduct_dvd_iff_all (fun p hp => hP p (hdP hp)), goldbachLambda_primeProduct N hdP hP]

end ArithmeticSupports
namespace SelbergCounting
open ArithmeticSupports

theorem goldbachSquareSum_eq_divisor_square (T : Finset ℕ) (C : ℕ → Prop)
    (F : ℕ → ℕ) (N : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (W : ℝ) :
    goldbachSquareSum T C (fun p t => p ∣ F t) N P W =
      ∑ t ∈ T.filter C, (∑ a ∈ levelDivisors P W,
        if a ∣ F t then goldbachLambda N P W a else 0)^2 := by
  classical
  unfold goldbachSquareSum squareSum
  apply Finset.sum_congr rfl
  intro t ht
  apply congrArg (fun x : ℝ => x^2)
  calc
    _ = ∑ d ∈ realSieveSupport P W, if ∀ p ∈ d, p ∣ F t then
        selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N) d else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      split_ifs <;> simp_all
    _ = _ := goldbach_divisor_weight_sum N hP W (F t)

end SelbergCounting
end Goldbach
