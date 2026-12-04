import Goldbach.RealSelbergWeights

/-! The arithmetic Möbius-signed lambda formula and its finite-support model. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def levelDivisors (P : Finset ℕ) (W : ℝ) : Finset ℕ :=
  (primeProduct P).divisors.filter (fun n : ℕ => (n : ℝ) ≤ W)

def goldbachLambda (M : ℕ) (P : Finset ℕ) (W : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) * (∏ p ∈ n.primeFactors, goldbachV M p) *
    divisorSum (P \ n.primeFactors) (goldbachH M) (W/(n : ℝ)) /
      divisorSum P (goldbachH M) W

theorem moebius_primeProduct {d : Finset ℕ} (hd : ∀ p ∈ d, p.Prime) :
    (ArithmeticFunction.moebius (primeProduct d) : ℝ) = (-1 : ℝ)^d.card := by
  have hsq := primeProduct_squarefree hd
  have hc : ArithmeticFunction.cardFactors (primeProduct d) = d.card := by
    rw [ArithmeticFunction.cardFactors_apply,
      ← List.toFinset_card_of_nodup hsq.nodup_primeFactorsList,
      Nat.toFinset_factors, primeFactors_primeProduct hd]
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hc]
  push_cast
  rfl

theorem goldbachLambda_primeProduct (M : ℕ) {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (W : ℝ) :
    goldbachLambda M P W (primeProduct d) =
      selbergSignedWeight (realSieveSupport P W) (goldbachH M) (goldbachV M) d := by
  unfold goldbachLambda selbergSignedWeight
  rw [moebius_primeProduct (fun p hp => hP p (hd hp)),
    primeFactors_primeProduct (fun p hp => hP p (hd hp)),
    real_selbergAbsWeight_eq_cofactor hd hP]
  ring

/-- The product of reciprocal local densities is the manuscript denominator. -/
theorem goldbachV_product_eq_inverse (M : ℕ) {d : Finset ℕ}
    (hd : ∀ p ∈ d, 5 ≤ p) :
    (∏ p ∈ d, goldbachV M p) = 1/(∏ p ∈ d, (1-(nu M p : ℝ)/(p : ℝ))) := by
  calc
    _ = ∏ p ∈ d, 1/(1-(nu M p : ℝ)/(p : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      simp only [goldbachV, if_pos (hd p hp)]
    _ = _ := by rw [Finset.prod_div_distrib]; simp

theorem goldbachLambda_eq_manuscript (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {n : ℕ} (hn : n ∣ primeProduct P) (W : ℝ) :
    goldbachLambda M P W n =
      (ArithmeticFunction.moebius n : ℝ)/(∏ p ∈ n.primeFactors, (1-(nu M p : ℝ)/(p : ℝ))) *
        (divisorSum (P \ n.primeFactors) (goldbachH M) (W/(n : ℝ)) /
          divisorSum P (goldbachH M) W) := by
  have hsub := ((dvd_primeProduct_iff (fun p hp => (hP p hp).1) n).mp hn).2
  unfold goldbachLambda
  rw [goldbachV_product_eq_inverse M (fun p hp => (hP p (hsub hp)).2)]
  ring

theorem goldbachLambda_abs_le_one (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {n : ℕ} (hn : n ∣ primeProduct P)
    {W : ℝ} (hW : 1 ≤ W) : |goldbachLambda M P W n| ≤ 1 := by
  obtain ⟨hsq,hsub⟩ := (dvd_primeProduct_iff (fun p hp => (hP p hp).1) n).mp hn
  have hprod : primeProduct n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hsq
  have he := goldbachLambda_primeProduct M hsub (fun p hp => (hP p hp).1) W
  rw [hprod] at he
  rw [he]
  exact real_goldbach_signedWeight_abs_le_one M hsub hP hW

theorem goldbachLambda_one (M : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {W : ℝ} (hW : 1 ≤ W) : goldbachLambda M P W 1 = 1 := by
  have hJ := ne_of_gt (goldbach_divisorJ_pos M hP hW)
  simp [goldbachLambda, hJ]

theorem goldbachLambda_zero_of_not_squarefree (M : ℕ) (P : Finset ℕ) (W : ℝ)
    {n : ℕ} (hn : ¬Squarefree n) : goldbachLambda M P W n = 0 := by
  simp [goldbachLambda, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

theorem goldbachLambda_zero_above_level (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {W : ℝ} (hW : 0 ≤ W) {n : ℕ} (hn : W < n) :
    goldbachLambda M P W n = 0 := by
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt hW hn
  have hc : divisorSum (P \ n.primeFactors) (goldbachH M) (W/(n : ℝ)) = 0 := by
    rw [← supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)]
    exact LogDP.supportSum_eq_zero_of_lt_one
      (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).one_lt.le) _ ((div_lt_one hn0).mpr hn)
  simp [goldbachLambda, hc]

/-- A bijection of the actual real-level supports with positive squarefree divisors. -/
theorem sum_realSieveSupport_eq_divisors {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (W : ℝ) (F : ℕ → ℝ) :
    (∑ d ∈ realSieveSupport P W, F (primeProduct d)) = ∑ n ∈ levelDivisors P W, F n := by
  apply Finset.sum_bij (fun d _ => primeProduct d)
  · intro d hd
    obtain ⟨hdP,hdW⟩ := mem_realSieveSupport.mp hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨primeProduct_dvd hdP, ne_of_gt (primeProduct_pos hP)⟩,hdW⟩
  · intro d hd e he hde
    have hdp := (mem_realSieveSupport.mp hd).1
    have hep := (mem_realSieveSupport.mp he).1
    have h := congrArg Nat.primeFactors hde
    simpa only [primeFactors_primeProduct (fun p hp => hP p (hdp hp)),
      primeFactors_primeProduct (fun p hp => hP p (hep hp))] using h
  · intro n hn
    obtain ⟨hn,hnW⟩ := Finset.mem_filter.mp hn
    obtain ⟨hsq,hsub⟩ := (dvd_primeProduct_iff hP n).mp (Nat.mem_divisors.mp hn).1
    have he : primeProduct n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hsq
    exact ⟨n.primeFactors, mem_realSieveSupport.mpr ⟨hsub,by simpa only [he] using hnW⟩,he⟩
  · intro d hd
    rfl

end ArithmeticSupports
end Goldbach
