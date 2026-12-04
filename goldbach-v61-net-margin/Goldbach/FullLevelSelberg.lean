import Goldbach.ArithmeticWeightDecay

/-! At a level covering the full prime product, the Selberg weights are
exactly Möbius weights and the density times J is exactly one. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem realSieveSupport_eq_powerset {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) : realSieveSupport P W = P.powerset := by
  ext d
  rw [mem_realSieveSupport, Finset.mem_powerset]
  constructor
  · exact And.left
  · intro hd
    have hle : primeProduct d ≤ primeProduct P :=
      Nat.le_of_dvd (primeProduct_pos hP) (primeProduct_dvd hd)
    exact ⟨hd, (by exact_mod_cast hle : (primeProduct d : ℝ) ≤ primeProduct P).trans hW⟩

theorem divisorSum_full_level {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    divisorSum P h W = ∏ p ∈ P, (1+h p) := by
  rw [← real_selbergJ_eq_divisorSum hP, realSieveSupport_eq_powerset hP hW]
  exact LogDP.powerset_weight_sum P h

def goldbachDensity (M : ℕ) (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1-(nu M p : ℝ)/(p : ℝ))

theorem goldbachDensity_pos (M : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, 5 ≤ p) :
    0 < goldbachDensity M P := by
  apply Finset.prod_pos
  intro p hp
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hP p hp
  have hnu : (nu M p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M p).2
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < p)).mpr (by linarith))

theorem goldbachDensity_mul_euler (M : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, 5 ≤ p) :
    goldbachDensity M P * (∏ p ∈ P, (1+goldbachH M p)) = 1 := by
  have he : (∏ p ∈ P, goldbachV M p) = ∏ p ∈ P, (1+goldbachH M p) :=
    Finset.prod_congr rfl (fun p hp => goldbachV_eq_one_add_H M (hP p hp))
  rw [← he, goldbachV_product_eq_inverse M hP]
  change goldbachDensity M P * (1/goldbachDensity M P) = 1
  exact mul_one_div_cancel (ne_of_gt (goldbachDensity_pos M hP))

theorem goldbachDensity_mul_J_full_level (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    goldbachDensity M P * divisorSum P (goldbachH M) W = 1 := by
  rw [divisorSum_full_level (fun p hp => (hP p hp).1) _ hW]
  exact goldbachDensity_mul_euler M (fun p hp => (hP p hp).2)

theorem primeProduct_split {P d : Finset ℕ} (hd : d ⊆ P) :
    primeProduct P = primeProduct d * primeProduct (P \ d) := by
  unfold primeProduct
  rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hd]

theorem real_goldbach_absWeight_full_level (M : ℕ) {P d : Finset ℕ} (hd : d ⊆ P)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    selbergAbsWeight (realSieveSupport P W) (goldbachH M) (goldbachV M) d = 1 := by
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hd0 : (0 : ℝ) < primeProduct d := by
    exact_mod_cast primeProduct_pos (fun p hp => hprime p (hd hp))
  have hcut : (primeProduct (P \ d) : ℝ) ≤ W/(primeProduct d : ℝ) := by
    apply (le_div_iff₀ hd0).mpr
    rw [mul_comm, ← Nat.cast_mul, ← primeProduct_split hd]
    exact hW
  rw [real_selbergAbsWeight_eq_cofactor hd hprime,
    divisorSum_full_level (fun p hp => hprime p (Finset.mem_sdiff.mp hp).1) _ hcut,
    divisorSum_full_level hprime _ hW]
  have hv : (∏ p ∈ d, goldbachV M p) = ∏ p ∈ d, (1+goldbachH M p) :=
    Finset.prod_congr rfl (fun p hp => goldbachV_eq_one_add_H M (hP p (hd hp)).2)
  rw [hv, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hd]
  apply div_self
  exact ne_of_gt (Finset.prod_pos (fun p _ => by have := goldbachH_nonneg M p; linarith))

theorem goldbachLambda_full_level (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {n : ℕ} (hn : n ∣ primeProduct P)
    {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    goldbachLambda M P W n = (ArithmeticFunction.moebius n : ℝ) := by
  obtain ⟨hsq,hsub⟩ := (dvd_primeProduct_iff (fun p hp => (hP p hp).1) n).mp hn
  have hprod : primeProduct n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hprod, goldbachLambda_primeProduct M hsub (fun p hp => (hP p hp).1),
    moebius_primeProduct (fun p hp => (hP p (hsub hp)).1), selbergSignedWeight,
    real_goldbach_absWeight_full_level M hsub hP hW, mul_one]

theorem goldbachUpsilon_full_level (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) :
    goldbachUpsilon M P W = ∏ p ∈ P, (1+(nu M p : ℝ)) := by
  rw [goldbachUpsilon_eq_support M (fun p hp => (hP p hp).1)]
  calc
    _ = ∑ d ∈ realSieveSupport P W, ∏ p ∈ d, (nu M p : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [abs_selbergSignedWeight _ _ _ (goldbachH_nonneg M) (goldbachV_nonneg M),
        real_goldbach_absWeight_full_level M (mem_realSieveSupport.mp hd).1 hP hW, one_mul]
    _ = _ := by
      rw [realSieveSupport_eq_powerset (fun p hp => (hP p hp).1) hW]
      exact LogDP.powerset_weight_sum P (fun p => (nu M p : ℝ))

theorem goldbachUpsilon_le_euler_root_mass (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ ∏ p ∈ P, (1+(nu M p : ℝ)) := by
  have he : (∑ d ∈ P.powerset, ∏ p ∈ d, (nu M p : ℝ)) =
      ∏ p ∈ P, (1+(nu M p : ℝ)) := LogDP.powerset_weight_sum P (fun p => (nu M p : ℝ))
  rw [goldbachUpsilon_eq_support M (fun p hp => (hP p hp).1), ← he]
  calc
    _ ≤ ∑ d ∈ realSieveSupport P W, ∏ p ∈ d, (nu M p : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (real_goldbach_signedWeight_abs_le_one M (mem_realSieveSupport.mp hd).1 hP hW)
        (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => Finset.prod_nonneg (fun p _ => Nat.cast_nonneg _))

theorem euler_root_mass_le_three_pow (M : ℕ) (P : Finset ℕ) :
    (∏ p ∈ P, (1+(nu M p : ℝ))) ≤ (3 : ℝ)^P.card := by
  calc
    _ ≤ ∏ p ∈ P, (3 : ℝ) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        have hn : (nu M p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds M p).2
        linarith
    _ = _ := by simp

theorem goldbachUpsilon_le_three_pow (M : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    goldbachUpsilon M P W ≤ (3 : ℝ)^P.card :=
  (goldbachUpsilon_le_euler_root_mass M hP hW).trans (euler_root_mass_le_three_pow M P)

end ArithmeticSupports
end Goldbach
