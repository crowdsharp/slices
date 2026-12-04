import Goldbach.SelbergRealKernel

/-! Exact general-M quadratic main term for the existing inclusive real-level
Goldbach Selberg weights. The proof adapts the companion's kernel argument. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SelbergKernel
open ArithmeticSupports

theorem containing_mass_factor (D : Finset (Finset ℕ)) (h : ℕ → ℝ) (d : Finset ℕ) :
    (∑ m ∈ D, if d ⊆ m then ∏ p ∈ m, h p else 0) =
      (∏ p ∈ d, h p)*(∑ m ∈ D, if d ⊆ m then ∏ p ∈ m \ d, h p else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hd : d ⊆ m
  · simp only [if_pos hd]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hd]
  · simp [hd]

theorem signedWeight_mass_formula (D : Finset (Finset ℕ)) (h v a : ℕ → ℝ)
    (d : Finset ℕ) (hloc : ∀ p ∈ d, a p*h p=v p) :
    selbergSignedWeight D h v d =
      (-1 : ℝ)^d.card*(∏ p ∈ d, a p)*
        (∑ m ∈ D, if d ⊆ m then ∏ p ∈ m, h p else 0)/selbergJ D h := by
  rw [containing_mass_factor]
  have he : (∏ p ∈ d, a p)*(∏ p ∈ d, h p)=∏ p ∈ d, v p := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hloc
  unfold selbergSignedWeight selbergAbsWeight
  rw [← he]
  ring

theorem goldbach_reciprocal_local (N : ℕ) {p : ℕ} (hp : 5 ≤ p) :
    ((p : ℝ)/(nu N p : ℝ))*((nu N p : ℝ)/p)=1 ∧
    goldbachH N p*(1-(p : ℝ)/(nu N p : ℝ)) = -1 ∧
    ((p : ℝ)/(nu N p : ℝ))*goldbachH N p=goldbachV N p := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hn1 : (1 : ℝ) ≤ nu N p := by exact_mod_cast (nu_bounds N p).1
  have hn2 : (nu N p : ℝ) ≤ 2 := by exact_mod_cast (nu_bounds N p).2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hn0 : (nu N p : ℝ) ≠ 0 := by linarith
  have hpn : (p : ℝ)-(nu N p : ℝ) ≠ 0 := by linarith
  simp only [goldbachH, goldbachV, if_pos hp]
  constructor
  · field_simp
  constructor <;> field_simp
  all_goals ring

theorem goldbach_signedWeight_dual (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 5 ≤ p) (D : Finset (Finset ℕ))
    (hD : DownwardClosed D) (hDP : ∀ d ∈ D, d ⊆ P)
    {e : Finset ℕ} (he : e ∈ D) :
    (∑ d ∈ D, selbergSignedWeight D (goldbachH N) (goldbachV N) d *
      (∏ p ∈ d ∪ e, (nu N p : ℝ)/p)) =
      if e=∅ then 1/selbergJ D (goldbachH N) else 0 := by
  let g := fun p => (nu N p : ℝ)/(p : ℝ)
  let a := fun p : ℕ => (p : ℝ)/(nu N p : ℝ)
  calc
    _ = (∑ d ∈ D, ((-1 : ℝ)^d.card*(∏ p ∈ d, a p)*(∏ p ∈ d ∪ e, g p))*
        (∑ m ∈ D, if d ⊆ m then ∏ p ∈ m, goldbachH N p else 0))/selbergJ D (goldbachH N) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d hd
      rw [signedWeight_mass_formula D (goldbachH N) (goldbachV N) a d
        (fun p hp => (goldbach_reciprocal_local N (hP p (hDP d hd hp))).2.2)]
      change _ * (∏ p ∈ d ∪ e, g p) = _
      ring
    _ = (∑ m ∈ D, (∏ p ∈ m, goldbachH N p)*
        (∑ d ∈ m.powerset, (-1 : ℝ)^d.card*(∏ p ∈ d, a p)*(∏ p ∈ d ∪ e, g p))) /
        selbergJ D (goldbachH N) := by rw [cofactor_kernel_exchange D hD]
    _ = ((∏ p ∈ e, g p)*(∑ m ∈ D, if m ⊆ e then (-1 : ℝ)^m.card else 0)) /
        selbergJ D (goldbachH N) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [selbergKernel_signed_sum m e a g
        (fun p hp => (goldbach_reciprocal_local N (hP p (hDP m hm hp))).1),
        mul_left_comm, selbergKernel_mass_cancel m e a (goldbachH N)
        (fun p hp => (goldbach_reciprocal_local N (hP p (hDP m hm hp))).2.1)]
    _ = _ := by
      rw [selbergDownward_sign_sum D hD he]
      by_cases he0 : e=∅ <;> simp [he0]

theorem signedWeight_empty (D : Finset (Finset ℕ)) (h v : ℕ → ℝ)
    (hJ : selbergJ D h ≠ 0) : selbergSignedWeight D h v ∅ = 1 := by
  simp only [selbergSignedWeight, selbergAbsWeight, Finset.card_empty, pow_zero,
    Finset.prod_empty, one_mul, Finset.empty_subset, if_true, Finset.sdiff_empty]
  exact div_self hJ

end SelbergKernel
namespace ArithmeticSupports

theorem real_goldbach_quadratic_main (N : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W) :
    (∑ d ∈ realSieveSupport P W, ∑ e ∈ realSieveSupport P W,
      selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N) d *
      selbergSignedWeight (realSieveSupport P W) (goldbachH N) (goldbachV N) e *
      (∏ p ∈ d ∪ e, (nu N p : ℝ)/p)) = 1/divisorSum P (goldbachH N) W := by
  let D := realSieveSupport P W
  have hD : DownwardClosed D := realSieveSupport_downward
    (fun p hp => (hP p hp).1.one_lt.le) W
  have hJ := real_goldbachJ_pos N P hW
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ D, selbergSignedWeight D (goldbachH N) (goldbachV N) e *
        (∑ d ∈ D, selbergSignedWeight D (goldbachH N) (goldbachV N) d *
          (∏ p ∈ d ∪ e, (nu N p : ℝ)/p)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ = ∑ e ∈ D, if e=∅ then 1/selbergJ D (goldbachH N) else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [SelbergKernel.goldbach_signedWeight_dual N P (fun p hp => (hP p hp).2) D hD
        (fun d hd => (mem_realSieveSupport.mp hd).1) he]
      by_cases he0 : e=∅
      · simp [he0, SelbergKernel.signedWeight_empty D _ _ hJ.ne']
      · simp [he0]
    _ = 1/selbergJ D (goldbachH N) := by simp [D, empty_mem_realSieveSupport P hW]
    _ = _ := by rw [real_selbergJ_eq_divisorSum (fun p hp => (hP p hp).1)]

end ArithmeticSupports
end Goldbach
