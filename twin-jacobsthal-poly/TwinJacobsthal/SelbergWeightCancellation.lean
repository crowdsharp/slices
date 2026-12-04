import TwinJacobsthal.WeightedSieveBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace TwinJacobsthal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

/-- A finite set of squarefree divisors, represented by their prime subsets. -/
def SelbergDownward (D : Finset (Finset ι)) : Prop :=
  ∀ m ∈ D, ∀ d ⊆ m, d ∈ D

def selbergMass (D : Finset (Finset ι)) (w : Finset ι → ℚ) : ℚ := ∑ m ∈ D, w m

def selbergMajorant (D : Finset (Finset ι)) (w : Finset ι → ℚ) (a : ι → ℚ) : ℚ :=
  ∑ m ∈ D, w m * ∏ p ∈ m, (1+a p)

def selbergCofactorSum (D : Finset (Finset ι)) (w : Finset ι → ℚ) (d : Finset ι) : ℚ :=
  ∑ m ∈ D, if d ⊆ m then w m else 0

/-- Selberg's explicit cofactor formula, extended by zero outside the divisor cutoff. -/
def selbergCofactorWeight (D : Finset (Finset ι)) (w : Finset ι → ℚ)
    (a : ι → ℚ) (d : Finset ι) : ℚ :=
  if d ∈ D then (-1)^d.card * (∏ p ∈ d, a p/2) * selbergCofactorSum D w d / selbergMass D w
  else 0

theorem selbergCofactorSum_nonneg (D : Finset (Finset ι)) (w : Finset ι → ℚ)
    (hw : ∀ m ∈ D, 0≤w m) (d : Finset ι) : 0≤selbergCofactorSum D w d := by
  apply Finset.sum_nonneg
  intro m hm
  split_ifs <;> first | exact hw m hm | exact le_rfl

theorem selbergCofactorWeight_of_not_mem (D : Finset (Finset ι))
    (w : Finset ι → ℚ) (a : ι → ℚ) {d : Finset ι} (hd : d ∉ D) :
    selbergCofactorWeight D w a d=0 := by simp [selbergCofactorWeight, hd]

theorem selbergCofactorWeight_empty (D : Finset (Finset ι))
    (w : Finset ι → ℚ) (a : ι → ℚ) (he : ∅ ∈ D) (hm : selbergMass D w≠0) :
    selbergCofactorWeight D w a ∅=1 := by
  simp [selbergCofactorWeight, he, selbergCofactorSum, selbergMass] at hm ⊢
  exact div_self hm

/-- The powers of two cancel exactly, before any summation or estimate. -/
theorem selbergCofactorWeight_weighted_abs (D : Finset (Finset ι))
    (w : Finset ι → ℚ) (a : ι → ℚ) (hw : ∀ m ∈ D, 0≤w m)
    (ha : ∀ p, 0≤a p) (hm : 0<selbergMass D w) {d : Finset ι} (hd : d ∈ D) :
    |selbergCofactorWeight D w a d| *(2:ℚ)^d.card =
      (∏ p ∈ d, a p)*selbergCofactorSum D w d/selbergMass D w := by
  have ht := selbergCofactorSum_nonneg D w hw d
  have hp : 0≤∏ p ∈ d, a p/2 := Finset.prod_nonneg (fun p _ => div_nonneg (ha p) (by norm_num))
  rw [selbergCofactorWeight, if_pos hd, abs_div, abs_mul, abs_mul,
    abs_of_pos hm, abs_of_nonneg ht, abs_of_nonneg hp, abs_pow]
  norm_num only [abs_neg, abs_one, one_pow, one_mul]
  rw [Finset.prod_div_distrib, Finset.prod_const]
  field_simp
  ring

theorem selbergDownward_filter (D : Finset (Finset ι)) (hD : SelbergDownward D)
    {m : Finset ι} (hm : m ∈ D) : D.filter (fun d => d ⊆ m)=m.powerset := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h => ⟨hD m hm d h, h⟩⟩

/-- Exchanging divisor and cofactor sums gives the product of (1+a_p). -/
theorem selbergCofactorSum_exchange (D : Finset (Finset ι)) (hD : SelbergDownward D)
    (w : Finset ι → ℚ) (a : ι → ℚ) :
    (∑ d ∈ D, (∏ p ∈ d, a p)*selbergCofactorSum D w d)=selbergMajorant D w a := by
  simp only [selbergCofactorSum, Finset.mul_sum, selbergMajorant]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  calc
    (∑ d ∈ D, (∏ p ∈ d, a p)*(if d ⊆ m then w m else 0)) =
        (∑ d ∈ D.filter (fun d => d ⊆ m), ∏ p ∈ d, a p)*w m := by
      rw [Finset.sum_mul, Finset.sum_filter]
      simp only [mul_ite, mul_zero]
    _ = w m*∏ p ∈ m, (1+a p) := by
      rw [selbergDownward_filter D hD hm, ← Finset.prod_one_add]
      ring

theorem selbergCofactorWeight_norm (D : Finset (Finset ι)) (hD : SelbergDownward D)
    (w : Finset ι → ℚ) (a : ι → ℚ) (hw : ∀ m ∈ D, 0≤w m)
    (ha : ∀ p, 0≤a p) (hm : 0<selbergMass D w) :
    (∑ d ∈ D, |selbergCofactorWeight D w a d| *(2:ℚ)^d.card)=
      selbergMajorant D w a/selbergMass D w := by
  simp_rw [Finset.sum_congr rfl (fun d hd => selbergCofactorWeight_weighted_abs D w a hw ha hm hd)]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, selbergCofactorSum_exchange D hD]

theorem two_pow_union_card_le (d e : Finset ι) :
    (2:ℚ)^(d ∪ e).card≤(2:ℚ)^d.card*(2:ℚ)^e.card := by
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (Finset.card_union_le d e)

theorem selbergDoubleRemainder_le_norm_square (D : Finset (Finset ι)) (rho : Finset ι → ℚ) :
    (∑ d ∈ D, ∑ e ∈ D, |rho d*rho e| *(2:ℚ)^(d ∪ e).card)≤
      (∑ d ∈ D, |rho d| *(2:ℚ)^d.card)^2 := by
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (|rho d| *(2:ℚ)^d.card)*(|rho e| *(2:ℚ)^e.card) := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro e _
      calc
        _ ≤ |rho d*rho e| *((2:ℚ)^d.card*(2:ℚ)^e.card) :=
          mul_le_mul_of_nonneg_left (two_pow_union_card_le d e) (abs_nonneg _)
        _ = _ := by rw [abs_mul]; ring
    _ = _ := by rw [← Finset.sum_mul_sum, pow_two]

theorem selbergCofactorWeight_decay (D : Finset (Finset ι)) (hD : SelbergDownward D)
    (w : Finset ι → ℚ) (a : ι → ℚ) (hw : ∀ m ∈ D, 0≤w m)
    (ha : ∀ p, 0≤a p) (hm : 0<selbergMass D w) :
    (∑ d ∈ D, ∑ e ∈ D,
      |selbergCofactorWeight D w a d*selbergCofactorWeight D w a e| *(2:ℚ)^(d ∪ e).card)≤
      (selbergMajorant D w a/selbergMass D w)^2 := by
  have h := selbergDoubleRemainder_le_norm_square D (selbergCofactorWeight D w a)
  rw [selbergCofactorWeight_norm D hD w a hw ha hm] at h
  exact h

end TwinJacobsthal
