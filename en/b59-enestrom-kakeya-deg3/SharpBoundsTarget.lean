import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Eneström–Kakeya Theorem (degree 3):
    if `0 < a0 ≤ a1 ≤ a2 ≤ a3` and `a3 z³ + a2 z² + a1 z + a0 = 0`, then `‖z‖ ≤ C` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a0 a1 a2 a3 : ℝ) (z : ℂ),
    0 < a0 → a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 →
    (a3 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a1 : ℂ) * z + (a0 : ℂ) = 0 →
    ‖z‖ ≤ C

end SharpBounds

namespace SharpBounds

private theorem telescope {n : ℕ} (a : Fin (n+1) → ℂ) (z : ℂ) :
    (1-z)*(∑ i, a i*z^i.val) =
      a 0+(∑ i : Fin n, (a i.succ-a i.castSucc)*z^(i.val+1)) -
        a (Fin.last n)*z^(n+1) := by
  have hfirst : (∑ i, a i*z^i.val) =
      a 0+(∑ i : Fin n, a i.succ*z^(i.val+1)) := by
    rw [Fin.sum_univ_succ]
    simp
  have hshift : z*(∑ i, a i*z^i.val) =
      (∑ i : Fin n, a i.castSucc*z^(i.val+1)) + a (Fin.last n)*z^(n+1) := by
    rw [Fin.sum_univ_castSucc,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_castSucc,pow_succ]
      ring
    · simp only [Fin.val_last,pow_succ]
      ring
  have hdiff : (∑ i : Fin n, a i.succ*z^(i.val+1)) -
      (∑ i : Fin n, a i.castSucc*z^(i.val+1)) =
      ∑ i : Fin n, (a i.succ-a i.castSucc)*z^(i.val+1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [sub_mul,one_mul,hshift,← hdiff]
  conv_lhs => rw [hfirst]
  ring

private theorem enestrom {n : ℕ} (a : Fin (n+1) → ℝ) (z : ℂ)
    (ha : 0 < a 0) (hm : Monotone a)
    (hz : ∑ i, (a i:ℂ)*z^i.val = 0) : ‖z‖ ≤ 1 := by
  by_contra! hr
  let r := ‖z‖
  let δ (i : Fin n) := a i.succ-a i.castSucc
  have hδ (i) : 0 ≤ δ i := sub_nonneg.mpr (hm (Fin.le_iff_val_le_val.mpr (Nat.le_succ _)))
  have hlast : 0 < a (Fin.last n) := ha.trans_le (hm (Fin.zero_le _))
  have htel : a 0 + (∑ i : Fin n, δ i) = a (Fin.last n) := by
    have hfirst := Fin.sum_univ_succ a
    have hsecond := Fin.sum_univ_castSucc a
    dsimp [δ]
    rw [Finset.sum_sub_distrib]
    linarith only [hfirst,hsecond]
  have he := telescope (fun i => (a i:ℂ)) z
  rw [hz, mul_zero] at he
  have hcomplex : (a (Fin.last n):ℂ)*z^(n+1) =
      (a 0:ℂ)+(∑ i : Fin n, (δ i:ℂ)*z^(i.val+1)) := by
    have hcast (i : Fin n) : (δ i:ℂ) = (a i.succ:ℂ)-(a i.castSucc:ℂ) := Complex.ofReal_sub ..
    simp_rw [hcast]
    exact (sub_eq_zero.mp he.symm).symm
  have hn := congrArg norm hcomplex
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hlast.le,norm_pow] at hn
  have ht : ‖(a 0:ℂ)+(∑ i : Fin n, (δ i:ℂ)*z^(i.val+1))‖ ≤
      a 0+(∑ i : Fin n, δ i*r^(i.val+1)) := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg ha.le]
    apply add_le_add le_rfl
    refine (norm_sum_le Finset.univ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, Complex.norm_real,Real.norm_of_nonneg (hδ i),norm_pow]
  have hs : a 0+(∑ i : Fin n, δ i*r^(i.val+1)) ≤
      (a 0+(∑ i : Fin n, δ i))*r^n := by
    rw [add_mul,Finset.sum_mul]
    refine add_le_add ?_ (Finset.sum_le_sum (fun i _ => ?_))
    · simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hr.le : 1 ≤ r^n) ha.le
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le i.isLt) (hδ i)
  have hle := hn.le.trans (ht.trans hs)
  rw [htel,pow_succ] at hle
  have hlt : a (Fin.last n)*r^n < a (Fin.last n)*r^n*r := by
    have hpos : 0 < a (Fin.last n)*r^n := mul_pos hlast (pow_pos (by linarith) _)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hr hpos
  exact hlt.not_ge (by simpa only [mul_assoc] using hle)

theorem target_bound : target_pred (1) := by
  intro a0 a1 a2 a3 z ha h01 h12 h23 hz
  let a : Fin 4 → ℝ := ![a0,a1,a2,a3]
  have hm : Monotone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [a] at hij <;> norm_num [a] <;> linarith
  have h : (∑ i : Fin 4, (a i:ℂ)*z^i.val)=0 := by
    rw [Fin.sum_univ_four]
    change (a0:ℂ)*z^0+(a1:ℂ)*z^1+(a2:ℂ)*z^2+(a3:ℂ)*z^3=0
    simpa [add_comm,add_left_comm,add_assoc] using hz
  exact enestrom a z ha hm h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
