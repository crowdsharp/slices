import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sorted Weights Capped-Budget Tail Lower Bound (∑ w_i (1 − p_i) ≥ ∑_{i≥k} w_i) (`lemma-eckart-young-capped-weight-tail`): Allocating a total leverage budget ∑ p_i ≤ k with 0 ≤ p_i ≤ 1 against non-increasing non-negative weights w_i = σ_i² minimizes ∑ w_i (1 − p_i) at p_0 = ··· = p_{k-1} = 1. -/
def lemma_eckart_young_capped_weight_tail_spec : Prop :=
  ∀ (n k : ℕ) (w p : Fin n → ℝ),
    k ≤ n →
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ p i ∧ p i ≤ 1) →
    (∀ i j : Fin n, i ≤ j → w j ≤ w i) →
    (∑ i : Fin n, p i) ≤ (k : ℝ) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), w i) ≤
      ∑ i : Fin n, w i * (1 - p i)


theorem target_lemma : lemma_eckart_young_capped_weight_tail_spec := by
  intro n k w p hk hp hw hm
  classical
  by_cases hkn : k=n
  · subst k
    have hh : (Finset.univ.filter (fun i : Fin n => n≤i.val))=∅ := by ext i; simp [Nat.not_le_of_lt i.isLt]
    rw [hh,Finset.sum_empty]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2.2))
  let c := w ⟨k,by omega⟩
  have pc : 0≤c := (hp _).1
  let head (i : Fin n) : ℝ := if i.val<k then 1 else 0
  have hs : (∑ i,head i)=(k:ℝ) := by simp only [head,Finset.sum_boole,Fin.card_filter_val_lt,min_eq_right hk]
  have pt (i : Fin n) : (if k≤i.val then w i else 0) ≤ w i*(1-p i)+c*(p i-head i) := by
    by_cases hki : k≤i.val
    · have h1 : w i ≤ c := hw ⟨k,by omega⟩ i hki
      simp only [if_pos hki,head,if_neg (Nat.not_lt.mpr hki),sub_zero]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (hp i).2.1]
    · have h1 : c ≤ w i := hw i ⟨k,by omega⟩ (Nat.le_of_lt (Nat.lt_of_not_ge hki))
      simp only [if_neg hki,head,if_pos (Nat.lt_of_not_ge hki)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (hp i).2.2)]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pt i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,hs] at total
  rw [Finset.sum_filter]
  exact total.trans (by linarith [mul_nonpos_of_nonneg_of_nonpos pc (sub_nonpos.mpr hm)])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
