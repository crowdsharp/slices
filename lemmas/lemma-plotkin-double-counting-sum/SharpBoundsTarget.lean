import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Plotkin Ordered-Pair Hamming Distance Double-Counting Bound (∑_{i,j} d_H(c_i, c_j) ≤ n M² / 2) (`lemma-plotkin-double-counting-sum`): Swaps summation to coordinates k ∈ Fin n and applies 4 a_k (M − a_k) ≤ M² to upper-bound the total pairwise Hamming distance sum. -/
def lemma_plotkin_double_counting_sum_spec : Prop :=
  ∀ (n M : ℕ) (code : Fin M → Fin n → Bool),
    2 * (∑ i : Fin M, ∑ j : Fin M,
      ((Finset.univ.filter (fun k : Fin n => code i k ≠ code j k)).card)) ≤ n * (M ^ 2)

theorem target_lemma : lemma_plotkin_double_counting_sum_spec := by
  intro n M code
  classical
  let diff (i j : Fin M) (k : Fin n) : ℕ := if code i k ≠ code j k then 1 else 0
  have dcard (i j : Fin M) : (Finset.univ.filter (fun k => code i k ≠ code j k)).card = ∑ k,diff i j k := by
    exact (Finset.sum_boole (R:=ℕ) (fun k : Fin n => code i k ≠ code j k) Finset.univ).symm
  have col (k : Fin n) : 2*(∑ i,∑ j,diff i j k) ≤ M^2 := by
    let t := (Finset.univ.filter (fun i : Fin M => code i k=true)).card
    let f := (Finset.univ.filter (fun i : Fin M => code i k=false)).card
    have ht : t+f=M := by
      have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun i : Fin M => code i k=true)
      simpa [t,f] using he
    have rows (i : Fin M) : ∑ j,diff i j k = if code i k then f else t := by
      cases hi : code i k <;> simp only [diff,hi,Finset.sum_boole,Bool.false_eq_true,ite_false,ite_true] <;>
        apply congrArg Finset.card <;> ext j <;> cases hj : code j k <;> simp [hj]
    have total : (∑ i,∑ j,diff i j k) = t*f + f*t := by
      simp_rw [rows]
      rw [Finset.sum_ite]
      simp [t,f]
    rw [total,← ht]
    have hsq := sq_nonneg ((t:ℤ)-f)
    zify
    nlinarith
  simp_rw [dcard]
  have hs : (∑ i,∑ j,∑ k,diff i j k) = ∑ k,∑ i,∑ j,diff i j k := by
    calc
      _ = ∑ i,∑ k,∑ j,diff i j k := Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hs,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => col k)).trans_eq (by simp)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
