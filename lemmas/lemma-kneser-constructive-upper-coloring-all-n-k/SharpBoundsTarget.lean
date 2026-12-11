import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kneser Constructive (n − 2k + 2)-Coloring Lemma (c(A) = min(min A, n − 2k + 1) Proper on Disjoint k-Sets) (`lemma-kneser-constructive-upper-coloring-all-n-k`): Proves Kneser's universal upper bound χ(KG_{n,k}) ≤ n − 2k + 2 for all n ≥ 2k ≥ 2: coloring each k-subset of Fin n by min(min A, n − 2k + 1) ∈ {0, …, n − 2k + 1} forces any monochromatic pair to intersect either at their shared minimum or by pigeonhole inside the top 2k − 1 elements. -/
def lemma_kneser_constructive_upper_coloring_all_n_k_spec : Prop :=
  ∀ {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty),
    A.card = k → B.card = k →
    min ((A.min' hA).val) (n - 2 * k + 1) = min ((B.min' hB).val) (n - 2 * k + 1) →
    (A ∩ B).Nonempty

theorem target_lemma : lemma_kneser_constructive_upper_coloring_all_n_k_spec := by
  intro n k hk hn A B hA hB cA cB eq
  let l := n-2*k+1
  change min (A.min' hA).val l = min (B.min' hB).val l at eq
  by_cases hsmall : (A.min' hA).val < l
  · rw [min_eq_left hsmall.le] at eq
    have hBsmall : (B.min' hB).val < l := by
      by_contra h
      rw [min_eq_right (by omega)] at eq
      omega
    rw [min_eq_left hBsmall.le] at eq
    have hh : A.min' hA = B.min' hB := Fin.ext eq
    exact ⟨A.min' hA, Finset.mem_inter.mpr ⟨A.min'_mem hA, hh.symm ▸ B.min'_mem hB⟩⟩
  · have hlarge : l ≤ (A.min' hA).val := by omega
    rw [min_eq_right hlarge] at eq
    have hBlarge : l ≤ (B.min' hB).val := by
      have t := Nat.min_le_left (B.min' hB).val l
      omega
    by_contra hI
    have hd : Disjoint A B := Finset.disjoint_left.mpr
      (fun i hi hj => hI ⟨i,Finset.mem_inter.mpr ⟨hi,hj⟩⟩)
    have hc : (A ∪ B).card ≤ (Finset.Ico l n).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ (fun a _ b _ e => Fin.ext e)
      intro i hi
      have hm := Finset.mem_union.mp hi
      apply Finset.mem_Ico.mpr
      refine ⟨?_,i.isLt⟩
      rcases hm with hi|hi
      · exact hlarge.trans (A.min'_le i hi)
      · exact hBlarge.trans (B.min'_le i hi)
    rw [Finset.card_union_of_disjoint hd,cA,cB,Nat.card_Ico] at hc
    dsimp [l] at hc
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
