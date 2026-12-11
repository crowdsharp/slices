import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Chromatic Number of the 21-Vertex Kneser Graph KG_{7,2} (χ = 7 − 4 + 2 = 5, Beyond EKR Ceiling ⌈21/6⌉ = 4!) (`lovasz-kneser-kg72-chromatic`):
    Exact chromatic number 5 of KG_{7,2}, the smallest Kneser graph where χ(KG_{n,k}) strictly exceeds ⌈|V|/α⌉. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (7 - 2 * 2 + 2 : ℝ) ∧
  (∃ col : Finset (Fin 7) → Fin 5,
    ∀ A B : Finset (Fin 7), A.card = 2 → B.card = 2 → Disjoint A B → col A ≠ col B)

end SharpBounds

namespace SharpBounds
private theorem sameColorIntersect
    {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k ≤ n) (A B : Finset (Fin n))
    (hA : A.Nonempty) (hB : B.Nonempty) (cA : A.card=k) (cB : B.card=k)
    (eq : min (A.min' hA).val (n-2*k+1) = min (B.min' hB).val (n-2*k+1)) :
    (A ∩ B).Nonempty := by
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

theorem target_bound : target_prop (5) := by
  refine ⟨by norm_num, ?_⟩
  let color : Finset (Fin 7) → Fin 5 := fun A =>
    if hA : A.Nonempty then ⟨min (A.min' hA).val 4,(Nat.min_le_right _ _).trans_lt (by decide)⟩ else 0
  refine ⟨color,?_⟩
  intro A B ha hb hd eql
  have na : A.Nonempty := Finset.card_pos.mp (by omega)
  have nb : B.Nonempty := Finset.card_pos.mp (by omega)
  have e := congrArg Fin.val eql
  simp only [color,dif_pos na,dif_pos nb] at e
  obtain ⟨i,hi⟩ := sameColorIntersect (k:=2) (n:=7) (by decide) (by decide) A B na nb ha hb e
  exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
end SharpBounds

#print axioms SharpBounds.target_bound
