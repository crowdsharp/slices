import ErdosGinzburgZivDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter

private theorem packBlocks {α : Type} [DecidableEq α] (a t : ℕ) (good : Finset α → Prop)
    (select : ∀ W : Finset α, t ≤ W.card → ∃ S ⊆ W, S.card = a ∧ good S) :
    ∀ k (W : Finset α), a*k+t ≤ W.card →
      ∃ B : Fin (k+1) → Finset α,
        (∀ i, B i ⊆ W ∧ (B i).card = a ∧ good (B i)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) := by
  intro k
  induction k with
  | zero =>
    intro W hW
    obtain ⟨S,hS,hcard,hgood⟩ := select W (by simpa using hW)
    exact ⟨fun _ => S, fun _ => ⟨hS,hcard,hgood⟩,
      fun i j h => (h (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim⟩
  | succ k ih =>
    intro W hW
    obtain ⟨S,hS,hcard,hgood⟩ := select W (by omega)
    have hremaining : a*k+t ≤ (W \ S).card := by
      rw [Finset.card_sdiff_of_subset hS, hcard]
      rw [Nat.mul_succ] at hW
      omega
    obtain ⟨B,hB,hdisj⟩ := ih (W \ S) hremaining
    have firstDisjoint (i : Fin (k+1)) : Disjoint S (B i) := by
      rw [Finset.disjoint_left]
      intro x hxs hxb
      exact (Finset.mem_sdiff.mp ((hB i).1 hxb)).2 hxs
    refine ⟨Fin.cons S B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using (show S ⊆ W ∧ S.card = a ∧ good S from ⟨hS,hcard,hgood⟩)
      · have hj := hB j
        simp only [Fin.cons_succ]
        exact ⟨hj.1.trans Finset.sdiff_subset,hj.2⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases ?_ (fun j _ => ?_) j
        · exact fun h => (h rfl).elim
        · simpa using firstDisjoint j
      · intro j
        refine Fin.cases ?_ (fun j h => ?_) j
        · intro _
          simpa using (firstDisjoint i).symm
        · simpa using hdisj i j (fun e => h (congrArg Fin.succ e))
theorem multiplicative_modulus_egz_lift_ok : ErdosGinzburgZivDag.Specs.MultiplicativeModulusLiftAdapterSpec := by
  intro d a b _haDim ha hb hA hB f
  classical
  let α := Fin (4^d*(a*b-1)+1)
  let t := 4^d*(a-1)+1
  let k := 4^d*(b-1)
  let good (S : Finset α) := ∀ j : Fin d, (S.sum fun i => f i j) % a = 0
  have select (W : Finset α) (hW : t ≤ W.card) :
      ∃ S ⊆ W, S.card = a ∧ good S := by
    obtain ⟨T,hTW,hT⟩ := Finset.exists_subset_card_eq hW
    let e := (T.equivFinOfCardEq hT).symm
    let e' : Fin t ↪ α := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨S,hS,hzero⟩ := hA fun i => f (e' i)
    refine ⟨S.map e', ?_, by simpa, ?_⟩
    · intro i hi
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
      exact hTW (e u).property
    · intro j
      rw [Finset.sum_map]
      exact hzero j
  have hm : a*(b-1)+(a-1) = a*b-1 := by
    have eh : a*(b-1)+a = a*b := by
      calc
        _ = a*((b-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    omega
  have hcap : a*k+t ≤ (Finset.univ : Finset α).card := by
    apply le_of_eq
    change a*(4^d*(b-1))+(4^d*(a-1)+1) = (Finset.univ : Finset α).card
    rw [Finset.card_univ]
    simp only [α,Fintype.card_fin]
    rw [← hm]
    ring
  obtain ⟨B,hGood,hSeparate⟩ := packBlocks a t good select k Finset.univ hcap
  let divided (i : Fin (k+1)) (j : Fin d) := ((B i).sum fun x => f x j) / a
  obtain ⟨S,hS,hDiv⟩ := hB divided
  have hdisj : (S : Set (Fin (k+1))).PairwiseDisjoint B :=
    fun i _ j _ h => hSeparate i j h
  refine ⟨S.biUnion B, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    simp only [show ∀ i, (B i).card = a from fun i => (hGood i).2.1]
    simp [hS, Nat.mul_comm]
  · intro j
    have haD (i : Fin (k+1)) : (B i).sum (fun x => f x j) = a * divided i j := by
      have hz : a ∣ (B i).sum (fun x => f x j) :=
        Nat.dvd_of_mod_eq_zero ((hGood i).2.2 j)
      simpa [divided, Nat.mul_comm] using (Nat.div_mul_cancel hz).symm
    have hbD : b ∣ S.sum (fun i => divided i j) := Nat.dvd_of_mod_eq_zero (hDiv j)
    rw [Finset.sum_biUnion hdisj]
    simp_rw [haD]
    rw [← Finset.mul_sum]
    exact Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left a hbD)

end ErdosGinzburgZivDag.MultiplicativeModulusLiftAdapter
