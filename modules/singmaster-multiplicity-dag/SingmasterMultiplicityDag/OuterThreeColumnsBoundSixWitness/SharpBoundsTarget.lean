import SingmasterMultiplicityDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace SingmasterMultiplicityDag.OuterThreeColumnsBoundSixWitness


private lemma column_strict (k n₁ n₂ : ℕ) (hk : 1 ≤ k) (hk₁ : k≤n₁) (hlt : n₁<n₂) :
    Nat.choose n₁ k < Nat.choose n₂ k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h1 : Nat.choose n₁ j.succ < Nat.choose n₁.succ j.succ := by
    rw [Nat.choose_succ_succ]
    have hp := Nat.choose_pos (by omega : j ≤ n₁)
    omega
  exact h1.trans_le (Nat.choose_le_choose _ (by omega))

theorem outer_three_columns_six_ok : SingmasterMultiplicityDag.Specs.OuterThreeColumnsBoundSixWitnessSpec := by

  intro t _ht
  let row (n : ℕ) := (Finset.Icc 1 (n-1)).filter (fun k =>
    (k ≤ 3 ∨ n ≤ k+3) ∧ Nat.choose n k=t)
  let cells : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 2 t).sigma row
  let col (e : Σ _ : ℕ, ℕ) := if e.2 ≤ 3 then e.2 else e.1-e.2
  let side (e : Σ _ : ℕ, ℕ) : Bool := if e.2 ≤ 3 then false else true
  let encode (e : Σ _ : ℕ, ℕ) : Bool × ℕ := (side e,col e)
  let slots := (Finset.univ : Finset Bool) ×ˢ Finset.Icc 1 3
  have columnBounds (e : Σ _ : ℕ, ℕ) (he : e ∈ cells) :
      1 ≤ col e ∧ col e ≤ 3 ∧ col e ≤ e.1 ∧ Nat.choose e.1 (col e)=t := by
    change e ∈ (Finset.Icc 2 t).sigma row at he
    have hR := (Finset.mem_sigma.mp he).2
    obtain ⟨hk,ho,hval⟩ := Finset.mem_filter.mp hR
    obtain ⟨hk1,hkN⟩ := Finset.mem_Icc.mp hk
    by_cases hl : e.2≤3
    · simp only [col,ite_eq_left hl]
      exact ⟨hk1,hl,by omega,hval⟩
    · simp only [col,ite_eq_right hl]
      exact ⟨by omega,by omega,by omega,(Nat.choose_symm (by omega)).trans hval⟩
  have maps : Set.MapsTo encode cells slots := by
    intro e he
    obtain ⟨h₁,h₃,_,_⟩ := columnBounds e he
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨h₁,h₃⟩⟩
  have injectiveOn : Set.InjOn encode cells := by
    intro e he u hu eq
    have hc : col e = col u := congrArg Prod.snd eq
    obtain ⟨hel,_,heBound,heVal⟩ := columnBounds e he
    obtain ⟨_,_,huBound,huVal⟩ := columnBounds u hu
    rw [← hc] at huBound huVal
    have hn : e.1 = u.1 := by
      rcases lt_trichotomy e.1 u.1 with h | h | h
      · exact ((column_strict _ _ _ hel heBound h).ne (heVal.trans huVal.symm)).elim
      · exact h
      · exact ((column_strict _ _ _ hel huBound h).ne (huVal.trans heVal.symm)).elim
    have hs : side e = side u := congrArg Prod.fst eq
    obtain ⟨n,k⟩ := e
    obtain ⟨n',j⟩ := u
    change n=n' at hn
    subst n'
    have hkL := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp he).2).1).2
    have hjL := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hu).2).1).2
    change k ≤ n-1 at hkL
    change j ≤ n-1 at hjL
    change (if k≤3 then false else true) = (if j≤3 then false else true) at hs
    change (if k≤3 then k else n-k) = (if j≤3 then j else n-j) at hc
    have hkj : k=j := by
      by_cases hk : k≤3 <;> by_cases hj : j≤3 <;> simp [hk,hj] at hs hc <;> omega
    subst j
    rfl
  change (∑ n ∈ Finset.Icc 2 t, (row n).card) ≤ 6
  rw [← Finset.card_sigma]
  change cells.card ≤ 6
  exact (Finset.card_le_card_of_injOn encode maps injectiveOn).trans_eq (by simp [slots])


end SingmasterMultiplicityDag.OuterThreeColumnsBoundSixWitness
