import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Singmaster's binomial-multiplicity identity: whenever positive integers `u, v` satisfy
    `Nat.choose (u - 1) v = Nat.choose u (v - 1)` with `2 ≤ v` and `v + 2 ≤ u`, the common value `t > 1`
    appears at least `6` distinct times in Pascal's triangle (`k ∈ {1, v-1, v, u-v, u+1-v, t-1}`),
    with `3003` attaining multiplicity `8`. -/
def bridge_singmaster_family_spec : Prop :=
  (∀ (u v : ℕ), 2 ≤ v → 2 * v + 1 ≤ u →
    Nat.choose (u - 1) v = Nat.choose u (v - 1) →
    let t := Nat.choose u (v - 1)
    6 ≤ (({(t, 1), (t, t - 1), (u - 1, v), (u - 1, u - 1 - v), (u, v - 1), (u, u - v + 1)} :
      Finset (ℕ × ℕ)).filter (fun p => Nat.choose p.1 p.2 = t)).card) ∧
  Nat.choose 78 2 = 3003 ∧ Nat.choose 15 5 = 3003 ∧ Nat.choose 14 6 = 3003

theorem target_lemma : bridge_singmaster_family_spec := by
  refine ⟨?_,by decide +kernel⟩
  intro u v hv hu he
  let t := Nat.choose u (v-1)
  change 6 ≤ (Finset.filter _ _).card
  have big : u<t := by
    have mono : ∀ k, 2≤k → k≤(u-1)/2 → Nat.choose (u-1) 2 ≤ Nat.choose (u-1) k := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro hlow hhigh
        rcases Nat.eq_or_lt_of_le hlow with eq|hlt
        · rw [←eq]
        · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    have hlo := mono v hv (by omega)
    rw [he,Nat.choose_two_right] at hlo
    change u < Nat.choose u (v-1)
    apply lt_of_lt_of_le _ hlo
    have h₅ : 5≤u := by omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h₅
    rw [hj]
    have h1 : 5+j-1=4+j := by omega
    have h2 : 4+j-1=3+j := by omega
    rw [h1,h2]
    have hmul : 2*((5+j)+1) ≤ (4+j)*(3+j) := by nlinarith
    omega
  have center : u-1-v ≠ v := by
    intro hbad
    have hc : u=2*v+1 := by omega
    subst u
    simp only [Nat.add_sub_cancel] at he
    let A := Nat.choose (2*v) v
    let B := Nat.choose (2*v) (v-1)
    have e1 : A*v=B*(v+1) := by
      have q:=Nat.choose_succ_right_eq (2*v) (v-1)
      rwa [show v-1+1=v by omega, show 2*v-(v-1)=v+1 by omega] at q
    have e2 : B*(2*v+1)=A*(v+2) := by
      have q:=Nat.choose_mul_succ_eq (2*v) (v-1)
      rwa [←he,show 2*v+1-(v-1)=v+2 by omega] at q
    have hp : 0<A := Nat.choose_pos (by omega)
    have key : A*(v*(2*v+1))=A*((v+2)*(v+1)) := by
      calc
        _ = A*v*(2*v+1) := by ring
        _ = B*(2*v+1)*(v+1) := by rw [e1]; ring
        _ = _ := by rw [e2]; ring
    have eq := Nat.eq_of_mul_eq_mul_left hp key
    by_cases h : v=2
    · simp [h] at eq
    · have h3 : 3 ≤ v := by omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h3
      rw [hj] at eq
      nlinarith
  have ht1 : 1<t := by omega
  have tr : Nat.choose t (t-1)=t := by rw [Nat.choose_symm (by omega),Nat.choose_one_right]
  have ur : Nat.choose (u-1) (u-1-v)=t := by rw [Nat.choose_symm (by omega),he]
  have vr : Nat.choose u (u-v+1)=t := by
    rw [show u-v+1=u-(v-1) by omega,Nat.choose_symm (by omega)]
  change 6 ≤ (({(t,1),(t,t-1),(u-1,v),(u-1,u-1-v),(u,v-1),(u,u-v+1)} : Finset (ℕ×ℕ)).filter _).card
  rw [Finset.filter_eq_self.mpr (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Nat.choose_one_right _
    · exact tr
    · exact he
    · exact ur
    · rfl
    · exact vr)]
  simp (disch := (simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] <;> omega)) only [Finset.card_insert_of_notMem,Finset.card_singleton] <;> decide


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
