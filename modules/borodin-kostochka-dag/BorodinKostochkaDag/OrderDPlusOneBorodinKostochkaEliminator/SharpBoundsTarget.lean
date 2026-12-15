import BorodinKostochkaDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.SplitIfs

namespace BorodinKostochkaDag.OrderDPlusOneBorodinKostochkaEliminator

open Specs

private theorem color_by_two_merges {n D : ℕ} (G : SimpleGraph (Fin n))
    (hn : n = D + 1) (hD : 9 ≤ D)
    (p q a b : Fin n) (hpq : p ≠ q)
    (hap : a ≠ p) (haq : a ≠ q) (hbp : b ≠ p) (hbq : b ≠ q)
    (hpa : ¬ G.Adj p a) (hqb : ¬ G.Adj q b)
    (hshared : a = b → ¬ G.Adj p q) :
    ∃ col : Fin n → Fin (D - 1), ∀ x y, G.Adj x y → col x ≠ col y := by
  classical
  let T := ((Finset.univ : Finset (Fin n)).erase p).erase q
  have hq : q ∈ (Finset.univ : Finset (Fin n)).erase p := by simp [Ne.symm hpq]
  have hcard : Fintype.card T = D - 1 := by
    rw [Fintype.card_coe]
    change (((Finset.univ : Finset (Fin n)).erase p).erase q).card = D - 1
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, Fintype.card_fin]
    omega
  let rep (x : Fin n) := if x = p then a else if x = q then b else x
  let cod (x : Fin n) : T := ⟨rep x, by
    dsimp [T, rep]
    split_ifs <;> simp_all⟩
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨fun x => e (cod x), ?_⟩
  intro x y hxy he
  have hr : rep x = rep y := congrArg Subtype.val (e.injective he)
  have hne := hxy.ne
  have hap' : ¬ G.Adj a p := fun h => hpa h.symm
  have hbq' : ¬ G.Adj b q := fun h => hqb h.symm
  have hqp : a = b → ¬ G.Adj q p := fun h hq' => hshared h hq'.symm
  dsimp only [rep] at hr
  split_ifs at hr <;> grind

theorem order_d_plus1_bk_ok : OrderDPlusOneBorodinKostochkaEliminatorSpec := by
  classical
  intro n D G hD hdeg hnoclique
  obtain ⟨v, hv⟩ := hdeg.2
  have hs : (Finset.univ.filter (fun u => G.Adj v u)) ⊆ Finset.univ.erase v := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.ne.symm, Finset.mem_univ _⟩
  have hc := Finset.card_le_card hs
  rw [hv, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
  refine ⟨by omega, ?_⟩
  intro hn
  have outside (z : Fin n) :
      ∃ x y : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ G.Adj x y := by
    by_contra! h
    apply hnoclique
    refine ⟨Finset.univ.erase z, ?_, ?_⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
      omega
    · intro x hx y hy hxy
      exact h x y hxy (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1
  obtain ⟨a, b, hab, _, _, hnab⟩ := outside v
  by_cases hdis : ∃ c d, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ ¬ G.Adj c d
  · obtain ⟨c, d, hcd, hca, hcb, hda, hdb, hncd⟩ := hdis
    exact color_by_two_merges G hn hD b d a c (Ne.symm hdb)
      hab (Ne.symm hda) hcb hcd (fun h => hnab h.symm) (fun h => hncd h.symm)
      (fun he => (hca he.symm).elim)
  · have near (x y : Fin n)
        (hex : ∀ c d, c ≠ d → c ≠ x → c ≠ y → d ≠ x → d ≠ y → G.Adj c d) :
        ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ ¬ G.Adj y z := by
      obtain ⟨c, d, hcd, hcx, hdx, hncd⟩ := outside x
      by_cases hc : c = y
      · subst c
        exact ⟨d, hdx, hcd.symm, hncd⟩
      · by_cases hd : d = y
        · subst d
          exact ⟨c, hcx, hc, fun h => hncd h.symm⟩
        · exact (hncd (hex c d hcd hcx hc hdx hd)).elim
    have hnot : ∀ c d, c ≠ d → c ≠ a → c ≠ b → d ≠ a → d ≠ b → G.Adj c d := by
      intro c d hcd hca hcb hda hdb
      by_contra h
      exact hdis ⟨c, d, hcd, hca, hcb, hda, hdb, h⟩
    obtain ⟨c, hca, hcb, hbc⟩ := near a b hnot
    obtain ⟨d, hdb, hda, had⟩ := near b a
      (fun x y hxy hxb hxa hyb hya => hnot x y hxy hxa hxb hya hyb)
    by_cases he : c = d
    · subst d
      exact color_by_two_merges G hn hD a b c c hab hca hcb hca hcb had hbc (fun _ => hnab)
    · exact color_by_two_merges G hn hD c d b a he hcb.symm hdb.symm hca.symm hda.symm
        (fun h => hbc h.symm) (fun h => had h.symm) (fun h => (hab h.symm).elim)

#print axioms order_d_plus1_bk_ok

end BorodinKostochkaDag.OrderDPlusOneBorodinKostochkaEliminator
