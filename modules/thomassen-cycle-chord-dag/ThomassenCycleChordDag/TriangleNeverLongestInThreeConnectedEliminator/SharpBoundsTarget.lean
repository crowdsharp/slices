import ThomassenCycleChordDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open scoped Classical

namespace ThomassenCycleChordDag.TriangleNeverLongestInThreeConnectedEliminator

private def withoutPair {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Fin n) :
    SimpleGraph (Fin n) where
  Adj u v := (u ≠ a ∧ u ≠ b) ∧ (v ≠ a ∧ v ≠ b) ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hu,hv,h⟩ => ⟨hv,hu,h.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

private theorem extendPathToCycle {n : ℕ} (G : SimpleGraph (Fin n)) (a b x y : Fin n)
    (hab : a ≠ b) (hax : G.Adj a x) (hyb : G.Adj y b) (hba : G.Adj b a)
    (hy : y ≠ a ∧ y ≠ b) (hxy : x ≠ y)
    (p : (withoutPair G a b).Walk x y) (hp : p.IsPath) :
    ∃ (L : ℕ) (f : Fin L ↪ Fin n),
      3 < L ∧ ∀ i j : Fin L, j.val = (i.val + 1) % L → G.Adj (f i) (f j) := by
  have hpos : 0 < p.length := by
    by_contra! hn
    have hzero : p.length = 0 := by omega
    exact hxy (p.getVert_zero.symm.trans (hzero ▸ p.getVert_length))
  have avoid {k : ℕ} (hk : k ≤ p.length) : p.getVert k ≠ a ∧ p.getVert k ≠ b := by
    rcases lt_or_eq_of_le hk with hs | hs
    · exact (p.adj_getVert_succ hs).1
    · rw [hs,p.getVert_length]
      exact hy
  have distinct {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
      (h : p.getVert i = p.getVert j) : i = j := by
    have hi' : i < p.support.length := by rw [p.length_support]; omega
    have hj' : j < p.support.length := by rw [p.length_support]; omega
    have he : p.support.get ⟨i,hi'⟩ = p.support.get ⟨j,hj'⟩ := by
      change p.support[i] = p.support[j]
      simpa only [p.support_getElem_eq_getVert] using h
    exact congrArg Fin.val ((p.isPath_iff_injective_get_support.mp hp) he)
  let f (i : Fin (p.length+3)) : Fin n :=
    if i.val = 0 then a else if i.val = p.length+2 then b else p.getVert (i.val-1)
  have fzero (i : Fin (p.length+3)) (h : i.val = 0) : f i = a := by simp only [f, if_pos h]
  have fend (i : Fin (p.length+3)) (h : i.val = p.length+2) : f i = b := by
    have hn : i.val ≠ 0 := by omega
    simp only [f, if_neg hn, if_pos h]
  have fmid (i : Fin (p.length+3)) (h0 : i.val ≠ 0) (h1 : i.val ≠ p.length+2) :
      f i = p.getVert (i.val-1) := by simp only [f, if_neg h0, if_neg h1]
  have hInj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : i.val = 0
    · rw [fzero i hi0] at h
      by_cases hj0 : j.val = 0
      · omega
      · by_cases hje : j.val = p.length+2
        · rw [fend j hje] at h
          exact (hab h).elim
        · rw [fmid j hj0 hje] at h
          exact ((avoid (show j.val-1 ≤ p.length by omega)).1 h.symm).elim
    · by_cases hie : i.val = p.length+2
      · rw [fend i hie] at h
        by_cases hj0 : j.val = 0
        · rw [fzero j hj0] at h
          exact (hab h.symm).elim
        · by_cases hje : j.val = p.length+2
          · omega
          · rw [fmid j hj0 hje] at h
            exact ((avoid (show j.val-1 ≤ p.length by omega)).2 h.symm).elim
      · rw [fmid i hi0 hie] at h
        by_cases hj0 : j.val = 0
        · rw [fzero j hj0] at h
          exact ((avoid (show i.val-1 ≤ p.length by omega)).1 h).elim
        · by_cases hje : j.val = p.length+2
          · rw [fend j hje] at h
            exact ((avoid (show i.val-1 ≤ p.length by omega)).2 h).elim
          · rw [fmid j hj0 hje] at h
            have ee := distinct (by omega) (by omega) h
            omega
  refine ⟨p.length+3, ⟨f,hInj⟩, by omega, ?_⟩
  intro i j h
  change G.Adj (f i) (f j)
  have hi := i.isLt
  have hj := j.isLt
  by_cases hs : i.val+1 < p.length+3
  · rw [Nat.mod_eq_of_lt hs] at h
    by_cases h0 : i.val = 0
    · have h1 : j.val-1 = 0 := by omega
      rw [fzero i h0, fmid j (by omega) (by omega), h1, p.getVert_zero]
      exact hax
    · by_cases hlast : j.val = p.length+2
      · have hlen : i.val-1 = p.length := by omega
        rw [fmid i h0 (by omega), fend j hlast, hlen, p.getVert_length]
        exact hyb
      · have e : j.val-1 = (i.val-1)+1 := by omega
        rw [fmid i h0 (by omega), fmid j (by omega) hlast, e]
        exact (p.adj_getVert_succ (show i.val-1 < p.length by omega)).2.2
  · have hEnd : i.val+1 = p.length+3 := by omega
    rw [hEnd, Nat.mod_self] at h
    rw [fend i (by omega), fzero j h]
    exact hba
theorem triangle_not_longest_3conn_ok : ThomassenCycleChordDag.Specs.TriangleNeverLongestInThreeConnectedEliminatorSpec := by
  intro n G hn hconn c hcycle
  classical
  let T : Finset (Fin n) := {c 0,c 1,c 2}
  have hT : T.card ≤ 3 := by
    have h₁ := Finset.card_insert_le (c 0) ({c 1,c 2} : Finset (Fin n))
    have h₂ : ({c 1,c 2} : Finset (Fin n)).card ≤ 2 := by
      simpa using Finset.card_insert_le (c 1) ({c 2} : Finset (Fin n))
    change T.card ≤ ({c 1,c 2} : Finset (Fin n)).card + 1 at h₁
    omega
  have hTl : T.card < (Finset.univ : Finset (Fin n)).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hTl
  have n01 : c 0 ≠ c 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (c.injective e)
  have n02 : c 0 ≠ c 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (c.injective e)
  have n12 : c 1 ≠ c 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (c.injective e)
  let S : Finset (Fin n) := {c 1,c 2}
  have hS : S.card < 3 := by
    have hh := Finset.card_insert_le (c 1) ({c 2} : Finset (Fin n))
    simpa [S] using Nat.lt_succ_of_le (show ({c 1,c 2} : Finset (Fin n)).card ≤ 2 by simpa using hh)
  have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
  have hcw : c 0 ≠ w := fun e => hw (by simp [T,← e])
  rcases (hconn S hS (c 0) w (by simp [S,n01,n02]) hwS).cases_head with e | ⟨x,hx,_⟩
  · exact (hcw e).elim
  let U : Finset (Fin n) := {c 0,c 2}
  have hU : U.card < 3 := by
    have hh := Finset.card_insert_le (c 0) ({c 2} : Finset (Fin n))
    simpa [U] using Nat.lt_succ_of_le (show ({c 0,c 2} : Finset (Fin n)).card ≤ 2 by simpa using hh)
  have hx2 : x ≠ c 2 := fun e => hx.2.1 (by simp [S,e])
  have hx1 : x ≠ c 1 := fun e => hx.2.1 (by simp [S,e])
  have hx0 : x ≠ c 0 := hx.2.2.ne.symm
  have hpath := hconn U hU x (c 1) (by simp [U,hx0,hx2]) (by simp [U,n01.symm,n12])
  have hr : (withoutPair G (c 0) (c 2)).Reachable x (c 1) :=
    ((withoutPair G (c 0) (c 2)).reachable_iff_reflTransGen _ _).mpr
      (by simpa [withoutPair,U] using hpath)
  obtain ⟨p,hp⟩ := hr.exists_isPath
  exact extendPathToCycle G (c 0) (c 2) x (c 1) n02 hx.2.2
    (hcycle 1 2 (by decide)) (hcycle 2 0 (by decide)) ⟨n01.symm,n12⟩ hx1 p hp

end ThomassenCycleChordDag.TriangleNeverLongestInThreeConnectedEliminator
