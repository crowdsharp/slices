import GracefulTreesDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace GracefulTreesDag.SmallTreesUpToThreeEdgesEliminator


private lemma certified_label {m : ℕ} {adj : Fin (m+1) → Fin (m+1) → Bool}
    (f : Fin (m+1) → Fin (m+1))
    (hinj : ∀ i j, f i = f j → i = j)
    (hcover : ∀ d : Fin m, ∃ u v, adj u v = true ∧ (f u).val + (d.val+1) = (f v).val) :
    Specs.IsGracefulLabeling m adj := by
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨(fun _ _ h => hinj _ _ h), rfl⟩, ?_⟩
  intro d hd hm
  let a : Fin m := ⟨d-1,by omega⟩
  have ha : a.val+1=d := by dsimp [a]; omega
  simpa only [ha] using hcover a

private def graph2 (a : Bool) (i j : Fin 2) : Bool :=
  if min i.val j.val * 2 + max i.val j.val = 1 then a
  else false

private lemma graph2_certify (a : Bool)
    (hcard : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
      (fun e => e.1 < e.2 ∧ graph2 a e.1 e.2 = true)).card = 1)
    (hne : ∀ i, ∃ j, graph2 a i j = true) :
    Specs.IsGracefulLabeling 1 (graph2 a) := by
  cases a
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 1] (by decide) (by decide)

private def graph3 (a b c : Bool) (i j : Fin 3) : Bool :=
  if min i.val j.val * 3 + max i.val j.val = 1 then a
  else if min i.val j.val * 3 + max i.val j.val = 2 then b
  else if min i.val j.val * 3 + max i.val j.val = 5 then c
  else false

private lemma graph3_certify (a b c : Bool)
    (hcard : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
      (fun e => e.1 < e.2 ∧ graph3 a b c e.1 e.2 = true)).card = 2)
    (hne : ∀ i, ∃ j, graph3 a b c i j = true) :
    Specs.IsGracefulLabeling 2 (graph3 a b c) := by
  cases a <;> cases b <;> cases c
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 1, 2] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 2, 1] (by decide) (by decide)
  · exact certified_label ![0, 1, 2] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim

private def graph4 (a b c d e f : Bool) (i j : Fin 4) : Bool :=
  if min i.val j.val * 4 + max i.val j.val = 1 then a
  else if min i.val j.val * 4 + max i.val j.val = 2 then b
  else if min i.val j.val * 4 + max i.val j.val = 3 then c
  else if min i.val j.val * 4 + max i.val j.val = 6 then d
  else if min i.val j.val * 4 + max i.val j.val = 7 then e
  else if min i.val j.val * 4 + max i.val j.val = 11 then f
  else false

private lemma graph4_certify (a b c d e f : Bool)
    (hcard : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun p => p.1 < p.2 ∧ graph4 a b c d e f p.1 p.2 = true)).card = 3)
    (hne : ∀ i, ∃ j, graph4 a b c d e f i j = true) :
    Specs.IsGracefulLabeling 3 (graph4 a b c d e f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · obtain ⟨v,hv⟩ := hne 0
    fin_cases v <;> exact (Bool.false_ne_true hv).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 1, 2, 3] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 2, 1, 3] (by decide) (by decide)
  · exact certified_label ![0, 1, 2, 3] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 2, 3, 1] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 1, 3, 2] (by decide) (by decide)
  · exact certified_label ![0, 1, 3, 2] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · obtain ⟨v,hv⟩ := hne 1
    fin_cases v <;> exact (Bool.false_ne_true hv).elim
  · exact certified_label ![0, 1, 3, 2] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 1, 2, 3] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 3, 2, 1] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 3, 1, 2] (by decide) (by decide)
  · exact certified_label ![0, 3, 1, 2] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 3, 1, 2] (by decide) (by decide)
  · obtain ⟨v,hv⟩ := hne 2
    fin_cases v <;> exact (Bool.false_ne_true hv).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 2, 1, 3] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 3, 2, 1] (by decide) (by decide)
  · exact certified_label ![0, 2, 3, 1] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · obtain ⟨v,hv⟩ := hne 3
    fin_cases v <;> exact (Bool.false_ne_true hv).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact certified_label ![0, 1, 2, 3] (by decide) (by decide)
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim
  · exact ((by decide : ¬ _) hcard).elim

theorem small_trees_three_edges_graceful_ok : GracefulTreesDag.Specs.SmallTreesUpToThreeEdgesEliminatorSpec := by

  intro m adj hm hloop hsym hcard hpath
  by_cases hzero : m = 0
  · subst m
    exact ⟨id, Function.bijective_id, fun d hd hdm => by omega⟩
  have hmpos : 1 ≤ m := by omega
  have hOut (i : Fin (m+1)) : ∃ j, adj i j = true := by
    let v : Fin (m+1) := if i = 0 then ⟨1, by omega⟩ else 0
    have hv : i ≠ v := by
      intro he
      by_cases hi : i = 0
      · have hh := congrArg Fin.val he
        simp [v,hi] at hh
      · simp [v,hi] at he
    obtain ⟨L, w, _, hw0, hLast, hEdge⟩ := hpath i v
    have hL : 0 < L := by
      by_contra! h
      have he : L = 0 := by omega
      exact hv (hw0.symm.trans (he ▸ hLast))
    exact ⟨w 1, by simpa only [hw0] using hEdge 0 hL⟩
  interval_cases m
  · have he : adj = graph2 (adj 0 1) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact hloop _ | exact hsym _ _
    have result := graph2_certify (adj 0 1) (he ▸ hcard) (he ▸ hOut)
    exact he.symm ▸ result
  · have he : adj = graph3 (adj 0 1) (adj 0 2) (adj 1 2) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact hloop _ | exact hsym _ _
    have result := graph3_certify (adj 0 1) (adj 0 2) (adj 1 2) (he ▸ hcard) (he ▸ hOut)
    exact he.symm ▸ result
  · have he : adj = graph4 (adj 0 1) (adj 0 2) (adj 0 3) (adj 1 2) (adj 1 3) (adj 2 3) := by
      funext i j
      fin_cases i <;> fin_cases j <;> first | rfl | exact hloop _ | exact hsym _ _
    have result := graph4_certify (adj 0 1) (adj 0 2) (adj 0 3) (adj 1 2) (adj 1 3) (adj 2 3) (he ▸ hcard) (he ▸ hOut)
    exact he.symm ▸ result


end GracefulTreesDag.SmallTreesUpToThreeEdgesEliminator
