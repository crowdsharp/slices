import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Dinitz 3×3 Latin List-Coloring Threshold (ch'(K_{3,3}) = C = 3) (`dinitz-n3-latin-list-threshold`):
    Exact list-coloring threshold C = 3 for the 3×3 Latin square grid K_{3,3}. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (L : Fin 3 → Fin 3 → Finset ℕ),
    (∀ i j, C ≤ ((L i j).card : ℝ)) →
    ∃ c : Fin 3 → Fin 3 → ℕ,
      (∀ i j, c i j ∈ L i j) ∧
      (∀ i j₁ j₂, j₁ ≠ j₂ → c i j₁ ≠ c i j₂) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → c i₁ j ≠ c i₂ j)

end SharpBounds

namespace SharpBounds
private def IsKernel {α : Type} (edge : α → α → Prop) (S K : Finset α) : Prop :=
  K ⊆ S ∧ (∀ a ∈ K, ∀ b ∈ K, ¬ edge a b) ∧
  (∀ a ∈ S, a ∉ K → ∃ b ∈ K, edge a b)

private theorem colorFromKernels {α : Type} [DecidableEq α] (edge : α → α → Prop)
    [DecidableRel edge] (kernels : ∀ S : Finset α, ∃ K, IsKernel edge S K)
    (U : Finset α) (lists : α → Finset ℕ)
    (enough : ∀ a ∈ U, (U.filter (edge a)).card + 1 ≤ (lists a).card) :
    ∃ color : α → ℕ, (∀ a ∈ U, color a ∈ lists a) ∧
      (∀ a ∈ U, ∀ b ∈ U, edge a b → color a ≠ color b) := by
  revert lists
  refine Finset.strongInductionOn U ?_
  intro U ih lists enough
  next =>
    by_cases hU : U.Nonempty
    · obtain ⟨v, hv⟩ := hU
      have hp : 0 < (lists v).card := by have := enough v hv; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hp
      let S := U.filter fun a => c ∈ lists a
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hc⟩
      obtain ⟨K, hsub, hind, hdom⟩ := kernels S
      have hKU : K ⊆ U := hsub.trans (Finset.filter_subset _ _)
      have hK : K.Nonempty := by
        by_cases hvK : v ∈ K
        · exact ⟨v, hvK⟩
        · obtain ⟨b, hb, _⟩ := hdom v hvS hvK
          exact ⟨b, hb⟩
      let W := U \ K
      have hWU : W ⊆ U := Finset.sdiff_subset
      have hW : W ⊂ U := by
        obtain ⟨b, hb⟩ := hK
        exact (Finset.ssubset_iff_of_subset hWU).mpr
          ⟨b, hKU hb, fun hbW => (Finset.mem_sdiff.mp hbW).2 hb⟩
      have newEnough : ∀ a ∈ W, (W.filter (edge a)).card + 1 ≤ ((lists a).erase c).card := by
        intro a ha
        have hau := hWU ha
        have hbase := enough a hau
        have subNeighbors : W.filter (edge a) ⊆ U.filter (edge a) := by
          intro b hb
          obtain ⟨hbw, he⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨hWU hbw, he⟩
        by_cases hca : c ∈ lists a
        · have haS : a ∈ S := Finset.mem_filter.mpr ⟨hau, hca⟩
          obtain ⟨b, hb, he⟩ := hdom a haS (Finset.mem_sdiff.mp ha).2
          have hmiss : W.filter (edge a) ⊂ U.filter (edge a) :=
            (Finset.ssubset_iff_of_subset subNeighbors).mpr
              ⟨b, Finset.mem_filter.mpr ⟨hKU hb, he⟩,
                fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).2 hb⟩
          have hcard := Finset.card_lt_card hmiss
          rw [Finset.card_erase_of_mem hca]
          omega
        · rw [Finset.erase_eq_of_notMem hca]
          have hcard := Finset.card_le_card subNeighbors
          omega
      obtain ⟨old, hold, hproper⟩ := ih W hW (fun a => (lists a).erase c) newEnough
      let color a := if a ∈ K then c else old a
      refine ⟨color, ?_, ?_⟩
      · intro a ha
        by_cases haK : a ∈ K
        · simpa [color, haK] using (Finset.mem_filter.mp (hsub haK)).2
        · simpa [color, haK] using (Finset.mem_erase.mp (hold a (Finset.mem_sdiff.mpr ⟨ha, haK⟩))).2
      · intro a ha b hb he
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · exact False.elim (hind a haK b hbK he)
        · have hn := (Finset.mem_erase.mp (hold b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩))).1
          simpa [color, haK, hbK] using hn.symm
        · have hn := (Finset.mem_erase.mp (hold a (Finset.mem_sdiff.mpr ⟨ha, haK⟩))).1
          simpa [color, haK, hbK] using hn
        · simpa [color, haK, hbK] using
            hproper a (Finset.mem_sdiff.mpr ⟨ha, haK⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbK⟩) he
    · exact ⟨fun _ => 0, fun a ha => (hU ⟨a, ha⟩).elim, fun a ha => (hU ⟨a, ha⟩).elim⟩

private def row (v : Fin 9) : Fin 3 := ⟨v.val / 3, by have := v.isLt; omega⟩
private def col (v : Fin 9) : Fin 3 := ⟨v.val % 3, Nat.mod_lt _ (by decide)⟩
private def cell (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
private def rank (v : Fin 9) : ℕ := ((row v).val + (col v).val) % 3
private def gridEdge (a b : Fin 9) : Prop :=
  (row a = row b ∧ rank a < rank b) ∨ (col a = col b ∧ rank b < rank a)

private instance : DecidableRel gridEdge := fun a b => by
  unfold gridEdge
  infer_instance

private theorem row_col_cell (i j : Fin 3) : row (cell i j) = i ∧ col (cell i j) = j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem sameRowEdge (i j k : Fin 3) (h : j ≠ k) :
    gridEdge (cell i j) (cell i k) ∨ gridEdge (cell i k) (cell i j) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at h <;> decide

private theorem sameColEdge (i k j : Fin 3) (h : i ≠ k) :
    gridEdge (cell i j) (cell k j) ∨ gridEdge (cell k j) (cell i j) := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> norm_num at h <;> decide

private theorem degreeBound (a : Fin 9) : (Finset.univ.filter (gridEdge a)).card ≤ 2 := by
  fin_cases a <;> decide

private def cells : List (Fin 9) := List.ofFn id

private def kernelCheck (s k : List (Fin 9)) : Bool :=
  (k.all fun a => k.all fun b => !(decide (gridEdge a b))) &&
  (s.all fun a => decide (a ∈ k) || k.any fun b => decide (gridEdge a b))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem kernelCertificate :
    (cells.sublists.all fun s => s.sublists.any (kernelCheck s)) = true := by
  rfl

private theorem gridKernels (S : Finset (Fin 9)) : ∃ K, IsKernel gridEdge S K := by
  let s := cells.filter fun a => decide (a ∈ S)
  have inList (a : Fin 9) : a ∈ s ↔ a ∈ S := by
    have ha : a ∈ cells := List.mem_ofFn.mpr ⟨a, rfl⟩
    simp only [s, List.mem_filter, decide_eq_true_eq, ha, true_and]
  have hs : s ∈ cells.sublists := List.mem_sublists.mpr List.filter_sublist
  obtain ⟨k, hk, hkernel⟩ := List.any_eq_true.mp (List.all_eq_true.mp kernelCertificate s hs)
  have hn := List.mem_sublists.mp hk
  simp only [kernelCheck, Bool.and_eq_true] at hkernel
  obtain ⟨hind, hdom⟩ := hkernel
  refine ⟨k.toFinset, ?_, ?_, ?_⟩
  · intro a ha
    exact (inList a).mp (hn.subset (List.mem_toFinset.mp ha))
  · intro a ha b hb
    have hbval := List.all_eq_true.mp (List.all_eq_true.mp hind a (List.mem_toFinset.mp ha))
      b (List.mem_toFinset.mp hb)
    simpa using hbval
  · intro a ha hna
    have hout := List.all_eq_true.mp hdom a ((inList a).mpr ha)
    have hna' : a ∉ k := fun ha' => hna (List.mem_toFinset.mpr ha')
    simp only [hna', decide_false, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at hout
    obtain ⟨b, hb, he⟩ := hout
    exact ⟨b, List.mem_toFinset.mpr hb, he⟩

theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, ?_⟩
  intro L hL
  let lists (a : Fin 9) := L (row a) (col a)
  have enough (a : Fin 9) (_ : a ∈ Finset.univ) :
      (Finset.univ.filter (gridEdge a)).card + 1 ≤ (lists a).card := by
    have hcard : 3 ≤ (lists a).card := by exact_mod_cast hL (row a) (col a)
    have hdegree := degreeBound a
    omega
  obtain ⟨color, hmem, hproper⟩ := colorFromKernels gridEdge gridKernels Finset.univ lists enough
  refine ⟨fun i j => color (cell i j), ?_, ?_, ?_⟩
  · intro i j
    simpa only [lists, (row_col_cell i j).1, (row_col_cell i j).2] using
      hmem (cell i j) (Finset.mem_univ _)
  · intro i j k hjk
    rcases sameRowEdge i j k hjk with h | h
    · exact hproper _ (Finset.mem_univ _) _ (Finset.mem_univ _) h
    · exact (hproper _ (Finset.mem_univ _) _ (Finset.mem_univ _) h).symm
  · intro i k j hik
    rcases sameColEdge i k j hik with h | h
    · exact hproper _ (Finset.mem_univ _) _ (Finset.mem_univ _) h
    · exact (hproper _ (Finset.mem_univ _) _ (Finset.mem_univ _) h).symm
end SharpBounds

#print axioms SharpBounds.target_bound
