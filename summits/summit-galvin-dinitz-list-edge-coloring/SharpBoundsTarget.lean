import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-galvin-dinitz-list-edge-coloring/ (exclude .lake/) -/



open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Galvin's Theorem (Dinitz Conjecture: Every Bipartite Graph Has List Chromatic Index ch'(G) = Δ(G)) (`summit-galvin-dinitz-list-edge-coloring`):
    Fred Galvin (1995) resolved the 1979 Dinitz Conjecture in two pages by combining König's edge coloring, Gale–Shapley stable matchings (kernels in oriented line graphs), and Bondy–Boppana–Siegel's kernel lemma to prove ch'(G) = Δ(G) for every bipartite multigraph. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-galvin-dinitz-list-edge-coloring/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (L : Fin n → Fin n → Finset ℕ),
      (∀ i j, n ≤ (L i j).card) →
      ∃ c : Fin n → Fin n → ℕ,
        (∀ i j, c i j ∈ L i j) ∧
        (∀ i j₁ j₂, j₁ ≠ j₂ → c i j₁ ≠ c i j₂) ∧
        (∀ i₁ i₂ j, i₁ ≠ i₂ → c i₁ j ≠ c i₂ j)

end SharpBounds.Summits

/- Reuses the kernel-accepted Galvin list-coloring proof by ChubbyChaCha, CrowdSharp constant record 31749. -/
namespace GalvinDonor
open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Galvin Bipartite List-Edge-Coloring Ratio (ch'(K_{n,n}) / n ≤ C = 1) (`galvin-bipartite-list-chromatic-ratio`):
    Sharp ratio C = 1 proving every n×n array of n-element lists has a Latin selection. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (L : Fin n → Fin n → Finset ℕ),
      (∀ i j, C * (n : ℝ) ≤ ((L i j).card : ℝ)) →
      ∃ c : Fin n → Fin n → ℕ,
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

private def oriented {α β : Type} (rank : α × β → ℕ)
    (a b : α × β) : Prop :=
  (a.1 = b.1 ∧ rank a < rank b) ∨ (a.2 = b.2 ∧ rank b < rank a)

private instance {α β : Type} [DecidableEq α] [DecidableEq β]
    (rank : α × β → ℕ) : DecidableRel (oriented rank) := fun a b => by
  unfold oriented
  infer_instance

private structure Proposals {α β : Type} (rank : α × β → ℕ)
    (E M R : Finset (α × β)) : Prop where
  selectedSubset : M ⊆ E
  rejected : R ⊆ E
  notRejected : ∀ a ∈ M, a ∉ R
  rowUnique : ∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b
  colUnique : ∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b
  bestRow : ∀ a ∈ M, ∀ b ∈ E, a.1 = b.1 → rank a < rank b → b ∈ R
  betterColumn : ∀ a ∈ R, ∃ b ∈ M, a.2 = b.2 ∧ rank b < rank a

private theorem gridKernels {α β : Type} [DecidableEq α] [DecidableEq β]
    (rank : α × β → ℕ)
    (rowInject : ∀ a b : α × β, a.1 = b.1 → rank a = rank b → a = b)
    (colInject : ∀ a b : α × β, a.2 = b.2 → rank a = rank b → a = b)
    (E : Finset (α × β)) : ∃ M, IsKernel (oriented rank) E M := by
  classical
  let pool := (E.powerset ×ˢ E.powerset).filter fun s => Proposals rank E s.1 s.2
  have emptyState : Proposals rank E ∅ ∅ := by
    refine ⟨Finset.empty_subset _, Finset.empty_subset _, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro a ha <;> simp at ha
  have existsState : pool.Nonempty :=
    ⟨(∅, ∅), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩, emptyState⟩⟩
  obtain ⟨⟨M, R⟩, hm, maximal⟩ := Finset.exists_max_image pool
    (fun s => s.1.card + s.2.card) existsState
  have state : Proposals rank E M R := (Finset.mem_filter.mp hm).2
  have score (M' R' : Finset (α × β)) (h' : Proposals rank E M' R') :
      M'.card + R'.card ≤ M.card + R.card :=
    maximal (M', R') (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h'.selectedSubset,
        Finset.mem_powerset.mpr h'.rejected⟩, h'⟩)
  refine ⟨M, state.selectedSubset, ?_, ?_⟩
  · intro a ha b hb hab
    rcases hab with ⟨hr, hl⟩ | ⟨hc, hl⟩
    · exact hl.ne (congrArg rank (state.rowUnique a ha b hb hr))
    · exact hl.ne (congrArg rank (state.colUnique a ha b hb hc)).symm
  · intro a ha haM
    by_cases haR : a ∈ R
    · obtain ⟨b, hb, hc, hl⟩ := state.betterColumn a haR
      exact ⟨b, hb, Or.inr ⟨hc, hl⟩⟩
    by_cases matched : ∃ b ∈ M, a.1 = b.1
    · obtain ⟨b, hb, hr⟩ := matched
      have hn : rank a ≠ rank b := fun h => haM (rowInject a b hr h ▸ hb)
      rcases lt_or_gt_of_ne hn with h | h
      · exact ⟨b, hb, Or.inl ⟨hr, h⟩⟩
      · exact (haR (state.bestRow b hb a ha hr.symm h)).elim
    exfalso
    let choices := E.filter fun b => a.1 = b.1 ∧ b ∉ R
    have choicesNonempty : choices.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl, haR⟩⟩
    obtain ⟨p, hpc, hbest⟩ := Finset.exists_max_image choices rank choicesNonempty
    obtain ⟨hp, hap, hpR⟩ := Finset.mem_filter.mp hpc
    have freeRow (b) (hb : b ∈ M) : p.1 ≠ b.1 :=
      fun h => matched ⟨b, hb, hap.trans h⟩
    have hpM : p ∉ M := fun h => freeRow p h rfl
    have bestForP (b) (hb : b ∈ E) (hr : p.1 = b.1) (hbetter : rank p < rank b) : b ∈ R := by
      by_contra h
      exact hbetter.not_ge (hbest b (Finset.mem_filter.mpr ⟨hb, hap.trans hr, h⟩))
    by_cases colMatched : ∃ q ∈ M, p.2 = q.2
    · obtain ⟨q, hqM, hpq⟩ := colMatched
      have hne : rank p ≠ rank q := fun he => hpM (colInject p q hpq he ▸ hqM)
      rcases lt_or_gt_of_ne hne with hpreplace | hpreject
      · let M' := insert p (M.erase q)
        let R' := insert q R
        have hqR := state.notRejected q hqM
        have hm' (b) : b ∈ M' ↔ b = p ∨ b ≠ q ∧ b ∈ M := by
          simp only [M', Finset.mem_insert, Finset.mem_erase]
        have hr' (b) : b ∈ R' ↔ b = q ∨ b ∈ R := Finset.mem_insert
        have h' : Proposals rank E M' R' := by
          constructor
          · intro b hb
            rcases (hm' b).mp hb with rfl | ⟨_, hb⟩
            · exact hp
            · exact state.selectedSubset hb
          · intro b hb
            rcases (hr' b).mp hb with rfl | hb
            · exact state.selectedSubset hqM
            · exact state.rejected hb
          · intro b hb hbr
            rcases (hm' b).mp hb with hbEq | ⟨hn, hb⟩
            · subst b
              rcases (hr' p).mp hbr with he | he
              · exact hpM (he ▸ hqM)
              · exact hpR he
            · rcases (hr' b).mp hbr with he | he
              · exact hn he
              · exact state.notRejected b hb he
          · intro b hb d hd he
            rcases (hm' b).mp hb with hbEq | ⟨_, hbOld⟩ <;>
              rcases (hm' d).mp hd with hdEq | ⟨_, hdOld⟩
            · exact hbEq.trans hdEq.symm
            · subst b
              exact (freeRow d hdOld he).elim
            · subst d
              exact (freeRow b hbOld he.symm).elim
            · exact state.rowUnique b hbOld d hdOld he
          · intro b hb d hd he
            rcases (hm' b).mp hb with hbEq | ⟨hbn, hbOld⟩ <;>
              rcases (hm' d).mp hd with hdEq | ⟨hdn, hdOld⟩
            · exact hbEq.trans hdEq.symm
            · subst b
              exact (hdn (state.colUnique d hdOld q hqM (he.symm.trans hpq))).elim
            · subst d
              exact (hbn (state.colUnique b hbOld q hqM (he.trans hpq))).elim
            · exact state.colUnique b hbOld d hdOld he
          · intro b hb d hd he hl
            rcases (hm' b).mp hb with rfl | ⟨_, hb⟩
            · exact (hr' d).mpr (Or.inr (bestForP d hd he hl))
            · exact (hr' d).mpr (Or.inr (state.bestRow b hb d hd he hl))
          · intro b hb
            rcases (hr' b).mp hb with rfl | hb
            · exact ⟨p, (hm' p).mpr (Or.inl rfl), hpq.symm, hpreplace⟩
            · obtain ⟨d, hd, hc, hl⟩ := state.betterColumn b hb
              by_cases hdq : d = q
              · subst d
                exact ⟨p, (hm' p).mpr (Or.inl rfl), hc.trans hpq.symm, hpreplace.trans hl⟩
              · exact ⟨d, (hm' d).mpr (Or.inr ⟨hdq, hd⟩), hc, hl⟩
        have smaller := score M' R' h'
        have notInErased : p ∉ M.erase q := fun h => hpM (Finset.mem_erase.mp h).2
        simp only [M', R', Finset.card_insert_of_notMem notInErased,
          Finset.card_insert_of_notMem hqR, Finset.card_erase_of_mem hqM] at smaller
        have := Finset.card_pos.mpr ⟨q, hqM⟩
        omega
      · let R' := insert p R
        have h' : Proposals rank E M R' := by
          refine ⟨state.selectedSubset, ?_, ?_, state.rowUnique, state.colUnique, ?_, ?_⟩
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact hp
            · exact state.rejected hb
          · intro b hb hbr
            rcases Finset.mem_insert.mp hbr with he | he
            · exact hpM (he ▸ hb)
            · exact state.notRejected b hb he
          · exact fun b hb d hd he hl => Finset.mem_insert_of_mem (state.bestRow b hb d hd he hl)
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hb
            · exact ⟨q, hqM, hpq, hpreject⟩
            · exact state.betterColumn b hb
        have smaller := score M R' h'
        simp only [R', Finset.card_insert_of_notMem hpR] at smaller
        omega
    · let M' := insert p M
      have freeCol (b) (hb : b ∈ M) : p.2 ≠ b.2 :=
        fun h => colMatched ⟨b, hb, h⟩
      have h' : Proposals rank E M' R := by
        refine ⟨?_, state.rejected, ?_, ?_, ?_, ?_, ?_⟩
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hp
          · exact state.selectedSubset hb
        · intro b hb
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact hpR
          · exact state.notRejected b hb
        · intro b hb d hd he
          rcases Finset.mem_insert.mp hb with hbEq | hbOld <;>
            rcases Finset.mem_insert.mp hd with hdEq | hdOld
          · exact hbEq.trans hdEq.symm
          · subst b
            exact (freeRow d hdOld he).elim
          · subst d
            exact (freeRow b hbOld he.symm).elim
          · exact state.rowUnique b hbOld d hdOld he
        · intro b hb d hd he
          rcases Finset.mem_insert.mp hb with hbEq | hbOld <;>
            rcases Finset.mem_insert.mp hd with hdEq | hdOld
          · exact hbEq.trans hdEq.symm
          · subst b
            exact (freeCol d hdOld he).elim
          · subst d
            exact (freeCol b hbOld he.symm).elim
          · exact state.colUnique b hbOld d hdOld he
        · intro b hb d hd he hl
          rcases Finset.mem_insert.mp hb with rfl | hb
          · exact bestForP d hd he hl
          · exact state.bestRow b hb d hd he hl
        · intro b hb
          obtain ⟨d, hd, hc, hl⟩ := state.betterColumn b hb
          exact ⟨d, Finset.mem_insert_of_mem hd, hc, hl⟩
      have smaller := score M' R h'
      simp only [M', Finset.card_insert_of_notMem hpM] at smaller
      omega

private def latinRank {n : ℕ} (a : Fin n × Fin n) : ℕ :=
  (a.1.val + a.2.val) % n

private theorem latinRow {n : ℕ} (a b : Fin n × Fin n)
    (hrow : a.1 = b.1) (he : latinRank a = latinRank b) : a = b := by
  refine Prod.ext hrow (Fin.ext ?_)
  unfold latinRank at he
  rw [← hrow] at he
  have hm := Nat.ModEq.add_left_cancel' a.1.val he
  simpa [Nat.ModEq, Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] using hm

private theorem latinCol {n : ℕ} (a b : Fin n × Fin n)
    (hcol : a.2 = b.2) (he : latinRank a = latinRank b) : a = b := by
  refine Prod.ext (Fin.ext ?_) hcol
  unfold latinRank at he
  rw [← hcol, Nat.add_comm a.1.val, Nat.add_comm b.1.val] at he
  have hm := Nat.ModEq.add_left_cancel' a.2.val he
  simpa [Nat.ModEq, Nat.mod_eq_of_lt a.1.isLt, Nat.mod_eq_of_lt b.1.isLt] using hm

private theorem latinDegree {n : ℕ} (a : Fin n × Fin n) :
    (Finset.univ.filter (oriented latinRank a)).card + 1 ≤ n := by
  have hn : 0 < n := a.1.isLt |> Nat.zero_lt_of_lt
  have valid (b : Fin n × Fin n) : latinRank b < n := Nat.mod_lt _ hn
  let row := Finset.univ.filter fun b : Fin n × Fin n => a.1 = b.1 ∧ latinRank a < latinRank b
  let col := Finset.univ.filter fun b : Fin n × Fin n => a.2 = b.2 ∧ latinRank b < latinRank a
  have hrow : row.card ≤ (Finset.Ico (latinRank a + 1) n).card := by
    apply Finset.card_le_card_of_injOn latinRank
    · intro b hb
      have hr := (Finset.mem_filter.mp hb).2.2
      exact Finset.mem_Ico.mpr ⟨hr, valid b⟩
    · intro b hb c hc he
      have hb' := (Finset.mem_filter.mp hb).2.1
      have hc' := (Finset.mem_filter.mp hc).2.1
      exact latinRow b c (hb'.symm.trans hc') he
  have hcol : col.card ≤ (Finset.range (latinRank a)).card := by
    apply Finset.card_le_card_of_injOn latinRank
    · intro b hb
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2.2
    · intro b hb c hc he
      have hb' := (Finset.mem_filter.mp hb).2.1
      have hc' := (Finset.mem_filter.mp hc).2.1
      exact latinCol b c (hb'.symm.trans hc') he
  have he : Finset.univ.filter (oriented latinRank a) = row ∪ col := by
    ext b
    simp [row, col, oriented]
  have hparts := Finset.card_union_le row col
  have ha := valid a
  rw [he]
  rw [Nat.card_Ico] at hrow
  rw [Finset.card_range] at hcol
  omega

theorem target_bound : target_pred (1) := by
  refine ⟨le_rfl, ?_⟩
  intro n _ L hL
  let lists (a : Fin n × Fin n) := L a.1 a.2
  have enough (a : Fin n × Fin n) (_ : a ∈ Finset.univ) :
      (Finset.univ.filter (oriented latinRank a)).card + 1 ≤ (lists a).card := by
    have hcard : n ≤ (lists a).card := by
      have h := hL a.1 a.2
      rw [one_mul] at h
      exact_mod_cast h
    exact (latinDegree a).trans hcard
  obtain ⟨color, hmem, hproper⟩ :=
    colorFromKernels (oriented latinRank) (gridKernels latinRank latinRow latinCol)
      Finset.univ lists enough
  refine ⟨fun i j => color (i, j), fun i j => hmem (i, j) (Finset.mem_univ _), ?_, ?_⟩
  · intro i j k hjk
    have hdiff : latinRank (i, j) ≠ latinRank (i, k) :=
      fun h => hjk (congrArg Prod.snd (latinRow (i,j) (i,k) rfl h))
    rcases lt_or_gt_of_ne hdiff with h | h
    · exact hproper (i, j) (Finset.mem_univ _) (i, k) (Finset.mem_univ _) (Or.inl ⟨rfl, h⟩)
    · exact (hproper (i, k) (Finset.mem_univ _) (i, j) (Finset.mem_univ _) (Or.inl ⟨rfl, h⟩)).symm
  · intro i k j hik
    have hdiff : latinRank (i, j) ≠ latinRank (k, j) :=
      fun h => hik (congrArg Prod.fst (latinCol (i,j) (k,j) rfl h))
    rcases lt_or_gt_of_ne hdiff with h | h
    · exact (hproper (k, j) (Finset.mem_univ _) (i, j) (Finset.mem_univ _) (Or.inr ⟨rfl, h⟩)).symm
    · exact hproper (i, j) (Finset.mem_univ _) (k, j) (Finset.mem_univ _) (Or.inr ⟨rfl, h⟩)
end SharpBounds

#print axioms SharpBounds.target_bound
end GalvinDonor

namespace SharpBounds.Summits

theorem target_theorem : target_conjecture := by
  intro n hn L hL
  refine GalvinDonor.SharpBounds.target_bound.2 n hn L ?_
  intro i j
  rw [one_mul]
  exact_mod_cast hL i j

end SharpBounds.Summits

namespace SharpBounds

theorem target_theorem : Summits.target_conjecture :=
  Summits.target_theorem

end SharpBounds

#print axioms SharpBounds.target_theorem
