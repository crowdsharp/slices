/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PigeonholeSimpleGraphEqualDegreePairBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PigeonholeSimpleGraphEqualDegreePairBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pi/pigeonhole-simple-graph-equal-degree-pair/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Simple Graph Equal-Degree Multiplicity Floor (Every n ≥ 2 Simple Graph Has ≥ C = 2 Vertices of Equal Degree) (`pigeonhole-simple-graph-equal-degree-pair`):
    Exact sharp lower bound C = 2 on the maximum equal-degree fiber in any n >= 2 simple graph. -/
def PigeonholeSimpleGraphEqualDegreePairBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    2 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ∃ d : ℕ, C ≤ ((Finset.univ.filter (fun u : Fin n =>
      (Finset.univ.filter (fun v => adj u v = true)).card = d)).card : ℝ)

theorem target_bound : PigeonholeSimpleGraphEqualDegreePairBound 2 := by
  intro n adj hn hl hs
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v=true)
  let deg (u : Fin n) := (N u).card
  have sub (u : Fin n) : N u ⊆ Finset.univ.erase u := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hne : v≠u := by rintro rfl; rw [hl] at hv'; contradiction
    exact Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
  have hd (u : Fin n) : deg u ≤ n-1 := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ u)] using Finset.card_le_card (sub u)
  have hdup : ∃ u v : Fin n, u≠v ∧ deg u=deg v := by
    by_contra h
    have hi : Function.Injective deg := by
      intro u v heu
      by_contra hn
      exact h ⟨u,v,hn,heu⟩
    by_cases hg : ∃ u, deg u=n-1
    · obtain ⟨u,hue⟩ := hg
      have he : N u = Finset.univ.erase u := by
        apply Finset.eq_of_subset_of_card_le (sub u)
        simp [Finset.card_erase_of_mem (Finset.mem_univ u),← hue,deg]
      have hlow (v : Fin n) : 1≤deg v := by
        by_cases h' : v=u
        · subst v
          omega
        · apply Finset.one_le_card.mpr
          refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
          have hv : v∈N u := he.symm ▸ Finset.mem_erase.mpr ⟨h',Finset.mem_univ _⟩
          exact (hs _ _).trans (Finset.mem_filter.mp hv).2
      have hm : Set.MapsTo deg (Finset.univ : Finset (Fin n)) (Finset.Ico 1 n : Finset ℕ) :=
        fun v _ => Finset.mem_Ico.mpr ⟨hlow v,by have := hd v; omega⟩
      have hh := Finset.card_le_card_of_injOn deg hm hi.injOn
      simp only [Finset.card_univ,Fintype.card_fin,Nat.card_Ico] at hh
      omega
    · have hm : Set.MapsTo deg (Finset.univ : Finset (Fin n)) (Finset.range (n-1) : Finset ℕ) := by
        intro v _
        have hne : deg v≠n-1 := fun he => hg ⟨v,he⟩
        exact Finset.mem_range.mpr (lt_of_le_of_ne (hd v) hne)
      have hh := Finset.card_le_card_of_injOn deg hm hi.injOn
      simp only [Finset.card_univ,Fintype.card_fin,Finset.card_range] at hh
      omega
  obtain ⟨u,v,hne,he⟩ := hdup
  refine ⟨deg u,?_⟩
  have hsub : ({u,v}:Finset (Fin n)) ⊆ Finset.univ.filter (fun w => deg w=deg u) := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · simp
    · simpa using he.symm
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hne),Finset.card_singleton] at hcard
  exact_mod_cast hcard

theorem coefficient_ceiling (C : ℝ) (h : PigeonholeSimpleGraphEqualDegreePairBound C) : C ≤ 2 := by
  obtain ⟨d,hd⟩ := h 2 (fun _ _ => false) (by decide) (by simp) (by simp)
  refine hd.trans ?_
  exact_mod_cast (show ((Finset.univ : Finset (Fin 2)).filter _).card ≤ 2 from
    (Finset.card_filter_le _ _).trans_eq (by simp))

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
