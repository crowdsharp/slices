import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Alon–Tarsi Even-Cycle C₄ List-Chromatic Number Ceiling via Nullstellensatz (ch(C₄) ≤ C = 2) (`alon-tarsi-c4-choosability-list-size`):
    Exact list-chromatic threshold C = 2 of the 4-cycle C_4. -/
def AlonTarsiC4ChoosabilityListSizeBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ L : Fin 4 → Finset ℝ,
    (∀ i : Fin 4, C ≤ ((L i).card : ℝ)) →
    ∃ c : Fin 4 → ℝ,
      (∀ i : Fin 4, c i ∈ L i) ∧
      c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 3 ≠ c 0

end SharpBounds

namespace SharpBounds
theorem target_bound : AlonTarsiC4ChoosabilityListSizeBound (2) := by
  classical
  refine ⟨le_rfl,?_⟩
  intro L size
  have two (i) : 1<(L i).card := by exact_mod_cast size i
  have finish (a b c d : ℝ) (ha : a∈L 0) (hb : b∈L 1) (hc : c∈L 2) (hd : d∈L 3)
      (edges : a≠b ∧ b≠c ∧ c≠d ∧ d≠a) : ∃ f : Fin 4 → ℝ,
        (∀ i, f i∈L i) ∧ f 0≠f 1 ∧ f 1≠f 2 ∧ f 2≠f 3 ∧ f 3≠f 0 := by
    refine ⟨![a,b,c,d],?_,edges⟩
    intro i
    fin_cases i <;> assumption
  by_cases shared : ∃ a∈L 0,a∈L 2
  · obtain ⟨a,ha,hc⟩ := shared
    obtain ⟨b,hb,ba⟩ := Finset.exists_mem_ne (two 1) a
    obtain ⟨d,hd,da⟩ := Finset.exists_mem_ne (two 3) a
    exact finish a b a d ha hb hc hd ⟨ba.symm,ba,da.symm,da⟩
  · by_cases sub : L 0⊆L 1
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<(L 0).card from lt_trans Nat.zero_lt_one (two 0))
      obtain ⟨b,hb,ba⟩ := Finset.exists_mem_ne (two 0) a
      obtain ⟨d,hd,da⟩ := Finset.exists_mem_ne (two 3) a
      obtain ⟨c,hc,cd⟩ := Finset.exists_mem_ne (two 2) d
      exact finish a b c d ha (sub hb) hc hd ⟨ba.symm,fun e => shared ⟨b,hb,e ▸ hc⟩,cd,da⟩
    · obtain ⟨a,ha,miss⟩ := Finset.not_subset.mp sub
      obtain ⟨d,hd,da⟩ := Finset.exists_mem_ne (two 3) a
      obtain ⟨c,hc,cd⟩ := Finset.exists_mem_ne (two 2) d
      obtain ⟨b,hb,bc⟩ := Finset.exists_mem_ne (two 1) c
      exact finish a b c d ha hb hc hd ⟨fun e => miss (e ▸ hb),bc,cd,da⟩
end SharpBounds

#print axioms SharpBounds.target_bound
