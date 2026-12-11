import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Universal Convex Weight C on (Δ + 1) vs. ω in χ(G) ≤ ⌈C(Δ + 1) + (1 − C)ω⌉ (Greedy C = 1 → Reed C = 1/2) (`greedy-coloring-delta-plus-one-factor`):
    Universal convex-combination weight C in [1/2, 1] bounding chi(G) <= ceil(C*(Delta+1) + (1-C)*omega). -/
def GreedyColoringDeltaPlusOneFactorBound (C : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ C ∧ C ≤ 1 ∧
  ∀ (n Δ ω K_col : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n → 1 ≤ ω →
    C * ((Δ + 1 : ℕ) : ℝ) + (1 - C) * (ω : ℝ) ≤ (K_col : ℝ) →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card ≤ Δ) →
    (∀ K : Finset (Fin n), (∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) → K.card ≤ ω) →
    ∃ c : Fin n → Fin K_col,
      ∀ u v : Fin n, adj u v = true → c u ≠ c v

end SharpBounds

namespace SharpBounds
private theorem colorWithLists {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (R : V → V → Prop) (symm : ∀ {u v}, R u v → R v u)
    (neighbors : V → Finset V) (contains : ∀ {u v}, R u v → v ∈ neighbors u)
    (small : ∀ u, (neighbors u).card < k+1) :
    ∃ f : V → Fin (k+1), ∀ u v, u ≠ v → R u v → f u ≠ f v := by
  classical
  have partialColor (S : Finset V) : ∃ f : V → Fin (k+1),
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v → f u ≠ f v := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp⟩
    | @insert w S hw ih =>
      obtain ⟨f,hf⟩ := ih
      have hcard : ((neighbors w).image f).card < (Finset.univ : Finset (Fin (k+1))).card := by
        simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_image_le.trans_lt (small w)
      obtain ⟨c,_,unused⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      have fresh {v} (h : R w v) : c ≠ f v := fun he =>
        unused (he ▸ Finset.mem_image_of_mem f (contains h))
      refine ⟨Function.update f w c,?_⟩
      intro u hu v hv hne h
      by_cases eu : u = w
      · subst u
        simpa [Function.update_of_ne hne.symm] using fresh h
      · by_cases ev : v = w
        · subst v
          simpa [Function.update_of_ne eu] using (fresh (symm h)).symm
        · simpa [Function.update_of_ne eu,Function.update_of_ne ev] using
            hf u ((Finset.mem_insert.mp hu).resolve_left eu) v ((Finset.mem_insert.mp hv).resolve_left ev) hne h
  obtain ⟨f,h⟩ := partialColor Finset.univ
  exact ⟨f,fun u v => h u (Finset.mem_univ _) v (Finset.mem_univ _)⟩


theorem target_bound : GreedyColoringDeltaPlusOneFactorBound (1) := by
  refine ⟨by norm_num,le_rfl,?_⟩
  intro n Δ ω K adj hn hω hbudget hl hs hd hcl
  have hk : Δ+1 ≤ K := by exact_mod_cast (show ((Δ+1:ℕ):ℝ) ≤ K by simpa using hbudget)
  let neighbors (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  obtain ⟨f,hf⟩ := colorWithLists (k := Δ) (fun u v => adj u v = true)
    (fun {u v} h => (hs v u).trans h) neighbors (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    (fun u => Nat.lt_succ_of_le (hd u))
  refine ⟨fun u => (f u).castLE hk, ?_⟩
  intro u v huv e
  have hn : u ≠ v := by rintro rfl; rw [hl] at huv; contradiction
  exact hf u v hn huv (Fin.ext (congrArg (fun i : Fin K => i.val) e))

end SharpBounds

#print axioms SharpBounds.target_bound
