/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-2sat-krom-implication-scc-duality`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-2sat-krom-implication-scc-duality/ (exclude .lake/) -/

import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Aspvall–Plass–Tarjan 2-SAT Krom Implication-Graph Reachability Duality Theorem (`summit-2sat-krom-implication-scc-duality`):
    A 2-CNF Boolean formula Φ over n variables is satisfiable iff NO variable x_i lies in the same Strongly Connected Component as its negation ¬x_i in the 2n-vertex skew-symmetric implication graph G_Φ (where clause (ℓ₁ ∨ ℓ₂) adds directed arcs ¬ℓ₁ → ℓ₂ and ¬ℓ₂ → ℓ₁)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-2sat-krom-implication-scc-duality/`. -/
def target_conjecture : Prop :=
  -- Formalizes 2-SAT Implication-Graph Duality over 2n literals Fin n × Bool (true = x_i, false = ¬x_i):
  ∀ (n m : ℕ) (c₁ c₂ : Fin m → Fin n × Bool),
    let neg : Fin n × Bool → Fin n × Bool := fun lit => (lit.1, !lit.2)
    let evalLit : (Fin n → Bool) → Fin n × Bool → Bool := fun σ lit => (σ lit.1 == lit.2)
    let step : Fin n × Bool → Fin n × Bool → Prop :=
      fun u v => ∃ r : Fin m, (u = neg (c₁ r) ∧ v = c₂ r) ∨ (u = neg (c₂ r) ∧ v = c₁ r)
    ((∃ σ : Fin n → Bool, ∀ r : Fin m, evalLit σ (c₁ r) = true ∨ evalLit σ (c₂ r) = true) ↔
     (∀ i : Fin n, ¬ (Relation.ReflTransGen step (i, true) (i, false) ∧
                      Relation.ReflTransGen step (i, false) (i, true))))

/- @donor: finite-involutive-reachability-choice | A finite implication relation admits a closed choice of one literal from each opposite pair. -/
private theorem closed_choice {V : Type*} [Fintype V] (opp : V → V)
    (hop : Function.Involutive opp) (r : V → V → Prop) (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) (hrev : ∀ {a b}, r a b → r (opp b) (opp a))
    (hsep : ∀ a, ¬ (r a (opp a) ∧ r (opp a) a)) :
    ∃ T : Finset V, (∀ {a b}, a ∈ T → r a b → b ∈ T) ∧ (∀ a, a ∈ T ↔ opp a ∉ T) := by
  classical
  let Good (T : Finset V) : Prop :=
    (∀ {a b}, a ∈ T → r a b → b ∈ T) ∧ (∀ a, a ∈ T → opp a ∉ T)
  let ok : Finset (Finset V) := Finset.univ.filter Good
  have hOk : ∅ ∈ ok := by simp [ok, Good]
  obtain ⟨T,hT,hmax⟩ := ok.exists_max_image Finset.card ⟨∅,hOk⟩
  have hTgood : Good T := (Finset.mem_filter.mp hT).2
  refine ⟨T,hTgood.1,?_⟩
  intro a
  refine ⟨hTgood.2 a,?_⟩
  intro ha
  by_contra ha'
  have hselect : ∃ u, (u ∉ T ∧ opp u ∉ T) ∧ ¬ r u (opp u) := by
    by_cases hr : r a (opp a)
    · refine ⟨opp a, ⟨ha, by simpa only [hop a] using ha'⟩, ?_⟩
      rw [hop]
      exact fun h => hsep a ⟨hr,h⟩
    · exact ⟨a,⟨ha',ha⟩,hr⟩
  obtain ⟨u,⟨hu,hou⟩,hru⟩ := hselect
  let T' := T ∪ Finset.univ.filter (r u)
  have hg : Good T' := by
    have hm (v : V) : v ∈ T' ↔ v ∈ T ∨ r u v := by simp [T']
    constructor
    · intro v w hv hvw
      exact (hm w).2 ((hm v).1 hv |>.imp (fun h => hTgood.1 h hvw) (fun h => htrans _ _ _ h hvw))
    · intro v hv hv'
      rcases (hm v).1 hv with hvt | huv
      · rcases (hm (opp v)).1 hv' with hvo | huvo
        · exact hTgood.2 v hvt hvo
        · exact hou (hTgood.1 hvt (by simpa only [hop v] using hrev huvo))
      · rcases (hm (opp v)).1 hv' with hvo | huvo
        · exact hou (hTgood.1 hvo (hrev huv))
        · exact hru (htrans _ _ _ huv (by simpa only [hop v] using hrev huvo))
  have hT' : T' ∈ ok := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  have hsub : T ⊂ T' := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,?_⟩
    intro heq
    have hm : u ∈ T' := by simp [T', hrefl u]
    exact hu (heq ▸ hm)
  exact (not_lt_of_ge (hmax T' hT')) (Finset.card_lt_card hsub)

example : ∃ T : Finset Bool, ∀ b, b ∈ T ↔ (!b) ∉ T := by
  have hflip : Function.Involutive Bool.not := by intro b; cases b <;> rfl
  have hsep (b : Bool) : ¬(b = (!b) ∧ (!b) = b) := by cases b <;> decide
  obtain ⟨T,_,h⟩ := closed_choice Bool.not hflip Eq (fun _ => rfl)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂) (fun h => congrArg Bool.not h.symm) hsep
  exact ⟨T,h⟩
/- @end_donor -/

theorem target_theorem : target_conjecture := by
  classical
  intro n m c₁ c₂
  let neg : Fin n × Bool → Fin n × Bool := fun lit => (lit.1, !lit.2)
  let ev : (Fin n → Bool) → Fin n × Bool → Bool := fun σ lit => (σ lit.1 == lit.2)
  let step : Fin n × Bool → Fin n × Bool → Prop := fun u v =>
    ∃ r : Fin m, (u = neg (c₁ r) ∧ v = c₂ r) ∨ (u = neg (c₂ r) ∧ v = c₁ r)
  let Reach := Relation.ReflTransGen step
  change ((∃ σ : Fin n → Bool, ∀ r : Fin m, ev σ (c₁ r) = true ∨ ev σ (c₂ r) = true) ↔
    (∀ i : Fin n, ¬ (Reach (i,true) (i,false) ∧ Reach (i,false) (i,true))))
  have hop : Function.Involutive neg := by rintro ⟨i,b⟩; cases b <;> rfl
  have heval (σ : Fin n → Bool) (a : Fin n × Bool) : ev σ (neg a) = true ↔ ev σ a ≠ true := by
    rcases a with ⟨i,b⟩
    cases b <;> cases h : σ i <;> simp [ev,neg,h]
  have hflip {a b} (h : step a b) : step (neg b) (neg a) := by
    obtain ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    · exact ⟨i,Or.inr ⟨rfl,hop _⟩⟩
    · exact ⟨i,Or.inl ⟨rfl,hop _⟩⟩
  have hcontr {a b} (h : Reach a b) : Reach (neg b) (neg a) := by
    induction h with
    | refl => exact .refl
    | tail _ hh ih => exact (Relation.ReflTransGen.single (hflip hh)).trans ih
  constructor
  · rintro ⟨σ,hσ⟩ i ⟨h₁,h₂⟩
    have hstep {a b} (h : step a b) (ha : ev σ a = true) : ev σ b = true := by
      obtain ⟨j,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
      · exact (hσ j).resolve_left ((heval σ _).1 ha)
      · exact (hσ j).resolve_right ((heval σ _).1 ha)
    have hreach {a b} (h : Reach a b) (ha : ev σ a = true) : ev σ b = true := by
      induction h with
      | refl => exact ha
      | tail _ hh ih => exact hstep hh ih
    have hc := heval σ (i,true)
    change ev σ (i,false) = true ↔ ev σ (i,true) ≠ true at hc
    by_cases j : ev σ (i,true) = true
    · exact (hc.1 (hreach h₁ j)) j
    · exact j (hreach h₂ (hc.2 j))
  · intro hs
    have hsep (a : Fin n × Bool) : ¬ (Reach a (neg a) ∧ Reach (neg a) a) := by
      rcases a with ⟨i,b⟩
      cases b with
      | false => exact fun h => hs i ⟨h.2,h.1⟩
      | true => exact hs i
    obtain ⟨T,hT,htot⟩ := closed_choice neg hop Reach (fun _ => .refl)
      (fun _ _ _ a b => a.trans b) (fun h => hcontr h) hsep
    let σ (i : Fin n) := decide ((i,true) ∈ T)
    have hval (a : Fin n × Bool) : ev σ a = true ↔ a ∈ T := by
      rcases a with ⟨i,b⟩
      cases b with
      | false => simpa [ev,σ,neg] using (htot (i,false)).symm
      | true => simp [ev,σ]
    refine ⟨σ,fun j => ?_⟩
    by_cases hh : c₁ j ∈ T
    · exact Or.inl ((hval _).2 hh)
    · have hneg : neg (c₁ j) ∈ T := (htot _).2 (by rw [hop (c₁ j)]; exact hh)
      exact Or.inr ((hval _).2 (hT hneg (.single ⟨j,Or.inl ⟨rfl,rfl⟩⟩)))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
