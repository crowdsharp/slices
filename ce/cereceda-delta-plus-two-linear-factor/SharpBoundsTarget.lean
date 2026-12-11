/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.CerecedaDeltaPlusTwoLinearFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : CerecedaDeltaPlusTwoLinearFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ce/cereceda-delta-plus-two-linear-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — (Delta + 2)-Coloring Single-Vertex Recoloring Diameter Factor (<= C * (Delta + 1) * n) (`cereceda-delta-plus-two-linear-factor`):
    Exact sharp constant C = 1 bounding the single-vertex Kempe/Glauber recoloring distance between any two proper (Delta + 2)-colorings by C * (Delta + 1) * n. -/
def CerecedaDeltaPlusTwoLinearFactorBound (C : ℝ) : Prop :=
  ∀ (n Δ : ℕ) (adj : Fin n → Fin n → Bool) (α β : Fin n → Fin (Δ + 2)),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card ≤ Δ) →
    (∀ u v : Fin n, adj u v = true → α u ≠ α v ∧ β u ≠ β v) →
    ∃ (T : ℕ) (seq : Fin (T + 1) → (Fin n → Fin (Δ + 2))),
      (T : ℝ) ≤ C * ((Δ : ℝ) + 1) * (n : ℝ) ∧
      seq ⟨0, by omega⟩ = α ∧
      seq ⟨T, by omega⟩ = β ∧
      (∀ t : Fin (T + 1), ∀ u v : Fin n, adj u v = true → seq t u ≠ seq t v) ∧
      (∀ t : Fin T, (Finset.univ.filter (fun u : Fin n => seq ⟨t.val + 1, by omega⟩ u ≠ seq ⟨t.val, by omega⟩ u)).card ≤ 1)

private def changed {n k : ℕ} (a b : Fin n → Fin k) : Finset (Fin n) :=
  Finset.univ.filter (fun i => b i ≠ a i)

private inductive Route {n k : ℕ} (Good : (Fin n → Fin k) → Prop) :
    (Fin n → Fin k) → (Fin n → Fin k) → ℕ → Prop
  | nil {a} (ha : Good a) : Route Good a a 0
  | step {a b c T} (ha : Good a) (hab : (changed a b).card ≤ 1)
      (r : Route Good b c T) : Route Good a c (T+1)

private theorem appendRoute {n k : ℕ} {Good : (Fin n → Fin k) → Prop}
    {a b c : Fin n → Fin k} {T U : ℕ} (r : Route Good a b T)
    (s : Route Good b c U) : Route Good a c (T+U) := by
  induction r with
  | nil ha => simpa using s
  | step ha hab r ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Route.step ha hab (ih s)

private theorem route_seq {n k : ℕ} {Good : (Fin n → Fin k) → Prop}
    {a b : Fin n → Fin k} {T : ℕ} (r : Route Good a b T) :
    ∃ seq : Fin (T+1) → (Fin n → Fin k),
      seq ⟨0,by omega⟩ = a ∧ seq ⟨T,by omega⟩ = b ∧
      (∀ i, Good (seq i)) ∧
      ∀ t : Fin T, (changed (seq ⟨t.val,by omega⟩) (seq ⟨t.val+1,by omega⟩)).card ≤ 1 := by
  induction r with
  | nil ha => exact ⟨fun _ => _,rfl,rfl,fun _ => ha,fun t => Fin.elim0 t⟩
  | @step a b c T ha hab r ih =>
    obtain ⟨tail,hzero,hlast,hgood,hmoves⟩ := ih
    let seq : Fin (T+1+1) → (Fin n → Fin k) := Fin.cons a tail
    refine ⟨seq,rfl,?_,?_,?_⟩
    · change tail ⟨T,by omega⟩ = c
      exact hlast
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact hgood j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (changed a (tail ⟨0,by omega⟩)).card ≤ 1
        rw [hzero]
        exact hab
      · change (changed (tail ⟨j.val,by omega⟩) (tail ⟨j.val+1,by omega⟩)).card ≤ 1
        exact hmoves j

theorem target_bound : CerecedaDeltaPlusTwoLinearFactorBound 1 := by
  intro n Δ adj α β hloop hsym hdeg hProper
  let Color := Fin (Δ+2)
  let State := Fin n → Color
  let Good (c : State) : Prop := ∀ u v, adj u v=true → c u ≠ c v
  let neigh (u : Fin n) := Finset.univ.filter (fun v => adj u v=true)
  have hα : Good α := fun u v h => (hProper u v h).1
  have hβ : Good β := fun u v h => (hProper u v h).2
  have two_ne (u v : Fin n) (h : adj u v=true) : u≠v := by
    rintro rfl
    rw [hloop] at h
    contradiction
  have update_good (c : State) (u : Fin n) (b : Color) (hg : Good c)
      (hb : ∀ v, adj u v=true → b≠c v) : Good (Function.update c u b) := by
    intro i j hij
    by_cases hi : i=u
    · subst i
      simpa only [Function.update_self,Function.update_of_ne (two_ne u j hij).symm] using hb j hij
    · by_cases hj : j=u
      · subst j
        have hv : adj u i=true := by rw [hsym]; exact hij
        simpa only [Function.update_of_ne hi,Function.update_self] using (hb i hv).symm
      · simpa only [Function.update_of_ne hi,Function.update_of_ne hj] using hg i j hij
  have update_one (c : State) (u : Fin n) (b : Color) :
      (changed c (Function.update c u b)).card ≤ 1 := by
    have hSub : changed c (Function.update c u b) ⊆ {u} := by
      intro i hi
      have hn := (Finset.mem_filter.mp hi).2
      by_contra! h
      have hie : i ≠ u := by simpa using h
      exact hn (Function.update_of_ne hie b c)
    simpa using Finset.card_le_card hSub
  have available (c : State) (v : Fin n) (avoid : Color) :
      ∃ b : Color, b≠avoid ∧ (∀ w, adj v w=true → b≠c w) := by
    let used := insert avoid ((neigh v).image c)
    have hdim : used.card ≤ Δ+1 :=
      (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right (Finset.card_image_le.trans (hdeg v)) 1)
    have hne : ∃ b : Color, b ∉ used := by
      by_contra! h
      have he : used = Finset.univ := Finset.eq_univ_of_forall h
      rw [he,Finset.card_univ] at hdim
      have hh : Δ+2 ≤ Δ+1 := by simpa [Color] using hdim
      omega
    obtain ⟨b,hb⟩ := hne
    refine ⟨b, ?_, ?_⟩
    · intro he
      apply hb
      rw [he]
      exact Finset.mem_insert_self _ _
    intro w hw he
    have hmem : w ∈ neigh v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
    apply hb
    rw [he]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hmem)
  let bad (u : Fin n) (c : State) :=
    Finset.univ.filter (fun v => adj u v=true ∧ c v=β u)
  have fixVertex (u : Fin n) (S : Finset (Fin n)) (B : ℕ) :
      ∀ c : State, Good c → (∀ v ∈ S, c v=β v) → (bad u c).card ≤ B →
        ∃ (d : State) (T : ℕ), Route Good c d T ∧ Good d ∧ T ≤ B+1 ∧
          d u=β u ∧ (∀ v ∈ S, d v=β v) := by
    have finish (c : State) (hc : Good c) (hfixed : ∀ v ∈ S, c v=β v)
        (hempty : bad u c=∅) :
        ∃ d : State, Route Good c d 1 ∧ Good d ∧ d u=β u ∧ (∀ v ∈ S, d v=β v) := by
      let d := Function.update c u (β u)
      have hav : ∀ v, adj u v=true → β u ≠ c v := by
        intro v hv he
        have hh : v ∈ bad u c := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,he.symm⟩
        rw [hempty] at hh
        exact (Finset.notMem_empty v) hh
      have hg : Good d := update_good c u (β u) hc hav
      refine ⟨d,Route.step hc (update_one c u (β u)) (Route.nil hg),hg,by simp [d],?_⟩
      intro v hv
      by_cases he : v=u
      · subst v
        simp [d]
      · simpa [d,Function.update_of_ne he] using hfixed v hv
    induction B with
    | zero =>
      intro c hc hf hb
      have h0 : bad u c=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
      obtain ⟨d,hr,hg,hu,hs⟩ := finish c hc hf h0
      exact ⟨d,1,hr,hg,le_rfl,hu,hs⟩
    | succ B ih =>
      intro c hc hf hb
      by_cases hempty : bad u c=∅
      · obtain ⟨d,hr,hg,hu,hs⟩ := finish c hc hf hempty
        exact ⟨d,1,hr,hg,by omega,hu,hs⟩
      · have hn : (bad u c).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨v,hv⟩ := hn
        obtain ⟨_,hAdj,hSame⟩ := Finset.mem_filter.mp hv
        have hnot : v ∉ S := by
          intro hS
          exact hβ u v hAdj (hSame.symm.trans (hf v hS))
        obtain ⟨color,hColor,hNeighbor⟩ := available c v (β u)
        let c' := Function.update c v color
        have hg : Good c' := update_good c v color hc hNeighbor
        have hf' (w : Fin n) (hw : w ∈ S) : c' w=β w := by
          have hne : w ≠ v := fun he => hnot (he ▸ hw)
          simpa only [c',Function.update_of_ne hne] using hf w hw
        have hbad : bad u c' = (bad u c).erase v := by
          ext w
          by_cases he : w=v
          · subst w
            simp [bad,c',hColor]
          · simp [bad,c',Function.update_of_ne he,he]
        have hb' : (bad u c').card ≤ B := by
          rw [hbad,Finset.card_erase_of_mem hv]
          omega
        obtain ⟨d,T,hr,hg',hT,hu,hs⟩ := ih c' hg hf' hb'
        exact ⟨d,T+1,Route.step hc (update_one c v color) hr,hg',by omega,hu,hs⟩
  have fixSet (S : Finset (Fin n)) : ∃ (d : State) (T : ℕ),
      Route Good α d T ∧ Good d ∧ T ≤ (Δ+1)*S.card ∧ (∀ v ∈ S, d v=β v) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨α,0,Route.nil hα,hα,by simp,by simp⟩
    | @insert u S hu ih =>
        obtain ⟨c,T,hr,hc,hT,hf⟩ := ih
        have hb : (bad u c).card ≤ Δ :=
          (Finset.card_le_card (fun v hv => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2.1⟩ :
            bad u c ⊆ neigh u)).trans (hdeg u)
        obtain ⟨d,U,hs,hg,hU,hdu,hf'⟩ := fixVertex u S Δ c hc hf hb
        refine ⟨d,T+U,appendRoute hr hs,hg,?_,?_⟩
        · rw [Finset.card_insert_of_notMem hu,Nat.mul_add,Nat.mul_one]
          exact Nat.add_le_add hT hU
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hS
          · exact hdu
          · exact hf' v hS
  obtain ⟨d,T,hr,_,hT,hf⟩ := fixSet Finset.univ
  have he : d=β := funext (fun v => hf v (Finset.mem_univ _))
  subst d
  obtain ⟨seq,h0,hEnd,hGood,hStep⟩ := route_seq hr
  simp only [Finset.card_univ,Fintype.card_fin] at hT
  exact ⟨T,seq,by simpa [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
    (show (T:ℝ) ≤ (((Δ+1)*n:ℕ):ℝ) by exact_mod_cast hT),h0,hEnd,hGood,hStep⟩

theorem coefficient_floor (C : ℝ) (h : CerecedaDeltaPlusTwoLinearFactorBound C) : 1 ≤ C := by
  let a : Fin 1 → Fin (0+2) := fun _ => 0
  let b : Fin 1 → Fin (0+2) := fun _ => 1
  have hn : a ≠ b := fun he => (by decide : (0:Fin 2) ≠ 1) (congrFun he 0)
  obtain ⟨T,s,hT,h₀,h₁,_,_⟩ := h 1 0 (fun _ _ => false) a b
    (fun _ => rfl) (fun _ _ => rfl) (by simp) (by simp)
  have hp : 1 ≤ T := by
    by_contra! ht
    have he : T=0 := by omega
    subst T
    exact hn (h₀.symm.trans h₁)
  have hReal : (1:ℝ) ≤ (T:ℝ) := by exact_mod_cast hp
  exact hReal.trans (by simpa using hT)

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
