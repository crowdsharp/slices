module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b48-ramsey-r-3-3-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `R(3, 3) ≤ C`:
    there exists `N ≤ C` such that every symmetric 2-coloring of `K_N` contains
    either a red `K_3` or a blue `K_3`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ C ∧
    ∀ c : Fin N → Fin N → Bool,
      (∀ i j : Fin N, c i j = c j i) →
      (∃ S : Finset (Fin N), S.card = 3 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∨
      (∃ T : Finset (Fin N), T.card = 3 ∧
        ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false)

theorem target_bound : target_pred (6) := by
  unfold target_pred
  refine ⟨6, by norm_num, ?_⟩
  intro c hs
  let Mono {β : Type} (d : (Fin 6) → (Fin 6) → β) (b : β) (S : Finset (Fin 6)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y = b
  have triple {β : Type} (d : (Fin 6) → (Fin 6) → β) (ds : ∀ x y, d x y = d y x)
      {a x y : (Fin 6)} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) (b : β)
      (hx : d a x = b) (hy : d a y = b) (h : d x y = b) :
      ({a,x,y} : Finset (Fin 6)).card = 3 ∧ Mono d b {a,x,y} := by
    refine ⟨?_, ?_⟩
    · simp [hax, hay, hxy]
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first | exact (huv rfl).elim | exact hx | exact hy | exact h | exact (ds _ _).trans hx | exact (ds _ _).trans hy | exact (ds _ _).trans h
  have r33 (d : (Fin 6) → (Fin 6) → Bool) (ds : ∀ x y, d x y = d y x)
      (U : Finset (Fin 6)) (hU : 6 ≤ U.card) :
      ∃ (b : Bool) (S : Finset (Fin 6)), S ⊆ U ∧ S.card = 3 ∧ Mono d b S := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let A := U.erase a
    have hA : 5 ≤ A.card := by
      change 5 ≤ (U.erase a).card
      rw [Finset.card_erase_of_mem ha]
      omega
    have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun x => d a x = true)
    let R := A.filter (fun x => d a x = true)
    let B := A.filter (fun x => ¬ d a x = true)
    change R.card + B.card = A.card at hsplit
    have select (b : Bool) (W : Finset (Fin 6)) (hW : 3 ≤ W.card) (hsub : W ⊆ A)
        (hc : ∀ x ∈ W, d a x = b) :
        ∃ (col : Bool) (S : Finset (Fin 6)), S ⊆ U ∧ S.card = 3 ∧ Mono d col S := by
      obtain ⟨S, hS, hCard⟩ := Finset.exists_subset_card_eq hW
      by_cases he : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ d x y = b
      · obtain ⟨x,hx,y,hy,hxy,hcol⟩ := he
        have mx := Finset.mem_erase.mp (hsub (hS hx))
        have my := Finset.mem_erase.mp (hsub (hS hy))
        refine ⟨b, {a,x,y}, ?_, triple d ds mx.1.symm my.1.symm hxy b
          (hc x (hS hx)) (hc y (hS hy)) hcol⟩
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ha
        · exact mx.2
        · exact my.2
      · refine ⟨!b, S, fun x hx => (Finset.mem_erase.mp (hsub (hS hx))).2, hCard, ?_⟩
        intro x hx y hy hxy
        have hn : d x y ≠ b := fun hc => he ⟨x,hx,y,hy,hxy,hc⟩
        cases b <;> cases h : d x y <;> simp_all
    by_cases hR : 3 ≤ R.card
    · exact select true R hR (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2)
    · apply select false B (by omega) (Finset.filter_subset _ _)
      intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      cases h : d a x <;> simp_all
  obtain ⟨b,S,_,hc,hm⟩ := r33 c hs Finset.univ (by decide)
  cases b
  · exact Or.inr ⟨S,hc,hm⟩
  · exact Or.inl ⟨S,hc,hm⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
