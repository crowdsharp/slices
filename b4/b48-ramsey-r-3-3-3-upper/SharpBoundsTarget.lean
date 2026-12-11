module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b48-ramsey-r-3-3-3-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3-color Ramsey number `R(3, 3, 3) ≤ C`:
    every symmetric 3-coloring of `K_N` (`N ≤ C`) contains a monochromatic triangle. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ C ∧
    ∀ c : Fin N → Fin N → Fin 3,
      (∀ i j : Fin N, c i j = c j i) →
      ∃ (col : Fin 3) (S : Finset (Fin N)), S.card = 3 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = col

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (17) := by
  unfold target_pred
  refine ⟨17,by norm_num,?_⟩
  intro c hs
  let Mono {β : Type} (d : (Fin 17) → (Fin 17) → β) (b : β) (S : Finset (Fin 17)) : Prop :=
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d x y = b
  have triple {β : Type} (d : (Fin 17) → (Fin 17) → β) (ds : ∀ x y, d x y = d y x)
      {a x y : (Fin 17)} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) (b : β)
      (hx : d a x = b) (hy : d a y = b) (h : d x y = b) :
      ({a,x,y} : Finset (Fin 17)).card = 3 ∧ Mono d b {a,x,y} := by
    refine ⟨?_, ?_⟩
    · simp [hax, hay, hxy]
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals first | exact (huv rfl).elim | exact hx | exact hy | exact h | exact (ds _ _).trans hx | exact (ds _ _).trans hy | exact (ds _ _).trans h
  have r33 (d : (Fin 17) → (Fin 17) → Bool) (ds : ∀ x y, d x y = d y x)
      (U : Finset (Fin 17)) (hU : 6 ≤ U.card) :
      ∃ (b : Bool) (S : Finset (Fin 17)), S ⊆ U ∧ S.card = 3 ∧ Mono d b S := by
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
    have select (b : Bool) (W : Finset (Fin 17)) (hW : 3 ≤ W.card) (hsub : W ⊆ A)
        (hc : ∀ x ∈ W, d a x = b) :
        ∃ (col : Bool) (S : Finset (Fin 17)), S ⊆ U ∧ S.card = 3 ∧ Mono d col S := by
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
  let U : Finset (Fin 17) := Finset.univ.erase 0
  let W (b : Fin 3) := U.filter (fun x => c 0 x = b)
  have hu : U.card = 16 := by decide
  have hf : U.card = ∑ b : Fin 3, (W b).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have someBig : ∃ b, 6 ≤ (W b).card := by
    by_contra h
    have hsmall (b : Fin 3) : (W b).card ≤ 5 := by
      have hb : ¬ 6 ≤ (W b).card := fun hi => h ⟨b,hi⟩
      omega
    have hL := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hsmall b)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hL
    omega
  obtain ⟨b,hb⟩ := someBig
  have nbr {x : Fin 17} (hx : x ∈ W b) : x ≠ 0 ∧ c 0 x = b :=
    ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩
  by_cases he : ∃ x ∈ W b, ∃ y ∈ W b, x ≠ y ∧ c x y = b
  · obtain ⟨x,hx,y,hy,hxy,hcol⟩ := he
    exact ⟨b,{0,x,y},triple c hs (nbr hx).1.symm (nbr hy).1.symm hxy b (nbr hx).2 (nbr hy).2 hcol⟩
  · let d (x y : Fin 17) := decide (c x y = b+1)
    have ds (x y : Fin 17) : d x y = d y x := by simp only [d, hs x y]
    obtain ⟨b',S,hS,hsc,hsm⟩ := r33 d ds (W b) hb
    have three : ∀ p q : Fin 3, p ≠ q → p ≠ q+1 → p = q+2 := by decide
    cases b'
    · refine ⟨b+2,S,hsc,?_⟩
      intro x hx y hy hxy
      have h1 : c x y ≠ b := fun h => he ⟨x,hS hx,y,hS hy,hxy,h⟩
      have h2 : c x y ≠ b+1 := of_decide_eq_false (hsm x hx y hy hxy)
      exact three _ _ h1 h2
    · exact ⟨b+1,S,hsc,fun x hx y hy hxy => of_decide_eq_true (hsm x hx y hy hxy)⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
