import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Bregman3regular6x6PermanentCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Bregman3regular6x6PermanentCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/bregman-3regular-6x6-permanent-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bregman–Minc 3-Regular 6×6 Binary Matrix Maximum Permanent (perm(A) ≤ C = 36 vs. Row-Product 729) (`bregman-3regular-6x6-permanent-cap`):
    Exact maximum permanent C = 36 of a 6x6 binary matrix with row sums at most 3. -/
def Bregman3regular6x6PermanentCapBound (C : ℝ) : Prop :=
  ∀ A : Fin 6 → Fin 6 → ℕ,
    (∀ i j : Fin 6, A i j = 0 ∨ A i j = 1) →
    (∀ i : Fin 6, ∑ j : Fin 6, A i j ≤ 3) →
    (((∑ σ : Equiv.Perm (Fin 6), ∏ i : Fin 6, A i (σ i) : ℕ) : ℝ)) ≤ C

private noncomputable def rowWeight : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 99 / 70
  | _ => 20 / 11

private theorem weight_nonneg (n : ℕ) : 0 ≤ rowWeight n := by
  cases n with
  | zero => norm_num [rowWeight]
  | succ n =>
    cases n with
    | zero => norm_num [rowWeight]
    | succ n => cases n <;> norm_num [rowWeight]

private theorem weight_le (n : ℕ) : rowWeight n ≤ 20 / 11 := by
  cases n with
  | zero => norm_num [rowWeight]
  | succ n =>
    cases n with
    | zero => norm_num [rowWeight]
    | succ n => cases n <;> norm_num [rowWeight]

private theorem columnWeights {α : Type*} [DecidableEq α] (W : Finset α) (d : α → ℕ)
    (hW : W.card ≤ 3) (hd : ∀ i ∈ W, 1 ≤ d i ∧ d i ≤ 3)
    (h₃ : W.card = 3 → ∀ i ∈ W, d i = 3) :
    (∑ r ∈ W, ∏ i ∈ W.erase r, rowWeight (d i-1)) ≤ ∏ i ∈ W, rowWeight (d i) := by
  have casesCard : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 ∨ W.card = 3 := by omega
  rcases casesCard with h | h | h | h
  · rw [Finset.card_eq_zero.mp h]
    norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨ha₁,ha₃⟩ := hd a (Finset.mem_singleton_self _)
    simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, Finset.prod_singleton]
    interval_cases hda : d a <;> norm_num [rowWeight]
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨ha₁,ha₃⟩ := hd a (Finset.mem_insert_self _ _)
    obtain ⟨hb₁,hb₃⟩ := hd b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hea : ({a,b} : Finset α).erase a = {b} := by ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    have heb : ({a,b} : Finset α).erase b = {a} := by ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    rw [Finset.sum_pair hab, Finset.prod_pair hab, hea, heb, Finset.prod_singleton, Finset.prod_singleton]
    interval_cases hda : d a <;> interval_cases hdb : d b <;> norm_num [rowWeight]
  · obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp h
    have ha := h₃ h a (Finset.mem_insert_self _ _)
    have hb := h₃ h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hc := h₃ h c (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
    have hea : ({a,b,c} : Finset α).erase a = {b,c} := by simp [hab,hac]
    have heb : ({a,b,c} : Finset α).erase b = {a,c} := by ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    have hec : ({a,b,c} : Finset α).erase c = {a,b} := by ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    have hnot : a ∉ ({b,c} : Finset α) := by simp [hab,hac]
    rw [Finset.sum_insert hnot, Finset.sum_pair hbc, Finset.prod_insert hnot,
      Finset.prod_pair hbc, hea, heb, hec, Finset.prod_pair hbc, Finset.prod_pair hac,
      Finset.prod_pair hab, ha,hb,hc]
    norm_num [rowWeight]

private theorem chooseColumn {α : Type*} [DecidableEq α] (V C : Finset α)
    (A : α → Finset α) (hsize : V.card = C.card) (hC : C.Nonempty)
    (hA : ∀ i ∈ V, A i ⊆ C) (hcap : ∀ i ∈ V, (A i).card ≤ 3) :
    ∃ j ∈ C, (V.filter (fun i => j ∈ A i)).card ≤ 3 ∧
      ((V.filter (fun i => j ∈ A i)).card = 3 → ∀ i ∈ V, (A i).card = 3) := by
  let neighbors (j : α) := V.filter (fun i => j ∈ A i)
  have hc : ∑ j ∈ C, (neighbors j).card = ∑ i ∈ V, (A i).card := by
    calc
      _ = ∑ j ∈ C, ∑ i ∈ V, (if j ∈ A i then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_boole]
        rfl
      _ = ∑ i ∈ V, ∑ j ∈ C, (if j ∈ A i then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hA i hi)]
        rfl
  have hsum : ∑ i ∈ V, (3 : ℕ) = ∑ j ∈ C, (3 : ℕ) := by simp only [Finset.sum_const, hsize]
  by_cases hall : ∀ i ∈ V, (A i).card = 3
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image C (fun j => (neighbors j).card) hC
    refine ⟨j,hj,?_,fun _ => hall⟩
    by_contra! hn
    have ht := Finset.sum_lt_sum_of_nonempty hC (fun k hk => hn.trans_le (hmin k hk))
    have hv := Finset.sum_le_sum hcap
    rw [hc,← hsum] at ht
    omega
  · have hlt : ∑ i ∈ V, (A i).card < ∑ i ∈ V, (3 : ℕ) := by
      apply Finset.sum_lt_sum hcap
      by_contra! he
      exact hall (fun i hi => Nat.le_antisymm (hcap i hi) (he i hi))
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image C (fun j => (neighbors j).card) hC
    have hn : (neighbors j).card < 3 := by
      by_contra! hh
      have ht := Finset.sum_le_sum (fun k hk => hh.trans (hmin k hk))
      rw [hc,← hsum] at ht
      omega
    exact ⟨j,hj,hn.le,fun he => (hn.ne he).elim⟩

private theorem permanentFamily {n : ℕ} (k : ℕ) (V C : Finset (Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (A : Fin n → Finset (Fin n))
    (hV : V.card = k) (hC : C.card = k)
    (hA : ∀ i ∈ V, A i ⊆ C) (hcap : ∀ i ∈ V, (A i).card ≤ 3)
    (hsupp : ∀ σ ∈ S, ∀ i ∈ V, σ i ∈ A i)
    (hactive : ∀ σ ∈ S, ∀ i, i ∈ V ↔ σ i ∈ C)
    (hfixed : ∀ i ∉ V, ∀ σ ∈ S, ∀ τ ∈ S, σ i = τ i) :
    (S.card : ℝ) ≤ ∏ i ∈ V, rowWeight (A i).card := by
  classical
  induction k generalizing V C S A with
  | zero =>
    rw [Finset.card_eq_zero.mp hV, Finset.prod_empty]
    exact_mod_cast Finset.card_le_one.mpr fun a ha b hb =>
      Equiv.ext fun i => hfixed i (by simp only [Finset.card_eq_zero.mp hV, Finset.notMem_empty, not_false_eq_true]) a ha b hb
  | succ k ih =>
    obtain ⟨j,hj,hjcap,hj3⟩ := chooseColumn V C A (hV.trans hC.symm)
      (Finset.card_pos.mp (by omega)) hA hcap
    let W := V.filter (fun i => j ∈ A i)
    let d (i : Fin n) := (A i).card
    let rest := ∏ i ∈ V \ W, rowWeight (d i)
    have hWV : W ⊆ V := Finset.filter_subset _ _
    have hweights := columnWeights W d hjcap
      (fun i hi => ⟨Finset.card_pos.mpr ⟨j,(Finset.mem_filter.mp hi).2⟩, hcap i (hWV hi)⟩) (fun he i hi => hj3 he i (hWV hi))
    have hrest : 0 ≤ rest := Finset.prod_nonneg (fun i _ => weight_nonneg (d i))
    let sub (r : Fin n) := S.filter (fun σ => σ.symm j = r)
    have hsplit : S.card = ∑ r ∈ W, (sub r).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro σ hσ
      have hv : σ.symm j ∈ V := (hactive σ hσ _).mpr (by simpa only [Equiv.apply_symm_apply] using hj)
      exact Finset.mem_filter.mpr ⟨hv, by simpa only [Equiv.apply_symm_apply] using hsupp σ hσ _ hv⟩
    have hbranch (r : Fin n) (hr : r ∈ W) :
        (((sub r).card : ℕ) : ℝ) ≤ (∏ i ∈ W.erase r, rowWeight (d i-1)) * rest := by
      have hVr := hWV hr
      have hc := ih (V.erase r) (C.erase j) (sub r) (fun i => (A i).erase j)
        (by rw [Finset.card_erase_of_mem hVr, hV]; omega) (by rw [Finset.card_erase_of_mem hj, hC]; omega)
        (fun i hi => Finset.erase_subset_erase j (hA i (Finset.mem_of_mem_erase hi)))
        (fun i hi => (Finset.card_le_card (Finset.erase_subset _ _)).trans (hcap i (Finset.mem_of_mem_erase hi)))
        (by
          intro σ hσ i hi
          obtain ⟨hs,he⟩ := Finset.mem_filter.mp hσ
          have hrj : σ r = j := by rw [← he, Equiv.apply_symm_apply]
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase hi) (σ.injective (h.trans hrj.symm)),
            hsupp σ hs i (Finset.mem_of_mem_erase hi)⟩)
        (by
          intro σ hσ i
          obtain ⟨hs,he⟩ := Finset.mem_filter.mp hσ
          have hrj : σ r = j := by rw [← he, Equiv.apply_symm_apply]
          simp only [Finset.mem_erase, hactive σ hs i, ← hrj, σ.injective.ne_iff])
        (by
          intro i hi σ hσ τ hτ
          obtain ⟨hs,he⟩ := Finset.mem_filter.mp hσ
          obtain ⟨ht,hf⟩ := Finset.mem_filter.mp hτ
          by_cases hir : i = r
          · subst i
            exact (show σ r = j by rw [← he, Equiv.apply_symm_apply]).trans
              (show τ r = j by rw [← hf, Equiv.apply_symm_apply]).symm
          · exact hfixed i (fun h => hi (Finset.mem_erase.mpr ⟨hir,h⟩)) σ hs τ ht)
      have heW : V.erase r \ W.erase r = V \ W := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hir : i = r
        · subst i
          simp [hr]
        · simp [hir]
      have hfactor :
          (∏ i ∈ V.erase r, rowWeight ((A i).erase j).card) =
            (∏ i ∈ W.erase r, rowWeight (d i-1)) * rest := by
        calc
          _ = (∏ i ∈ W.erase r, rowWeight ((A i).erase j).card) *
              ∏ i ∈ V \ W, rowWeight ((A i).erase j).card := by
                rw [← heW, mul_comm, Finset.prod_sdiff (Finset.erase_subset_erase r hWV)]
          _ = _ := by
            congr 1
            · apply Finset.prod_congr rfl
              intro i hi
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2]
            · apply Finset.prod_congr rfl
              intro i hi
              obtain ⟨hiV,hiW⟩ := Finset.mem_sdiff.mp hi
              have hn : j ∉ A i := fun hh => hiW (Finset.mem_filter.mpr ⟨hiV,hh⟩)
              rw [Finset.erase_eq_of_notMem hn]
      exact hc.trans_eq hfactor
    rw [hsplit, Nat.cast_sum]
    calc
      _ ≤ ∑ r ∈ W, (∏ i ∈ W.erase r, rowWeight (d i-1)) * rest := Finset.sum_le_sum hbranch
      _ = (∑ r ∈ W, ∏ i ∈ W.erase r, rowWeight (d i-1)) * rest := (Finset.sum_mul ..).symm
      _ ≤ (∏ i ∈ W, rowWeight (d i)) * rest := mul_le_mul_of_nonneg_right hweights hrest
      _ = _ := by rw [mul_comm, Finset.prod_sdiff hWV]

theorem target_bound : Bregman3regular6x6PermanentCapBound (36) := by
  intro M hbin hrows
  classical
  let A (i : Fin 6) := Finset.univ.filter (fun j => M i j = 1)
  let S := (Finset.univ : Finset (Equiv.Perm (Fin 6))).filter (fun σ => ∀ i, M i (σ i) = 1)
  have hperm : (∑ σ : Equiv.Perm (Fin 6), ∏ i : Fin 6, M i (σ i)) = S.card := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin 6), (if ∀ i, M i (σ i) = 1 then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro σ _
        by_cases h : ∀ i, M i (σ i) = 1
        · rw [ite_eq_left h, Finset.prod_eq_one (fun i _ => h i)]
        · rw [ite_eq_right h]
          obtain ⟨i,hi⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) ((hbin i (σ i)).resolve_right hi)
      _ = S.card := by rw [Finset.sum_boole]; rfl
  have hcard (i : Fin 6) : (A i).card ≤ 3 := calc
    _ = ∑ j : Fin 6, (if M i j = 1 then 1 else 0 : ℕ) := by rw [Finset.sum_boole]; rfl
    _ = ∑ j, M i j := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hbin i j with hh | hh <;> simp only [hh, zero_ne_one, ite_false, ite_true]
    _ ≤ 3 := hrows i
  have hb := permanentFamily 6 Finset.univ Finset.univ S A (Finset.card_fin _) (Finset.card_fin _)
    (fun _ _ => Finset.subset_univ _) (fun i _ => hcard i)
    (fun σ hσ i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2 i⟩)
    (by simp) (by simp)
  have hp : (∏ i : Fin 6, rowWeight (A i).card) ≤ (20 / 11 : ℝ)^6 := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => weight_nonneg (A i).card)
        (fun i _ => weight_le (A i).card))
  have h : (S.card : ℝ) < 37 := (hb.trans hp).trans_lt (by norm_num)
  have hn : S.card < 37 := by exact_mod_cast h
  rw [hperm]
  exact_mod_cast (show S.card ≤ 36 by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
