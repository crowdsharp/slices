/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Unsat2cnfDistinctLitsMinClausesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Unsat2cnfDistinctLitsMinClausesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/un/unsat-2cnf-distinct-lits-min-clauses/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimum Number of Distinct-Variable 2-CNF Clauses Required for Unsatisfiability (m_min = C = 4) (`unsat-2cnf-distinct-lits-min-clauses`):
    Exact minimum number of proper 2-CNF clauses C = 4 required for unsatisfiability. -/
def Unsat2cnfDistinctLitsMinClausesBound (C : ℝ) : Prop :=
  C ≤ 4 ∧
  ∀ (n m : ℕ) (c₁ c₂ : Fin m → Fin n × Bool),
    (∀ r : Fin m, (c₁ r).1 ≠ (c₂ r).1) →
    (¬ ∃ σ : Fin n → Bool, ∀ r : Fin m, ((σ (c₁ r).1 == (c₁ r).2) = true) ∨ ((σ (c₂ r).1 == (c₂ r).2) = true)) →
    C ≤ (m : ℝ)

private theorem bool_sum (f : Bool → ℕ) : ∑ x : Bool, f x=f true+f false := by
  rw [Fintype.univ_bool,Finset.sum_insert (by decide),Finset.sum_singleton]

private theorem count_fixed {n : ℕ} (i j : Fin n) (hne : i≠j) (a b : Bool) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun σ => σ i≠a ∧ σ j≠b)).card = 2^(n-2) := by
  classical
  let f (k : Fin n) (v : Bool) : ℕ :=
    if k=i then (if v≠a then 1 else 0) else if k=j then (if v≠b then 1 else 0) else 1
  let w (k : Fin n) := ∑ v : Bool, f k v
  let T := ((Finset.univ : Finset (Fin n)).erase i).erase j
  have hi : w i=1 := by rw [show w i=∑ v : Bool, f i v from rfl,bool_sum]; cases a <;> simp [f]
  have hj : w j=1 := by
    rw [show w j=∑ v : Bool, f j v from rfl,bool_sum]
    cases b <;> simp [f,Ne.symm hne]
  have hk (k : Fin n) (hk : k∈T) : w k=2 := by
    have hj' := (Finset.mem_erase.mp hk).1
    have hi' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [show w k=∑ v : Bool, f k v from rfl,bool_sum]
    simp [f,hi',hj']
  have he (σ : Fin n → Bool) :
      (if σ i≠a ∧ σ j≠b then (1:ℕ) else 0) = ∏ k : Fin n, f k (σ k) := by
    by_cases ha : σ i≠a
    · by_cases hb : σ j≠b
      · rw [ite_eq_left ⟨ha,hb⟩]
        symm
        apply Finset.prod_eq_one
        intro k _
        by_cases hki : k=i
        · subst k; simp [f,ha]
        · by_cases hkj : k=j
          · subst k; simp [f,hki,hb]
          · simp [f,hki,hkj]
      · rw [ite_eq_right (fun h => hb h.2)]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [f,Ne.symm hne,hb])
    · rw [ite_eq_right (fun h => ha h.1)]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,ha])
  calc
    _ = ∑ σ : Fin n → Bool, ∏ k : Fin n, f k (σ k) := by
      trans ∑ σ : Fin n → Bool, if σ i≠a ∧ σ j≠b then (1:ℕ) else 0
      · exact (Finset.sum_boole (R:=ℕ) _ Finset.univ).symm
      · exact Finset.sum_congr rfl (fun σ _ => he σ)
    _ = ∏ k : Fin n, w k := (Fintype.prod_sum f).symm
    _ = ∏ k ∈ T, w k := by
      rw [← Finset.prod_erase_mul Finset.univ w (Finset.mem_univ i),hi,mul_one]
      have hjmem : j∈(Finset.univ : Finset (Fin n)).erase i := by simp [Ne.symm hne]
      rw [← Finset.prod_erase_mul _ w hjmem,hj,mul_one]
    _ = _ := by
      rw [Finset.prod_congr rfl hk,Finset.prod_const]
      congr 1
      rw [Finset.card_erase_of_mem (by simp [Ne.symm hne] : j ∈ (Finset.univ : Finset (Fin n)).erase i),
        Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      omega

private theorem count_good (n m : ℕ) (c₁ c₂ : Fin m → Fin n × Bool) (hn : 2≤n)
    (hd : ∀ r, (c₁ r).1 ≠ (c₂ r).1) :
    ∃ σ : Fin n → Bool, 3*m ≤ 4*((Finset.univ.filter (fun r : Fin m =>
      (σ (c₁ r).1 == (c₁ r).2)=true ∨ (σ (c₂ r).1 == (c₂ r).2)=true)).card) := by
  classical
  let bad (σ : Fin n → Bool) (r : Fin m) := σ (c₁ r).1≠(c₁ r).2 ∧ σ (c₂ r).1≠(c₂ r).2
  let B (σ : Fin n → Bool) := (Finset.univ.filter (bad σ)).card
  have hsum : (∑ σ : Fin n → Bool, B σ) = m*2^(n-2) := by
    calc
      _ = ∑ σ : Fin n → Bool, ∑ r : Fin m, if bad σ r then (1:ℕ) else 0 :=
        Finset.sum_congr rfl (fun σ _ => (Finset.sum_boole (R:=ℕ) _ Finset.univ).symm)
      _ = ∑ r : Fin m, ∑ σ : Fin n → Bool, if bad σ r then (1:ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_boole,Nat.cast_id]
        have he (r : Fin m) : (Finset.univ.filter (fun σ => bad σ r)).card=2^(n-2) :=
          count_fixed (c₁ r).1 (c₂ r).1 (hd r) (c₁ r).2 (c₂ r).2
        simp [he]
  have exists_low : ∃ σ : Fin n → Bool, 4*B σ≤m := by
    by_contra! hall
    have hh : (∑ _σ : Fin n → Bool, m) < ∑ σ : Fin n → Bool, 4*B σ :=
      Finset.sum_lt_sum (fun σ _ => (hall σ).le)
        ⟨fun _ => false,Finset.mem_univ _,hall (fun _=>false)⟩
    rw [← Finset.mul_sum,hsum] at hh
    have hcard : Fintype.card (Fin n → Bool) = 2^n := by simp [Fintype.card_bool]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hh
    have he : (2:ℕ)^n=4*2^(n-2) := by
      rw [show n=2+(n-2) by omega,pow_add]
      norm_num
    rw [he] at hh
    have he' : (4*2^(n-2))*m = 4*(m*2^(n-2)) := by ring
    exact (not_lt_of_ge he'.ge) hh
  obtain ⟨σ,hσ⟩ := exists_low
  refine ⟨σ,?_⟩
  have hs := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin m))) (p:=bad σ)
  have hp (r : Fin m) : (¬ bad σ r) ↔
      (σ (c₁ r).1 == (c₁ r).2)=true ∨ (σ (c₂ r).1 == (c₂ r).2)=true := by
    simp only [bad,beq_iff_eq,not_and,not_not]
    tauto
  simp only [hp,Finset.card_univ,Fintype.card_fin] at hs
  change B σ + _ = m at hs
  omega

theorem target_bound : Unsat2cnfDistinctLitsMinClausesBound 4 := by
  refine ⟨le_rfl,?_⟩
  intro n m c₁ c₂ hd hu
  have hm : 1≤m := by
    by_contra! h
    have hm0 : m=0 := by omega
    subst m
    exact hu ⟨fun _=>false,fun r=>r.elim0⟩
  have hn : 2≤n := by
    by_contra! h
    let r : Fin m := ⟨0,by omega⟩
    interval_cases n
    · exact (c₁ r).1.elim0
    · exact hd r (Subsingleton.elim _ _)
  obtain ⟨σ,hσ⟩ := count_good n m c₁ c₂ hn hd
  let A := Finset.univ.filter (fun r : Fin m =>
    (σ (c₁ r).1 == (c₁ r).2)=true ∨ (σ (c₂ r).1 == (c₂ r).2)=true)
  have hlt : A.card < m := by
    by_contra! h
    have he : A=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simpa using h)
    apply hu
    refine ⟨σ,?_⟩
    intro r
    have hr : r∈A := he.symm ▸ Finset.mem_univ r
    exact (Finset.mem_filter.mp hr).2
  change 3*m≤4*A.card at hσ
  exact_mod_cast (show 4≤m by omega)

theorem coefficient_ceiling (C : ℝ) (h : Unsat2cnfDistinctLitsMinClausesBound C) : C ≤ 4 := h.1

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
