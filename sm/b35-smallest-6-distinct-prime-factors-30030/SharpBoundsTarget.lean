module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/b35-smallest-6-distinct-prime-factors-30030/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Smallest Positive Integer n With ω(n) ≥ 6 Distinct Prime Factors (6th Primorial P₆# = 30,030) (`min {n >= 1 : omega(n) >= 6} = C = 30030`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → (n : ℝ) < C → n.primeFactors.card < 6) ∧ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ C ∧ 6 ≤ n.primeFactors.card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (30030) := by
  unfold target_pred
  constructor
  · intro n hn hN
    have hsmall : n < 30030 := by exact_mod_cast hN
    by_contra! hsize
    obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq hsize
    let f := S.orderEmbOfFin hc
    have hp (i : Fin 6) : (f i).Prime := Nat.prime_of_mem_primeFactors (hS (S.orderEmbOfFin_mem hc i))
    have form (p : ℕ) (h : p.Prime) : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ 13 ≤ p := by
      by_cases h13 : 13≤p
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h13))))
      · have h2 := h.two_le
        have h12 : p≤12 := by omega
        interval_cases p <;> norm_num at h <;> decide
    have h0 : 2 ≤ f 0 := (hp 0).two_le
    have h1 : 3 ≤ f 1 := by
      have h := f.strictMono (by decide : (0:Fin 6) < 1)
      rcases form (f 1) (hp 1) with he | he | he | he | he | he <;> omega
    have h2 : 5 ≤ f 2 := by
      have h := f.strictMono (by decide : (1:Fin 6) < 2)
      rcases form (f 2) (hp 2) with he | he | he | he | he | he <;> omega
    have h3 : 7 ≤ f 3 := by
      have h := f.strictMono (by decide : (2:Fin 6) < 3)
      rcases form (f 3) (hp 3) with he | he | he | he | he | he <;> omega
    have h4 : 11 ≤ f 4 := by
      have h := f.strictMono (by decide : (3:Fin 6) < 4)
      rcases form (f 4) (hp 4) with he | he | he | he | he | he <;> omega
    have h5 : 13 ≤ f 5 := by
      have h := f.strictMono (by decide : (4:Fin 6) < 5)
      rcases form (f 5) (hp 5) with he | he | he | he | he | he <;> omega
    let q : Fin 6 → ℕ := ![2,3,5,7,11,13]
    have hQ (i : Fin 6) : q i ≤ f i := by fin_cases i <;> assumption
    have hP := Finset.prod_le_prod' (s := Finset.univ) (fun i _ => hQ i)
    have hq : (∏ i, q i) = 30030 := by decide
    rw [hq] at hP
    have hdivS : (∏ i, f i) ∣ n := by
      have eq : Finset.univ.map f.toEmbedding = S := S.map_orderEmbOfFin_univ hc
      have hd : (∏ p ∈ S, p) ∣ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ hS
      have he := dvd_trans hd (Nat.prod_primeFactors_dvd n)
      rw [← eq,Finset.prod_map] at he
      exact he
    exact (not_lt_of_ge (hP.trans (Nat.le_of_dvd (by omega) hdivS))) hsmall
  · refine ⟨30030,by decide,by norm_num,?_⟩
    norm_num [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat, List.toFinset_cons,List.toFinset_nil,
      Finset.card_insert_of_notMem,Finset.card_empty,Finset.mem_insert,Finset.notMem_empty]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
