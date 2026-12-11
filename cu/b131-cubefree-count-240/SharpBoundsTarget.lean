module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cu/b131-cubefree-count-240/ (exclude .lake/) -/


namespace SharpBounds

/-- Cubefree Integer Count Q₃(240) ≥ C (Exact 202) (Cubefree density checkpoint Q₃(240)/240 ≈ 0.8417 (vs 1/ζ(3) ≈ 0.8319)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun m => ∀ p ∈ m.primeFactors, ¬(p ^ 3 ∣ m)) (Finset.Icc 1 240)).card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (202) := by
  unfold target_pred
  let s := (Finset.Icc 1 240).filter (fun m : ℕ => ¬8 ∣ m ∧ ¬27 ∣ m ∧ ¬125 ∣ m)
  have hs : s ⊆ Finset.filter (fun m => ∀ p ∈ m.primeFactors, ¬(p ^ 3 ∣ m)) (Finset.Icc 1 240) := by
    intro m hm
    obtain ⟨hmI, hm8, hm27, hm125⟩ := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Icc.mp hmI).1
    have hmmax := (Finset.mem_Icc.mp hmI).2
    refine Finset.mem_filter.mpr ⟨hmI, ?_⟩
    intro p hp hd
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hlow := hprime.two_le
    have hdmax := Nat.le_of_dvd hmpos hd
    have hupp : p ≤ 6 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left (show 7 ≤ p by omega) 3
      omega
    interval_cases p
    · exact hm8 hd
    · exact hm27 hd
    · norm_num at hprime
    · exact hm125 hd
    · norm_num at hprime
  have hc : s.card = 202 := by rfl
  have hbound := Finset.card_le_card hs
  rw [hc] at hbound
  have hr : (202 : ℝ) ≤ ((Finset.filter (fun m => ∀ p ∈ m.primeFactors, ¬(p ^ 3 ∣ m)) (Finset.Icc 1 240)).card : ℝ) := by exact_mod_cast hbound
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
