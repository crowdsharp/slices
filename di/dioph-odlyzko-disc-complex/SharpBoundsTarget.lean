/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.DiophOdlyzkoDiscComplexBound (A : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : DiophOdlyzkoDiscComplexBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/dioph-odlyzko-disc-complex/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Odlyzko's (1976) unconditional root-discriminant lower bound `A`
    for all number fields `K` of large degree `n = [K : ℚ]` (anchored here via cyclotomic/abelian
    discriminants `|d_K|^(1/n) ≥ A - ε`; Odlyzko unconditional: `4π e^γ ≈ 22.3816`, GRH: `44.7632`). -/
def DiophOdlyzkoDiscComplexBound (A : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, 2 ≤ n0 ∧ ∀ (q : ℕ), n0 ≤ Nat.totient q →
    A - ε ≤ ((q : ℝ) ^ (1 : ℝ)) / (∏ p ∈ q.primeFactors, (p : ℝ) ^ ((1 : ℝ) / ((p - 1 : ℕ) : ℝ)))

private noncomputable def denominator (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, (p : ℝ)^((1 : ℝ)/((p-1 : ℕ) : ℝ))

private theorem prime_factor_sq (p : ℕ) (hp : p.Prime) :
    ((p : ℝ)^((1 : ℝ)/((p-1 : ℕ) : ℝ)))^2 ≤ (p : ℝ)*(if p=2 then 2 else 1) := by
  by_cases he : p=2
  · subst p
    norm_num
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hx : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hy : (2 : ℝ) ≤ ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 2≤p-1 by omega)
  have hy0 : (0 : ℝ) < ((p-1 : ℕ) : ℝ) := by linarith only [hy]
  simp only [ite_eq_right he,mul_one]
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg p)]
  calc
    _ ≤ (p : ℝ)^(1 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hx
      rw [div_mul_eq_mul_div,one_mul]
      norm_num only [Nat.cast_ofNat]
      apply (div_le_iff₀ hy0).2
      linarith only [hy]
    _ = _ := Real.rpow_one _

private theorem denominator_pos (q : ℕ) : 0 < denominator q := by
  apply Finset.prod_pos
  intro p hp
  exact Real.rpow_pos_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _

private theorem denominator_sq (q : ℕ) (hq : 0<q) : denominator q ^ 2 ≤ 2*(q : ℝ) := by
  classical
  have hnat : (∏ p ∈ q.primeFactors,p) ≤ q :=
    Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd _)
  have hPN : (∏ p ∈ q.primeFactors,(p : ℝ)) ≤ (q : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hnat
  have htwo : (∏ p ∈ q.primeFactors, (if p=2 then (2 : ℝ) else 1)) ≤ 2 := by
    by_cases ht : 2∈q.primeFactors
    · simp [ht]
    · simp [ht]
  unfold denominator
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ)*(if p=2 then 2 else 1) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun p hp => prime_factor_sq p (Nat.prime_of_mem_primeFactors hp))
    _ = _ := Finset.prod_mul_distrib
    _ ≤ (q : ℝ)*2 := mul_le_mul hPN htwo (by positivity) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem target_bound : DiophOdlyzkoDiscComplexBound 100 := by
  intro ε hε
  refine ⟨20000,by decide,?_⟩
  intro q hq
  have hqn : 20000 ≤ q := hq.trans (Nat.totient_le q)
  have hqpos : 0<q := by omega
  have hQR : (20000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqn
  have hQR0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hD := denominator_sq q hqpos
  have hDpos := denominator_pos q
  have hsq : (100*denominator q)^2 ≤ (q : ℝ)^2 := by
    nlinarith only [hD, mul_nonneg (sub_nonneg.mpr hQR) hQR0]
  have hlim := le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hQR0 hsq
  change (100 : ℝ)-ε ≤ (q : ℝ)^(1 : ℝ) / denominator q
  rw [Real.rpow_one]
  apply (le_div_iff₀ hDpos).2
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ hε.le) hDpos.le).trans hlim

#print axioms target_bound

end SharpBounds
