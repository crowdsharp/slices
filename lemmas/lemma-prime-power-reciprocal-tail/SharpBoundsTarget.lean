/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-prime-power-reciprocal-tail/ -/

import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Divisors

namespace CrowdSharp.Lemmas

open Finset Set

/-- Elementary explicit tail bound for reciprocal prime powers `k ≥ 2`:
    for every integer `N ≥ 2` and `k ≥ 2`, `∑'_{p > N} p^{-k} ≤ ((k - 1) * (N - 1)^{k-1})⁻¹`
    (with finite-window telescoping form valid for all `M > N`). -/
def prime_power_reciprocal_tail_spec : Prop :=
  ∀ (k N M : ℕ), 2 ≤ k → 2 ≤ N → N ≤ M →
    (∑ p ∈ (Finset.Ioc N M).filter Nat.Prime, ((p : ℝ) ^ k)⁻¹) ≤
      (((k - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ) ^ (k - 1))⁻¹

theorem target_lemma : prime_power_reciprocal_tail_spec := by
  intro k N M hk hN hNM
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hs : 0 < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMp : 0 < (M : ℝ) := hNp.trans_le (by exact_mod_cast hNM)
  let f (x : ℝ) := x ^ (-(s + 1 : ℝ))
  have hval (i : ℕ) : f i = ((i : ℝ) ^ (s+1))⁻¹ := by
    dsimp [f]
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  have ha : AntitoneOn f (Set.Icc (N : ℝ) M) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (hNp.trans_le ha.1) hab (by linarith)
  have hsum := ha.sum_le_integral_Ico hNM
  rw [Finset.sum_Ico_add' (fun n : ℕ => f n) N M 1, Finset.Ico_add_one_add_one_eq_Ioc] at hsum
  simp_rw [hval] at hsum
  have hInt : (∫ x in (N : ℝ)..M, f x) = (((N : ℝ)^s)⁻¹ - ((M : ℝ)^s)⁻¹) / s := by
    dsimp [f]
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by exact_mod_cast hNM)]
      exact fun h => hNp.not_ge h.1⟩), show -(s + 1 : ℝ) + 1 = -s by ring,
      Real.rpow_neg hNp.le, Real.rpow_neg hMp.le, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [hInt] at hsum
  simp only [Nat.succ_sub_one]
  calc
    _ ≤ ∑ p ∈ Finset.Ioc N M, ((p : ℝ) ^ (s+1))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := hsum
    _ ≤ ((N : ℝ)^s)⁻¹ / s := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hs.le
    _ ≤ _ := by
      rw [mul_inv_rev, div_eq_mul_inv]
      gcongr
      · exact pow_pos (by exact_mod_cast (by omega : 0 < N - 1)) _
      · exact_mod_cast Nat.sub_le N 1

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
