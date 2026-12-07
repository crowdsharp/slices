/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-chebyshev-theta-to-psi/ -/

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace CrowdSharp.Lemmas

/-- Chebyshev θ(x) = ∑_{p ≤ x} log p and ψ(x) = ∑_{n ≤ x} Λ(n) differ by ∑_{k ≥ 2} θ(x^{1/k}). -/
noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)

noncomputable def chebyshevPsi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n

def chebyshev_theta_to_psi_spec : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    chebyshevPsi x - chebyshevTheta x =
      ∑ k ∈ Finset.Icc 2 (Nat.log 2 (Nat.floor x)), chebyshevTheta (x ^ ((1 : ℝ) / (k : ℝ)))

theorem target_lemma : chebyshev_theta_to_psi_spec := by
  intro x hx
  have hfloor : ⌊Real.log x / Real.log 2⌋₊ ≤ Nat.log 2 ⌊x⌋₊ := by
    have h₀ : (0 : ℝ) < x := by linarith
    have h₁ : (1 : ℕ) ≤ ⌊x⌋₊ := (Nat.le_floor_iff h₀.le).2 (by norm_num; linarith)
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).2
    apply (Nat.le_floor_iff h₀.le).2
    push_cast
    rw [← Real.rpow_natCast]
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h₀).1
    exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by linarith))
  have h := Chebyshev.psi_eq_theta_add_sum_theta' hx hfloor
  have hI (m : ℕ) : Finset.Ioc 0 m = Finset.Icc 1 m := by ext; simp; omega
  simpa only [Chebyshev.psi, Chebyshev.theta, chebyshevPsi, chebyshevTheta, hI] using
    (show Chebyshev.psi x - Chebyshev.theta x = _ from sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _)))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
