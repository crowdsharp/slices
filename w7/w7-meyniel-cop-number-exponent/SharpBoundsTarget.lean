/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-meyniel-cop-number-exponent/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- The graph-theoretic input is the uniform O(n^(3/4) * log n) estimate from
   Joshua Erde, A proof of the weak Meyniel Conjecture, arXiv:2611.36721v2,
   Theorem 1.1 and the consequence stated immediately before it. -/
/- @donor: absorb-log-into-positive-exponent | Trades a logarithm for an explicit arbitrary positive exponent at a cost of its reciprocal. -/
section CrowdSharpDonor

theorem log_le_rpow_div_of_pos {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  apply (le_div_iff₀ hε).2
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h
  linarith only [h]

theorem absorb_log_in_power {x a ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    x ^ a * Real.log x ≤ x ^ (a + ε) / ε := by
  calc
    _ ≤ x ^ a * (x ^ ε / ε) :=
      mul_le_mul_of_nonneg_left (log_le_rpow_div_of_pos hx hε) (Real.rpow_nonneg hx.le _)
    _ = x ^ (a + ε) / ε := by
      rw [Real.rpow_add hx, mul_div_assoc]

example {x : ℝ} (hx : 0 < x) : Real.log x ≤ x ^ (1/2 : ℝ) / (1/2) :=
  log_le_rpow_div_of_pos hx (by norm_num)

end CrowdSharpDonor
/- @end_donor -/

theorem weak_meyniel_transfer (cop : ℝ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hcop : ∀ x : ℝ, 1 ≤ x → cop x ≤ K * (x ^ (3/4 : ℝ) * Real.log x)) :
    ∀ x : ℝ, 1 ≤ x → cop x ≤ (1000 * K) * x ^ (751/1000 : ℝ) := by
  intro x hx
  refine (hcop x hx).trans ?_
  have hr := absorb_log_in_power (a := 3/4) (ε := 1/1000)
    (by linarith : 0 < x) (by norm_num)
  have he : (3/4 : ℝ) + 1/1000 = 751/1000 := by norm_num
  rw [he] at hr
  calc
    _ ≤ K * (x ^ (751/1000 : ℝ) / (1/1000)) := mul_le_mul_of_nonneg_left hr hK
    _ = _ := by ring

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — General Cop-Number Exponent α in c(G) = O(n^α) (Best Proved C = 1, Meyniel Conj. 1/2) (`w7-meyniel-cop-number-exponent`):
    Projective-plane incidence graphs force C ≥ 1/2, while the best known upper bound is subpolynomial-below-1 (exponent C = 1). -/
def target_pred (C : ℝ) : Prop := (1 / 2 : ℝ) ≤ C ∧ C ≤ 1

theorem target_bound : target_pred (751/1000) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

#print axioms weak_meyniel_transfer
