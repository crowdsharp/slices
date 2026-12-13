/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0234_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0234_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0234-harmonic-fourier-kernels`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0234-harmonic-fourier-kernels/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0234-harmonic-fourier-kernels`) feeding `summit-harmonic-fourier-kernels` (Harmonic Analysis Kernels Summit (Poisson, Dirichlet, Parseval & Sinc)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (20, 7)) -/
def w11_s0c_0234_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (20 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (27 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (140 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0234_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by linarith only [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
