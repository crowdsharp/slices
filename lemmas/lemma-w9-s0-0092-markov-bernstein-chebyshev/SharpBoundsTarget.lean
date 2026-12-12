import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0092_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0092_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0092-markov-bernstein-chebyshev`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0092-markov-bernstein-chebyshev/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0092-markov-bernstein-chebyshev`) feeding `summit-markov-bernstein-chebyshev` (Chebyshev Minimax, Markov Brothers & Bohr Radius):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 19/4) -/
def w9_s0_0092_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((19 : ℝ) / (4 : ℝ))) ^ 2)

theorem target_lemma : w9_s0_0092_spec := by
  intro n w x _ hw
  let m := ∑ i : Fin n, w i * x i
  have hexpand (z : ℝ) : (∑ i : Fin n, w i * (x i - z)^2) =
      (∑ i : Fin n, w i * (x i)^2) - 2*z*m + z^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i)^2 - (2*z)*(w i*x i) + z^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  change (∑ i : Fin n, w i * (x i - m)^2) ≤ (∑ i : Fin n, w i * (x i - 19/4)^2)
  rw [hexpand m, hexpand (19/4)]
  nlinarith [sq_nonneg (m-(19/4 : ℝ))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
