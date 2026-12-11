/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_poincare_bounded_diameter_variance/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded-Diameter Lipschitz Variance Cap (diam(K) ≤ D ⟹ Var_μ(f) ≤ (D² / 2) · Lip(f)²) (`lemma-poincare-bounded-diameter-variance`): Proves via symmetrized double summation 2 Var_P(f) = ∑_{x,y} P(x) P(y) (f(x) − f(y))² that diameter D immediately caps Lipschitz variance at (1/2) D² L². -/
def lemma_poincare_bounded_diameter_variance_spec : Prop :=
  ∀ (n d : ℕ) (pts : Fin n → Fin d → ℝ) (P : Fin n → ℝ) (f : Fin n → ℝ) (D L : ℝ),
    1 ≤ n → 0 ≤ D → 0 ≤ L →
    (∀ i : Fin n, 0 ≤ P i) → (∑ i : Fin n, P i = 1) →
    (∀ i j : Fin n,
      Real.sqrt (∑ k : Fin d, (pts i k - pts j k) ^ 2) ≤ D ∧
      |f i - f j| ≤ L * Real.sqrt (∑ k : Fin d, (pts i k - pts j k) ^ 2)) →
    (∑ i : Fin n, P i * (f i - ∑ j : Fin n, P j * f j) ^ 2) ≤ (1 / 2 : ℝ) * (D ^ 2) * (L ^ 2)

theorem target_lemma : lemma_poincare_bounded_diameter_variance_spec := by
  intro n d pts P f D L _ _ hL hP hmass hdiam
  let a := ∑ i, P i*f i
  let s := ∑ i, P i*(f i)^2
  have shift (b : ℝ) : (∑ i, P i*(f i-b)^2) = s-2*b*a+b^2 := by
    calc
      _ = ∑ i, (P i*(f i)^2 - (2*b)*(P i*f i) + b^2*P i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hmass,mul_one]
        rfl
  have row (i : Fin n) : (∑ j, P j*(f i-f j)^2) = s-2*f i*a+(f i)^2 := by
    calc
      _ = ∑ j, P j*(f j-f i)^2 := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := shift (f i)
  have pairSum :
      (∑ i, P i*(∑ j, P j*(f i-f j)^2)) = 2*s-2*a^2 := by
    simp_rw [row]
    calc
      _ = ∑ i, (s*P i - (2*a)*(P i*f i) + P i*(f i)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hmass,mul_one]
        change s-2*a*a+s = 2*s-2*a^2
        ring
  have hpair (i j : Fin n) : (f i-f j)^2 ≤ D^2*L^2 := by
    obtain ⟨h₁,h₂⟩ := hdiam i j
    have hh := h₂.trans (mul_le_mul_of_nonneg_left h₁ hL)
    simpa only [sq_abs,mul_pow,mul_comm] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have hRow (i : Fin n) : (∑ j, P j*(f i-f j)^2) ≤ D^2*L^2 := by
    calc
      _ ≤ ∑ j, P j*(D^2*L^2) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hpair i j) (hP j))
      _ = _ := by rw [← Finset.sum_mul,hmass,one_mul]
  have hf : (2*s-2*a^2) ≤ D^2*L^2 := by
    rw [← pairSum]
    calc
      _ ≤ ∑ i, P i*(D^2*L^2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hRow i) (hP i))
      _ = _ := by rw [← Finset.sum_mul,hmass,one_mul]
  change (∑ i, P i*(f i-a)^2) ≤ _
  rw [shift a]
  nlinarith only [hf]

#print axioms target_lemma

end CrowdSharp.Lemmas
