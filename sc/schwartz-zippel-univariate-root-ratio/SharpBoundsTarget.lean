/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SchwartzZippelUnivariateRootRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SchwartzZippelUnivariateRootRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/schwartz-zippel-univariate-root-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Roots

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Schwartz–Zippel Zero-Fraction Factor (|{x ∈ S : P(x) = 0}| ≤ C · d for Univariate Degree-d P ≠ 0, C = 1) (`schwartz-zippel-univariate-root-ratio`):
    Exact sharp factor C = 1 in |{s in S : P(s) = 0}| <= C * d. -/
def SchwartzZippelUnivariateRootRatioBound (C : ℝ) : Prop :=
  ∀ (d : ℕ) (P : Polynomial ℝ) (S : Finset ℝ),
    1 ≤ d → P ≠ 0 → P.natDegree ≤ d →
    (((S.filter (fun s => P.eval s = 0)).card : ℕ) : ℝ) ≤ C * (d : ℝ)

theorem target_bound : SchwartzZippelUnivariateRootRatioBound 1 := by
  classical
  intro d P S hd hp hdeg
  have sub : S.filter (fun x => P.eval x=0) ⊆ P.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (Finset.mem_filter.mp hx).2)
  have h := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hdeg))
  simpa only [one_mul] using (show (((S.filter (fun x => P.eval x=0)).card:ℕ):ℝ)≤(d:ℝ) by exact_mod_cast h)

theorem coefficient_floor (C : ℝ) (h : SchwartzZippelUnivariateRootRatioBound C) : 1 ≤ C := by
  have hh := h 1 (Polynomial.X : Polynomial ℝ) {0} (by decide) Polynomial.X_ne_zero (by simp)
  have he : ({0}:Finset ℝ).filter (fun x => (Polynomial.X : Polynomial ℝ).eval x=0) = {0} := by
    ext x
    simp [Finset.mem_filter]
  rw [he,Finset.card_singleton] at hh
  simpa using hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
