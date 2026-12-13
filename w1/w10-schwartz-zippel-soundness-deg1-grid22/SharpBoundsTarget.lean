import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-schwartz-zippel-soundness-deg1-grid22/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-schwartz-zippel-soundness-deg1-grid22` — Complexity & Algebraic Coding · Schwartz–Zippel Soundness):
    Schwartz–Zippel Degree-1 Polynomial Zero-Testing Soundness Error on Grid |S| = 22.
    Exact univariate Schwartz–Zippel / Reed–Solomon collision probability d/|S| = 1/22 = 1/22 for nonzero degree-≤1 polynomials over an evaluation domain of size 22. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 1 → S.card = 22 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ C * (S.card : ℝ)

theorem target_bound : target_pred (1/22) := by
  refine ⟨by norm_num, ?_⟩
  intro P S hp hdeg hcard
  have hroots : (S.filter (fun x : ℝ => P.eval x = 0)).card ≤ P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    exact (Polynomial.mem_roots hp).2
      (Finset.mem_filter.1 (show x ∈ S.filter (fun y : ℝ => P.eval y = 0) from hx)).2
  have hreal : ((S.filter (fun x : ℝ => P.eval x = 0)).card : ℝ) ≤ 1 := by
    exact_mod_cast hroots.trans hdeg
  convert hreal using 1; norm_num [hcard]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
