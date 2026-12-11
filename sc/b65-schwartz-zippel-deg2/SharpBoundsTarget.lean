import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sc/b65-schwartz-zippel-deg2/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- 1D degree-2 Schwartz–Zippel root ceiling: a nonzero quadratic has at most `C` roots in any finite set `S` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a b c : ℝ) (S : Finset ℝ), a ≠ 0 →
    ((S.filter (fun x => a * x ^ 2 + b * x + c = 0)).card : ℝ) ≤ C

theorem target_bound : target_pred (2) := by
  classical
  refine ⟨by norm_num, fun a b c S ha => ?_⟩
  let p := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hpdeg : p.natDegree = 2 := Polynomial.natDegree_quadratic ha
  have hp : p ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hpdeg
    omega
  have hcard : (S.filter (fun x => a*x^2 + b*x + c = 0)).card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    apply (Polynomial.mem_roots hp).mpr
    simpa only [Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using
      (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
  exact_mod_cast (hcard.trans_eq hpdeg)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
