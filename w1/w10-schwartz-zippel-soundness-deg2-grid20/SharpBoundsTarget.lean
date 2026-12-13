import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-schwartz-zippel-soundness-deg2-grid20/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-schwartz-zippel-soundness-deg2-grid20` — Complexity & Algebraic Coding · Schwartz–Zippel Soundness):
    Schwartz–Zippel Degree-2 Polynomial Zero-Testing Soundness Error on Grid |S| = 20.
    Exact univariate Schwartz–Zippel / Reed–Solomon collision probability d/|S| = 2/20 = 1/10 for nonzero degree-≤2 polynomials over an evaluation domain of size 20. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (P : Polynomial ℝ) (S : Finset ℝ),
    P ≠ 0 → Polynomial.natDegree P ≤ 2 → S.card = 20 →
    ((S.filter (fun x : ℝ => Polynomial.eval x P = 0)).card : ℝ) ≤ C * (S.card : ℝ)

theorem target_bound : target_pred (1/10) := by
  refine ⟨by norm_num, ?_⟩
  intro P S hp hdeg hs
  let Z := S.filter (fun x : ℝ => Polynomial.eval x P = 0)
  have hsub : Z.val ⊆ P.roots := by
    intro x hx
    have hz : x ∈ Z := Finset.mem_def.mpr hx
    exact (Polynomial.mem_roots hp).mpr (Finset.mem_filter.mp hz).2
  have hcount : Z.card ≤ 2 :=
    (Polynomial.card_le_degree_of_subset_roots hsub).trans hdeg
  calc
    (Z.card : ℝ) ≤ 2 := by exact_mod_cast hcount
    _ = _ := by rw [hs]; norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
