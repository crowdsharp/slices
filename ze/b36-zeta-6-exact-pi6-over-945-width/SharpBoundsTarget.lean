module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ze/b36-zeta-6-exact-pi6-over-945-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified Rational Enclosure Width for ζ(6) = π⁶ / 945 ≈ 1.0173431 (`exists (lo hi : Q), lo <= pi^6 / 945 <= hi and hi - lo <= C  (zeta(6) = 1.017343062...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ lo hi : ℚ, (lo : ℝ) ≤ Real.pi ^ 6 / 945 ∧ Real.pi ^ 6 / 945 ≤ (hi : ℝ) ∧ ((hi : ℝ) - (lo : ℝ)) ≤ C

theorem target_bound : target_pred (1 / 1000) := by
  unfold target_pred
  
  refine ⟨(10173430619844491397/10000000000000000000 : ℚ), (10173430619844491398/10000000000000000000 : ℚ), ?_, ?_, by norm_num⟩
  · have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (3.14159265358979323846 : ℝ)) Real.pi_gt_d20.le 6
    norm_num at hp ⊢
    linarith only [hp]
  · have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 6
    norm_num at hp ⊢
    linarith only [hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
