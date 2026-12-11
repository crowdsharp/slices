module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b59-schur-ineq-r1/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur's Algebraic Inequality (`r = 1`):
    for all `a, b, c ≥ 0`, `C ≤ a(a-b)(a-c) + b(b-c)(b-a) + c(c-a)(c-b)` (exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    C ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b)

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro a b c ha hb hc
  have ordered (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hxy : y ≤ x) (hyz : z ≤ y) :
      0 ≤ x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) := by
    have hxz := hyz.trans hxy
    have h₁ : 0 ≤ x + y - z := by linarith only [hxz, hy]
    have h₂ := mul_nonneg (mul_nonneg hz (sub_nonneg.mpr hxz)) (sub_nonneg.mpr hyz)
    nlinarith only [mul_nonneg h₁ (sq_nonneg (x - y)), h₂]
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · nlinarith only [ordered c b a hb ha hbc hab]
    · rcases le_total a c with hac | hca
      · nlinarith only [ordered b c a hc ha hcb hac]
      · nlinarith only [ordered b a c ha hc hab hca]
  · rcases le_total a c with hac | hca
    · nlinarith only [ordered c a b ha hb hac hba]
    · rcases le_total b c with hbc | hcb
      · nlinarith only [ordered a c b hc hb hca hbc]
      · nlinarith only [ordered a b c hb hc hba hcb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
