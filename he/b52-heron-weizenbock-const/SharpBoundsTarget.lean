module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b52-heron-weizenbock-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Weitzenböck's Inequality:
    for all triangle sides `a, b, c > 0`, `C · Area ≤ a² + b² + c²` (sharp `C = 4 √3`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c : ℝ,
    0 < a → 0 < b → 0 < c → a + b > c → b + c > a → c + a > b →
    let s := (a + b + c) / 2
    C ^ 2 * (s * (s - a) * (s - b) * (s - c)) ≤ (a ^ 2 + b ^ 2 + c ^ 2) ^ 2

theorem target_bound : target_pred (6928203 / 1000000) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro a b c ha hb hc hab hbc hca

  let x := (a+b+c)/2-a
  let y := (a+b+c)/2-b
  let z := (a+b+c)/2-c
  have hx : 0 ≤ x := by dsimp only [x]; linarith
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  have hz : 0 ≤ z := by dsimp only [z]; linarith

  let s := (a+b+c)/2
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hn : (6928203/1000000:ℝ)^2*(s*x*y*z) ≤ 48*(s*x*y*z) :=
    mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg hs hx) hy) hz)
  change (6928203/1000000:ℝ)^2*(s*x*y*z) ≤ _
  apply hn.trans
  dsimp only [s,x,y,z]
  nlinarith only [sq_nonneg (a^2-b^2),sq_nonneg (b^2-c^2),sq_nonneg (c^2-a^2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
