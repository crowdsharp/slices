module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b52-hadwiger-finsler-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hadwiger–Finsler Inequality:
    `4 √3 · Area + C · ((a-b)² + (b-c)² + (c-a)²) ≤ a² + b² + c²` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ,
    0 < a → 0 < b → 0 < c → a + b > c → b + c > a → c + a > b →
    let s := (a + b + c) / 2
    4 * Real.sqrt 3 * Real.sqrt (s * (s - a) * (s - b) * (s - c)) +
      C * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) ≤ a ^ 2 + b ^ 2 + c ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a b c ha hb hc hab hbc hca

  let x := (a+b+c)/2-a
  let y := (a+b+c)/2-b
  let z := (a+b+c)/2-c
  have hx : 0 ≤ x := by dsimp only [x]; linarith
  have hy : 0 ≤ y := by dsimp only [y]; linarith
  have hz : 0 ≤ z := by dsimp only [z]; linarith

  let s := (a+b+c)/2
  have he : s = x+y+z := by dsimp only [s,x,y,z]; ring
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hn : Real.sqrt 3 * Real.sqrt (s*x*y*z) ≤ x*y + y*z + z*x := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity),he]
    nlinarith only [sq_nonneg (x*y-y*z),sq_nonneg (y*z-z*x),sq_nonneg (z*x-x*y)]
  have hr : a^2+b^2+c^2 - ((a-b)^2+(b-c)^2+(c-a)^2) = 4*(x*y+y*z+z*x) := by
    dsimp only [x,y,z]
    ring
  change 4*Real.sqrt 3*Real.sqrt (s*x*y*z) + 1*((a-b)^2+(b-c)^2+(c-a)^2) ≤ _
  linarith only [hn,hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
