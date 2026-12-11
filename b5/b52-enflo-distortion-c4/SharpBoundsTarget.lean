module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/en/b52-enflo-distortion-c4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Euclidean Distortion of `C_4`:
    every non-contracting embedding `f : ZMod 4 → Fin d → ℝ` of `C_4` has Lipschitz constant `≥ C` (exact `√2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (f : ZMod 4 → Fin d → ℝ) (L : ℝ),
    0 < L →
    (∀ i : ZMod 4, (∑ k : Fin d, (f (i + 1) k - f i k) ^ 2) ≤ L ^ 2) →
    (∀ i : ZMod 4, 4 ≤ ∑ k : Fin d, (f (i + 2) k - f i k) ^ 2) →
    C ≤ L

theorem target_bound : target_pred (1414213 / 1000000) := by
  unfold target_pred
  intro d f L hL hedge hdiag
  let a := f (0 : ZMod 4)
  let b := f (1 : ZMod 4)
  let c := f (2 : ZMod 4)
  let e := f (3 : ZMod 4)
  let Q (v w : Fin d → ℝ) := ∑ k : Fin d, (v k-w k)^2
  have h0 : Q b a ≤ L^2 := hedge 0
  have h1 : Q c b ≤ L^2 := hedge 1
  have h2 : Q e c ≤ L^2 := hedge 2
  have h3 : Q a e ≤ L^2 := hedge 3
  have hd0 : 4 ≤ Q c a := hdiag 0
  have hd1 : 4 ≤ Q e b := hdiag 1
  have hq : Q c a + Q e b ≤ Q b a + Q c b + Q e c + Q a e := by
    simp only [Q, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    nlinarith only [sq_nonneg (a k - b k + c k - e k)]
  apply (sq_le_sq₀ (by norm_num) hL.le).mp
  nlinarith only [h0,h1,h2,h3,hd0,hd1,hq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
