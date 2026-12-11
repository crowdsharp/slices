module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (R : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mm/b47-mm-rank-3-3-3-mod2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of an explicit rank-`r` bilinear tensor decomposition
    for `3×3` by `3×3` matrix multiplication over `ZMod 2` with `r ≤ R`. -/
def target_pred (R : ℝ) : Prop :=
  ∃ (r : ℕ)
    (U : Fin r → Fin 3 → Fin 3 → ZMod 2)
    (V : Fin r → Fin 3 → Fin 3 → ZMod 2)
    (W : Fin r → Fin 3 → Fin 3 → ZMod 2),
    (r : ℝ) ≤ R ∧
    ∀ (A : Fin 3 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 3 → ZMod 2)
      (i : Fin 3) (k : Fin 3),
      (∑ t : Fin r,
        W t i k * (∑ a : Fin 3, ∑ b : Fin 3, U t a b * A a b) *
          (∑ b : Fin 3, ∑ c : Fin 3, V t b c * B b c)) =
      ∑ j : Fin 3, A i j * B j k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (23) := by
  unfold target_pred
  let u : Fin 23 → Fin 3 → Fin 3 → ZMod 2 := ![![![1, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![1, 0, 1], ![0, 0, 0], ![1, 0, 1]], ![![1, 1, 0], ![0, 0, 0], ![1, 1, 0]], ![![1, 0, 1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 1], ![0, 1, 0], ![0, 0, 0]], ![![0, 1, 1], ![0, 1, 1], ![0, 0, 0]], ![![1, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 1], ![1, 1, 0], ![0, 0, 0]], ![![1, 1, 0], ![1, 1, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 0, 1], ![0, 0, 0]], ![![1, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 1], ![0, 1, 1]], ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 0, 1], ![1, 0, 1]], ![![0, 0, 0], ![0, 1, 1], ![0, 1, 1]], ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![1, 0, 1], ![0, 1, 1]], ![![0, 1, 0], ![0, 1, 0], ![0, 0, 0]]]
  let v : Fin 23 → Fin 3 → Fin 3 → ZMod 2 := ![![![1, 0, 0], ![1, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![1, 0, 1], ![1, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![1, 0, 1], ![1, 0, 0], ![1, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![1, 1, 1]], ![![1, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![1, 0, 1], ![0, 0, 0], ![0, 1, 0]], ![![1, 0, 1], ![0, 1, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 1, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 1, 0], ![0, 1, 1], ![0, 1, 1]], ![![0, 1, 0], ![0, 1, 1], ![0, 1, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 1, 0], ![0, 1, 0]], ![![0, 0, 0], ![0, 0, 1], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 1, 1], ![0, 0, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 1, 0]], ![![1, 0, 1], ![1, 0, 1], ![1, 0, 1]]]
  let w : Fin 23 → Fin 3 → Fin 3 → ZMod 2 := ![![![1, 0, 1], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0]], ![![1, 0, 1], ![0, 0, 0], ![1, 0, 0]], ![![1, 0, 0], ![1, 0, 0], ![1, 0, 0]], ![![0, 0, 1], ![1, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]], ![![1, 1, 0], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 1, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![1, 0, 1], ![0, 0, 1]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]], ![![0, 1, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 0, 0], ![1, 0, 1], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 1]], ![![0, 1, 1], ![0, 1, 1], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 1, 0]], ![![0, 1, 0], ![0, 1, 0], ![0, 0, 0]], ![![1, 0, 1], ![0, 0, 0], ![1, 0, 1]], ![![0, 1, 0], ![0, 1, 0], ![0, 1, 0]], ![![0, 0, 1], ![0, 0, 0], ![0, 0, 0]]]
  refine ⟨23,u,v,w,by norm_num,?_⟩
  intro A B i j
  let X (t : Fin 23) := ∑ a : Fin 3, ∑ b : Fin 3, u t a b * A a b
  let Y (t : Fin 23) := ∑ b : Fin 3, ∑ c : Fin 3, v t b c * B b c
  change (∑ t : Fin 23, w t i j * X t * Y t) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w] <;>
    norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring_nf <;> simp only [show (2:ZMod 2) = 0 by decide, show (3:ZMod 2) = 1 by decide, show (4:ZMod 2) = 0 by decide, show (5:ZMod 2) = 1 by decide, show (6:ZMod 2) = 0 by decide, show (7:ZMod 2) = 1 by decide, show (8:ZMod 2) = 0 by decide, show (9:ZMod 2) = 1 by decide, show (10:ZMod 2) = 0 by decide, show (11:ZMod 2) = 1 by decide, show (12:ZMod 2) = 0 by decide, show (13:ZMod 2) = 1 by decide, show (14:ZMod 2) = 0 by decide, show (15:ZMod 2) = 1 by decide, show (16:ZMod 2) = 0 by decide, show (17:ZMod 2) = 1 by decide, show (18:ZMod 2) = 0 by decide, show (19:ZMod 2) = 1 by decide, mul_zero, mul_one, add_zero, zero_add]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
