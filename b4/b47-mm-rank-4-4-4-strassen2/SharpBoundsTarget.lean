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

namespace MatrixProductCertificate

noncomputable def u : Fin 49 → Fin 4 → Fin 4 → ℝ := ![![![1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]], ![![1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0]], ![![1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, -1, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, -1, -1], ![0, 0, 0, 0], ![-1, 1, 0, 0]], ![![1, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, 0], ![-1, 1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, -1, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, -1, -1], ![0, 0, 0, 0], ![-1, 1, -1, -1]], ![![0, 0, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![1, -1, 0, 0], ![1, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, -1, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![-1, 1, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![-1, 1, 1, 1], ![0, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 1, 0, 0], ![-1, 1, 0, 0], ![0, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![-1, 1, 1, 1], ![0, 1, 0, 1], ![1, -1, -1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 1], ![0, -1, 0, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, -1, -1]], ![![1, -1, -1, -1], ![1, -1, -1, -1], ![1, -1, -1, -1], ![-1, 1, 1, 1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 1, 1], ![0, 0, 1, 1], ![-1, 1, 1, 1], ![1, -1, -1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 1, 1, 1], ![1, -1, -1, -1]], ![![0, -1, 0, 0], ![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 0]], ![![0, 0, -1, -1], ![0, 0, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, -1]], ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]
noncomputable def v : Fin 49 → Fin 4 → Fin 4 → ℝ := ![![![1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]], ![![1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]], ![![1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, -1, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0]], ![![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, -1, -1], ![0, 0, 0, 0], ![-1, 1, 0, 0]], ![![1, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, 0, 0], ![0, 0, 0, 0], ![-1, 1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, -1, 0, 0]], ![![0, 0, 0, 0], ![-1, 1, -1, -1], ![0, 0, 0, 0], ![-1, 1, -1, -1]], ![![0, -1, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![-1, 1, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![-1, 1, 1, 1], ![0, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 1, 0, 0], ![-1, 1, 0, 0], ![0, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 1, 0, 1], ![-1, 1, 1, 1], ![0, 1, 0, 1], ![1, -1, -1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![1, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 0], ![0, -1, 0, 0]], ![![0, 1, 0, 1], ![0, 1, 0, 1], ![0, 1, 0, 1], ![0, -1, 0, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, 1, 1], ![0, 0, -1, -1]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![-1, 0, 1, 0], ![0, 0, 0, 0], ![1, 0, -1, 0]], ![![1, -1, 0, 0], ![1, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![1, -1, -1, -1], ![1, -1, -1, -1], ![1, -1, -1, -1], ![-1, 1, 1, 1]], ![![0, 0, 1, 1], ![0, 0, 1, 1], ![-1, 1, 1, 1], ![1, -1, -1, -1]], ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 1, 1, 1], ![1, -1, -1, -1]], ![![0, -1, 0, 0], ![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, -1, -1], ![0, 0, -1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 1, 0, 0], ![1, -1, 0, 0]]]
noncomputable def w : Fin 49 → Fin 4 → Fin 4 → ℝ := ![![![1, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![-1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]], ![![-1, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]], ![![0, -1, 0, 0], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, -1, 0, 0]], ![![0, 1, 0, 1], ![0, -1, 0, -1], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![1, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0]], ![![0, -1, 0, -1], ![0, 1, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 1], ![0, -1, 0, -1], ![0, 1, 0, 1], ![0, 1, 0, 1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, -1], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![1, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, -1, 0, 0], ![-1, -1, 0, 0]], ![![0, -1, 0, 1], ![1, 1, 1, -1], ![0, 1, 0, 0], ![1, 1, 0, 0]], ![![0, 1, 0, -1], ![-1, -1, -1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, -1], ![0, 0, -1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, -1, 0, 0], ![-1, -1, 0, 0]], ![![0, 1, 0, -1], ![-1, -1, -1, 1], ![0, -1, 0, 1], ![-1, -1, -1, 1]], ![![0, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 0, 0], ![-1, -1, -1, 1], ![0, 0, 0, 0], ![-1, -1, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 0, 0], ![1, 1, 1, -1], ![0, 0, 0, 0], ![1, 1, 1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -1, 1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, -1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, -1, -1, 1], ![-1, -1, -1, 1]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, -1, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, -1, 0]], ![![1, 1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, 1], ![-1, -1, -1, 1]], ![![0, 0, -1, 1], ![0, 0, 1, -1], ![1, 1, 1, -1], ![1, 1, 1, -1]], ![![0, -1, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 0, 0]], ![![0, -1, 0, 1], ![0, 0, 0, 0], ![0, 1, 0, -1], ![0, 0, 0, 0]], ![![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 0, 0]], ![![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, -1, 1], ![0, 0, 1, -1], ![0, 0, 1, -1], ![0, 0, 1, -1]], ![![0, 0, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![-1, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0]], ![![0, 0, 0, 0], ![1, 1, 1, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, 0], ![0, 0, -1, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 1]], ![![0, 0, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell00 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 0 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 0 k * B k 0 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 0 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell01 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 0 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 0 k * B k 1 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 0 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell02 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 0 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 0 k * B k 2 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 0 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell03 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 0 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 0 k * B k 3 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 0 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell10 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 1 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 1 k * B k 0 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 1 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell11 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 1 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 1 k * B k 1 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 1 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell12 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 1 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 1 k * B k 2 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 1 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell13 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 1 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 1 k * B k 3 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 1 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell20 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 2 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 2 k * B k 0 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 2 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell21 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 2 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 2 k * B k 1 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 2 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell22 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 2 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 2 k * B k 2 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 2 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell23 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 2 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 2 k * B k 3 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 2 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell30 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 3 0 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 3 k * B k 0 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 3 0 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell31 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 3 1 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 3 k * B k 1 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 3 1 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell32 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 3 2 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 3 k * B k 2 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 3 2 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem cell33 (A B : Fin 4 → Fin 4 → ℝ) :
    (∑ t : Fin 49, w t 3 3 * (∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b) *
      (∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c)) = ∑ k : Fin 4, A 3 k * B k 3 := by
  let X (t : Fin 49) := ∑ a : Fin 4, ∑ b : Fin 4, u t a b * A a b
  let Y (t : Fin 49) := ∑ b : Fin 4, ∑ c : Fin 4, v t b c * B b c
  change (∑ t : Fin 49, w t 3 3 * X t * Y t) = _
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, w]
  norm_num [Fin.sum_univ_succ, Fin.sum_univ_zero, X, Y, u, v] <;> ring

end MatrixProductCertificate

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (R : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mm/b47-mm-rank-4-4-4-strassen2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of an explicit rank-`r` bilinear tensor decomposition
    for `4×4` by `4×4` matrix multiplication over `ℝ` with `r ≤ R`. -/
def target_pred (R : ℝ) : Prop :=
  ∃ (r : ℕ)
    (U : Fin r → Fin 4 → Fin 4 → ℝ)
    (V : Fin r → Fin 4 → Fin 4 → ℝ)
    (W : Fin r → Fin 4 → Fin 4 → ℝ),
    (r : ℝ) ≤ R ∧
    ∀ (A : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ)
      (i : Fin 4) (k : Fin 4),
      (∑ t : Fin r,
        W t i k * (∑ a : Fin 4, ∑ b : Fin 4, U t a b * A a b) *
          (∑ b : Fin 4, ∑ c : Fin 4, V t b c * B b c)) =
      ∑ j : Fin 4, A i j * B j k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (49) := by
  unfold target_pred
  refine ⟨49,MatrixProductCertificate.u,MatrixProductCertificate.v,MatrixProductCertificate.w,by norm_num,?_⟩
  intro A B i j
  fin_cases i <;> fin_cases j
  · exact MatrixProductCertificate.cell00 A B
  · exact MatrixProductCertificate.cell01 A B
  · exact MatrixProductCertificate.cell02 A B
  · exact MatrixProductCertificate.cell03 A B
  · exact MatrixProductCertificate.cell10 A B
  · exact MatrixProductCertificate.cell11 A B
  · exact MatrixProductCertificate.cell12 A B
  · exact MatrixProductCertificate.cell13 A B
  · exact MatrixProductCertificate.cell20 A B
  · exact MatrixProductCertificate.cell21 A B
  · exact MatrixProductCertificate.cell22 A B
  · exact MatrixProductCertificate.cell23 A B
  · exact MatrixProductCertificate.cell30 A B
  · exact MatrixProductCertificate.cell31 A B
  · exact MatrixProductCertificate.cell32 A B
  · exact MatrixProductCertificate.cell33 A B

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
