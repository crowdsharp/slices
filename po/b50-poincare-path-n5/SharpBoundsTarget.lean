module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b50-poincare-path-n5/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Poincaré Inequality on path `P_5`:
    for all mean-zero `x : Fin 5 → ℝ`, `C · ∑ x_k² ≤ ∑_{k<n-1} (x_(k+1) - x_k)²`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : Fin 5 → ℝ,
    (∑ k : Fin 5, x k) = 0 →
    C * (∑ k : Fin 5, (x k) ^ 2) ≤
      ∑ k : Fin (5 - 1), (x k.succ - x k.castSucc) ^ 2

theorem target_bound : target_pred (190983 / 500000) := by
  unfold target_pred
  intro x h
  let N := ∑ i : Fin 5, x i ^ 2
  let T := ∑ i : Fin 5, x i
  let E := ∑ i : Fin (5 - 1), (x i.succ - x i.castSucc) ^ 2
  change T = 0 at h
  change (190983 / 500000 : ℝ) * N ≤ E
  have hN : N = (x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + (x 4 ^ 2 + (0)))))) := by
    simp only [N, Fin.sum_univ_succ, Fin.sum_univ_zero]
    try rfl
  have hT : T = (x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (0)))))) := by
    simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero]
    try rfl
  have hE : E = ((x 1 - x 0) ^ 2 + ((x 2 - x 1) ^ 2 + ((x 3 - x 2) ^ 2 + ((x 4 - x 3) ^ 2 + (0))))) := by
    simp only [E, Fin.sum_univ_succ, Fin.sum_univ_zero]
    try rfl
  have hc : E - (190983 / 500000 : ℝ) * N + (190983 / 2500000 : ℝ) * T ^ 2 =
      (434017 / 625000 : ℝ) * ((1 : ℝ) * x 0 + (-2309017 / 1736068 : ℝ) * x 1 + (190983 / 1736068 : ℝ) * x 2 + (190983 / 1736068 : ℝ) * x 3 + (190983 / 1736068 : ℝ) * x 4) ^ 2 +
        (404508518867 / 868034000000 : ℝ) * ((1 : ℝ) * x 1 + (-713525506289 / 404508518867 : ℝ) * x 2 + (154508493711 / 404508518867 : ℝ) * x 3 + (154508493711 / 404508518867 : ℝ) * x 4) ^ 2 +
        (23872881660157913 / 101127129716750000 : ℝ) * ((1 : ℝ) * x 2 + (-125000011376907913 / 47745763320315826 : ℝ) * x 3 + (77254248056592087 / 47745763320315826 : ℝ) * x 4) ^ 2 +
        (5087907952551521 / 23872881660157913000000 : ℝ) * ((1 : ℝ) * x 3 + (-1 : ℝ) * x 4) ^ 2 := by
    rw [hE, hN, hT]
    ring
  have hh : 0 ≤ E - (190983 / 500000 : ℝ) * N + (190983 / 2500000 : ℝ) * T ^ 2 := hc.symm ▸ (by positivity)
  rw [h] at hh
  linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
