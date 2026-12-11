/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SamuelsonN10MaxZscoreCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SamuelsonN10MaxZscoreCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sa/samuelson-n10-max-zscore-cap/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Samuelson Maximum Possible Sample Z-Score in Any n = 10 Sample (|x_i − x̄| / √((1/10) ∑ (x_j − x̄)²) ≤ C = 3) (`samuelson-n10-max-zscore-cap`):
    Exact maximum sample z-score C = 3 achievable in any 10-element real sample. -/
def SamuelsonN10MaxZscoreCapBound (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (x : Fin 10 → ℝ) (i : Fin 10),
    let xbar := (∑ j : Fin 10, x j) / 10
    |x i - xbar| ≤ C * Real.sqrt ((1 / 10 : ℝ) * (∑ j : Fin 10, (x j - xbar) ^ 2))

private theorem centered (n : ℕ) (d : Fin (n+1) → ℝ) (i : Fin (n+1))
    (h₀ : ∑ j : Fin (n+1), d j=0) :
    ((n+1:ℕ):ℝ)*(d i)^2 ≤ (n:ℝ)*(∑ j : Fin (n+1), (d j)^2) := by
  let T := (Finset.univ : Finset (Fin (n+1))).erase i
  have hcard : T.card=n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have hh := Finset.sum_mul_sq_le_sq_mul_sq T d (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul,hcard] at hh
  have hE : (∑ j ∈ T, d j) = -d i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),h₀,zero_sub]
  have hD : (∑ j ∈ T, (d j)^2) = (∑ j : Fin (n+1), (d j)^2) - (d i)^2 :=
    Finset.sum_erase_eq_sub (Finset.mem_univ i)
  rw [hE,hD] at hh
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [hh]

theorem target_bound : SamuelsonN10MaxZscoreCapBound 3 := by
  refine ⟨by norm_num,?_⟩
  intro x i
  let μ := (∑ j : Fin 10, x j)/10
  let d (j : Fin 10) := x j-μ
  have h₀ : (∑ j : Fin 10, d j)=0 := by
    dsimp [d]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [μ]
    linarith
  have h := centered 9 d i h₀
  norm_num at h
  let E := ∑ j : Fin 10, (d j)^2
  have hnon : 0 ≤ (1/10:ℝ)*E := by dsimp [E]; positivity
  change |d i| ≤ 3*Real.sqrt ((1/10:ℝ)*E)
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hnon]
  change (10:ℝ)*(d i)^2 ≤ 9*E at h
  linarith only [h]

private theorem sum_spike (a b : ℝ) :
    (∑ j : Fin 10, if j=0 then a else b) = a + 9*b := by
  rw [Finset.sum_ite]
  have hs : ((Finset.univ : Finset (Fin 10)).filter (fun i => i=0)) = {0} := by
    ext i
    simp
  have hr : ((Finset.univ : Finset (Fin 10)).filter (fun i => ¬i=0)) = Finset.univ.erase 0 := by
    ext i
    simp
  rw [hs,hr,Finset.sum_singleton,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem coefficient_floor (C : ℝ) (h : SamuelsonN10MaxZscoreCapBound C) : 3 ≤ C := by
  let x (j : Fin 10) : ℝ := if j=0 then 9 else -1
  have he : (∑ j : Fin 10, x j) = 0 := by unfold x; rw [sum_spike]; norm_num
  have hE : (∑ j : Fin 10, (x j)^2) = 90 := by
    have hh (j : Fin 10) : (x j)^2 = if j=0 then (81:ℝ) else 1 := by
      by_cases h : j=0 <;> norm_num [x,h]
    simp_rw [hh,sum_spike]
    norm_num
  have hh := h.2 x 0
  dsimp only at hh
  rw [he] at hh
  norm_num only [zero_div,sub_zero] at hh
  rw [hE] at hh
  have hs : Real.sqrt ((1/10:ℝ)*90) = 3 := by
    rw [show (1/10:ℝ)*90=3^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs] at hh
  norm_num [x] at hh
  linarith only [hh]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
