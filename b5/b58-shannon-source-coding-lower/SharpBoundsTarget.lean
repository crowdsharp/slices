module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b58-shannon-source-coding-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Shannon's Source-Coding Lower Bound:
    if `∑ 2^(-ℓ_i) ≤ 1`, then `C · (-∑ p_i log₂ p_i) ≤ ∑ p_i ℓ_i` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ) (L : Fin n → ℕ),
    (∀ i, 0 < p i) → (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, (1 : ℝ) / (2 : ℝ) ^ (L i)) ≤ 1 →
    C * (-(∑ i : Fin n, p i * Real.log (p i)) / Real.log 2) ≤ ∑ i : Fin n, p i * (L i : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n p L hp hmass hkraft
  rw [one_mul]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hl).mpr
  have hpw (i : Fin n) : (0 : ℝ) < 2 ^ L i := pow_pos (by norm_num) _
  have hpt (i : Fin n) : -(p i * Real.log (p i)) - (p i * (L i : ℝ)) * Real.log 2 ≤
      1 / (2 : ℝ)^L i - p i := by
    let x := (1 / (2 : ℝ)^L i) / p i
    have hx : 0 < x := div_pos (one_div_pos.mpr (hpw i)) (hp i)
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (hp i).le
    have hlog : Real.log x = -(L i : ℝ) * Real.log 2 - Real.log (p i) := by
      dsimp only [x]
      rw [Real.log_div (one_div_ne_zero (hpw i).ne') (hp i).ne',
        one_div, Real.log_inv, Real.log_pow]
      ring
    have hx' : p i * (x - 1) = 1 / (2 : ℝ)^L i - p i := by
      dsimp only [x]
      field_simp [(hp i).ne', (hpw i).ne']
    rw [hlog, hx'] at h
    linarith only [h]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hmass] at h
  linarith only [h,hkraft]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
