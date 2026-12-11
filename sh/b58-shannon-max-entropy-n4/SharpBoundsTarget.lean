module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b58-shannon-max-entropy-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Maximum Shannon Entropy on `Fin 4` (in nats):
    for any positive distribution `p` on `Fin 4`, `-∑ p_i log p_i ≤ C` (exact `log 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : Fin 4 → ℝ, (∀ i, 0 < p i) → (∑ i : Fin 4, p i) = 1 →
    -(∑ i : Fin 4, p i * Real.log (p i)) ≤ C

theorem target_bound : target_pred (277259 / 200000) := by
  unfold target_pred
  intro p hp hsum

  have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := p) (p := fun i => (p i)⁻¹)
    (fun i _ => (hp i).le) hsum (fun i _ => inv_pos.mpr (hp i))
  simp only [smul_eq_mul, Real.log_inv, mul_neg, Finset.sum_neg_distrib] at h

  have hsum' : (∑ i : Fin 4, p i * (p i)⁻¹) = (4 : ℝ) := by
    simp only [mul_inv_cancel₀ (hp _).ne', Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [hsum'] at h
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at h
  linarith only [h,Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
