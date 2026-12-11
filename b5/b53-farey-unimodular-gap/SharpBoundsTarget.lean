module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b53-farey-unimodular-gap/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Unimodular Farey Separation:
    for any `a/b < c/d` with `b, d ≥ 1`, `c/d - a/b ≥ C / (b * d)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a c : ℤ) (b d : ℕ), 1 ≤ b → 1 ≤ d →
    (a : ℝ) / (b : ℝ) < (c : ℝ) / (d : ℝ) →
    C / ((b : ℝ) * (d : ℝ)) ≤ (c : ℝ) / (d : ℝ) - (a : ℝ) / (b : ℝ)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a c b d hb0 hd0 h
  have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hd : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hz : a * (d : ℤ) < c * (b : ℤ) := by
    exact_mod_cast (div_lt_div_iff₀ hb hd).mp h
  have hz1 : (1 : ℤ) ≤ c * (b : ℤ) - a * (d : ℤ) := by omega
  have hr : (1 : ℝ) ≤ (c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ) := by exact_mod_cast hz1
  calc
    _ ≤ ((c : ℝ) * (b : ℝ) - (a : ℝ) * (d : ℝ)) / ((b : ℝ) * (d : ℝ)) :=
      div_le_div_of_nonneg_right hr (mul_nonneg hb.le hd.le)
    _ = _ := by field_simp [hb.ne', hd.ne'] <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
