module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b55-gautschi-gamma-half/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Gautschi's Gamma Ratio at `s = 1/2`:
    for all `n ≥ 1`, `Real.Gamma (n + 1) / Real.Gamma (n + 1/2) ≤ √(n + C)` (sharp `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) + C)

theorem target_bound : target_pred (1 / 2) := by
  unfold target_pred
  refine ⟨by norm_num,?_⟩
  intro n hn

  have HW (x s : ℝ) (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Real.Gamma (x+s) ≤ x^s * Real.Gamma x := by
    rcases eq_or_lt_of_le hs0 with rfl | hs
    · simp only [add_zero,Real.rpow_zero,one_mul,le_refl]
    rcases eq_or_lt_of_le hs1 with he | ht
    · subst s
      rw [Real.Gamma_add_one hx.ne',Real.rpow_one]
    have H := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
      (s := x) (t := x+1) (a := 1-s) (b := s) hx (by positivity) (by linarith only [ht]) hs (by ring)
    rw [show (1-s)*x + s*(x+1) = x+s by ring, Real.Gamma_add_one hx.ne',
      Real.mul_rpow hx.le (Real.Gamma_pos_of_pos hx).le] at H
    calc
      _ ≤ _ := H
      _ = x^s * (Real.Gamma x^(1-s)*Real.Gamma x^s) := by ring
      _ = _ := by rw [← Real.rpow_add (Real.Gamma_pos_of_pos hx), show 1-s+s = 1 by ring, Real.rpow_one]

  have hpos : (0:ℝ) < (n:ℝ)+1/2 := by positivity
  apply (div_le_iff₀ (Real.Gamma_pos_of_pos hpos)).mpr
  rw [Real.sqrt_eq_rpow]
  have h := HW ((n:ℝ)+1/2) (1/2) hpos (by norm_num) (by norm_num)
  rw [show (n:ℝ)+1/2+1/2 = (n:ℝ)+1 by ring] at h
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
