import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b77-projective-resolution-zmod-len/ (exclude .lake/) -/


namespace SharpBounds

/-- Global dimension of `ℤ` (hereditary ring): `pd_ℤ(ℤ/nℤ) = 1 ≤ C` for `n ≥ 2`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ C ∧
    ∀ n : ℕ, 2 ≤ n →
      Function.Injective (fun k : ℤ => (n : ℤ) * k) ∧
      Function.Surjective (fun k : ℤ => (k : ZMod n)) ∧
      ∀ k : ℤ, ((k : ZMod n) = 0 ↔ ∃ m : ℤ, k = (n : ℤ) * m)

theorem target_bound : target_pred (1) := by
  refine ⟨1, le_rfl, by norm_num, fun n hn => ?_⟩
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨fun x y h => mul_left_cancel₀ hnz h, ZMod.intCast_surjective, fun k => ?_⟩
  exact ZMod.intCast_zmod_eq_zero_iff_dvd k n

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
