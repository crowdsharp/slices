import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under th/b34-three-cubes-mod9-forbidden-classes/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Count of Residue Classes Modulo 9 Excluded From Sums of Three Integer Cubes x³ + y³ + z³ (`9 - #{(x^3 + y^3 + z^3) mod 9 : x, y, z in ZMod 9} = C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  (9 - (((Finset.univ : Finset (ZMod 9 × ZMod 9 × ZMod 9)).image (fun t => t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3)).card : ℝ)) = C

theorem target_bound : target_pred (2) := by
  have hc (a : ZMod 9) : a ^ 3 = 0 ∨ a ^ 3 = 1 ∨ a ^ 3 = 8 := by
    have ha := ZMod.natCast_zmod_val a
    have ha' := a.val_lt
    rw [← ha]
    interval_cases a.val <;> decide
  have hSet : ((Finset.univ : Finset (ZMod 9 × ZMod 9 × ZMod 9)).image
      (fun t => t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3)) = {0,1,2,3,6,7,8} := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨a,b,c⟩, _, rfl⟩ := Finset.mem_image.mp hx
      change a ^ 3 + b ^ 3 + c ^ 3 ∈ ({0,1,2,3,6,7,8} : Finset (ZMod 9))
      rcases hc a with h | h | h <;> rw [h] <;>
        rcases hc b with h | h | h <;> rw [h] <;>
        rcases hc c with h | h | h <;> rw [h] <;> decide
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨(0,0,0), Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨(1,0,0), Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨(1,1,0), Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨(1,1,1), Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨(8,8,8), Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨(8,8,0), Finset.mem_univ _, by decide⟩
      · exact Finset.mem_image.mpr ⟨(8,0,0), Finset.mem_univ _, by decide⟩
  unfold target_pred
  rw [hSet]
  have hCard : ({0,1,2,3,6,7,8} : Finset (ZMod 9)).card = 7 := by decide
  rw [hCard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
