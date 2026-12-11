import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Complete Graph Edge Coloring: Order n vs. χ'(K_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 3 ≤ y ∧ ∃ (n c : ℕ) (col : Fin n → Fin n → Fin c), 3 ≤ n ∧ x ≤ (n : ℝ) ∧ (c : ℝ) ≤ y ∧ (∀ u v, col u v = col v u) ∧ (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w → col u v ≠ col u w)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def edgeColor {m : ℕ} (hm : 2 ≤ 2^m) (u v : Fin (2^m)) : Fin (2^m-1) :=
  ⟨(u.val ^^^ v.val)-1, by
    have h := Nat.xor_lt_two_pow u.isLt v.isLt
    omega⟩

private theorem symmetric {m : ℕ} (hm : 2 ≤ 2^m) (u v : Fin (2^m)) :
    edgeColor hm u v = edgeColor hm v u := by
  apply Fin.ext
  exact congrArg (fun k : ℕ => k-1) (Nat.xor_comm _ _)

private theorem incident_distinct {m : ℕ} (hm : 2 ≤ 2^m)
    {u v w : Fin (2^m)} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    edgeColor hm u v ≠ edgeColor hm u w := by
  intro h
  have hv : u.val ^^^ v.val ≠ 0 := Nat.xor_ne_zero_iff.mpr (fun he => huv (Fin.ext he))
  have hw : u.val ^^^ w.val ≠ 0 := Nat.xor_ne_zero_iff.mpr (fun he => huw (Fin.ext he))
  have he : (u.val ^^^ v.val)-1 = (u.val ^^^ w.val)-1 := congrArg Fin.val h
  have he' : u.val ^^^ v.val = u.val ^^^ w.val := by omega
  exact hvw (Fin.ext (by simpa using congrArg (fun k : ℕ => u.val ^^^ k) he'))

theorem target_point : pareto_pred (65536) (65535) := by
  have hm : 2 ≤ (2:ℕ)^16 := by decide
  refine ⟨by norm_num, by norm_num, 2^16, 2^16-1, edgeColor hm,
    by decide, by norm_num, by norm_num, symmetric hm, ?_⟩
  exact fun _ _ _ => incident_distinct hm

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
