module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b120-primepow-count-400/ (exclude .lake/) -/


namespace SharpBounds

/-- Prime-Power Counting Function Π₀(400) ≥ C (Exact 97) (Exact count of prime powers up to N = 400). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter IsPrimePow (Finset.Icc 1 400)).card : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (96) := by
  unfold target_pred
  let s : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397}
  have hs : s ⊆ Finset.filter IsPrimePow (Finset.Icc 1 400) := by
    intro m hm
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], ?_⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨3, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨5, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨7, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨11, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨13, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 4, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨17, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨19, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨23, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨5, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨29, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨31, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨37, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨41, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨43, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨47, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨7, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨53, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨59, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨61, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 6, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨67, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨71, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨73, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨79, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨3, 4, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨83, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨89, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨97, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨101, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨103, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨107, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨109, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨113, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨11, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨5, 3, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨127, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨131, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨137, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨139, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨149, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨151, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨157, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨163, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨167, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨13, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨173, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨179, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨181, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨191, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨193, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨197, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨199, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨211, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨223, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨227, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨229, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨233, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨239, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨241, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨251, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨2, 8, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨257, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨263, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨269, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨271, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨277, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨281, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨283, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨17, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨293, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨307, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨311, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨313, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨317, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨331, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨337, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨7, 3, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨347, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨349, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨353, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨359, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨19, 2, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨367, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨373, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨379, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨383, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨389, 1, by norm_num, by norm_num, by norm_num⟩
    · exact (isPrimePow_nat_iff _).mpr ⟨397, 1, by norm_num, by norm_num, by norm_num⟩
  have hc : s.card = 97 := by decide
  have hbound := Finset.card_le_card hs
  rw [hc] at hbound
  have hr : (97 : ℝ) ≤ ((Finset.filter IsPrimePow (Finset.Icc 1 400)).card : ℝ) := by
    exact_mod_cast hbound
  exact le_trans (by norm_num) hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
