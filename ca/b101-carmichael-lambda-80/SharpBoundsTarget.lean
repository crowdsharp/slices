module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b101-carmichael-lambda-80/ (exclude .lake/) -/


namespace SharpBounds

/-- Carmichael Universal Exponent λ(80) ≤ C (Exact 4) (Exact exponent of the unit group (Z/80Z)×). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C ∧
    ∀ a : ZMod 80, IsUnit a → a ^ m = 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  intro a unit
  have hcop : a.val.Coprime 80 := (ZMod.isUnit_iff_coprime a.val 80).mp (by rwa [ZMod.natCast_zmod_val])
  have hlt := a.val_lt
  have good0 : ∀ i : Fin 48, (i.val + 0).Coprime 80 →
      ((i.val + 0 : ℕ) : ZMod 80) ^ 4 = 1 := by decide
  have good48 : ∀ i : Fin 32, (i.val + 48).Coprime 80 →
      ((i.val + 48 : ℕ) : ZMod 80) ^ 4 = 1 := by decide
  rw [← ZMod.natCast_zmod_val a]
  by_cases h0 : a.val < 48
  · let b : Fin 48 := ⟨a.val - 0, by omega⟩
    have hb : b.val + 0 = a.val := by
      change (a.val - 0) + 0 = a.val
      omega
    simpa only [hb] using good0 b (by simpa only [hb] using hcop)
  let b : Fin 32 := ⟨a.val - 48, by omega⟩
  have hb : b.val + 48 = a.val := by
    change (a.val - 48) + 48 = a.val
    omega
  simpa only [hb] using good48 b (by simpa only [hb] using hcop)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
