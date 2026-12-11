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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b101-carmichael-lambda-240/ (exclude .lake/) -/


namespace SharpBounds

/-- Carmichael Universal Exponent λ(240) ≤ C (Exact 4) (Exact exponent of the unit group (Z/240Z)×). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ C ∧
    ∀ a : ZMod 240, IsUnit a → a ^ m = 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  intro a unit
  have hcop : a.val.Coprime 240 := (ZMod.isUnit_iff_coprime a.val 240).mp (by rwa [ZMod.natCast_zmod_val])
  have hlt := a.val_lt
  have good0 : ∀ i : Fin 48, (i.val + 0).Coprime 240 →
      ((i.val + 0 : ℕ) : ZMod 240) ^ 4 = 1 := by decide
  have good48 : ∀ i : Fin 48, (i.val + 48).Coprime 240 →
      ((i.val + 48 : ℕ) : ZMod 240) ^ 4 = 1 := by decide
  have good96 : ∀ i : Fin 48, (i.val + 96).Coprime 240 →
      ((i.val + 96 : ℕ) : ZMod 240) ^ 4 = 1 := by decide
  have good144 : ∀ i : Fin 48, (i.val + 144).Coprime 240 →
      ((i.val + 144 : ℕ) : ZMod 240) ^ 4 = 1 := by decide
  have good192 : ∀ i : Fin 48, (i.val + 192).Coprime 240 →
      ((i.val + 192 : ℕ) : ZMod 240) ^ 4 = 1 := by decide
  rw [← ZMod.natCast_zmod_val a]
  by_cases h0 : a.val < 48
  · let b : Fin 48 := ⟨a.val - 0, by omega⟩
    have hb : b.val + 0 = a.val := by
      change (a.val - 0) + 0 = a.val
      omega
    simpa only [hb] using good0 b (by simpa only [hb] using hcop)
  by_cases h48 : a.val < 96
  · let b : Fin 48 := ⟨a.val - 48, by omega⟩
    have hb : b.val + 48 = a.val := by
      change (a.val - 48) + 48 = a.val
      omega
    simpa only [hb] using good48 b (by simpa only [hb] using hcop)
  by_cases h96 : a.val < 144
  · let b : Fin 48 := ⟨a.val - 96, by omega⟩
    have hb : b.val + 96 = a.val := by
      change (a.val - 96) + 96 = a.val
      omega
    simpa only [hb] using good96 b (by simpa only [hb] using hcop)
  by_cases h144 : a.val < 192
  · let b : Fin 48 := ⟨a.val - 144, by omega⟩
    have hb : b.val + 144 = a.val := by
      change (a.val - 144) + 144 = a.val
      omega
    simpa only [hb] using good144 b (by simpa only [hb] using hcop)
  let b : Fin 48 := ⟨a.val - 192, by omega⟩
  have hb : b.val + 192 = a.val := by
    change (a.val - 192) + 192 = a.val
    omega
  simpa only [hb] using good192 b (by simpa only [hb] using hcop)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
