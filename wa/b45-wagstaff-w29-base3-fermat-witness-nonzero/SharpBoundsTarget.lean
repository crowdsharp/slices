/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b45-wagstaff-w29-base3-fermat-witness-nonzero/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

open Mathlib.Tactic.Primality

/- @donor: modular-power-representative | Turn a checked natural modular power into an exact representative of a ZMod power minus one -/
section CrowdSharpDonor

/-- Interpret an already checked modular power as an equality in `ZMod`. -/
theorem modular_power_cast (b e m r : ℕ) (hpow : powMod b e m = r) :
    (b : ZMod m)^e = (r : ZMod m) := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod (b^e) m, ← powMod_def, hpow]

/-- Recover the canonical natural representative when the certificate is reduced. -/
theorem modular_power_val (b e m r : ℕ) (hpow : powMod b e m = r) (hlt : r < m) :
    ((b : ZMod m)^e).val = r := by
  rw [modular_power_cast b e m r hpow, ZMod.val_natCast_of_lt hlt]

/-- For a positive representative, subtracting one needs no modular wraparound. -/
theorem modular_power_sub_one_val (b e m r : ℕ) (hpow : powMod b e m = r)
    (hpos : 1 ≤ r) (hlt : r < m) :
    (((b : ZMod m)^e - 1).val : ℕ) = r - 1 := by
  rw [modular_power_cast b e m r hpow, ← Nat.cast_one, ← Nat.cast_sub hpos,
    ZMod.val_natCast_of_lt (by omega)]

example : (((3 : ZMod 11)^2 - 1).val : ℕ) = 8 :=
  modular_power_sub_one_val 3 2 11 9 (by decide +kernel) (by decide) (by decide)

example : ((2 : ZMod 178956971)^178956970).val = 1 :=
  modular_power_val 2 178956970 178956971 1 (by decide +kernel) (by decide)

end CrowdSharpDonor
/- @end_donor -/

theorem wagstaff29_residue : (((3 : ZMod 178956971)^178956970 - 1).val : ℕ) = 47986470 :=
  modular_power_sub_one_val 3 178956970 178956971 47986471 (by decide +kernel) (by decide) (by decide)


namespace SharpBounds

/-- Base-3 Fermat Compositeness Witness (3^{W₂₉ − 1} − 1) mod W₂₉ ≥ C on Base-2 Pseudoprime W₂₉ = (2²⁹ + 1)/3 (`(3^(W_29 - 1) - 1) mod W_29 >= C  (1 -> sharp 47986470, exposing composite Poulet W_29)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let W29 : ℕ := (2 ^ 29 + 1) / 3
  Nat.Prime 29 ∧ C ≤ ((((3 : ZMod W29) ^ (W29 - 1) - 1).val : ℕ) : ℝ)

theorem target_bound : target_pred (47986470 : ℝ) := by
  change Nat.Prime 29 ∧ (47986470 : ℝ) ≤ (↑(((3 : ZMod 178956971)^178956970 - 1).val) : ℝ)
  rw [wagstaff29_residue]
  exact ⟨by norm_num, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
