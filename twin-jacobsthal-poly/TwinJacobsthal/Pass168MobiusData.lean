import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

namespace TwinJacobsthal.Pass168
open scoped BigOperators

/-- Truncated Möbius table for d ≤ 154 used in the zero-lcm Chebyshev-Selberg step function. -/
noncomputable def mobius154 (d : ℕ) : ℤ :=
  ([0, 1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 1, 0, -1, -1, -1, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 1, -1, -1, 0, -1, 1, 0, 0, 1, -1, -1, 0, 0, 1, -1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 1, 1, 1, 0, -1, 0, 0, 0, -1, -1, -1, 0, -1, 1, -1, 0, -1, -1, 1, 0, -1, -1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, -1, 0, 1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, 1, 1, 0, 0, -1, 0, -1, 0, 0, -1][d]?).getD 0

noncomputable def c155Exact : ℚ := (-774925721037986124275366676266697490065342673242708598 : ℚ) / 34611295697669919712579145350075576244344879164724507541

noncomputable def mobCoeff (d : ℕ) : ℚ :=
  if d ≤ 154 then (mobius154 d : ℚ)
  else if d = 155 then c155Exact
  else 0

noncomputable def c155LoInt : ℤ := -22389388
noncomputable def c155HiInt : ℤ := -22389387
noncomputable def scaleC155 : ℤ := 1000000000
noncomputable def scaleW : ℕ := 1000000000000

theorem mobCoeff_harmonic_zero :
    (∑ d ∈ Finset.Icc 1 155, mobCoeff d / (d : ℚ)) = 0 := by
  decide +kernel

theorem c155_enclosure :
    (c155LoInt : ℚ) / scaleC155 ≤ c155Exact ∧ c155Exact ≤ (c155HiInt : ℚ) / scaleC155 := by
  decide +kernel

/-- Evaluate the integer part of the step function without indexing
the truncated Möbius table once for each divisor. -/
noncomputable def baseMobiusInteger (u : ℕ) : ℤ :=
    (u:ℤ)
    - ((u/2:ℕ):ℤ) - ((u/3:ℕ):ℤ) - ((u/5:ℕ):ℤ) + ((u/6:ℕ):ℤ)
    - ((u/7:ℕ):ℤ) + ((u/10:ℕ):ℤ) - ((u/11:ℕ):ℤ) - ((u/13:ℕ):ℤ)
    + ((u/14:ℕ):ℤ) + ((u/15:ℕ):ℤ) - ((u/17:ℕ):ℤ) - ((u/19:ℕ):ℤ)
    + ((u/21:ℕ):ℤ) + ((u/22:ℕ):ℤ) - ((u/23:ℕ):ℤ) + ((u/26:ℕ):ℤ)
    - ((u/29:ℕ):ℤ) - ((u/30:ℕ):ℤ) - ((u/31:ℕ):ℤ) + ((u/33:ℕ):ℤ)
    + ((u/34:ℕ):ℤ) + ((u/35:ℕ):ℤ) - ((u/37:ℕ):ℤ) + ((u/38:ℕ):ℤ)
    + ((u/39:ℕ):ℤ) - ((u/41:ℕ):ℤ) - ((u/42:ℕ):ℤ) - ((u/43:ℕ):ℤ)
    + ((u/46:ℕ):ℤ) - ((u/47:ℕ):ℤ) + ((u/51:ℕ):ℤ) - ((u/53:ℕ):ℤ)
    + ((u/55:ℕ):ℤ) + ((u/57:ℕ):ℤ) + ((u/58:ℕ):ℤ) - ((u/59:ℕ):ℤ)
    - ((u/61:ℕ):ℤ) + ((u/62:ℕ):ℤ) + ((u/65:ℕ):ℤ) - ((u/66:ℕ):ℤ)
    - ((u/67:ℕ):ℤ) + ((u/69:ℕ):ℤ) - ((u/70:ℕ):ℤ) - ((u/71:ℕ):ℤ)
    - ((u/73:ℕ):ℤ) + ((u/74:ℕ):ℤ) + ((u/77:ℕ):ℤ) - ((u/78:ℕ):ℤ)
    - ((u/79:ℕ):ℤ) + ((u/82:ℕ):ℤ) - ((u/83:ℕ):ℤ) + ((u/85:ℕ):ℤ)
    + ((u/86:ℕ):ℤ) + ((u/87:ℕ):ℤ) - ((u/89:ℕ):ℤ) + ((u/91:ℕ):ℤ)
    + ((u/93:ℕ):ℤ) + ((u/94:ℕ):ℤ) + ((u/95:ℕ):ℤ) - ((u/97:ℕ):ℤ)
    - ((u/101:ℕ):ℤ) - ((u/102:ℕ):ℤ) - ((u/103:ℕ):ℤ) - ((u/105:ℕ):ℤ)
    + ((u/106:ℕ):ℤ) - ((u/107:ℕ):ℤ) - ((u/109:ℕ):ℤ) - ((u/110:ℕ):ℤ)
    + ((u/111:ℕ):ℤ) - ((u/113:ℕ):ℤ) - ((u/114:ℕ):ℤ) + ((u/115:ℕ):ℤ)
    + ((u/118:ℕ):ℤ) + ((u/119:ℕ):ℤ) + ((u/122:ℕ):ℤ) + ((u/123:ℕ):ℤ)
    - ((u/127:ℕ):ℤ) + ((u/129:ℕ):ℤ) - ((u/130:ℕ):ℤ) - ((u/131:ℕ):ℤ)
    + ((u/133:ℕ):ℤ) + ((u/134:ℕ):ℤ) - ((u/137:ℕ):ℤ) - ((u/138:ℕ):ℤ)
    - ((u/139:ℕ):ℤ) + ((u/141:ℕ):ℤ) + ((u/142:ℕ):ℤ) + ((u/143:ℕ):ℤ)
    + ((u/145:ℕ):ℤ) + ((u/146:ℕ):ℤ) - ((u/149:ℕ):ℤ) - ((u/151:ℕ):ℤ)
    - ((u/154:ℕ):ℤ)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem base_mobius_integer_eq_sum (u : ℕ) :
    baseMobiusInteger u = ∑ d ∈ Finset.Icc 1 154, mobius154 d * ((u/d:ℕ):ℤ) := by
  have h := Finset.sum_insert (f:=fun d => mobius154 d * ((u/d:ℕ):ℤ))
    (show 0 ∉ Finset.Icc 1 154 by decide +kernel)
  rw [show insert 0 (Finset.Icc 1 154) = Finset.range 155 by decide +kernel] at h
  simp only [show mobius154 0 = 0 by rfl, zero_mul, zero_add] at h
  rw [← h]
  simp (config := {maxSteps := 250000}) [Finset.sum_range_succ,mobius154,baseMobiusInteger,sub_eq_add_neg]

/-- Integer-scaled ceiling of positive discrepancy term at u ∈ [1, 16383]. -/
noncomputable def posTermScaled (u : ℕ) : ℕ :=
  if u = 0 ∨ 16384 ≤ u then 0
  else
    let base : ℤ := baseMobiusInteger u
    let fvHi : ℤ := base * scaleC155 + c155HiInt * ((u / 155 : ℕ) : ℤ)
    if scaleC155 < fvHi then
      let diff : ℕ := (fvHi - scaleC155).toNat
      let den : ℕ := u * (u + 1) * 1000000000
      (diff * scaleW + den - 1) / den
    else 0

/-- Integer-scaled ceiling of negative discrepancy term at u ∈ [1, 16383]. -/
noncomputable def negTermScaled (u : ℕ) : ℕ :=
  if u = 0 ∨ 16384 ≤ u then 0
  else
    let base : ℤ := baseMobiusInteger u
    let fvLo : ℤ := base * scaleC155 + c155LoInt * ((u / 155 : ℕ) : ℤ)
    if fvLo < scaleC155 then
      let diff : ℕ := (scaleC155 - fvLo).toNat
      let den : ℕ := u * (u + 1) * 1000000000
      (diff * scaleW + den - 1) / den
    else 0

noncomputable def checkDiscrepancyBlock (blk posCap negCap : ℕ) : Bool :=
  decide ((∑ j ∈ Finset.range 64, posTermScaled (64 * blk + 1 + j)) ≤ posCap ∧
          (∑ j ∈ Finset.range 64, negTermScaled (64 * blk + 1 + j)) ≤ negCap)

end TwinJacobsthal.Pass168
