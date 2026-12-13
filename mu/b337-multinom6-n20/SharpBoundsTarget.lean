import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n20/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·20)!/(20!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 20)) : ℝ) / (((Nat.factorial 20) : ℝ) ^ 6))

theorem target_bound : target_pred (32258646836814191456643382465470061226277351265102961033974332661920396272363597643360000) := by
  unfold target_pred
  have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
  have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
      show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
  have hfac120 : Nat.factorial 120 = 6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 120) (k := 24) (by decide),
      show (120 : ℕ) - 24 = 96 by rfl, hfac96]; rfl
  have hnum : Nat.factorial (6 * 20) = 6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000000 := hfac120
  have hden : Nat.factorial 20 = 2432902008176640000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
