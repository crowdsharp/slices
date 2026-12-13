import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n21/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·21)!/(21!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 21)) : ℝ) / (((Nat.factorial 21) : ℝ) ^ 6))

theorem target_bound : target_pred (1333776106941816440754743673370546563927621109516089717040002037330007468010495066012480000000) := by
  unfold target_pred
  have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
  have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
      show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
  have hfac126 : Nat.factorial 126 = 23721732428800468856771473051394170805702085973808045661837377170052497697783313457227249544076486314839447086187187275319400401837013955325179315652376928996065123321190898603130880000000000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 126) (k := 30) (by decide),
      show (126 : ℕ) - 30 = 96 by rfl, hfac96]; rfl
  have hnum : Nat.factorial (6 * 21) = 23721732428800468856771473051394170805702085973808045661837377170052497697783313457227249544076486314839447086187187275319400401837013955325179315652376928996065123321190898603130880000000000000000000000000000000 := hfac126
  have hden : Nat.factorial 21 = 51090942171709440000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
