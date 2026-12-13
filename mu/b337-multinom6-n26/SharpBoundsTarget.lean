import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n26/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·26)!/(26!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 26)) : ℝ) / (((Nat.factorial 26) : ℝ) ^ 6))

theorem target_bound : target_pred (173647379387125552531756188551006684360600842331423011050526081735118051514855681599895968633089501889081030471270400) := by
  unfold target_pred
  have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
  have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
      show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
  have hfac144 : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 144) (k := 48) (by decide),
      show (144 : ℕ) - 48 = 96 by rfl, hfac96]; rfl
  have hfac156 : Nat.factorial 156 = 747106292628289444708380937293831544659502112248691679154935029028947927533099589206864815366798234329153235562080607562019236871366935959116501738803666174537810867225241796085310597754619259343815926673638047312709851500780194770609766400000000000000000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 156) (k := 12) (by decide),
      show (156 : ℕ) - 12 = 144 by rfl, hfac144]; rfl
  have hnum : Nat.factorial (6 * 26) = 747106292628289444708380937293831544659502112248691679154935029028947927533099589206864815366798234329153235562080607562019236871366935959116501738803666174537810867225241796085310597754619259343815926673638047312709851500780194770609766400000000000000000000000000000000000000 := hfac156
  have hden : Nat.factorial 26 = 403291461126605635584000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
