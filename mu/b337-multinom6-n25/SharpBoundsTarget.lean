import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n25/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·25)!/(25!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 25)) : ℝ) / (((Nat.factorial 25) : ℝ) ^ 6))

theorem target_bound : target_pred (4102223686318152616645288965714366713713995819893525351158086033739833046195920736231306481648695301328088350720) := by
  unfold target_pred
  have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
  have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
      show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
  have hfac144 : Nat.factorial 144 = 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 144) (k := 48) (by decide),
      show (144 : ℕ) - 48 = 96 by rfl, hfac96]; rfl
  have hfac150 : Nat.factorial 150 = 57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 150) (k := 6) (by decide),
      show (150 : ℕ) - 6 = 144 by rfl, hfac144]; rfl
  have hnum : Nat.factorial (6 * 25) = 57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000000 := hfac150
  have hden : Nat.factorial 25 = 15511210043330985984000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
