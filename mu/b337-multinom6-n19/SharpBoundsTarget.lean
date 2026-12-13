import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n19/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·19)!/(19!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 19)) : ℝ) / (((Nat.factorial 19) : ℝ) ^ 6))

theorem target_bound : target_pred (785008237169497073315085943673722461442951066428275289895978259278260401299200000000) := by
  unfold target_pred
  have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
  have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
      show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
  have hfac114 : Nat.factorial 114 = 2543559733472187557120132004189335234812341496026552301496526393412538629248600474981599398141467853800514886431180030568224218435400019580180261753940817530060800000000000000000000000000 := by
    rw [← Nat.factorial_mul_descFactorial (n := 114) (k := 18) (by decide),
      show (114 : ℕ) - 18 = 96 by rfl, hfac96]; rfl
  have hnum : Nat.factorial (6 * 19) = 2543559733472187557120132004189335234812341496026552301496526393412538629248600474981599398141467853800514886431180030568224218435400019580180261753940817530060800000000000000000000000000 := hfac114
  have hden : Nat.factorial 19 = 121645100408832000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
