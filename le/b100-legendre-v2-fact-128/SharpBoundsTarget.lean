import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b100-legendre-v2-fact-128/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre Valuation v_{2}(128!) ≥ C (Exact 127) (Exact 2-adic valuation of 128!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 128 / (2 ^ j) : ℕ) : ℝ) ∧
  (2 ^ 127 ∣ Nat.factorial 128)

theorem target_bound : target_pred (127) := by
  refine ⟨?_, ?_⟩
  · have h : (∑ j ∈ Finset.Icc (1 : ℕ) 8, 128 / (2 ^ j) : ℕ) = 127 := by decide +kernel
    rw [h]
    norm_num
  · have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
    have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
      rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
        show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
    have hfac128 : Nat.factorial 128 = 385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000000 := by
      rw [← Nat.factorial_mul_descFactorial (n := 128) (k := 32) (by decide),
        show (128 : ℕ) - 32 = 96 by rfl, hfac96]; rfl
    exact ⟨2266473492892894213172669801297728855456125068602158955680618267315816729004826866852861604666771560537596201951474583228930218003442810130412667755516771334223449230194091796875, by rw [hfac128]; rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
