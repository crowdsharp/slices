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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b100-legendre-v2-fact-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre Valuation v_{2}(100!) ≥ C (Exact 97) (Exact 2-adic valuation of 100!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 8, 100 / (2 ^ j) : ℕ) : ℝ) ∧
  (2 ^ 97 ∣ Nat.factorial 100)

theorem target_bound : target_pred (97) := by
  refine ⟨?_, ?_⟩
  · have h : (∑ j ∈ Finset.Icc (1 : ℕ) 8, 100 / (2 ^ j) : ℕ) = 97 := by decide +kernel
    rw [h]
    norm_num
  · have hfac48 : Nat.factorial 48 = 12413915592536072670862289047373375038521486354677760000000000 := rfl
    have hfac96 : Nat.factorial 96 = 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 := by
      rw [← Nat.factorial_mul_descFactorial (n := 96) (k := 48) (by decide),
        show (96 : ℕ) - 48 = 48 by rfl, hfac48]; rfl
    have hfac100 : Nat.factorial 100 = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 := by
      rw [← Nat.factorial_mul_descFactorial (n := 100) (k := 4) (by decide),
        show (100 : ℕ) - 4 = 96 by rfl, hfac96]; rfl
    exact ⟨588971222367687651371627846346807888288472382883312574253249804256440585603406374176100610302040933304083276457607746124267578125, by rw [hfac100]; rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
