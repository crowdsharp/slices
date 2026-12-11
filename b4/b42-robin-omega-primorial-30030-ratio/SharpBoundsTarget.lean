import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b42-robin-omega-primorial-30030-ratio/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Robin Normalized Distinct-Prime-Factor Ratio ω(30030) · ln ln 30030 / ln 30030 ≥ C (`6 * ln(ln(30030)) / ln(30030) >= C  (13/10 = 1.30 -> sharp 1.35778108...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 30030
  C ≤ ((((Finset.Icc 2 13).filter (fun p => Nat.Prime p ∧ p ∣ n)).card : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)

private theorem log_bracket_of_series (q l u : ℝ) (hq : 1 ≤ q)
    (hlo : l ≤ 2*∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1))
    (hhi : 2*((∑ j ∈ Finset.range 16, ((q-1)/(q+1))^(2*j+1)/(2*j+1)) +
      ((q-1)/(q+1))^33/(1-((q-1)/(q+1))^2)) ≤ u) :
    l ≤ Real.log q ∧ Real.log q ≤ u := by
  let z := (q-1)/(q+1)
  have hden : 0 < q+1 := by linarith
  have h0 : 0 ≤ z := div_nonneg (by linarith) hden.le
  have h1 : z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have heq : (1+z)/(1-z) = q := by
    have hj : 1-z ≠ 0 := by linarith
    apply (div_eq_iff hj).2
    dsimp only [z]
    field_simp [hden.ne']
    ring
  have hl := Real.sum_range_le_log_div h0 h1 16
  have hu := Real.log_div_le_sum_range_add h0 h1 16
  rw [heq] at hl hu
  constructor <;> linarith only [hl, hu, hlo, hhi]

private theorem log_two_bounds : (0.693147180559945 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (0.693147180559946 : ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN_scaled : (605891633138/1000000000000:ℝ) ≤ Real.log (15015/8192) ∧
    Real.log (15015/8192) ≤ (605891633139/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logN : (10309952160975/1000000000000:ℝ) ≤ Real.log (30030/1) ∧
    Real.log (30030/1) ≤ (10309952160980/1000000000000:ℝ) := by
  rw [show (30030/1:ℝ) = 2^14*(15015/8192) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logN_scaled.1,log_two_bounds.1]
  · linarith only [logN_scaled.2,log_two_bounds.2]

private theorem logLower_scaled : (253668116277/1000000000000:ℝ) ≤ Real.log (412398086439/320000000000) ∧
    Real.log (412398086439/320000000000) ≤ (253668116278/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logLower : (2333109657955/1000000000000:ℝ) ≤ Real.log (412398086439/40000000000) ∧
    Real.log (412398086439/40000000000) ≤ (2333109657960/1000000000000:ℝ) := by
  rw [show (412398086439/40000000000:ℝ) = 2^3*(412398086439/320000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logLower_scaled.1,log_two_bounds.1]
  · linarith only [logLower_scaled.2,log_two_bounds.2]

private theorem logUpper_scaled : (253668116278/1000000000000:ℝ) ≤ Real.log (515497608049/400000000000) ∧
    Real.log (515497608049/400000000000) ≤ (253668116279/1000000000000:ℝ) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem logUpper : (2333109657955/1000000000000:ℝ) ≤ Real.log (515497608049/50000000000) ∧
    Real.log (515497608049/50000000000) ≤ (2333109657960/1000000000000:ℝ) := by
  rw [show (515497608049/50000000000:ℝ) = 2^3*(515497608049/400000000000) by norm_num,
    Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  constructor
  · linarith only [logUpper_scaled.1,log_two_bounds.1]
  · linarith only [logUpper_scaled.2,log_two_bounds.2]

private theorem log_n : (10309952160975/1000000000000:ℝ) ≤ Real.log 30030 ∧ Real.log 30030 ≤ (10309952160980/1000000000000:ℝ) := by
  simpa only [div_one] using logN

private theorem log_log_n :
    (2333109657955/1000000000000:ℝ) ≤ Real.log (Real.log 30030) ∧
      Real.log (Real.log 30030) ≤ (2333109657960/1000000000000:ℝ) := by
  have hl : (0:ℝ) < 10309952160975/1000000000000 := by norm_num
  have hlow : (2333109657955/1000000000000:ℝ) ≤ Real.log (10309952160975/1000000000000) := by
    convert logLower.1 using 1 <;> norm_num
  have hhigh : Real.log (10309952160980/1000000000000) ≤ (2333109657960/1000000000000:ℝ) := by
    convert logUpper.2 using 1 <;> norm_num
  exact ⟨hlow.trans (Real.log_le_log hl log_n.1),
    (Real.log_le_log (hl.trans_le log_n.1) log_n.2).trans hhigh⟩

private theorem certified_factors : (30030:ℕ).primeFactors = {2,3,5,7,11,13} := by
  rw [show (30030:ℕ) = 2*3*5*7*11*13 by decide]
  rw [Nat.primeFactors_mul (a:=2*3*5*7*11) (b:=13) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a:=2*3*5*7) (b:=11) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a:=2*3*5) (b:=7) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a:=2*3) (b:=5) (by decide) (by decide)]
  rw [Nat.primeFactors_mul (a:=2) (b:=3) (by decide) (by decide)]
  simp only [(by decide : Nat.Prime 2).primeFactors,(by decide : Nat.Prime 3).primeFactors,(by decide : Nat.Prime 5).primeFactors,(by decide : Nat.Prime 7).primeFactors,(by decide : Nat.Prime 11).primeFactors,(by decide : Nat.Prime 13).primeFactors]
  decide

private theorem factor_count :
    ((Finset.Icc 2 13).filter (fun p => Nat.Prime p ∧ p∣30030)).card = 6 := by
  have hs : ((Finset.Icc 2 13).filter (fun p => Nat.Prime p ∧ p∣30030)) = (30030:ℕ).primeFactors := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
    constructor
    · intro h
      exact ⟨h.2.1,h.2.2,by decide⟩
    · intro h
      refine ⟨⟨h.1.two_le,?_⟩,h.1,h.2.1⟩
      have hm : p ∈ (30030:ℕ).primeFactors := Nat.mem_primeFactors.mpr h
      rw [certified_factors] at hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [hs,certified_factors]
  decide

theorem target_bound : target_pred (13577810768/10000000000) := by
  unfold target_pred
  try dsimp only
  rw [factor_count]
  apply (le_div_iff₀ ((by norm_num : (0:ℝ)<10309952160975/1000000000000).trans_le log_n.1)).mpr
  have h1 := mul_le_mul_of_nonneg_left log_n.2 (by norm_num : (0:ℝ) ≤ 13577810768/10000000000)
  have h2 := mul_le_mul_of_nonneg_left log_log_n.1 (by norm_num : (0:ℝ) ≤ 6)
  norm_num only [Nat.cast_ofNat]
  linarith only [h1,h2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
