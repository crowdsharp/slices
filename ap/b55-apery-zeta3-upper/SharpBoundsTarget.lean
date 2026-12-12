import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ap/b55-apery-zeta3-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `ζ(3) = ∑' n : ℕ, 1 / (n + 1)^3 ≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3) ≤ C

set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

private def scale : ℕ := 1000000000000

private def fixedPrefix (d : ℕ → ℕ) (s : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => fixedPrefix d s n + s n * ↑(scale / d n)

private theorem fixedTerm (d : ℕ) (hd : 0 < d) :
    |1 / (d : ℝ) - ((scale / d : ℕ) : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hscale : 0 < (scale : ℝ) := by norm_num [scale]
  have hlo : ((scale / d : ℕ) : ℝ) * (d : ℝ) ≤ (scale : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self scale d
  have hhi : (scale : ℝ) < (d : ℝ) * (((scale / d : ℕ) : ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ scale hd
  have h₁ : ((scale / d : ℕ) : ℝ) / (scale : ℝ) ≤ (1:ℝ) / (d : ℝ) := (div_le_div_iff₀ hscale hdR).2 (by simpa only [one_mul] using hlo)
  have h₂ : (1 : ℝ)/(d : ℝ) ≤ (((scale / d : ℕ) : ℝ)+1) / (scale : ℝ) :=
    (div_le_div_iff₀ hdR hscale).2 (by simpa only [one_mul, mul_one, mul_comm] using hhi.le)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  rw [add_div] at h₂
  exact (sub_le_iff_le_add').mpr h₂

private theorem fixedError (d : ℕ → ℕ) (s : ℕ → ℤ)
    (hd : ∀ k, 0 < d k) (hs : ∀ k, |((s k : ℤ) : ℝ)| = 1) (n : ℕ) :
    |(∑ k ∈ Finset.range n, (s k : ℝ) * (1 / (d k : ℝ))) -
      ((fixedPrefix d s n : ℤ) : ℝ) / (scale : ℝ)| ≤ (n : ℝ) / (scale : ℝ) := by
  induction n with
  | zero => simp [fixedPrefix, scale]
  | succ n ih =>
    rw [Finset.sum_range_succ, fixedPrefix]
    push_cast only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_succ]
    rw [add_div, add_div, mul_div_assoc, add_sub_add_comm, ← mul_sub]
    refine (abs_add_le ..).trans (add_le_add ih ?_)
    rw [abs_mul, hs, one_mul]
    exact fixedTerm (d n) (hd n)

private def denom (n : ℕ) : ℕ := (n+1)^3

private theorem denomCast (n : ℕ) : (denom n : ℝ) = ((n : ℝ)+1)^3 := by
  simp only [denom, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

private theorem zetaSummable : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)^3) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))

set_option maxRecDepth 12000 in
private theorem zetaFixed : fixedPrefix denom (fun _ => 1) 1000 = 1202056403170 := rfl

private theorem zetaError :
    |(∑ k ∈ Finset.range 1000, (1 : ℝ) / ((k : ℝ)+1)^3) -
      (1202056403170 : ℝ) / (scale : ℝ)| ≤ (1000 : ℝ) / (scale : ℝ) := by
  simpa only [denomCast, zetaFixed, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, one_mul] using
    fixedError denom (fun _ => 1) (by intro k; unfold denom; positivity) (by simp) 1000

private noncomputable def inverseTailMajorant (x : ℝ) : ℝ := 1 / (2 * x^2)

private theorem inverseTailStep (x : ℝ) (hx : 1 ≤ x) :
    (1 : ℝ) / (x + 1)^3 ≤ inverseTailMajorant x - inverseTailMajorant (x+1) := by
  have hp : 0 < x := by linarith
  have hs : 0 < x + 1 := by linarith
  unfold inverseTailMajorant
  field_simp [hp, hs]
  nlinarith only [hx, sq_nonneg x, pow_nonneg hp.le 3, pow_nonneg hp.le 4]

private theorem inverseTailAux (N M : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc (N + 1) (N + M), (1 : ℝ) / ((k : ℝ)^3)) ≤
    inverseTailMajorant N - inverseTailMajorant (N+M : ℕ) := by
  induction M with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    have hempty : Finset.Icc (N+1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
  | succ M ih =>
    rw [show N + (M+1) = (N+M)+1 by omega]
    rw [Finset.sum_Icc_succ_top (a := N+1) (b := N+M) (by omega)]
    push_cast
    have hNM : (1 : ℝ) ≤ (N+M : ℕ) := by exact_mod_cast (show 1 ≤ N+M by omega)
    have hstep := inverseTailStep (↑(N+M : ℕ)) hNM
    push_cast at ih hstep
    linarith only [ih, hstep]

private theorem zetaTail :
    (∑' n : ℕ, (1:ℝ)/((n:ℝ)+1001)^3) ≤ 1/(2*(1000:ℝ)^2) := by
  have hs : Summable (fun n : ℕ => (1:ℝ)/((n:ℝ)+1001)^3) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc,
      show (1000 : ℝ)+1=1001 by norm_num] using (summable_nat_add_iff 1000).mpr zetaSummable
  refine le_of_tendsto' hs.hasSum.tendsto_sum_nat fun M => ?_
  have h := inverseTailAux 1000 M (by decide)
  have ht := h.trans (sub_le_self _ (by unfold inverseTailMajorant; positivity))
  unfold inverseTailMajorant at ht
  have hEq : (∑ k ∈ Finset.Icc 1001 (1000+M), (1 : ℝ)/(k:ℝ)^3) =
      ∑ k ∈ Finset.range M, (1:ℝ)/((k:ℝ)+1001)^3 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    rw [show 1000+M+1-1001=M by omega]
    simp only [Nat.cast_add, Nat.cast_ofNat, add_comm]
  rwa [hEq] at ht

theorem target_bound : target_pred (120205695/100000000) := by
  have h := (abs_le.mp zetaError).2
  unfold scale at h
  norm_num at h
  have ht := zetaTail
  have he := zetaSummable.sum_add_tsum_nat_add 1000
  simp only [Nat.cast_add, Nat.cast_ofNat, add_assoc, show (1000 : ℝ)+1=1001 by norm_num] at he
  unfold target_pred
  rw [← he]
  linarith only [h, ht]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
