import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under al/b55-alternating-harmonic-log2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Alternating Harmonic Series Lower Bound `C ≤ log 2`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k) / ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (Real.log 2)) ∧
  C ≤ Real.log 2

private theorem alternatingEven (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), (-1 : ℝ)^k * (1 / ((k+1 : ℕ) : ℝ))) =
    (harmonic (2*n) : ℝ) - (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    rw [Nat.mul_succ, show 2*n+2 = 2*n+1+1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [_root_.pow_succ', pow_mul, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, one_div]
    rw [show (2 : ℝ) * n + 1 + 1 = 2 * ((n : ℝ)+1) by ring, mul_inv]
    ring_nf
    rw [show (2 : ℝ) + (n : ℝ)*2 = (1+(n : ℝ))*2 by ring, mul_inv]
    ring

theorem target_bound : target_pred (69314718/100000000) := by
  refine ⟨?_, (by
    exact (by norm_num : (69314718/100000000 : ℝ) ≤ 0.6931471803).trans
      Real.log_two_gt_d9.le)⟩
  let a : ℕ → ℝ := fun k => 1 / ((k+1 : ℕ) : ℝ)
  let s : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, (-1 : ℝ)^k * a k
  have ha : Antitone a := antitone_iff_forall_lt.mpr fun i j h => by
    dsimp [a]
    gcongr
  have h0 : Filter.Tendsto a Filter.atTop (nhds 0) := by
    simp only [a, one_div]
    exact (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono
      (fun n => Nat.le_succ n) Filter.tendsto_id)).inv_tendsto_atTop
  obtain ⟨l, hl⟩ := ha.tendsto_alternating_series_of_tendsto_zero h0
  have hm : Filter.Tendsto (fun n : ℕ => 2*n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n => by dsimp; omega) Filter.tendsto_id
  have hh := (Real.tendsto_harmonic_sub_log.comp hm).sub Real.tendsto_harmonic_sub_log
  have hh' := hh.const_add (Real.log 2)
  simp only [sub_self, add_zero] at hh'
  have hEven : Filter.Tendsto (fun n => s (2*n)) Filter.atTop (nhds (Real.log 2)) := by
    apply hh'.congr'
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    rw [show s (2*n) = (harmonic (2*n) : ℝ) - (harmonic n : ℝ) from alternatingEven n]
    dsimp [Function.comp_def]
    push_cast
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (show n ≠ 0 by omega))]
    ring
  have hlim := tendsto_nhds_unique (hl.comp hm) hEven
  simpa only [s, a, mul_one_div, hlim] using hl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
