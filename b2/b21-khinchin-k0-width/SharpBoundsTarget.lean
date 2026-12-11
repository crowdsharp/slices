import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21KhinchinK0WidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21KhinchinK0WidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kh/b21-khinchin-k0-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Khinchin's constant
    `K₀ = ∏_{k ≥ 1} (1 + 1/(k(k+2)))^(log₂ k)` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21KhinchinK0WidthBound (W : ℝ) : Prop :=
  ∃ (K₀ : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ =>
        ∏ k ∈ Finset.Icc 1 N, (1 + ((k : ℝ) * ((k : ℝ) + 2))⁻¹) ^ (Real.log (k : ℝ) / Real.log 2))
      Filter.atTop (nhds K₀) ∧
    (lo : ℝ) ≤ K₀ ∧ K₀ ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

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

open Filter

private noncomputable def khStep (i : ℕ) : ℝ :=
  Real.log ((i:ℝ)+2) - Real.log ((i:ℝ)+1)

private noncomputable def khSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, khStep i * khStep (i+1)

private theorem khStep_eq (i : ℕ) : khStep i = Real.log (((i:ℝ)+2)/((i:ℝ)+1)) := by
  rw [Real.log_div (by positivity) (by positivity)]
  rfl

private theorem khStep_bounds (i : ℕ) :
    1/((i:ℝ)+2) ≤ khStep i ∧ khStep i ≤ 1/((i:ℝ)+1) := by
  have h1 : 0 < (i:ℝ)+1 := by positivity
  have h2 : 0 < (i:ℝ)+2 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  have hu := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h1.ne' h2.ne'] at hl
  rw [Real.log_div h2.ne' h1.ne'] at hu
  have hl' : ((i:ℝ)+1)/((i:ℝ)+2)-1 = -(1/((i:ℝ)+2)) := by field_simp [h2.ne'] <;> ring
  have hu' : ((i:ℝ)+2)/((i:ℝ)+1)-1 = 1/((i:ℝ)+1) := by field_simp [h1.ne'] <;> ring
  unfold khStep
  rw [hl'] at hl
  rw [hu'] at hu
  constructor <;> linarith only [hl,hu]

private theorem khStep_nonneg (i : ℕ) : 0 ≤ khStep i :=
  (by positivity : 0 ≤ 1/((i:ℝ)+2)).trans (khStep_bounds i).1

private theorem khSum_succ (n : ℕ) : khSum (n+1) = khSum n + khStep n * khStep (n+1) :=
  Finset.sum_range_succ _ n

private theorem kh_step_interval (n : ℕ) :
    (1/((n:ℝ)+2)-1/((n:ℝ)+3)) ≤ khStep n * khStep (n+1) ∧
      khStep n * khStep (n+1) ≤ (1/((n:ℝ)+1)-1/((n:ℝ)+2)) := by
  have he (r : ℝ) (hr : 0 < r) : 1/r - 1/(r+1) = (1/r)*(1/(r+1)) := by
    field_simp [hr.ne', (show 0 < r+1 by positivity).ne'] <;> ring
  have hl := mul_le_mul (khStep_bounds n).1 (khStep_bounds (n+1)).1 (by positivity) (khStep_nonneg n)
  have hu := mul_le_mul (khStep_bounds n).2 (khStep_bounds (n+1)).2
    (khStep_nonneg (n+1)) (by positivity)
  push_cast at hl hu
  rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring] at hl
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring] at hu
  constructor
  · rw [show (n:ℝ)+3=((n:ℝ)+2)+1 by ring, he _ (by positivity)]
    simpa only [add_assoc, show (2:ℝ)+1=3 by norm_num] using hl
  · rw [show (n:ℝ)+2=((n:ℝ)+1)+1 by ring, he _ (by positivity)]
    simpa only [add_assoc, one_add_one_eq_two] using hu

private theorem khSum_limit :
    ∃ L : ℝ, Filter.Tendsto khSum Filter.atTop (nhds L) ∧
      khSum 24+1/26 ≤ L ∧ L ≤ khSum 24+1/25 := by
  let lower (n : ℕ) := khSum n + 1/((n:ℝ)+2)
  let upper (n : ℕ) := khSum n + 1/((n:ℝ)+1)
  have hl : Monotone lower := by
    apply monotone_nat_of_le_succ
    intro n
    have hb := (kh_step_interval n).1
    simp only [lower, khSum_succ, Nat.cast_add, Nat.cast_one]
    rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring]
    linarith only [hb]
  have hu : Antitone upper := by
    apply antitone_nat_of_succ_le
    intro n
    have hb := (kh_step_interval n).2
    simp only [upper,khSum_succ, Nat.cast_add, Nat.cast_one]
    rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    linarith only [hb]
  have hm : Monotone khSum := by
    apply monotone_nat_of_le_succ
    intro n
    rw [khSum_succ]
    exact le_add_of_nonneg_right (mul_nonneg (khStep_nonneg n) (khStep_nonneg _))
  have hbd : BddAbove (Set.range khSum) := ⟨upper 0, by
    rintro _ ⟨n,rfl⟩
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 1/((n:ℝ)+1))).trans (hu (Nat.zero_le n))⟩
  have hlim := tendsto_atTop_ciSup hm hbd
  have h1 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) Filter.atTop (nhds 0) := by
    have hc := h1.comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => 1/(((n+1 : ℕ):ℝ)+1)) atTop (nhds 0) at hc
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hc
  have hL : Filter.Tendsto lower Filter.atTop (nhds (iSup khSum)) := by
    simpa only [lower,add_zero] using hlim.add h2
  have hU : Filter.Tendsto upper Filter.atTop (nhds (iSup khSum)) := by
    simpa only [upper,add_zero] using hlim.add h1
  refine ⟨iSup khSum,hlim,?_,?_⟩
  · have h := hl.ge_of_tendsto hL 24
    norm_num [lower] at h
    exact h
  · have h := hu.le_of_tendsto hU 24
    norm_num [upper] at h
    exact h

private theorem khAbel (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n+1), Real.log (k:ℝ)*(khStep (k-1)-khStep k)) =
      khSum n - Real.log ((n:ℝ)+1)*khStep (n+1) := by
  induction n with
  | zero => simp [khSum,Finset.Icc_self]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1+1), ih,khSum_succ]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have he : Real.log ((n:ℝ)+1+1) = Real.log ((n:ℝ)+1) + khStep n := by
      unfold khStep
      rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
      ring
    rw [he]
    ring

private theorem khLogTerm (k : ℕ) (hk : 1 ≤ k) :
    Real.log (1+((k:ℝ)*((k:ℝ)+2))⁻¹) = khStep (k-1)-khStep k := by
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith only [hkR]
  have hk₁ : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hk₂ : (0:ℝ) < (k:ℝ)+2 := by positivity
  have he : 1+((k:ℝ)*((k:ℝ)+2))⁻¹ = ((k:ℝ)+1)^2/((k:ℝ)*((k:ℝ)+2)) := by
    field_simp [hk₀.ne',hk₂.ne'] <;> ring
  rw [he,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_mul hk₀.ne' hk₂.ne']
  unfold khStep
  rw [Nat.cast_sub hk,Nat.cast_one]
  rw [show (k:ℝ)-1+1=k by ring, show (k:ℝ)-1+2=(k:ℝ)+1 by ring]
  ring

private theorem khError_tendsto :
    Filter.Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)*khStep (n+1)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hb : Filter.Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/((n:ℝ)+1)) Filter.atTop (nhds 0) := by
    have hc := (hreal.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => Real.log ((n+1:ℕ):ℝ)/((n+1:ℕ):ℝ)) atTop (nhds 0) at hc
    simpa only [Nat.cast_add,Nat.cast_one] using hc
  apply squeeze_zero _ _ hb
  · intro n
    exact mul_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n])) (khStep_nonneg _)
  · intro n
    have hle := (khStep_bounds (n+1)).2
    push_cast at hle
    have hpos : 0 < (n:ℝ)+1 := by positivity
    have hr : 1/((n:ℝ)+1+1) ≤ 1/((n:ℝ)+1) :=
      one_div_le_one_div_of_le hpos (by linarith)
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      mul_le_mul_of_nonneg_left (hle.trans hr) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) n] : (1:ℝ) ≤ (n:ℝ)+1))

private theorem khProd_limit (L : ℝ) (hL : Filter.Tendsto khSum Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N,
        (1+((k:ℝ)*((k:ℝ)+2))⁻¹) ^ (Real.log (k:ℝ)/Real.log 2))
      Filter.atTop (nhds (Real.exp (L/Real.log 2))) := by
  apply (Filter.tendsto_add_atTop_iff_nat 1).1
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    ((hL.sub khError_tendsto).div_const (Real.log 2))
  simp only [sub_zero] at h
  apply h.congr
  intro n
  simp only [Function.comp_apply]
  rw [← khAbel,div_eq_mul_inv,Finset.sum_mul,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro k hk
  rw [Real.rpow_def_of_pos (by positivity),khLogTerm k (Finset.mem_Icc.mp hk).1]
  congr 1
  ring

private theorem kh_step_0 : (6931471805599/10000000000000) ≤ khStep 0 ∧ khStep 0 ≤ (8664339757/12500000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_1 : (4054651081081/10000000000000) ≤ khStep 1 ∧ khStep 1 ≤ (2027325540541/5000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_2 : (2876820724517/10000000000000) ≤ khStep 2 ∧ khStep 2 ≤ (1438410362259/5000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_3 : (1115717756571/5000000000000) ≤ khStep 3 ∧ khStep 3 ≤ (2231435513143/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_4 : (1823215567939/10000000000000) ≤ khStep 4 ∧ khStep 4 ≤ (91160778397/500000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_5 : (24086043723/156250000000) ≤ khStep 5 ∧ khStep 5 ≤ (1541506798273/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_6 : (267062785249/2000000000000) ≤ khStep 6 ∧ khStep 6 ≤ (667656963123/5000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_7 : (1177830356563/10000000000000) ≤ khStep 7 ∧ khStep 7 ≤ (294457589141/2500000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_8 : (526802578289/5000000000000) ≤ khStep 8 ∧ khStep 8 ≤ (1053605156579/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_9 : (953101798043/10000000000000) ≤ khStep 9 ∧ khStep 9 ≤ (238275449511/2500000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_10 : (108764221237/1250000000000) ≤ khStep 10 ∧ khStep 10 ≤ (870113769897/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_11 : (160085415347/2000000000000) ≤ khStep 11 ∧ khStep 11 ≤ (6253336537/78125000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_12 : (741079721537/10000000000000) ≤ khStep 12 ∧ khStep 12 ≤ (370539860769/5000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_13 : (689928714869/10000000000000) ≤ khStep 13 ∧ khStep 13 ≤ (68992871487/1000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_14 : (5163081691/80000000000) ≤ khStep 14 ∧ khStep 14 ≤ (40336575711/625000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_15 : (151561554541/2500000000000) ≤ khStep 15 ∧ khStep 15 ≤ (121249243633/2000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_16 : (571584138399/10000000000000) ≤ khStep 16 ∧ khStep 16 ≤ (714480173/12500000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_17 : (270336106351/5000000000000) ≤ khStep 17 ∧ khStep 17 ≤ (540672212703/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_18 : (4103463551/80000000000) ≤ khStep 18 ∧ khStep 18 ≤ (128233235969/2500000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_19 : (243950820847/5000000000000) ≤ khStep 19 ∧ khStep 19 ≤ (97580328339/2000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_20 : (116300039087/2500000000000) ≤ khStep 20 ∧ khStep 20 ≤ (465200156349/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_21 : (111129406427/2500000000000) ≤ khStep 21 ∧ khStep 21 ≤ (444517625709/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_22 : (425596144187/10000000000000) ≤ khStep 22 ∧ khStep 22 ≤ (106399036047/2500000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_23 : (204109972601/5000000000000) ≤ khStep 23 ∧ khStep 23 ≤ (408219945203/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_step_24 : (98051782883/2500000000000) ≤ khStep 24 ∧ khStep 24 ≤ (392207131533/10000000000000) := by
  rw [khStep_eq]
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_sum_numeric : (6455057507/10000000000) ≤ khSum 24 ∧ khSum 24 ≤ (1613764377/2500000000) := by
  unfold khSum
  norm_num [Finset.sum_range_succ]
  constructor
  · have h0 := mul_le_mul kh_step_0.1 kh_step_1.1 (by norm_num : 0 ≤ ((4054651081081/10000000000000) : ℝ)) (khStep_nonneg 0)
    have h1 := mul_le_mul kh_step_1.1 kh_step_2.1 (by norm_num : 0 ≤ ((2876820724517/10000000000000) : ℝ)) (khStep_nonneg 1)
    have h2 := mul_le_mul kh_step_2.1 kh_step_3.1 (by norm_num : 0 ≤ ((1115717756571/5000000000000) : ℝ)) (khStep_nonneg 2)
    have h3 := mul_le_mul kh_step_3.1 kh_step_4.1 (by norm_num : 0 ≤ ((1823215567939/10000000000000) : ℝ)) (khStep_nonneg 3)
    have h4 := mul_le_mul kh_step_4.1 kh_step_5.1 (by norm_num : 0 ≤ ((24086043723/156250000000) : ℝ)) (khStep_nonneg 4)
    have h5 := mul_le_mul kh_step_5.1 kh_step_6.1 (by norm_num : 0 ≤ ((267062785249/2000000000000) : ℝ)) (khStep_nonneg 5)
    have h6 := mul_le_mul kh_step_6.1 kh_step_7.1 (by norm_num : 0 ≤ ((1177830356563/10000000000000) : ℝ)) (khStep_nonneg 6)
    have h7 := mul_le_mul kh_step_7.1 kh_step_8.1 (by norm_num : 0 ≤ ((526802578289/5000000000000) : ℝ)) (khStep_nonneg 7)
    have h8 := mul_le_mul kh_step_8.1 kh_step_9.1 (by norm_num : 0 ≤ ((953101798043/10000000000000) : ℝ)) (khStep_nonneg 8)
    have h9 := mul_le_mul kh_step_9.1 kh_step_10.1 (by norm_num : 0 ≤ ((108764221237/1250000000000) : ℝ)) (khStep_nonneg 9)
    have h10 := mul_le_mul kh_step_10.1 kh_step_11.1 (by norm_num : 0 ≤ ((160085415347/2000000000000) : ℝ)) (khStep_nonneg 10)
    have h11 := mul_le_mul kh_step_11.1 kh_step_12.1 (by norm_num : 0 ≤ ((741079721537/10000000000000) : ℝ)) (khStep_nonneg 11)
    have h12 := mul_le_mul kh_step_12.1 kh_step_13.1 (by norm_num : 0 ≤ ((689928714869/10000000000000) : ℝ)) (khStep_nonneg 12)
    have h13 := mul_le_mul kh_step_13.1 kh_step_14.1 (by norm_num : 0 ≤ ((5163081691/80000000000) : ℝ)) (khStep_nonneg 13)
    have h14 := mul_le_mul kh_step_14.1 kh_step_15.1 (by norm_num : 0 ≤ ((151561554541/2500000000000) : ℝ)) (khStep_nonneg 14)
    have h15 := mul_le_mul kh_step_15.1 kh_step_16.1 (by norm_num : 0 ≤ ((571584138399/10000000000000) : ℝ)) (khStep_nonneg 15)
    have h16 := mul_le_mul kh_step_16.1 kh_step_17.1 (by norm_num : 0 ≤ ((270336106351/5000000000000) : ℝ)) (khStep_nonneg 16)
    have h17 := mul_le_mul kh_step_17.1 kh_step_18.1 (by norm_num : 0 ≤ ((4103463551/80000000000) : ℝ)) (khStep_nonneg 17)
    have h18 := mul_le_mul kh_step_18.1 kh_step_19.1 (by norm_num : 0 ≤ ((243950820847/5000000000000) : ℝ)) (khStep_nonneg 18)
    have h19 := mul_le_mul kh_step_19.1 kh_step_20.1 (by norm_num : 0 ≤ ((116300039087/2500000000000) : ℝ)) (khStep_nonneg 19)
    have h20 := mul_le_mul kh_step_20.1 kh_step_21.1 (by norm_num : 0 ≤ ((111129406427/2500000000000) : ℝ)) (khStep_nonneg 20)
    have h21 := mul_le_mul kh_step_21.1 kh_step_22.1 (by norm_num : 0 ≤ ((425596144187/10000000000000) : ℝ)) (khStep_nonneg 21)
    have h22 := mul_le_mul kh_step_22.1 kh_step_23.1 (by norm_num : 0 ≤ ((204109972601/5000000000000) : ℝ)) (khStep_nonneg 22)
    have h23 := mul_le_mul kh_step_23.1 kh_step_24.1 (by norm_num : 0 ≤ ((98051782883/2500000000000) : ℝ)) (khStep_nonneg 23)
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]
  · have h0 := mul_le_mul kh_step_0.2 kh_step_1.2 (khStep_nonneg 1) (by norm_num : 0 ≤ ((8664339757/12500000000) : ℝ))
    have h1 := mul_le_mul kh_step_1.2 kh_step_2.2 (khStep_nonneg 2) (by norm_num : 0 ≤ ((2027325540541/5000000000000) : ℝ))
    have h2 := mul_le_mul kh_step_2.2 kh_step_3.2 (khStep_nonneg 3) (by norm_num : 0 ≤ ((1438410362259/5000000000000) : ℝ))
    have h3 := mul_le_mul kh_step_3.2 kh_step_4.2 (khStep_nonneg 4) (by norm_num : 0 ≤ ((2231435513143/10000000000000) : ℝ))
    have h4 := mul_le_mul kh_step_4.2 kh_step_5.2 (khStep_nonneg 5) (by norm_num : 0 ≤ ((91160778397/500000000000) : ℝ))
    have h5 := mul_le_mul kh_step_5.2 kh_step_6.2 (khStep_nonneg 6) (by norm_num : 0 ≤ ((1541506798273/10000000000000) : ℝ))
    have h6 := mul_le_mul kh_step_6.2 kh_step_7.2 (khStep_nonneg 7) (by norm_num : 0 ≤ ((667656963123/5000000000000) : ℝ))
    have h7 := mul_le_mul kh_step_7.2 kh_step_8.2 (khStep_nonneg 8) (by norm_num : 0 ≤ ((294457589141/2500000000000) : ℝ))
    have h8 := mul_le_mul kh_step_8.2 kh_step_9.2 (khStep_nonneg 9) (by norm_num : 0 ≤ ((1053605156579/10000000000000) : ℝ))
    have h9 := mul_le_mul kh_step_9.2 kh_step_10.2 (khStep_nonneg 10) (by norm_num : 0 ≤ ((238275449511/2500000000000) : ℝ))
    have h10 := mul_le_mul kh_step_10.2 kh_step_11.2 (khStep_nonneg 11) (by norm_num : 0 ≤ ((870113769897/10000000000000) : ℝ))
    have h11 := mul_le_mul kh_step_11.2 kh_step_12.2 (khStep_nonneg 12) (by norm_num : 0 ≤ ((6253336537/78125000000) : ℝ))
    have h12 := mul_le_mul kh_step_12.2 kh_step_13.2 (khStep_nonneg 13) (by norm_num : 0 ≤ ((370539860769/5000000000000) : ℝ))
    have h13 := mul_le_mul kh_step_13.2 kh_step_14.2 (khStep_nonneg 14) (by norm_num : 0 ≤ ((68992871487/1000000000000) : ℝ))
    have h14 := mul_le_mul kh_step_14.2 kh_step_15.2 (khStep_nonneg 15) (by norm_num : 0 ≤ ((40336575711/625000000000) : ℝ))
    have h15 := mul_le_mul kh_step_15.2 kh_step_16.2 (khStep_nonneg 16) (by norm_num : 0 ≤ ((121249243633/2000000000000) : ℝ))
    have h16 := mul_le_mul kh_step_16.2 kh_step_17.2 (khStep_nonneg 17) (by norm_num : 0 ≤ ((714480173/12500000000) : ℝ))
    have h17 := mul_le_mul kh_step_17.2 kh_step_18.2 (khStep_nonneg 18) (by norm_num : 0 ≤ ((540672212703/10000000000000) : ℝ))
    have h18 := mul_le_mul kh_step_18.2 kh_step_19.2 (khStep_nonneg 19) (by norm_num : 0 ≤ ((128233235969/2500000000000) : ℝ))
    have h19 := mul_le_mul kh_step_19.2 kh_step_20.2 (khStep_nonneg 20) (by norm_num : 0 ≤ ((97580328339/2000000000000) : ℝ))
    have h20 := mul_le_mul kh_step_20.2 kh_step_21.2 (khStep_nonneg 21) (by norm_num : 0 ≤ ((465200156349/10000000000000) : ℝ))
    have h21 := mul_le_mul kh_step_21.2 kh_step_22.2 (khStep_nonneg 22) (by norm_num : 0 ≤ ((444517625709/10000000000000) : ℝ))
    have h22 := mul_le_mul kh_step_22.2 kh_step_23.2 (khStep_nonneg 23) (by norm_num : 0 ≤ ((106399036047/2500000000000) : ℝ))
    have h23 := mul_le_mul kh_step_23.2 kh_step_24.2 (khStep_nonneg 24) (by norm_num : 0 ≤ ((408219945203/10000000000000) : ℝ))
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

private theorem kh_log_a : (367007178527/1250000000000) ≤ Real.log (268251/200000) ∧
      Real.log (268251/200000) ≤ (2936057428217/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_log_b : (591665034309/2000000000000) ≤ Real.log (268849/200000) ∧
      Real.log (268849/200000) ≤ (1479162585773/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem kh_log_two : (6931471805599/10000000000000) ≤ Real.log 2 ∧ Real.log 2 ≤ (8664339757/12500000000) := by
  simpa only [khStep, Nat.cast_zero, zero_add, Real.log_one, sub_zero] using kh_step_0

private theorem kh_log_exponent {L : ℝ} (hL : khSum 24+1/26 ≤ L) (hU : L ≤ khSum 24+1/25) :
    Real.log ((268251/100000) : ℝ) ≤ L/Real.log 2 ∧
      L/Real.log 2 ≤ Real.log ((268849/100000) : ℝ) := by
  have hd := Real.log_pos (by norm_num : (1:ℝ)<2)
  have ha : Real.log ((268251/100000) : ℝ) = Real.log 2 + Real.log (268251/200000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hb : Real.log ((268849/100000) : ℝ) = Real.log 2 + Real.log (268849/200000) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  constructor
  · apply (le_div_iff₀ hd).2
    rw [ha]
    have hsum : Real.log 2 + Real.log (268251/200000) ≤ (9867529233817/10000000000000) :=
      by linarith only [kh_log_two.2,kh_log_a.2]
    have h := mul_le_mul hsum kh_log_two.2 hd.le (by norm_num)
    linarith only [h, hL, kh_sum_numeric.1]
  · apply (div_le_iff₀ hd).2
    rw [hb]
    have hsum : (1236224622143/1250000000000) ≤ Real.log 2 + Real.log (268849/200000) :=
      by linarith only [kh_log_two.1,kh_log_b.1]
    have h := mul_le_mul hsum (show (6931471805599/10000000000000) ≤ Real.log 2 from kh_log_two.1) (by norm_num)
      (le_trans (by norm_num) hsum)
    linarith only [h, hU, kh_sum_numeric.2]

theorem target_bound : B21KhinchinK0WidthBound (299/50000) := by
  obtain ⟨L,h,hl,hu⟩ := khSum_limit
  obtain ⟨h₁,h₂⟩ := kh_log_exponent hl hu
  refine ⟨Real.exp (L/Real.log 2), (268251/100000), (268849/100000), khProd_limit L h, ?_, ?_, by norm_num⟩
  · have he := Real.exp_le_exp.mpr h₁
    rw [Real.exp_log (by norm_num)] at he
    norm_num at he ⊢
    exact he
  · have he := Real.exp_le_exp.mpr h₂
    rw [Real.exp_log (by norm_num)] at he
    norm_num at he ⊢
    exact he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
