import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21PorterConstWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21PorterConstWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b21-porter-const-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Porter's constant
    `(6 log 2 / π²) * (3 log 2 + 4 γ - 24/π² * (-∑' n, log(n+1)/(n+1)²) - 2) - 1/2`
    lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21PorterConstWidthBound (W : ℝ) : Prop :=
  ∃ (γ : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.range m, (1 : ℝ) / (k + 1)) - Real.log (m + 1))
      Filter.atTop (nhds γ) ∧
    let ζ'2 : ℝ := -(∑' n : ℕ, Real.log (n + 1 : ℝ) / ((n + 1 : ℝ) ^ 2))
    let cP : ℝ := (6 * Real.log 2 / Real.pi ^ 2) *
      (3 * Real.log 2 + 4 * γ - 24 / Real.pi ^ 2 * ζ'2 - 2) - 1 / 2
    (lo : ℝ) ≤ cP ∧ cP ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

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

private theorem log_two_bounds : (138629436111989/200000000000000) ≤ Real.log 2 ∧
    Real.log 2 ≤ (346573590279973/500000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_513_over_512 : (609756291/312500000000) ≤ Real.log (513/512) ∧
    Real.log (513/512) ≤ (19512201313/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_base_2 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_2 : (138629436111989/200000000000000) ≤ Real.log 2 ∧ Real.log 2 ≤ (346573590279973/500000000000000) := by
  have hp : Real.log (2:ℝ) = (1:ℝ)*Real.log 2 := by simp only [one_mul]
  have hf : Real.log (2:ℝ) = Real.log 2 + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_2.1,log_base_2.2]

private theorem log_base_3 : (4054651081081/10000000000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (2027325540541/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_3 : (219722457733609/200000000000000) ≤ Real.log 3 ∧ Real.log 3 ≤ (549306144334073/500000000000000) := by
  have hp : Real.log (2:ℝ) = (1:ℝ)*Real.log 2 := by simp only [one_mul]
  have hf : Real.log (3:ℝ) = Real.log 2 + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_3.1,log_base_3.2]

private theorem log_base_4 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_4 : (138629436111989/100000000000000) ≤ Real.log 4 ∧ Real.log 4 ≤ (346573590279973/250000000000000) := by
  have hp : Real.log (4:ℝ) = (2:ℝ)*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (4:ℝ) = Real.log 4 + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_4.1,log_base_4.2]

private theorem log_base_5 : (1115717756571/5000000000000) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (2231435513143/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_5 : (160943791243409/100000000000000) ≤ Real.log 5 ∧ Real.log 5 ≤ (100589869527137/62500000000000) := by
  have hp : Real.log (4:ℝ) = (2:ℝ)*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (5:ℝ) = Real.log 4 + Real.log (5/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_5.1,log_base_5.2]

private theorem log_base_6 : (4054651081081/10000000000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (2027325540541/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_6 : (179175946922799/100000000000000) ≤ Real.log 6 ∧ Real.log 6 ≤ (447939867307023/250000000000000) := by
  have hp : Real.log (4:ℝ) = (2:ℝ)*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (6:ℝ) = Real.log 4 + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_6.1,log_base_6.2]

private theorem log_base_7 : (2798078939677/5000000000000) ≤ Real.log (7/4) ∧
    Real.log (7/4) ≤ (1119231575871/2000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_7 : (194591014905529/100000000000000) ≤ Real.log 7 ∧ Real.log 7 ≤ (60809692157981/31250000000000) := by
  have hp : Real.log (4:ℝ) = (2:ℝ)*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (7:ℝ) = Real.log 4 + Real.log (7/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_7.1,log_base_7.2]

private theorem log_base_8 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_8 : (415888308335967/200000000000000) ≤ Real.log 8 ∧ Real.log 8 ≤ (1039720770839919/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (8:ℝ) = Real.log 8 + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_8.1,log_base_8.2]

private theorem log_base_9 : (1177830356563/10000000000000) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (294457589141/2500000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_9 : (439444915467227/200000000000000) ≤ Real.log 9 ∧ Real.log 9 ≤ (1098612288668119/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (9:ℝ) = Real.log 8 + Real.log (9/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_9.1,log_base_9.2]

private theorem log_base_10 : (1115717756571/5000000000000) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (2231435513143/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_10 : (460517018598807/200000000000000) ≤ Real.log 10 ∧ Real.log 10 ≤ (1151292546497069/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (10:ℝ) = Real.log 8 + Real.log (5/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_10.1,log_base_10.2]

private theorem log_base_11 : (636907462237/2000000000000) ≤ Real.log (11/8) ∧
    Real.log (11/8) ≤ (1592268655593/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_11 : (479579054559667/200000000000000) ≤ Real.log 11 ∧ Real.log 11 ≤ (1198947636399219/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (11:ℝ) = Real.log 8 + Real.log (11/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_11.1,log_base_11.2]

private theorem log_base_12 : (4054651081081/10000000000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (2027325540541/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_12 : (496981329957587/200000000000000) ≤ Real.log 12 ∧ Real.log 12 ≤ (1242453324894019/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (12:ℝ) = Real.log 8 + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_12.1,log_base_12.2]

private theorem log_base_13 : (4855078157817/10000000000000) ≤ Real.log (13/8) ∧
    Real.log (13/8) ≤ (2427539078909/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_13 : (512989871492307/200000000000000) ≤ Real.log 13 ∧ Real.log 13 ≤ (1282474678730819/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (13:ℝ) = Real.log 8 + Real.log (13/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_13.1,log_base_13.2]

private theorem log_base_14 : (2798078939677/5000000000000) ≤ Real.log (7/4) ∧
    Real.log (7/4) ≤ (1119231575871/2000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_14 : (527811465923047/200000000000000) ≤ Real.log 14 ∧ Real.log 14 ≤ (1319528664807669/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (14:ℝ) = Real.log 8 + Real.log (7/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_14.1,log_base_14.2]

private theorem log_base_15 : (6286086594223/10000000000000) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (392880412139/625000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_15 : (541610040220427/200000000000000) ≤ Real.log 15 ∧ Real.log 15 ≤ (1354025100551119/500000000000000) := by
  have hp : Real.log (8:ℝ) = (3:ℝ)*Real.log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (15:ℝ) = Real.log 8 + Real.log (15/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_15.1,log_base_15.2]

private theorem log_base_16 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_16 : (138629436111989/50000000000000) ≤ Real.log 16 ∧ Real.log 16 ≤ (346573590279973/125000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (16:ℝ) = Real.log 16 + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_16.1,log_base_16.2]

private theorem log_base_17 : (151561554541/2500000000000) ≤ Real.log (17/16) ∧
    Real.log (17/16) ≤ (121249243633/2000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_17 : (141660667202809/50000000000000) ≤ Real.log 17 ∧ Real.log 17 ≤ (708303336014071/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (17:ℝ) = Real.log 16 + Real.log (17/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_17.1,log_base_17.2]

private theorem log_base_18 : (1177830356563/10000000000000) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (294457589141/2500000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_18 : (36129646973701/12500000000000) ≤ Real.log 18 ∧ Real.log 18 ≤ (361296469737023/125000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (18:ℝ) = Real.log 16 + Real.log (9/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_18.1,log_base_18.2]

private theorem log_base_19 : (859251284633/5000000000000) ≤ Real.log (19/16) ∧
    Real.log (19/16) ≤ (1718502569267/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_19 : (147221948958319/50000000000000) ≤ Real.log 19 ∧ Real.log 19 ≤ (736109744791621/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (19:ℝ) = Real.log 16 + Real.log (19/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_19.1,log_base_19.2]

private theorem log_base_20 : (1115717756571/5000000000000) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (2231435513143/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_20 : (149786613677699/50000000000000) ≤ Real.log 20 ∧ Real.log 20 ≤ (748933068388521/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (20:ℝ) = Real.log 16 + Real.log (5/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_20.1,log_base_20.2]

private theorem log_base_21 : (679834288709/2500000000000) ≤ Real.log (21/16) ∧
    Real.log (21/16) ≤ (2719337154837/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_21 : (152226121886169/50000000000000) ≤ Real.log 21 ∧ Real.log 21 ≤ (761130609430871/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (21:ℝ) = Real.log 16 + Real.log (21/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_21.1,log_base_21.2]

private theorem log_base_22 : (636907462237/2000000000000) ≤ Real.log (11/8) ∧
    Real.log (11/8) ≤ (1592268655593/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_22 : (77276061333957/25000000000000) ≤ Real.log 22 ∧ Real.log 22 ≤ (193190153334899/62500000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (22:ℝ) = Real.log 16 + Real.log (11/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_22.1,log_base_22.2]

private theorem log_base_23 : (3629054936893/10000000000000) ≤ Real.log (23/16) ∧
    Real.log (23/16) ≤ (1814527468447/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_23 : (78387355398227/25000000000000) ≤ Real.log 23 ∧ Real.log 23 ≤ (97984194247787/31250000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (23:ℝ) = Real.log 16 + Real.log (23/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_23.1,log_base_23.2]

private theorem log_base_24 : (4054651081081/10000000000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (2027325540541/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_24 : (79451345758697/25000000000000) ≤ Real.log 24 ∧ Real.log 24 ≤ (198628364396749/62500000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (24:ℝ) = Real.log 16 + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_24.1,log_base_24.2]

private theorem log_base_25 : (1115717756571/2500000000000) ≤ Real.log (25/16) ∧
    Real.log (25/16) ≤ (892574205257/2000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_25 : (160943791243409/50000000000000) ≤ Real.log 25 ∧ Real.log 25 ≤ (804718956217071/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (25:ℝ) = Real.log 16 + Real.log (25/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_25.1,log_base_25.2]

private theorem log_base_26 : (4855078157817/10000000000000) ≤ Real.log (13/8) ∧
    Real.log (13/8) ≤ (2427539078909/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_26 : (81452413450537/25000000000000) ≤ Real.log 26 ∧ Real.log 26 ≤ (203631033626349/62500000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (26:ℝ) = Real.log 16 + Real.log (13/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_26.1,log_base_26.2]

private theorem log_base_27 : (1046496287529/2000000000000) ≤ Real.log (27/16) ∧
    Real.log (27/16) ≤ (2616240718823/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_27 : (82395921650107/25000000000000) ≤ Real.log 27 ∧ Real.log 27 ≤ (102994902062637/31250000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (27:ℝ) = Real.log 16 + Real.log (27/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_27.1,log_base_27.2]

private theorem log_base_28 : (2798078939677/5000000000000) ≤ Real.log (7/4) ∧
    Real.log (7/4) ≤ (1119231575871/2000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_28 : (166610225508759/50000000000000) ≤ Real.log 28 ∧ Real.log 28 ≤ (833051127543821/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (28:ℝ) = Real.log 16 + Real.log (7/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_28.1,log_base_28.2]

private theorem log_base_29 : (2973535538733/5000000000000) ≤ Real.log (29/16) ∧
    Real.log (29/16) ≤ (5947071077467/10000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_29 : (168364791499319/50000000000000) ≤ Real.log 29 ∧ Real.log 29 ≤ (841823957496621/250000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (29:ℝ) = Real.log 16 + Real.log (29/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_29.1,log_base_29.2]

private theorem log_base_30 : (6286086594223/10000000000000) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (392880412139/625000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_30 : (5314370908847/1562500000000) ≤ Real.log 30 ∧ Real.log 30 ≤ (425149672707773/125000000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (30:ℝ) = Real.log 16 + Real.log (15/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_30.1,log_base_30.2]

private theorem log_base_31 : (6613984822453/10000000000000) ≤ Real.log (31/16) ∧
    Real.log (31/16) ≤ (3306992411227/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_31 : (85849680112127/25000000000000) ≤ Real.log 31 ∧ Real.log 31 ≤ (53656050070081/15625000000000) := by
  have hp : Real.log (16:ℝ) = (4:ℝ)*Real.log 2 := by rw [show (16:ℝ)=2^4 by norm_num,Real.log_pow]; norm_num
  have hf : Real.log (31:ℝ) = Real.log 16 + Real.log (31/16) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf,hp]
  constructor <;> linarith only [log_two_bounds.1,log_two_bounds.2,log_base_31.1,log_base_31.2]

open Filter

private noncomputable def portTerm (x : ℝ) := Real.log x / x^2
private noncomputable def portTail (x : ℝ) := (Real.log x + 1)/x
private noncomputable def portCoeff : ℝ := Real.log 32/32

private theorem log32_eq : Real.log 32 = 5*Real.log 2 := by
  rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow]
  norm_num

private theorem log32_ge : 1 ≤ Real.log 32 := by
  rw [log32_eq]
  linarith only [log_two_bounds.1]

private theorem portTail_diff {x : ℝ} (hx : (32:ℝ) ≤ x) :
    portTail x-portTail (x+1) ≤ portTerm x ∧
    portTerm x ≤ portTail x-portTail (x+1) + portCoeff*(1/x-1/(x+1)) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 0 < x+1 := by positivity
  have hlx : 1 ≤ Real.log x := log32_ge.trans (Real.log_le_log (by norm_num) hx)
  have hlow := Real.log_le_sub_one_of_pos (div_pos hx0 hx1)
  have hhigh := Real.log_le_sub_one_of_pos (div_pos hx1 hx0)
  rw [Real.log_div hx0.ne' hx1.ne',show x/(x+1)-1 = -(1/(x+1)) by field_simp [hx1.ne'] <;> ring] at hlow
  rw [Real.log_div hx1.ne' hx0.ne',show (x+1)/x-1 = 1/x by field_simp [hx0.ne'] <;> ring] at hhigh
  have hδ : 1/(x+1) ≤ Real.log (x+1)-Real.log x := by linarith only [hlow]
  have hD : portTail x - portTail (x+1) =
      (Real.log x+1)/(x*(x+1)) - (Real.log (x+1)-Real.log x)/(x+1) := by
    unfold portTail
    field_simp [hx0.ne',hx1.ne'] <;> ring
  have hDlow : Real.log x/(x*(x+1)) ≤ portTail x-portTail (x+1) := by
    rw [hD]
    have h := div_le_div_of_nonneg_right hhigh hx1.le
    rw [div_div] at h
    rw [show (Real.log x+1)/(x*(x+1)) = Real.log x/(x*(x+1))+1/(x*(x+1)) by ring] 
    linarith only [h]
  have hDhigh : portTail x-portTail (x+1) ≤
      (Real.log x*(x+1)+1)/(x*(x+1)^2) := by
    rw [hD]
    have h := div_le_div_of_nonneg_right hδ hx1.le
    have he : (Real.log x+1)/(x*(x+1))-1/(x+1)/(x+1) =
        (Real.log x*(x+1)+1)/(x*(x+1)^2) := by
      field_simp [hx0.ne',hx1.ne'] <;> ring
    linarith only [h,he]
  have hfrac : Real.log x/x ≤ portCoeff := by
    unfold portCoeff
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0:ℝ)<32))
    rw [Real.log_div hx0.ne' (by norm_num)] at h
    apply (div_le_div_iff₀ hx0 (by norm_num)).2
    have hp := mul_nonneg (sub_nonneg.mpr log32_ge) (sub_nonneg.mpr hx)
    nlinarith only [h,hp]
  constructor
  · apply hDhigh.trans
    unfold portTerm
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hp := mul_nonneg (sub_nonneg.mpr hlx) (by positivity : (0:ℝ) ≤ x^2)
    nlinarith only [hp,mul_nonneg hx0.le (show 0 ≤ Real.log x by linarith only [hlx])]
  · have h := mul_le_mul_of_nonneg_right hfrac (by positivity : (0:ℝ) ≤ 1/(x*(x+1)))
    have heq : portTerm x = Real.log x/(x*(x+1))+(Real.log x/x)*(1/(x*(x+1))) := by
      unfold portTerm
      field_simp [hx0.ne',hx1.ne'] <;> ring
    have hd : 1/x-1/(x+1) = 1/(x*(x+1)) := by field_simp [hx0.ne',hx1.ne'] <;> ring
    rw [hd,heq]
    linarith only [h,hDlow]

private noncomputable def portPartial (n : ℕ) := ∑ k ∈ Finset.range n, portTerm ((k:ℝ)+1)

private theorem portPartial_succ (n : ℕ) :
    portPartial (n+1) = portPartial n + portTerm ((n:ℝ)+1) := Finset.sum_range_succ _ n

private theorem portTerm_nonneg (k : ℕ) : 0 ≤ portTerm ((k:ℝ)+1) :=
  div_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)

private theorem portTail_tendsto :
    Tendsto (fun n : ℕ => portTail ((n:ℝ)+32)) atTop (nhds 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+32)/((n:ℝ)+32)) atTop (nhds 0) := by
    have hc := (hreal.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 32)
    change Tendsto (fun n : ℕ => Real.log ((n+32:ℕ):ℝ)/((n+32:ℕ):ℝ)) atTop (nhds 0) at hc
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hc
  have h2 : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+32)) atTop (nhds 0) := by
    have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 31)
    change Tendsto (fun n : ℕ => 1/(((n+31:ℕ):ℝ)+1)) atTop (nhds 0) at hc
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (31:ℝ)+1=32 by norm_num] using hc
  simpa only [portTail,add_div,add_zero] using h1.add h2

private theorem portSeries_bounds :
    portPartial 31+portTail 32 ≤ ∑' k : ℕ, portTerm ((k:ℝ)+1) ∧
    ∑' k : ℕ, portTerm ((k:ℝ)+1) ≤ portPartial 31+portTail 32+portCoeff/32 := by
  let u (n : ℕ) := portPartial (n+31)
  let lo (n : ℕ) := u n + portTail ((n:ℝ)+32)
  let hi (n : ℕ) := u n + portTail ((n:ℝ)+32) + portCoeff / ((n:ℝ)+32)
  have hstep (n : ℕ) : u (n+1) = u n + portTerm ((n:ℝ)+32) := by
    simp only [u,show n+1+31=n+31+1 by omega,portPartial_succ,Nat.cast_add,Nat.cast_ofNat]
    norm_num [add_assoc]
  have hlow : Monotone lo := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [lo,hstep,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+32=(n:ℝ)+32+1 by ring]
    linarith only [(portTail_diff (x := (n:ℝ)+32) (by linarith only [Nat.cast_nonneg (α := ℝ) n])).1]
  have hhigh : Antitone hi := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hi,hstep,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+32=(n:ℝ)+32+1 by ring]
    have h := (portTail_diff (x := (n:ℝ)+32) (by linarith only [Nat.cast_nonneg (α := ℝ) n])).2
    simp only [mul_sub,mul_one_div] at h
    linarith only [h]
  have hu : Monotone u := monotone_nat_of_le_succ (fun n => by
    rw [hstep]
    have hn : 1 ≤ (n:ℝ)+32 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg hn) (sq_nonneg _)))
  have hBd : BddAbove (Set.range u) := ⟨hi 0, by
    rintro _ ⟨n,rfl⟩
    have hn : 1 ≤ (n:ℝ)+32 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hp : 0 ≤ portTail ((n:ℝ)+32) := by
      unfold portTail
      exact div_nonneg (add_nonneg (Real.log_nonneg hn) zero_le_one) (by positivity)
    have hq : 0 ≤ portCoeff / ((n:ℝ)+32) := by
      unfold portCoeff
      exact div_nonneg (div_nonneg (by linarith only [log32_ge]) (by norm_num)) (by positivity)
    exact (show u n ≤ hi n by unfold hi; linarith only [hp,hq]).trans (hhigh (Nat.zero_le n))⟩
  have hlim := tendsto_atTop_ciSup hu hBd
  have hrec : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+32)) atTop (nhds 0) := by
    have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 31)
    change Tendsto (fun n : ℕ => 1/(((n+31:ℕ):ℝ)+1)) atTop (nhds 0) at hc
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_assoc,show (31:ℝ)+1=32 by norm_num] using hc
  have hrec' : Tendsto (fun n : ℕ => portCoeff/((n:ℝ)+32)) atTop (nhds 0) := by
    simpa only [mul_zero, mul_one_div] using hrec.const_mul portCoeff
  have hl : Tendsto lo atTop (nhds (iSup u)) := by
    simpa only [lo,add_zero] using hlim.add portTail_tendsto
  have hh : Tendsto hi atTop (nhds (iSup u)) := by
    simpa only [hi,add_zero] using (hlim.add portTail_tendsto).add hrec'
  have hbase : Tendsto portPartial atTop (nhds (iSup u)) :=
    (tendsto_add_atTop_iff_nat 31).1 hlim
  have hs := (hasSum_iff_tendsto_nat_of_nonneg portTerm_nonneg (iSup u)).2 hbase
  rw [hs.tsum_eq]
  exact ⟨by simpa only [lo,u,Nat.zero_add,Nat.cast_zero,zero_add] using hlow.ge_of_tendsto hl 0,
    by simpa only [hi,u,Nat.zero_add,Nat.cast_zero,zero_add] using hhigh.le_of_tendsto hh 0⟩

private def portHarmonicScaled : ℕ → ℕ
  | 0 => 0
  | n+1 => portHarmonicScaled n + 10000000000/(n+1)

private theorem portHarmonicBounds (n : ℕ) :
  (portHarmonicScaled n : ℝ)/10000000000 ≤ (harmonic n : ℝ) ∧
    (harmonic n : ℝ) ≤ ((portHarmonicScaled n:ℝ)+(n:ℝ))/10000000000 := by
  induction n with
  | zero => norm_num [portHarmonicScaled,harmonic_zero]
  | succ n ih =>
    have hp : 0 < (n:ℝ)+1 := by positivity
    have h₁ := Nat.div_mul_le_self 10000000000 (n+1)
    have h₂ := Nat.lt_mul_div_succ 10000000000 (Nat.succ_pos n)
    have hl : (((10000000000/(n+1) : ℕ):ℝ)/10000000000) ≤ ((n:ℝ)+1)⁻¹ := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ (by norm_num) hp).2
      exact_mod_cast (show (10000000000/(n+1))*(n+1) ≤ 1*10000000000 by simpa using h₁)
    have hu : ((n:ℝ)+1)⁻¹ ≤ (((10000000000/(n+1):ℕ):ℝ)+1)/10000000000 := by
      rw [inv_eq_one_div]
      apply (div_le_div_iff₀ hp (by norm_num)).2
      exact_mod_cast (show 1*10000000000 ≤ (10000000000/(n+1)+1)*(n+1) by
        simpa only [one_mul,mul_comm] using h₂.le)
    simp only [portHarmonicScaled, Nat.cast_add,Nat.cast_one,harmonic_succ,Rat.cast_add,
      Rat.cast_inv,Rat.cast_natCast, Nat.cast_succ]
    have ihl := ih.1
    have ihu := ih.2
    constructor <;> linarith only [ihl,ihu,hl,hu]


set_option maxRecDepth 4096 in
private theorem port_gamma_bracket :
    (0.5762406 : ℝ) ≤ Real.eulerMascheroniConstant ∧
      Real.eulerMascheroniConstant ≤ 0.578192 := by
  have hH := portHarmonicBounds 512
  rw [show portHarmonicScaled 512 = 68165165098 by rfl] at hH
  have h₁ := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 512).le
  have h₂ := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 512).le
  have hL512 : Real.log 512 = 9*Real.log 2 := by
    rw [show (512:ℝ)=2^9 by norm_num,Real.log_pow]
    norm_num
  have hL513 : Real.log 513 = 9*Real.log 2 + Real.log (513/512) := by
    rw [← hL512, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h₁' : (harmonic 512:ℝ) - Real.log 513 ≤ Real.eulerMascheroniConstant := by
    simpa only [Real.eulerMascheroniSeq,Nat.cast_ofNat,show (512:ℝ)+1=513 by norm_num] using h₁
  have h₂' : Real.eulerMascheroniConstant ≤ (harmonic 512:ℝ)-Real.log 512 := by
    simpa only [Real.eulerMascheroniSeq',show (512:ℕ) ≠ 0 by decide,if_false,Nat.cast_ofNat] using h₂
  rw [hL513] at h₁'
  rw [hL512] at h₂'
  norm_num only [Nat.cast_ofNat] at hH
  constructor
  · linarith only [h₁',hH.1,log_two_bounds.2,log_513_over_512.2]
  · linarith only [h₂',hH.2,log_two_bounds.1]

private theorem harmonic_cast_sum (n : ℕ) :
    (harmonic n : ℝ) = ∑ k ∈ Finset.range n, (1:ℝ)/((k:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [harmonic_succ, Finset.sum_range_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      Nat.cast_succ, one_div]

private theorem port_partial_numeric : (7962866713/10000000000) ≤ portPartial 31 ∧ portPartial 31 ≤ (3981433357/5000000000) := by
  norm_num [portPartial,Finset.sum_range_succ,portTerm]
  constructor
  · linarith only [log_nat_2.1, log_nat_3.1, log_nat_4.1, log_nat_5.1, log_nat_6.1, log_nat_7.1, log_nat_8.1, log_nat_9.1, log_nat_10.1, log_nat_11.1, log_nat_12.1, log_nat_13.1, log_nat_14.1, log_nat_15.1, log_nat_16.1, log_nat_17.1, log_nat_18.1, log_nat_19.1, log_nat_20.1, log_nat_21.1, log_nat_22.1, log_nat_23.1, log_nat_24.1, log_nat_25.1, log_nat_26.1, log_nat_27.1, log_nat_28.1, log_nat_29.1, log_nat_30.1, log_nat_31.1]
  · linarith only [log_nat_2.2, log_nat_3.2, log_nat_4.2, log_nat_5.2, log_nat_6.2, log_nat_7.2, log_nat_8.2, log_nat_9.2, log_nat_10.2, log_nat_11.2, log_nat_12.2, log_nat_13.2, log_nat_14.2, log_nat_15.2, log_nat_16.2, log_nat_17.2, log_nat_18.2, log_nat_19.2, log_nat_20.2, log_nat_21.2, log_nat_22.2, log_nat_23.2, log_nat_24.2, log_nat_25.2, log_nat_26.2, log_nat_27.2, log_nat_28.2, log_nat_29.2, log_nat_30.2, log_nat_31.2]

private theorem port_series_numeric :
    (0.9358409 : ℝ) ≤ (∑' k : ℕ, portTerm ((k:ℝ)+1)) ∧
    (∑' k : ℕ, portTerm ((k:ℝ)+1)) ≤ (0.9392255 : ℝ) := by
  obtain ⟨hl,hu⟩ := portSeries_bounds
  simp only [portTail,portCoeff,log32_eq] at hl hu
  exact ⟨by linarith only [hl,port_partial_numeric.1,log_two_bounds.1],
    by linarith only [hu,port_partial_numeric.2,log_two_bounds.2]⟩

private noncomputable def portExpression : ℝ :=
    (6*Real.log 2/Real.pi^2) *
      (3*Real.log 2+4*Real.eulerMascheroniConstant+
        (24/Real.pi^2)*(∑' k : ℕ, portTerm ((k:ℝ)+1))-2)-1/2

private theorem port_checked : (146367/100000) ≤ portExpression ∧ portExpression ≤ (73523/50000) := by
  have hpos : 0 < Real.pi^2 := by positivity
  have hpl : (3.14159265358979323846 : ℝ)^2 ≤ Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have hpu : Real.pi^2 ≤ (3.14159265358979323847 : ℝ)^2 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  have hFL : (105345739159/250000000000) ≤ 6*Real.log 2/Real.pi^2 := by
    apply (le_div_iff₀ hpos).2
    linarith only [hpu,log_two_bounds.1]
  have hFU : 6*Real.log 2/Real.pi^2 ≤ (421382956637/1000000000000) := by
    apply (div_le_iff₀ hpos).2
    linarith only [hpl,log_two_bounds.2]
  have hKL : (303963550927/125000000000) ≤ 24/Real.pi^2 := by
    apply (le_div_iff₀ hpos).2
    linarith only [hpu]
  have hKU : 24/Real.pi^2 ≤ (2431708407417/1000000000000) := by
    apply (div_le_iff₀ hpos).2
    linarith only [hpl]
  let S := ∑' k : ℕ, portTerm ((k:ℝ)+1)
  let X := 3*Real.log 2+4*Real.eulerMascheroniConstant+(24/Real.pi^2)*S-2
  have hSL : (0.9358409:ℝ) ≤ S := port_series_numeric.1
  have hSU : S ≤ (0.9392255:ℝ) := port_series_numeric.2
  have hXL : (23300480631/5000000000) ≤ X := by
    unfold X
    have h := mul_le_mul hKL hSL (by norm_num) (by positivity)
    linarith only [h,log_two_bounds.1,port_gamma_bracket.1]
  have hXU : X ≤ (9352264173/2000000000) := by
    unfold X
    have h := mul_le_mul hKU hSU ((by norm_num : (0:ℝ) ≤ 0.9358409).trans hSL) (by norm_num)
    linarith only [h,log_two_bounds.2,port_gamma_bracket.2]
  change (146367/100000) ≤ (6*Real.log 2/Real.pi^2)*X-1/2 ∧
      (6*Real.log 2/Real.pi^2)*X-1/2 ≤ (73523/50000)
  constructor
  · have h := mul_le_mul hFL hXL (by norm_num) (by positivity)
    linarith only [h]
  · have h := mul_le_mul hFU hXU ((by norm_num : (0:ℝ) ≤ (23300480631/5000000000)).trans hXL) (by norm_num)
    linarith only [h]

theorem target_bound : B21PorterConstWidthBound (679/100000) := by
  refine ⟨Real.eulerMascheroniConstant, (146367/100000), (73523/50000), ?_, ?_⟩
  · apply Real.tendsto_eulerMascheroniSeq.congr
    intro n
    rw [Real.eulerMascheroniSeq,harmonic_cast_sum]
  · dsimp only
    have hc := port_checked
    unfold portExpression portTerm at hc
    norm_num only [Rat.cast_ofNat,Rat.cast_div]
    constructor
    · convert hc.1 using 1 <;> ring
    · constructor
      · convert hc.2 using 1 <;> ring
      · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
