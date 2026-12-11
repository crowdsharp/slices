import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/b46-gram-point-second-g2-stirling-enclosure/ (exclude .lake/) -/


namespace SharpBounds

/-- Second Gram Point g₂ ≤ C Solving ϑ_{Stirling}(g₂) = 2π (Bracketing the Third Zeta Zero γ₃ ≈ 25.01086) (`unique t > 20 with (t/2)*log(t/(2*pi)) - t/2 - pi/8 + 1/(48*t) = 2*pi : t <= C  (28 -> sharp 27.670182...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ t : ℝ, 20 < t ∧ (t / 2) * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t) = 2 * Real.pi ∧ t ≤ C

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

private noncomputable def phase (t : ℝ) :=
  t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8

private theorem phase_mono {x y : ℝ} (hx : 2*Real.pi < x) (hxy : x < y) :
    phase x < phase y := by
  have hπ : 0 < 2*Real.pi := by positivity
  have hxp : 0 < x := hπ.trans hx
  have hyp := hxp.trans hxy
  have hlx : 0 < Real.log (x/(2*Real.pi)) :=
    Real.log_pos ((lt_div_iff₀ hπ).2 (by simpa only [one_mul] using hx))
  have hl := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
  have hh := mul_le_mul_of_nonneg_left hl hyp.le
  rw [Real.log_div hxp.ne' hyp.ne'] at hh
  have he : y*(x/y-1) = x-y := by field_simp <;> ring
  rw [he] at hh
  have hpos := mul_pos (sub_pos.mpr hxy) hlx
  unfold phase
  rw [Real.log_div hxp.ne' hπ.ne'] at hpos
  rw [Real.log_div hxp.ne' hπ.ne', Real.log_div hyp.ne' hπ.ne']
  nlinarith only [hpos, hh]

private theorem log_two_bounds : (138629436111989/200000000000000) ≤ Real.log 2 ∧
    Real.log 2 ≤ (346573590279973/500000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem phase_log_g2_left : (9618395443003/100000000000000) ≤ Real.log (55048078606289/50000000000000) ∧
    Real.log (55048078606289/50000000000000) ≤ (1923679088601/20000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem g2_left : phase (5534036459/200000000) + 1 / (48 * (5534036459/200000000)) < (2 : ℝ) * Real.pi := by
  have hq : (5534036459/200000000) / (2*Real.pi*4) ≤ (55048078606289/50000000000000) := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [Real.pi_gt_d20]
  have hlog := Real.log_le_log (show 0 < (5534036459/200000000)/(2*Real.pi*4) by positivity) hq
  have hb := phase_log_g2_left.2
  have h2 := log_two_bounds.2
  have hscale : Real.log (4 : ℝ) = (2 : ℝ)*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hformula : Real.log ((5534036459/200000000)/(2*Real.pi)) =
      Real.log (4 : ℝ) + Real.log ((5534036459/200000000)/(2*Real.pi*4)) := by
    rw [← Real.log_mul (by norm_num) (by positivity : 0 < ((5534036459/200000000) : ℝ)/(2*Real.pi*4)).ne']
    congr 1
    field_simp [Real.pi_ne_zero]
  unfold phase
  rw [hformula, hscale]
  nlinarith only [hlog, hb, h2, Real.pi_gt_d20, Real.pi_lt_d20]

private theorem phase_log_g2_right : (4809197723309/50000000000000) ≤ Real.log (27524039304139/25000000000000) ∧
    Real.log (27524039304139/25000000000000) ≤ (480919772331/5000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem g2_right : (2 : ℝ) * Real.pi < phase (3458772787/125000000) + 1 / (48 * (3458772787/125000000)) := by
  have hq : (27524039304139/25000000000000) ≤ (3458772787/125000000) / (2*Real.pi*4) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [Real.pi_lt_d20]
  have hlog := Real.log_le_log (show 0 < ((27524039304139/25000000000000) : ℝ) by norm_num) hq
  have hb := phase_log_g2_right.1
  have h2 := log_two_bounds.1
  have hscale : Real.log (4 : ℝ) = (2 : ℝ)*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hformula : Real.log ((3458772787/125000000)/(2*Real.pi)) =
      Real.log (4 : ℝ) + Real.log ((3458772787/125000000)/(2*Real.pi*4)) := by
    rw [← Real.log_mul (by norm_num) (by positivity : 0 < ((3458772787/125000000) : ℝ)/(2*Real.pi*4)).ne']
    congr 1
    field_simp [Real.pi_ne_zero]
  unfold phase
  rw [hformula, hscale]
  nlinarith only [hlog, hb, h2, Real.pi_gt_d20, Real.pi_lt_d20]

theorem target_bound : target_pred (3458772787/125000000) := by
  let f : ℝ → ℝ := fun t => phase t + 1/(48*t)
  have hcont : ContinuousOn f (Set.Icc (5534036459/200000000) (3458772787/125000000)) := by
    have hpos : ∀ t ∈ Set.Icc ((5534036459/200000000) : ℝ) (3458772787/125000000), 0 < t := by
      intro t ht
      exact lt_of_lt_of_le (by norm_num) ht.1
    intro t ht
    have hp := hpos t ht
    have hπ : 0 < Real.pi := Real.pi_pos
    apply ContinuousAt.continuousWithinAt
    unfold f phase
    fun_prop (disch := positivity)
  have hab : ((5534036459/200000000) : ℝ) ≤ (3458772787/125000000) := by norm_num
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hab hcont
    (show 2*Real.pi ∈ Set.Icc (f (5534036459/200000000)) (f (3458772787/125000000)) from ⟨g2_left.le,g2_right.le⟩)
  exact ⟨t, lt_of_lt_of_le (by norm_num) ht.1, heq, ht.2⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
