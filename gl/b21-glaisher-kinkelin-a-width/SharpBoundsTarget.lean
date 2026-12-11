import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21GlaisherKinkelinAWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21GlaisherKinkelinAWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gl/b21-glaisher-kinkelin-a-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Glaisher–Kinkelin constant
    `A = lim (∏_{k=1}^n k^k) / (n^(n²/2 + n/2 + 1/12) * exp(-n²/4))` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21GlaisherKinkelinAWidthBound (W : ℝ) : Prop :=
  ∃ (A : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun n : ℕ =>
        Real.exp ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.log (k : ℝ)) -
          (((n : ℝ) ^ 2 / 2 + (n : ℝ) / 2 + 1 / 12) * Real.log (n : ℝ) - (n : ℝ) ^ 2 / 4)))
      Filter.atTop (nhds A) ∧
    (lo : ℝ) ≤ A ∧ A ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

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

private theorem log_two_cert : (34657359027997/50000000000000) ≤ Real.log 2 ∧
    Real.log 2 ≤ (13862943611199/20000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_small_2 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_2 : (34657359027997/50000000000000) ≤ Real.log 2 ∧
    Real.log 2 ≤ (13862943611199/20000000000000) := by
  have hf : Real.log (2 : ℝ) = Real.log (2 : ℝ) + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_2.1,log_small_2.2]

private theorem log_small_3 : (633539231419/1562500000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (40546510810817/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_3 : (10986122886681/10000000000000) ≤ Real.log 3 ∧
    Real.log 3 ≤ (27465307216703/25000000000000) := by
  have hf : Real.log (3 : ℝ) = Real.log (2 : ℝ) + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_3.1,log_small_3.2]

private theorem log_small_4 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_4 : (34657359027997/25000000000000) ≤ Real.log 4 ∧
    Real.log 4 ≤ (13862943611199/10000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hp
  have hf : Real.log (4 : ℝ) = Real.log (4 : ℝ) + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_4.1,log_small_4.2]

private theorem log_small_5 : (1115717756571/5000000000000) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (22314355131421/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_5 : (10058986952713/6250000000000) ≤ Real.log 5 ∧
    Real.log 5 ≤ (160943791243411/100000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hp
  have hf : Real.log (5 : ℝ) = Real.log (4 : ℝ) + Real.log (5/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_5.1,log_small_5.2]

private theorem log_small_6 : (633539231419/1562500000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (40546510810817/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_6 : (44793986730701/25000000000000) ≤ Real.log 6 ∧
    Real.log 6 ≤ (179175946922807/100000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hp
  have hf : Real.log (6 : ℝ) = Real.log (4 : ℝ) + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_6.1,log_small_6.2]

private theorem log_small_7 : (27980789396771/50000000000000) ≤ Real.log (7/4) ∧
    Real.log (7/4) ≤ (55961578793543/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_7 : (19459101490553/10000000000000) ≤ Real.log 7 ∧
    Real.log 7 ≤ (194591014905533/100000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 2
  norm_num at hp
  have hf : Real.log (7 : ℝ) = Real.log (4 : ℝ) + Real.log (7/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_7.1,log_small_7.2]

private theorem log_small_8 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_8 : (103972077083991/50000000000000) ≤ Real.log 8 ∧
    Real.log 8 ≤ (41588830833597/20000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (8 : ℝ) = Real.log (8 : ℝ) + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_8.1,log_small_8.2]

private theorem log_small_9 : (5889151782819/50000000000000) ≤ Real.log (9/8) ∧
    Real.log (9/8) ≤ (11778303565639/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_9 : (10986122886681/5000000000000) ≤ Real.log 9 ∧
    Real.log 9 ≤ (27465307216703/12500000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (9 : ℝ) = Real.log (8 : ℝ) + Real.log (9/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_9.1,log_small_9.2]

private theorem log_small_10 : (1115717756571/5000000000000) ≤ Real.log (5/4) ∧
    Real.log (5/4) ≤ (22314355131421/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_10 : (115129254649701/50000000000000) ≤ Real.log 10 ∧
    Real.log 10 ≤ (115129254649703/50000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (10 : ℝ) = Real.log (8 : ℝ) + Real.log (5/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_10.1,log_small_10.2]

private theorem log_small_11 : (31845373111853/100000000000000) ≤ Real.log (11/8) ∧
    Real.log (11/8) ≤ (15922686555927/50000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_11 : (47957905455967/20000000000000) ≤ Real.log 11 ∧
    Real.log 11 ≤ (239789527279839/100000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (11 : ℝ) = Real.log (8 : ℝ) + Real.log (11/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_11.1,log_small_11.2]

private theorem log_small_12 : (633539231419/1562500000000) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ (40546510810817/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_12 : (124245332489399/50000000000000) ≤ Real.log 12 ∧
    Real.log 12 ≤ (124245332489401/50000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (12 : ℝ) = Real.log (8 : ℝ) + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_12.1,log_small_12.2]

private theorem log_small_13 : (4855078157817/10000000000000) ≤ Real.log (13/8) ∧
    Real.log (13/8) ≤ (48550781578171/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_13 : (32061866968269/12500000000000) ≤ Real.log 13 ∧
    Real.log 13 ≤ (64123733936539/25000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (13 : ℝ) = Real.log (8 : ℝ) + Real.log (13/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_13.1,log_small_13.2]

private theorem log_small_14 : (27980789396771/50000000000000) ≤ Real.log (7/4) ∧
    Real.log (7/4) ≤ (55961578793543/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_14 : (65976433240381/25000000000000) ≤ Real.log 14 ∧
    Real.log 14 ≤ (32988216620191/12500000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (14 : ℝ) = Real.log (8 : ℝ) + Real.log (7/4) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_14.1,log_small_14.2]

private theorem log_small_15 : (62860865942237/100000000000000) ≤ Real.log (15/8) ∧
    Real.log (15/8) ≤ (31430432971119/50000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_15 : (270805020110219/100000000000000) ≤ Real.log 15 ∧
    Real.log 15 ≤ (270805020110223/100000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 3
  norm_num at hp
  have hf : Real.log (15 : ℝ) = Real.log (8 : ℝ) + Real.log (15/8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_15.1,log_small_15.2]

private theorem log_small_16 : 0 ≤ Real.log 1 ∧
    Real.log 1 ≤ 0 := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem log_nat_16 : (34657359027997/12500000000000) ≤ Real.log 16 ∧
    Real.log 16 ≤ (13862943611199/5000000000000) := by
  have hp := Real.log_pow (2 : ℝ) 4
  norm_num at hp
  have hf : Real.log (16 : ℝ) = Real.log (16 : ℝ) + Real.log 1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hf, hp]
  constructor <;> linarith only [log_two_cert.1,log_two_cert.2,log_small_16.1,log_small_16.2]

private theorem glaisher_lo : (24867850172137/100000000000000) ≤ Real.log (12823297/10000000) ∧
    Real.log (12823297/10000000) ≤ (12433925086069/50000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private theorem glaisher_hi : (12437995636349/50000000000000) ≤ Real.log (12824341/10000000) ∧
    Real.log (12824341/10000000) ≤ (24875991272699/100000000000000) := by
  exact log_bracket_of_series _ _ _ (by norm_num)
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private noncomputable def glaisherLog (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.log (k : ℝ)) -
    (((n : ℝ)^2/2 + (n : ℝ)/2 + 1/12)*Real.log (n : ℝ) - (n : ℝ)^2/4)

private noncomputable def glaisherTail (n : ℕ) : ℝ := 1/(48*(n : ℝ)^2)

private theorem glaisher_step (n : ℕ) (hn : 1 ≤ n) :
    glaisherLog (n+1) ≤ glaisherLog n ∧
    glaisherLog n - glaisherTail n ≤ glaisherLog (n+1) - glaisherTail (n+1) := by
  let r : ℝ := n
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hn
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r+1 := by positivity
  have htwo : 0 < 2*r+1 := by positivity
  let x : ℝ := 1/(2*r+1)
  let B : ℝ := r^2/2+r/2+1/12
  have hx0 : 0 < x := by dsimp only [x]; positivity
  have hx3 : x ≤ 1/3 := by
    dsimp only [x]
    apply (div_le_div_iff₀ htwo (by norm_num)).2
    linarith
  have hx1 : x < 1 := by linarith
  have hxs : x^2 ≤ 1/9 := by nlinarith only [mul_nonneg hx0.le (sub_nonneg.mpr hx3),hx3,hx0]
  have hden : 0 < 1-x^2 := by linarith
  have hb : 0 ≤ B := by dsimp only [B]; positivity
  have heq : (1+x)/(1-x) = (r+1)/r := by
    have hd : 1-x ≠ 0 := by linarith
    dsimp only [x] at hd ⊢
    field_simp [hr0.ne', htwo.ne', hd] <;> ring
  have hl := Real.sum_range_le_log_div hx0.le hx1 3
  have hu := Real.log_div_le_sum_range_add hx0.le hx1 2
  rw [heq] at hl hu
  norm_num [Finset.sum_range_succ] at hl hu
  have hlogl : 2*(x+x^3/3+x^5/5) ≤ Real.log ((r+1)/r) := by linarith only [hl]
  have hlogu : Real.log ((r+1)/r) ≤ 2*(x+x^3/3+x^5/(1-x^2)) := by linarith only [hu]
  have hbalance : glaisherLog (n+1) - glaisherLog n =
      (2*r+1)/4 - B*Real.log ((r+1)/r) := by
    unfold glaisherLog
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    simp only [Nat.cast_add, Nat.cast_one]
    change _ = (2*r+1)/4 - B*Real.log ((r+1)/r)
    rw [Real.log_div hr1.ne' hr0.ne']
    dsimp only [B,r]
    ring
  have hlow : B*(2*(x+x^3/3+x^5/5))-(2*r+1)/4 = x^3/45-x^5/60 := by
    dsimp only [x,B]
    field_simp [htwo.ne'] <;> ring
  have hm : B*(2*(x+x^3/3))-(2*r+1)/4 = -x^3/36 := by
    dsimp only [x,B]
    field_simp [htwo.ne'] <;> ring
  have htop : B*(2*x^5) = (1/4-x^2/12)*x^3 := by
    dsimp only [x,B]
    field_simp [htwo.ne'] <;> ring
  have htail : B*(2*x^5/(1-x^2)) ≤ x^3/3 := by
    rw [← mul_div_assoc, htop]
    apply (div_le_iff₀ hden).2
    have hcf : 1/4-x^2/12 ≤ (1-x^2)/3 := by nlinarith only [hxs]
    have ht := mul_le_mul_of_nonneg_right hcf (pow_nonneg hx0.le 3)
    nlinarith only [ht]
  have hL := mul_le_mul_of_nonneg_left hlogl hb
  have hU := mul_le_mul_of_nonneg_left hlogu hb
  have hpos := mul_nonneg (pow_nonneg hx0.le 3)
    (show 0 ≤ 1/45-x^2/60 by nlinarith only [hxs])
  have hpx := pow_nonneg hx0.le 3
  have hA : 0 ≤ B*Real.log ((r+1)/r)-(2*r+1)/4 := by
    nlinarith only [hL,hlow,hpos]
  have hB : B*Real.log ((r+1)/r)-(2*r+1)/4 ≤ x^3/3 := by
    have hU' : B*Real.log ((r+1)/r)-(2*r+1)/4 ≤
        (B*(2*(x+x^3/3))-(2*r+1)/4) + B*(2*x^5/(1-x^2)) := by
      calc
        _ ≤ B*(2*(x+x^3/3+x^5/(1-x^2)))-(2*r+1)/4 := sub_le_sub_right hU _
        _ = _ := by simp only [div_eq_mul_inv]; ring
    rw [hm] at hU'
    linarith only [hU',htail,hpx]
  have hdiff : glaisherTail n-glaisherTail (n+1) = (2*r+1)/(48*r^2*(r+1)^2) := by
    unfold glaisherTail
    simp only [Nat.cast_add,Nat.cast_one]
    change 1/(48*r^2)-1/(48*(r+1)^2) = _
    field_simp [hr0.ne',hr1.ne'] <;> ring
  have hxpow : x^3/3 = 1/(3*(2*r+1)^3) := by
    dsimp only [x]
    field_simp [htwo.ne'] <;> ring
  have ht' : x^3/3 ≤ glaisherTail n-glaisherTail (n+1) := by
    rw [hxpow,hdiff]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [sq_nonneg r, hr0.le]
  constructor <;> linarith only [hbalance,hA,hB,ht']

private theorem glaisher_converges :
    ∃ L : ℝ, Filter.Tendsto glaisherLog Filter.atTop (nhds L) ∧
      glaisherLog 16-glaisherTail 16 ≤ L ∧ L ≤ glaisherLog 16 := by
  let u : ℕ → ℝ := fun n => glaisherLog (n+1)
  let v : ℕ → ℝ := fun n => glaisherLog (n+1)-glaisherTail (n+1)
  have hu : Antitone u := antitone_nat_of_succ_le (fun n => (glaisher_step (n+1) (by omega)).1)
  have hv : Monotone v := monotone_nat_of_le_succ (fun n => (glaisher_step (n+1) (by omega)).2)
  have huv (n : ℕ) : v n ≤ u n := sub_le_self _ (by unfold glaisherTail; positivity)
  have hb : BddBelow (Set.range u) := ⟨v 0, by
    rintro _ ⟨n,rfl⟩
    exact (hv (Nat.zero_le n)).trans (huv n)⟩
  have hlim := tendsto_atTop_ciInf hu hb
  refine ⟨iInf u, (Filter.tendsto_add_atTop_iff_nat 1).1 hlim, ?_, ciInf_le hb 15⟩
  change v 15 ≤ _
  apply ge_of_tendsto hlim
  exact Filter.eventually_atTop.2 ⟨15, fun n hn => (hv hn).trans (huv n)⟩

private theorem glaisher_numeric :
    Real.log (1.2823297 : ℝ) ≤ glaisherLog 16-glaisherTail 16 ∧
      glaisherLog 16 ≤ Real.log (1.2824341 : ℝ) := by
  have hset : Finset.Icc 1 16 = ({1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16} : Finset ℕ) := by decide +kernel
  unfold glaisherLog glaisherTail
  rw [hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton]
  constructor
  · linarith only [glaisher_lo.2, log_nat_2.1, log_nat_3.1, log_nat_4.1, log_nat_5.1, log_nat_6.1, log_nat_7.1, log_nat_8.1, log_nat_9.1, log_nat_10.1, log_nat_11.1, log_nat_12.1, log_nat_13.1, log_nat_14.1, log_nat_15.1, log_nat_16.1, log_nat_16.2]
  · linarith only [glaisher_hi.1, log_nat_2.2, log_nat_3.2, log_nat_4.2, log_nat_5.2, log_nat_6.2, log_nat_7.2, log_nat_8.2, log_nat_9.2, log_nat_10.2, log_nat_11.2, log_nat_12.2, log_nat_13.2, log_nat_14.2, log_nat_15.2, log_nat_16.2, log_nat_16.1]

theorem target_bound : B21GlaisherKinkelinAWidthBound (1044/10000000) := by
  obtain ⟨L,hlim,hl,hu⟩ := glaisher_converges
  refine ⟨Real.exp L, 1.2823297, 1.2824341,
    Real.continuous_exp.continuousAt.tendsto.comp hlim, ?_, ?_, by norm_num⟩
  · rw [show ((1.2823297 : ℚ) : ℝ) = (1.2823297 : ℝ) by norm_num]
    calc
      _ = Real.exp (Real.log (1.2823297 : ℝ)) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (glaisher_numeric.1.trans hl)
  · rw [show ((1.2824341 : ℚ) : ℝ) = (1.2824341 : ℝ) by norm_num]
    calc
      _ ≤ Real.exp (Real.log (1.2824341 : ℝ)) := Real.exp_le_exp.mpr (hu.trans glaisher_numeric.2)
      _ = _ := Real.exp_log (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
