import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Landau's totient constant `315 * ζ(3) / (2 * π⁴)` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21TotientSummatoryConstWidthBound (W : ℝ) : Prop :=
  let cPhi : ℝ := 315 * (∑' n : ℕ, ((n + 1 : ℝ) ^ 3)⁻¹) / (2 * Real.pi ^ 4)
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ cPhi ∧ cPhi ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds
private noncomputable def f (i:ℕ) : ℝ := (((i:ℝ)+1)^3)⁻¹
private theorem summable_f : Summable f := by
  apply ((summable_nat_add_iff (f:=fun n : ℕ => ((n:ℝ)^3)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))).congr
  intro n
  simp only [f,Nat.cast_add,Nat.cast_one]

private theorem tail_bound (M:ℕ) (hm : 0 < M) :
    (∑' i : ℕ, f (i+M)) ≤ 1/(M:ℝ)^2 := by
  have tel (k:ℕ) : (∑ i ∈ Finset.range k, f (i+M)) + 1/((k:ℝ)+M)^2 ≤ 1/(M:ℝ)^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have x : 0 < (k:ℝ)+M := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by exact_mod_cast hm)
      have step (t : ℝ) (ht : 0<t) :
          ((t+1)^3)⁻¹ + 1/(t+1)^2 ≤ 1/t^2 := by
        field_simp
        nlinarith [sq_nonneg t]
      have hh := step _ x
      simp only [f,Nat.cast_add,Nat.cast_succ] at *
      rw [show (k:ℝ)+1+M = (k:ℝ)+M+1 by ring]
      linarith only [ih,hh]
  apply le_of_tendsto' ((summable_nat_add_iff M).2 summable_f).hasSum.tendsto_sum_nat
  intro k
  exact (le_add_of_nonneg_right (by positivity)).trans (tel k)

private theorem partial_bracket (m:ℕ) (hm:0<m) :
    (∑ i ∈ Finset.range m, f i) ≤ ∑' i, f i ∧
    (∑' i, f i) ≤ (∑ i ∈ Finset.range m, f i) + 1/(m:ℝ)^2 := by
  rw [←summable_f.sum_add_tsum_nat_add m]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg fun i => by dsimp [f]; positivity)
  · exact add_le_add_right (tail_bound m hm) _

theorem target_bound : B21TotientSummatoryConstWidthBound (1/10000000000) := by
  let S : ℚ := ∑ i ∈ Finset.range 200000, (((i:ℚ)+1)^3)⁻¹
  have hcast : (S:ℝ) = ∑ i ∈ Finset.range 200000, f i := by
    dsimp only [S,f]
    push_cast
    rfl
  have h := partial_bracket 200000 (by decide)
  rw [← hcast] at h
  have htwo : (∑' i, f i) ≤ 2 := by
    have hb := (partial_bracket 1 (by decide)).2
    norm_num [f] at hb ⊢
    exact hb
  have hs : 0 ≤ (S:ℝ) := by rw [hcast]; exact Finset.sum_nonneg (fun i _ => by dsimp [f]; positivity)
  have hs2 := h.1.trans htwo
  clear hcast
  clear_value S
  have hcoef : (202111525639/125000000000:ℝ) ≤ 315/(2*Real.pi^4) ∧ 315/(2*Real.pi^4) ≤ (1616892205113/1000000000000:ℝ) := by
    constructor
    · apply (le_div_iff₀ (by positivity)).2
      calc
        _ ≤ (202111525639/125000000000:ℝ)*(2*3.14159265358979323847^4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 4) (by norm_num)) (by norm_num)
        _ ≤ 315 := by norm_num
    · apply (div_le_iff₀ (by positivity)).2
      calc
        _ ≤ (1616892205113/1000000000000:ℝ)*(2*3.14159265358979323846^4) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 4) (by norm_num)) (by norm_num)
  refine ⟨(202111525639/125000000000:ℚ)*S,(1616892205113/1000000000000:ℚ)*(S+1/200000^2),?_,?_,?_⟩
  · change _ ≤ 315*(∑' i, f i)/(2*Real.pi^4)
    push_cast
    rw [mul_div_right_comm]
    exact mul_le_mul hcoef.1 h.1 hs (by positivity)
  · change 315*(∑' i, f i)/(2*Real.pi^4) ≤ _
    push_cast
    rw [mul_div_right_comm]
    exact mul_le_mul hcoef.2 h.2 (hs.trans h.1) (by norm_num)
  · push_cast
    linarith only [hs2]
end SharpBounds

#print axioms SharpBounds.target_bound
