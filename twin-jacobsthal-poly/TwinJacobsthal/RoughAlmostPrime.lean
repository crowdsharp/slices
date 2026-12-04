import TwinJacobsthal.MillsIntegerRemoval
import Mathlib.NumberTheory.ArithmeticFunction

open Filter Topology Asymptotics
namespace TwinJacobsthal
noncomputable section

def AlmostPrime (r n : ℕ) : Prop := 2 ≤ n ∧ ArithmeticFunction.cardFactors n ≤ r

def OddSquarefreeAlmostPrime (r n : ℕ) : Prop :=
  AlmostPrime r n ∧ Odd n ∧ Squarefree n

theorem pow_length_le_nat_list_prod (l : List ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hl : ∀ p ∈ l, z ≤ (p : ℝ)) : z ^ l.length ≤ (l.prod : ℝ) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ]
    have ht := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    have hp := hl p List.mem_cons_self
    nlinarith [mul_le_mul ht hp hz (Nat.cast_nonneg l.prod)]

theorem roughAtReal_pow_cardFactors_le {z : ℝ} {n : ℕ} (hz : 0 ≤ z)
    (hn : n ≠ 0) (hr : RoughAtReal z n) : z ^ ArithmeticFunction.cardFactors n ≤ (n : ℝ) := by
  have h := pow_length_le_nat_list_prod n.primeFactorsList hz (fun p hp =>
    (hr p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)).le)
  simpa only [ArithmeticFunction.cardFactors_apply, Nat.prod_primeFactorsList hn] using h

theorem roughAtReal_cardFactors_le {z : ℝ} {n r : ℕ} (hz : 1 ≤ z)
    (hn : n ≠ 0) (hr : RoughAtReal z n) (hupper : (n : ℝ) < z ^ (r + 1)) :
    ArithmeticFunction.cardFactors n ≤ r := by
  by_contra h
  have hk : r + 1 ≤ ArithmeticFunction.cardFactors n := by omega
  have hp := pow_le_pow_right₀ hz hk
  have hq := roughAtReal_pow_cardFactors_le (by linarith : 0 ≤ z) hn hr
  linarith

theorem roughAtReal_odd {z : ℝ} {n : ℕ} (hz : 2 ≤ z) (hr : RoughAtReal z n) : Odd n := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have h := hr 2 Nat.prime_two (even_iff_two_dvd.mp he)
  norm_num at h
  linarith

theorem roughAtReal_almostPrime {z : ℝ} {n r : ℕ} (hz : 1 ≤ z)
    (hn : 2 ≤ n) (hr : RoughAtReal z n) (hupper : (n : ℝ) < z ^ (r + 1)) :
    AlmostPrime r n :=
  ⟨hn, roughAtReal_cardFactors_le hz (by omega) hr hupper⟩

theorem roughAtReal_oddSquarefreeAlmostPrime {z : ℝ} {n r : ℕ} (hz : 2 ≤ z)
    (hn : 2 ≤ n) (hr : RoughAtReal z n) (hupper : (n : ℝ) < z ^ (r + 1))
    (hs : Squarefree n) : OddSquarefreeAlmostPrime r n :=
  ⟨roughAtReal_almostPrime (by linarith) hn hr hupper, roughAtReal_odd hz hr, hs⟩

theorem millsPaperRoughCutoff_pow_ge_endpoint {β x : ℝ} (hβ : 1 ≤ β) (hx : 1 ≤ x)
    (r : ℕ) : (x + 1) ^ β - 1 ≤ millsPaperRoughCutoff β r x ^ (r + 1) := by
  have ht : 0 ≤ (x + 1) ^ β - 1 := by
    have hp := Real.one_le_rpow (by linarith : 1 ≤ x + 1) (by linarith : 0 ≤ β)
    linarith
  have hb : 0 ≤ ((x + 1) ^ β - 1) ^ (1 / ((r : ℝ) + 1)) := Real.rpow_nonneg ht _
  have hp := pow_le_pow_left₀ hb (le_max_right (Real.log x) _) (r + 1)
  have he : (((x + 1) ^ β - 1) ^ (1 / ((r : ℝ) + 1))) ^ (r + 1) = (x + 1) ^ β - 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, one_div_mul_cancel hr, Real.rpow_one]
  rw [he] at hp
  exact hp

theorem millsPaperRoughCutoff_eventually_ge_two {β : ℝ} (hβ : 1 ≤ β) (r : ℕ) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ millsPaperRoughCutoff β r x := by
  have hd : 0 < β / ((r : ℝ) + 1) := by positivity
  filter_upwards [(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  exact hx.trans (millsPaperRoughCutoff_ge_power hβ hx0 r)

theorem mills_paper_cutoff_almostPrime {β x : ℝ} {r n : ℕ} (hβ : 1 ≤ β)
    (hx : 1 ≤ x) (hn : x ^ β < (n : ℝ) ∧ (n : ℝ) < (x + 1) ^ β - 1)
    (hr : RoughAtReal (millsPaperRoughCutoff β r x) n) : AlmostPrime r n := by
  have hxp := Real.one_le_rpow hx (by linarith : 0 ≤ β)
  have hn1 : 1 < n := by exact_mod_cast (hxp.trans_lt hn.1)
  have hn2 : 2 ≤ n := by omega
  have hz := (Real.one_le_rpow hx (by positivity : 0 ≤ β / ((r : ℝ) + 1))).trans
    (millsPaperRoughCutoff_ge_power hβ (by linarith) r)
  exact roughAtReal_almostPrime hz hn2 hr (hn.2.trans_le (millsPaperRoughCutoff_pow_ge_endpoint hβ hx r))

end
end TwinJacobsthal
