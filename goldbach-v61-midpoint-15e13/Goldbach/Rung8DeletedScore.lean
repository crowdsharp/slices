import Goldbach.Rung8RichertBudget
import Goldbach.Rung8ProductBudget
import Goldbach.Rung8JointScore

/-! Stronger deleted score from the cutoff-sensitive ninth-stage remainder. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung8
namespace Budget
open FixedPoint ArithmeticSupports SelbergCounting ProductCRT LogGridDP LogGridDP.Rung0
theorem score_thirty_nine_twentieths (M c r L : ℕ) (hc : c=1 ∨ c=2) (hL : 833333331 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hupper : A ≤ Real.log 140000) (hK : (39/20 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ M)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < M-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(M-c*(6*t+r))).Coprime 6) :
    (143/500 : ℝ) ≤ richertScore M c r L A K/((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hd := core_denominator_pos M L (by omega)
  have hcp : ∀ p ∈ primes.toFinset, c.Coprime p := by
    rcases hc with rfl | rfl
    · exact fun p _ => Nat.coprime_one_left p
    · exact wheel_coprime_two
  have hcount := (le_div_iff₀ hd).mp
    (SourcePower.Rung8.normalized_core_survivor_lower M c 6 r L hL hcp wheel_coprime_six hw)
  have hp := numerical_two_component_penalty M c r L hc hL hA hupper hw ha hb hcop
  have hn : (0 : ℝ) ≤ ∑ t ∈ survivorSet (Finset.range L) primes.toFinset (productBad M c 6 r),
      (richert A (6*t+r)+richert A (M-c*(6*t+r))) :=
    Finset.sum_nonneg (fun t _ => add_nonneg (richert_nonneg _ _) (richert_nonneg _ _))
  have hk := div_le_div_of_nonneg_left hn (by norm_num : (0 : ℝ) < 39/20) hK
  apply (le_div_iff₀ hd).mpr
  rw [richertScore_eq]
  nlinarith

theorem deleted_score_lower (N c r L : ℕ) (hN : 0 < N) (hupper : N ≤ 31622776601)
    (hc : c=1 ∨ c=2) (hL : 833333331 ≤ L)
    {A K : ℝ} (hA : 0 < A) (hAlim : A ≤ Real.log 140000) (hK : (39/20 : ℝ) ≤ K)
    (hw : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/8 : ℝ) ≤ deletedRichertScore N c r L A K/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  rw [deletedRichertScore,sub_div]
  have hs := score_thirty_nine_twentieths N c r L hc hL hA hAlim hK hw ha hb hcop
  have hp := actual_product_penalty_normalized N c r L hN hupper hc hL hw ha hb
  linarith

theorem computed_deleted_score_lower (N c r L : ℕ) (hN : 0<N) (hupper : (N : ℝ)≤sourceTop)
    (hc : c=1 ∨ c=2) (hL : 833333331≤L)
    (hw : ∀ t<L, c*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-c*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/8 : ℝ)≤deletedRichertScore N c r L sourceA sourceK/
      ((L : ℝ)*goldbachDensity N primes.toFinset) := by
  have hmax : N≤31622776601 := by
    have h : (N : ℝ)<31622776602 := hupper.trans_lt (by norm_num [sourceTop])
    have hn : N<31622776602 := by exact_mod_cast h
    omega
  exact deleted_score_lower N c r L hN hmax hc hL sourceA_positive sourceA_le_log140000
    jointCap_ge_thirty_nine_twentieths hw ha hb hcop

theorem computed_joint_count_lower (N c r L : ℕ) (hN : 0<N) (hupper : (N : ℝ)≤sourceTop)
    (hc : c=1 ∨ c=2) (hL : 833333331≤L)
    (hw : ∀ t<L, c*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-c*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (1/8 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset)≤
      (cleanJointCount N c 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hs := computed_deleted_score_lower N c r L hN hupper hc hL hw ha hb hcop
  have hd := core_denominator_pos N L (by omega)
  exact ((le_div_iff₀ hd).mp hs).trans
    (computed_deleted_score_le_count N c r L (by rcases hc with rfl | rfl <;> omega)
      hupper hw ha hb hcop)

end Budget
end Rung8
end SourcePower
end Goldbach
