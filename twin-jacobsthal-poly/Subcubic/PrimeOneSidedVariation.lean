import Subcubic.OneSidedVariationAbel
import Subcubic.PrimeVariationAbel
import Subcubic.MertensReciprocalBounds

/-! Total-variation prime-bin bounds from one-sided interval estimates.
No absolute prime-prefix bound and no weight monotonicity are required. -/
namespace Subcubic
namespace VariationAbel
open Oppermann
open scoped BigOperators

theorem grid_le_of_step (b : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k < N, b k ≤ b (k+1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    b i ≤ b j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases hi : i ≤ j
    · exact (ih hi (by omega)).trans (hstep j (by omega))
    · have : i = j+1 := by omega
      subst i
      exact le_rfl

/-- A constant one-sided estimate on every subinterval gives the same
half-variation coefficient as the stronger centered-prefix route. -/
theorem prime_bins_upper_of_interval_error (w b : ℕ → ℝ) (n : ℕ)
    {X z E : ℝ} (hX : 1 < X) (hE : 0 ≤ E)
    (hb : ∀ i ≤ n+1, 0 < b i) (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i) (hzbase : z ≤ X^(b 0))
    (hprime : ∀ a d : ℝ, z ≤ a → a < d →
      (∑ p ∈ primeWindow a d, 1/(p : ℝ)) ≤
        Real.log (Real.log d)-Real.log (Real.log a)+E) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i*((b (i+1)-b i)/b i)) +
        (E/2)*(w 0+w n+∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  have hXp : 0 < X := by linarith
  have hgrid {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n+1) : X^(b i) ≤ X^(b j) :=
    Real.rpow_le_rpow_of_exponent_le hX.le
      (grid_le_of_step b (n+1) (fun k hk => hstep k (by omega)) hij hj)
  have h := weighted_bins_upper_of_interval_error w
    (fun i => primeReciprocalPrefix (X^(b i)))
    (fun i => Real.log (Real.log (X^(b i))))
    (fun i => (b (i+1)-b i)/b i) n hE hw (by
      intro i j hij hj
      have ht := hgrid hij.le hj
      dsimp only
      rcases lt_or_eq_of_le ht with hlt | he
      · rw [primeReciprocalPrefix_sub (Real.rpow_pos_of_pos hXp _).le hlt.le]
        exact hprime _ _ (hzbase.trans (hgrid (Nat.zero_le i) (by omega))) hlt
      · rw [he]
        simpa using hE)
    (fun i hi => loglog_rpow_increment_le hX (hb i (by omega)) (hb (i+1) (by omega)))
  have he : (∑ i ∈ Finset.range (n+1),
      w i*(primeReciprocalPrefix (X^(b (i+1)))-primeReciprocalPrefix (X^(b i)))) =
      ∑ i ∈ Finset.range (n+1),
        w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [primeReciprocalPrefix_sub (Real.rpow_pos_of_pos hXp _).le
      (hgrid (Nat.le_succ i) (by have := Finset.mem_range.mp hi; omega))]
  rw [he, boundaryVariation_of_nonneg w n (hw 0 (Nat.zero_le _)) (hw n le_rfl)] at h
  exact h

theorem prime_bins_upper_of_shrinking_interval_error (w b : ℕ → ℝ) (n : ℕ)
    {X z V : ℝ} (hX : 1 < X) (hz : 1 < z) (hV : 0 ≤ V)
    (hb : ∀ i ≤ n+1, 0 < b i) (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i) (hzbase : z ≤ X^(b 0))
    (hprime : ∀ a d : ℝ, z ≤ a → a < d →
      (∑ p ∈ primeWindow a d, 1/(p : ℝ)) ≤
        Real.log (Real.log d)-Real.log (Real.log a)+V/(Real.log a)^3) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i*((b (i+1)-b i)/b i)) +
        (V/(2*(Real.log z)^3))*(w 0+w n+∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  have he : 0 ≤ V/(Real.log z)^3 := div_nonneg hV (pow_nonneg (Real.log_pos hz).le 3)
  have h := prime_bins_upper_of_interval_error w b n hX he hb hstep hw hzbase (by
    intro a d hza had
    have hlog := Real.log_le_log (by linarith : 0 < z) hza
    have hpow := pow_le_pow_left₀ (Real.log_pos hz).le hlog 3
    exact (hprime a d hza had).trans (add_le_add_left
      (div_le_div_of_nonneg_left hV (pow_pos (Real.log_pos hz) 3) hpow) _))
  convert h using 1 <;> ring

/-- Uses the existing one-sided V=5 interface, not a cumulative-prime input. -/
theorem prime_bins_upper_of_reciprocal_input (hprime : ReciprocalPrimeInput)
    (w b : ℕ → ℝ) (n : ℕ) {X z : ℝ} (hX : 1 < X) (hz : 1000 < z)
    (hb : ∀ i ≤ n+1, 0 < b i) (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i) (hzbase : z ≤ X^(b 0)) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i*((b (i+1)-b i)/b i)) +
        (5/(2*(Real.log z)^3))*(w 0+w n+∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  exact prime_bins_upper_of_shrinking_interval_error w b n hX (by linarith) (by norm_num)
    hb hstep hw hzbase (fun a d hza had => (hprime a d (hz.trans_le hza) had).le)

/-- The retained partial-Mertens input suffices, with a constant epsilon error. -/
theorem prime_bins_upper_of_partial_mertens {Z ε : ℝ}
    (hmertens : PartialMertensInput Z ε) (hε : 0 ≤ ε)
    (w b : ℕ → ℝ) (n : ℕ) {X z : ℝ} (hX : 1 < X) (hZ : Z ≤ z) (hz : 3 ≤ z)
    (hb : ∀ i ≤ n+1, 0 < b i) (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i) (hzbase : z ≤ X^(b 0)) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i*((b (i+1)-b i)/b i)) +
        (ε/2)*(w 0+w n+∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  exact prime_bins_upper_of_interval_error w b n hX hε hb hstep hw hzbase (by
    intro a d hza had
    exact (mertens_reciprocal_prime_sum hmertens hε ((hZ.trans hza).trans had.le)
      (hz.trans hza) had).le)

/-- Retains the slightly sharper log(1+epsilon) Mertens error. -/
theorem prime_bins_upper_of_partial_mertens_log {Z ε : ℝ}
    (hmertens : PartialMertensInput Z ε) (hε : 0 ≤ ε)
    (w b : ℕ → ℝ) (n : ℕ) {X z : ℝ} (hX : 1 < X) (hZ : Z ≤ z) (hz : 3 ≤ z)
    (hb : ∀ i ≤ n+1, 0 < b i) (hstep : ∀ i ≤ n, b i ≤ b (i+1))
    (hw : ∀ i ≤ n, 0 ≤ w i) (hzbase : z ≤ X^(b 0)) :
    (∑ i ∈ Finset.range (n+1),
      w i * ∑ p ∈ primeWindow (X^(b i)) (X^(b (i+1))), 1/(p : ℝ)) ≤
      (∑ i ∈ Finset.range (n+1), w i*((b (i+1)-b i)/b i)) +
        (Real.log (1+ε)/2)*(w 0+w n+∑ i ∈ Finset.range n, |w i-w (i+1)|) := by
  exact prime_bins_upper_of_interval_error w b n hX (Real.log_nonneg (by linarith))
    hb hstep hw hzbase (by
      intro a d hza had
      exact (mertens_reciprocal_prime_sum_log hmertens hε ((hZ.trans hza).trans had.le)
        (hz.trans hza) had).le)

end VariationAbel
end Subcubic
