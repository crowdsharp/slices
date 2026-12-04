import TwinJacobsthal.Pass180EulerLocal

open scoped BigOperators
namespace TwinJacobsthal.Pass180

noncomputable def eulerTaylorRat (r : ℚ) : ℚ :=
  (∑ i ∈ Finset.range 19, r ^ (i + 2) / (i + 2)) + r ^ (21 : ℕ) / (1 - r)

theorem euler_taylor_rat_cast (r : ℚ) : (eulerTaylorRat r : ℝ) = eulerTaylor 19 (r : ℝ) := by
  push_cast [eulerTaylorRat, eulerTaylor]
  rfl

/-- A zero first entry records either 0, 1, or a proper divisor.
A positive first entry records an upper bound on the power (p^{-2/3})
and a rational upper bound on its Taylor majorant. -/
def EulerRowCheck (p r t : ℕ) : Prop :=
  if r = 0 then p < 2 ∨ (2 ≤ t ∧ t < p ∧ p % t = 0)
  else r < 10^9 ∧ (10^9 : ℕ)^3 ≤ r^3 * p^2 ∧
    eulerTaylorRat ((r : ℚ) / 10^9) ≤ (t : ℚ) / 10^9

noncomputable instance (p r t : ℕ) : Decidable (EulerRowCheck p r t) := by
  unfold EulerRowCheck
  infer_instance

def eulerRowTick (row : ℕ × ℕ) : ℕ := if row.1 = 0 then 0 else row.2

noncomputable def eulerPrimeTerm (p : ℕ) : ℝ :=
  if p.Prime then eulerExcess (eulerRatio p) else 0

theorem euler_prime_term_nonneg (p : ℕ) : 0 ≤ eulerPrimeTerm p := by
  by_cases hp : p.Prime
  · simpa only [eulerPrimeTerm, if_pos hp] using
      euler_excess_nonneg (euler_ratio_lt_one hp.one_lt)
  · simp [eulerPrimeTerm, hp]

theorem euler_row_term_le {p : ℕ} {row : ℕ × ℕ} (h : EulerRowCheck p row.1 row.2) :
    eulerPrimeTerm p ≤ (eulerRowTick row : ℝ) / 10^9 := by
  rcases row with ⟨r,t⟩
  by_cases hp : p.Prime
  · have hr : r ≠ 0 := by
      intro hr
      have hc : p < 2 ∨ (2 ≤ t ∧ t < p ∧ p % t = 0) := by
        simpa only [EulerRowCheck, hr, if_true] using h
      rcases hc with hsmall | ⟨h₂, ht, hd⟩
      · exact (not_lt_of_ge hp.two_le) hsmall
      · have hfd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)
        omega
    have hc : r < 10^9 ∧ (10^9 : ℕ)^3 ≤ r^3 * p^2 ∧
        eulerTaylorRat ((r : ℚ) / 10^9) ≤ (t : ℚ) / 10^9 := by
      simpa only [EulerRowCheck, if_neg hr] using h
    let q := (r : ℝ) / 10^9
    have hq : q < 1 := by
      have hc' : (r : ℝ) < (10 : ℝ)^9 := by exact_mod_cast hc.1
      exact (div_lt_one (by positivity)).mpr hc'
    have hrq : eulerRatio p ≤ q := by
      have hp₂ : (0 : ℝ) < (p : ℝ)^2 :=
        pow_pos (Nat.cast_pos.mpr hp.pos) _
      have hc' : ((10:ℝ)^9)^3 ≤ (r : ℝ)^3 * (p : ℝ)^2 := by exact_mod_cast hc.2.1
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
      rw [euler_ratio_cube]
      dsimp only [q]
      rw [div_pow]
      exact (div_le_div_iff₀ hp₂ (by positivity)).mpr (by simpa only [one_mul, mul_comm] using hc')
    have hcast : (eulerTaylorRat ((r : ℚ) / 10^9) : ℝ) ≤ (((t : ℚ) / 10^9 : ℚ) : ℝ) := by
      exact_mod_cast hc.2.2
    rw [euler_taylor_rat_cast] at hcast
    push_cast at hcast
    rw [eulerPrimeTerm, if_pos hp, eulerRowTick, if_neg hr]
    exact ((euler_excess_le_taylor (euler_ratio_pos hp.pos).le (hrq.trans_lt hq) 19).trans
      (euler_taylor_mono (euler_ratio_pos hp.pos).le hrq hq 19)).trans hcast
  · rw [eulerPrimeTerm, if_neg hp]
    positivity

def eulerPageRow (rows : Array (ℕ × ℕ)) (j : ℕ) : ℕ × ℕ := rows[j]?.getD (0,0)

def EulerPageCheck (start : ℕ) (rows : Array (ℕ × ℕ)) (budget : ℕ) : Prop :=
  (∀ j : Fin 250, EulerRowCheck (start + j.val) (eulerPageRow rows j.val).1
    (eulerPageRow rows j.val).2) ∧
  (∑ j ∈ Finset.range 250, eulerRowTick (eulerPageRow rows j)) ≤ budget

noncomputable instance (start : ℕ) (rows : Array (ℕ × ℕ)) (budget : ℕ) :
    Decidable (EulerPageCheck start rows budget) := by
  unfold EulerPageCheck
  infer_instance

noncomputable def eulerHeadPartial (n : ℕ) : ℝ := ∑ p ∈ Finset.range n, eulerPrimeTerm p

theorem euler_head_page {start budget : ℕ} {rows : Array (ℕ × ℕ)}
    (h : EulerPageCheck start rows budget) :
    eulerHeadPartial (start + 250) ≤ eulerHeadPartial start + (budget : ℝ) / 10^9 := by
  unfold eulerHeadPartial
  rw [Finset.sum_range_add]
  apply add_le_add_left
  calc
    _ ≤ ∑ j ∈ Finset.range 250, (eulerRowTick (eulerPageRow rows j) : ℝ) / 10^9 :=
      Finset.sum_le_sum fun j hj => euler_row_term_le (h.1 ⟨j, Finset.mem_range.mp hj⟩)
    _ ≤ _ := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast h.2

theorem euler_head_extend {origin start budget prior : ℕ} {rows : Array (ℕ × ℕ)}
    (h : EulerPageCheck start rows budget)
    (hp : eulerHeadPartial start ≤ eulerHeadPartial origin + (prior : ℝ) / 10^9) :
    eulerHeadPartial (start + 250) ≤ eulerHeadPartial origin + ((prior + budget : ℕ) : ℝ) / 10^9 := by
  exact (euler_head_page h).trans (by push_cast; linarith only [hp])

end TwinJacobsthal.Pass180
