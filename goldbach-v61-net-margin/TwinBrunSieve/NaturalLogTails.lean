import TwinBrunSieve.LogTailCalculus

namespace TwinBrunSieve
open Set Filter
open scoped BigOperators Topology

noncomputable def logTailAfter (k N n : ℕ) : ℝ :=
  if N<n then logTailWeight k (n : ℝ) else 0

theorem logTailWeight_nat_nonneg (k n : ℕ) : 0 ≤ logTailWeight k (n : ℝ) := by
  unfold logTailWeight
  positivity

theorem logTailWeight_nat_summable (k : ℕ) : Summable (fun n : ℕ => logTailWeight k (n : ℝ)) := by
  simpa only [logTailWeight,abs_of_nonneg (Real.log_natCast_nonneg _)] using
    log_power_div_square_summable k

theorem logTailAfter_nonneg (k N n : ℕ) : 0 ≤ logTailAfter k N n := by
  unfold logTailAfter
  split_ifs
  · exact logTailWeight_nat_nonneg k n
  · exact le_rfl

theorem logTailAfter_summable (k N : ℕ) : Summable (logTailAfter k N) := by
  apply Summable.of_nonneg_of_le (logTailAfter_nonneg k N) _ (logTailWeight_nat_summable k)
  intro n
  unfold logTailAfter
  split_ifs
  · exact le_rfl
  · exact logTailWeight_nat_nonneg k n

theorem logTailAfter_tsum_eq_shift (k N : ℕ) :
    (∑' n : ℕ, logTailAfter k N n) = ∑' i : ℕ, logTailWeight k (i+(N+1) : ℕ) := by
  have h := (logTailAfter_summable k N).sum_add_tsum_nat_add (N+1)
  have hz : (∑ i ∈ Finset.range (N+1), logTailAfter k N i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simp [logTailAfter, show ¬ (N < i) by omega]
  have he : (fun i : ℕ => logTailAfter k N (i+(N+1))) =
      (fun i : ℕ => logTailWeight k (i+(N+1) : ℕ)) := by
    funext i
    simp [logTailAfter, show N < i+(N+1) by omega]
  rw [hz,zero_add,he] at h
  exact h.symm

theorem shifted_tsum_le_primitive {f Q : ℝ → ℝ} {N : ℕ}
    (hfs : Summable (fun n : ℕ => f (n : ℝ)))
    (hf : AntitoneOn f (Ici (N : ℝ)))
    (hQ : ∀ x, (N : ℝ) ≤ x → 0 ≤ Q x)
    (hd : ∀ x, (N : ℝ) ≤ x → HasDerivAt Q (-f x) x) :
    (∑' i : ℕ, f (i+(N+1) : ℕ)) ≤ Q (N : ℝ) := by
  have hs : Summable (fun i : ℕ => f (i+(N+1) : ℕ)) :=
    hfs.comp_injective (by intro i j h; change i+(N+1)=j+(N+1) at h; omega)
  apply le_of_tendsto' hs.hasSum.tendsto_sum_nat
  intro m
  have h := decreasing_sum_le_primitive hf hQ hd m
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  push_cast
  ring

/-- Explicit elementary tail beyond N; no prime-counting estimate is used. -/
theorem logTailAfter_one_bound {N : ℕ} (hN : 0<N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    (∑' n : ℕ, logTailAfter 1 N n) ≤ logTailPrimitive1 (N : ℝ) := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  rw [logTailAfter_tsum_eq_shift]
  apply shifted_tsum_le_primitive (logTailWeight_nat_summable 1)
    (logTailWeight_one_antitone hn hlog)
  · intro x hx
    have hx0 := lt_of_lt_of_le hn hx
    have hl : 1 ≤ Real.log x := hlog.trans (Real.log_le_log hn hx)
    unfold logTailPrimitive1
    exact div_nonneg (by linarith) hx0.le
  · intro x hx
    exact logTailPrimitive1_hasDerivAt (lt_of_lt_of_le hn hx)

theorem logTailAfter_two_bound {N : ℕ} (hN : 0<N) (hlog : 1 ≤ Real.log (N : ℝ)) :
    (∑' n : ℕ, logTailAfter 2 N n) ≤ logTailPrimitive2 (N : ℝ) := by
  have hn : (0 : ℝ)<N := by exact_mod_cast hN
  rw [logTailAfter_tsum_eq_shift]
  apply shifted_tsum_le_primitive (logTailWeight_nat_summable 2)
    (logTailWeight_two_antitone hn hlog)
  · intro x hx
    have hx0 := lt_of_lt_of_le hn hx
    have hl : 1 ≤ Real.log x := hlog.trans (Real.log_le_log hn hx)
    unfold logTailPrimitive2
    exact div_nonneg (by nlinarith [sq_nonneg (Real.log x)]) hx0.le
  · intro x hx
    exact logTailPrimitive2_hasDerivAt (lt_of_lt_of_le hn hx)

end TwinBrunSieve
