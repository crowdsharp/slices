import TwinBrunSieve.SmallPrimeLogs
import TwinBrunSieve.RationalPrimeSums

namespace TwinBrunSieve
open Set Filter
open scoped BigOperators Topology

/-- A progression with spacing d pays only 1/d of the integral bound. -/
theorem spaced_tsum_le_primitive {f Q : ℝ → ℝ} {N d : ℕ} (hd : 0 < d)
    (hfs : Summable (fun n : ℕ => f (n : ℝ)))
    (hf : AntitoneOn f (Ici (N : ℝ)))
    (hQ : ∀ x, (N : ℝ) ≤ x → 0 ≤ Q x)
    (hder : ∀ x, (N : ℝ) ≤ x → HasDerivAt Q (-f x) x) :
    (∑' i : ℕ, f (N+d*(i+1) : ℕ)) ≤ Q (N : ℝ)/(d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : Summable (fun i : ℕ => f (N+d*(i+1) : ℕ)) :=
    hfs.comp_injective (by
      intro i j h
      change N+d*(i+1)=N+d*(j+1) at h
      exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)))
  have ha : ∀ x : ℝ, 0 ≤ x → (N : ℝ) ≤ (N : ℝ)+(d : ℝ)*x := by
    intro x hx
    exact le_add_of_nonneg_right (mul_nonneg hdR.le hx)
  have hf' : AntitoneOn (fun x : ℝ => f ((N : ℝ)+(d : ℝ)*x)) (Ici 0) := by
    intro x hx y hy hxy
    exact hf (ha x hx) (ha y hy) (by nlinarith)
  have hQ' : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q ((N : ℝ)+(d : ℝ)*x)/(d : ℝ) := by
    intro x hx
    exact div_nonneg (hQ _ (ha x hx)) hdR.le
  have hder' : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun t : ℝ => Q ((N : ℝ)+(d : ℝ)*t)/(d : ℝ))
        (-f ((N : ℝ)+(d : ℝ)*x)) x := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ => (N : ℝ)+(d : ℝ)*t) (d : ℝ) x := by
      simpa only [mul_one] using ((hasDerivAt_id x).const_mul (d : ℝ)).const_add (N : ℝ)
    convert ((hder _ (ha x hx)).comp x hlin).div_const (d : ℝ) using 1
    field_simp
  apply le_of_tendsto' hs.hasSum.tendsto_sum_nat
  intro m
  have h := decreasing_sum_le_primitive hf' hQ' hder' m
  simp only [mul_zero,add_zero] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  push_cast
  ring

theorem spaced_log_one_tail_bound {N d : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    (∑' i : ℕ, logTailWeight 1 (N+d*(i+1) : ℕ)) ≤ logTailPrimitive1 (N : ℝ)/(d : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply spaced_tsum_le_primitive hd (logTailWeight_nat_summable 1)
    (logTailWeight_one_antitone hn hlog)
  · intro x hx
    have hx0 := lt_of_lt_of_le hn hx
    have hl := hlog.trans (Real.log_le_log hn hx)
    unfold logTailPrimitive1
    exact div_nonneg (by linarith) hx0.le
  · intro x hx
    exact logTailPrimitive1_hasDerivAt (lt_of_lt_of_le hn hx)

theorem spaced_log_two_tail_bound {N d : ℕ} (hd : 0 < d) (hN : 0 < N)
    (hlog : 1 ≤ Real.log (N : ℝ)) :
    (∑' i : ℕ, logTailWeight 2 (N+d*(i+1) : ℕ)) ≤ logTailPrimitive2 (N : ℝ)/(d : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  apply spaced_tsum_le_primitive hd (logTailWeight_nat_summable 2)
    (logTailWeight_two_antitone hn hlog)
  · intro x hx
    have hx0 := lt_of_lt_of_le hn hx
    have hl := hlog.trans (Real.log_le_log hn hx)
    unfold logTailPrimitive2
    exact div_nonneg (by nlinarith [sq_nonneg (Real.log x)]) hx0.le
  · intro x hx
    exact logTailPrimitive2_hasDerivAt (lt_of_lt_of_le hn hx)

end TwinBrunSieve
