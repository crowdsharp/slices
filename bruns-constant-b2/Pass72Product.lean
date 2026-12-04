import Pass72Head

namespace TwinBrunSieve.Certificate72
open Certificate70 Certificate71

theorem advance_product {n : Nat} {s : Totals} (hn : 3 ≤ n) (hb : n+1<180000)
    (hs : (s.productLo:ℝ)/10^15 ≤ twinPrefix n) :
    ((advance s (n+1)).productLo:ℝ)/10^15 ≤ twinPrefix (n+1) := by
  unfold advance
  by_cases h : 5 ≤ n+1 ∧ (n+1).Prime
  · rw [if_pos ((flag_iff hb).2 h),twinPrefix_step,if_pos h.2]
    exact (product_step (p:=n+1) (by omega) s.productLo).trans
      (mul_le_mul_of_nonneg_right hs (factor_unit_interval h.2).1.le)
  · have hc : ¬(n+1).Prime := by
      intro hp
      have ho := hp.eq_two_or_odd
      exact h ⟨by omega,hp⟩
    rw [if_neg (fun hf => h ((flag_iff hb).1 hf)),twinPrefix_step,if_neg hc,mul_one]
    exact hs

theorem sweep_product {n k : Nat} {s : Totals} (hn : 3 ≤ n) (hb : n+k<180000)
    (hs : (s.productLo:ℝ)/10^15 ≤ twinPrefix n) :
    ((sweep n k s).productLo:ℝ)/10^15 ≤ twinPrefix (n+k) := by
  induction k generalizing n s with
  | zero => simpa [sweep] using hs
  | succ k ih =>
    simpa only [sweep,Nat.add_assoc,Nat.add_comm 1 k] using
      ih (n:=n+1) (by omega) (by omega) (advance_product hn (by omega) hs)

theorem prefix_lower_179999 : (660162096918415:ℝ)/10^15 ≤ twinPrefix 179999 := by
  have h := sweep_product (n:=3) (k:=179996) (by decide) (by decide) (initial (fun _ => 0)).prod
  rw [finite_head_totals] at h
  exact h
end TwinBrunSieve.Certificate72
