import TwinBrunSieve.OddPrimeTails

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 400000

theorem prime_mod_six_one_or_five {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hn : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hm2 : p % 6 % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] using ho
  have hm3 : p % 6 % 3 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using hn
  have hlt := Nat.mod_lt p (by decide : 0 < 6)
  omega

/-- The two progressions contain every omitted prime when N is 5 modulo 6. -/
theorem primeTail_abs_le_modSix_progressions {f : ℕ → ℝ} {C : ℝ} {k N : ℕ}
    (hN : 5 ≤ N) (hmod : N % 6 = 5) (hC : 0 ≤ C)
    (hs : Summable (fun n : ℕ => |f n|))
    (hb : ∀ n : ℕ, N < n → |f n| ≤ C*logTailWeight k (n : ℝ)) :
    |∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, f (p.val : ℕ)| ≤
      C*((∑' i : ℕ, logTailWeight k (N-4+6*(i+1) : ℕ))+
         (∑' i : ℕ, logTailWeight k (N+6*(i+1) : ℕ))) := by
  let T := {p : Nat.Primes // p ∉ primeCutoff N}
  let a : ℕ ⊕ ℕ → ℕ := Sum.elim (fun i => N-4+6*(i+1)) (fun i => N+6*(i+1))
  let e : T → ℕ ⊕ ℕ := fun p =>
    if (p.val : ℕ) % 6 = 1 then Sum.inl (((p.val : ℕ)-N-2)/6)
    else Sum.inr (((p.val : ℕ)-N-6)/6)
  have hpN : ∀ p : T, N < (p.val : ℕ) := by
    intro p
    have h := p.property
    rw [mem_primeCutoff] at h
    omega
  have hrepr : ∀ p : T, a (e p) = (p.val : ℕ) := by
    intro p
    have hn := hpN p
    have hm := prime_mod_six_one_or_five p.val.property (by omega)
    by_cases h1 : (p.val : ℕ) % 6 = 1
    · simp only [e,if_pos h1,a,Sum.elim_inl]
      omega
    · simp only [e,if_neg h1,a,Sum.elim_inr]
      omega
  have he : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    apply Subtype.ext
    rw [← hrepr p,← hrepr q,h]
  have hw1 : Summable (fun i : ℕ => logTailWeight k (N-4+6*(i+1) : ℕ)) :=
    (logTailWeight_nat_summable k).comp_injective (by
      intro i j h
      change N-4+6*(i+1)=N-4+6*(j+1) at h
      omega)
  have hw5 : Summable (fun i : ℕ => logTailWeight k (N+6*(i+1) : ℕ)) :=
    (logTailWeight_nat_summable k).comp_injective (by
      intro i j h
      change N+6*(i+1)=N+6*(j+1) at h
      omega)
  have hw : Summable (fun i : ℕ ⊕ ℕ => logTailWeight k (a i : ℕ)) :=
    Summable.sum _ hw1 hw5
  have ht : Summable (fun p : T => |f (p.val : ℕ)|) :=
    (hs.subtype Nat.Prime).subtype _
  calc
    _ ≤ ∑' p : T, |f (p.val : ℕ)| := by
      have hn : Summable (fun p : T => ‖f (p.val : ℕ)‖) := by
        simpa only [Real.norm_eq_abs] using ht
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    _ ≤ ∑' i : ℕ ⊕ ℕ, C*logTailWeight k (a i : ℕ) := by
      apply Summable.tsum_le_tsum_of_inj e he _ _ ht (hw.mul_left C)
      · intro i hi
        exact mul_nonneg hC (logTailWeight_nat_nonneg k _)
      · intro p
        rw [hrepr p]
        exact hb _ (hpN p)
    _ = C*(∑' i : ℕ ⊕ ℕ, logTailWeight k (a i : ℕ)) := tsum_mul_left
    _ = _ := congrArg (fun t : ℝ => C*t)
      (Summable.tsum_sum (f := fun i : ℕ ⊕ ℕ => logTailWeight k (a i : ℕ)) hw1 hw5)

theorem manuscriptS1_modSix_tail_bound {N : ℕ} (hN : 5 ≤ N) (hmod : N % 6 = 5)
    (hlog : 1 ≤ Real.log (N-4 : ℕ)) :
    |manuscriptS1-manuscriptS1Partial N| ≤
      (primeTailRatio N/3)*(logTailPrimitive1 (N-4 : ℕ)+logTailPrimitive1 (N : ℝ)) := by
  have hn : 0 < N := by omega
  have hn4 : 0 < N-4 := by omega
  have hn4R : (0 : ℝ) < (N-4 : ℕ) := by exact_mod_cast hn4
  have hlogN : 1 ≤ Real.log (N : ℝ) :=
    hlog.trans (Real.log_le_log hn4R (by exact_mod_cast Nat.sub_le N 4))
  rw [manuscriptS1_sub_partial]
  calc
    _ ≤ (2*primeTailRatio N)*
        ((∑' i : ℕ, logTailWeight 1 (N-4+6*(i+1) : ℕ))+
         (∑' i : ℕ, logTailWeight 1 (N+6*(i+1) : ℕ))) :=
      primeTail_abs_le_modSix_progressions hN hmod
        (mul_nonneg (by norm_num) (primeTailRatio_nonneg N)) largePrimeSlopeTerm_abs_summable
        (fun n hp => largePrimeSlopeTerm_cutoff_bound hn hp)
    _ ≤ (2*primeTailRatio N)*
        (logTailPrimitive1 (N-4 : ℕ)/6+logTailPrimitive1 (N : ℝ)/6) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (spaced_log_one_tail_bound (by norm_num) hn4 hlog)
          (spaced_log_one_tail_bound (by norm_num) hn hlogN))
        (mul_nonneg (by norm_num) (primeTailRatio_nonneg N))
    _ = _ := by ring

theorem manuscriptS2_modSix_tail_bound {N : ℕ} (hN : 5 ≤ N) (hmod : N % 6 = 5)
    (hlog : 1 ≤ Real.log (N-4 : ℕ)) :
    |manuscriptS2-manuscriptS2Partial N| ≤
      (4*primeTailRatio N/3)*(logTailPrimitive2 (N-4 : ℕ)+logTailPrimitive2 (N : ℝ)) := by
  have hn : 0 < N := by omega
  have hn4 : 0 < N-4 := by omega
  have hn4R : (0 : ℝ) < (N-4 : ℕ) := by exact_mod_cast hn4
  have hlogN : 1 ≤ Real.log (N : ℝ) :=
    hlog.trans (Real.log_le_log hn4R (by exact_mod_cast Nat.sub_le N 4))
  rw [manuscriptS2_sub_partial]
  calc
    _ ≤ (8*primeTailRatio N)*
        ((∑' i : ℕ, logTailWeight 2 (N-4+6*(i+1) : ℕ))+
         (∑' i : ℕ, logTailWeight 2 (N+6*(i+1) : ℕ))) :=
      primeTail_abs_le_modSix_progressions hN hmod
        (mul_nonneg (by norm_num) (primeTailRatio_nonneg N)) largePrimeCurvatureTerm_abs_summable
        (fun n hp => largePrimeCurvatureTerm_cutoff_bound hn hp)
    _ ≤ (8*primeTailRatio N)*
        (logTailPrimitive2 (N-4 : ℕ)/6+logTailPrimitive2 (N : ℝ)/6) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (spaced_log_two_tail_bound (by norm_num) hn4 hlog)
          (spaced_log_two_tail_bound (by norm_num) hn hlogN))
        (mul_nonneg (by norm_num) (primeTailRatio_nonneg N))
    _ = _ := by ring

end TwinBrunSieve
