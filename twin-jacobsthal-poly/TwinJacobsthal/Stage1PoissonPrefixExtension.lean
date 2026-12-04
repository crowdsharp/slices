import TwinJacobsthal.Stage1PoissonFixedPoint

namespace TwinJacobsthal.Stage1

def extendPoissonRows (old extension : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ 960 then old i else extension (i - 961)

theorem poisson_dot_agree_below {tail p q : ℕ → ℕ} {i k : ℕ}
    (h : ∀ j ≤ i, p j = q j) :
    poissonDot tail p i k = poissonDot tail q i k := by
  induction k with
  | zero => simp only [poissonDot.eq_1]
  | succ k ih =>
    simp only [poissonDot.eq_2, ih, h (i - (k + 1)) (Nat.sub_le i (k + 1))]

theorem poisson_extension_recurrence {tail p u p' u' : ℕ → ℕ} {top : ℕ}
    (old : ∀ j ≤ 960, 0 < j →
      j * p j * poissonRateScale ≤ poissonDot tail p j (min 256 j) ∧ u j = u (j - 1) + p j)
    (extension : ∀ j ≤ top, 960 < j →
      j * extendPoissonRows p p' j * poissonRateScale ≤
        poissonDot tail (extendPoissonRows p p') j (min 256 j) ∧
      extendPoissonRows u u' j = extendPoissonRows u u' (j - 1) + extendPoissonRows p p' j)
    (j : ℕ) (ht : j ≤ top) (hp : 0 < j) :
    j * extendPoissonRows p p' j * poissonRateScale ≤
      poissonDot tail (extendPoissonRows p p') j (min 256 j) ∧
    extendPoissonRows u u' j = extendPoissonRows u u' (j - 1) + extendPoissonRows p p' j := by
  by_cases h : j ≤ 960
  · have hprev : j - 1 ≤ 960 := (Nat.sub_le j 1).trans h
    have hagree : ∀ k ≤ j, extendPoissonRows p p' k = p k := by
      intro k hk
      simp [extendPoissonRows, hk.trans h]
    rw [poisson_dot_agree_below hagree]
    simpa only [extendPoissonRows, if_pos h, if_pos hprev] using old j h hp
  · exact extension j ht (Nat.lt_of_not_ge h)

end TwinJacobsthal.Stage1
