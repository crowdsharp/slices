import TwinJacobsthal.SearchExamples
import TwinJacobsthal.TwinCondensation

namespace TwinJacobsthal

theorem maxCover_empty : maxCover [] = 0 := by
  rw [← omegaTwo_eq_maxCover]
  exact omegaTwo_empty

/-- Global uniform bounds for supports of at most three primes at least five. -/
theorem maxCover_atMost_three {ps : List ℕ} (hps : PrimeSupport ps)
    (hlen : ps.length ≤ 3) (h5 : ∀ p ∈ ps, 5 ≤ p) : maxCover ps ≤ 10 := by
  have hcases : ps.length = 0 ∨ ps.length = 1 ∨ ps.length = 2 ∨ ps.length = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have he : ps = [] := List.length_eq_zero_iff.mp h0
    simp [he, maxCover_empty]
  · have := cover_atLeastFive_one.1 ps hps h1 h5; omega
  · have := cover_atLeastFive_two.1 ps hps h2 h5; omega
  · exact cover_atLeastFive_three.1 ps hps h3 h5

theorem maxCover_atMost_two {ps : List ℕ} (hps : PrimeSupport ps)
    (hlen : ps.length ≤ 2) (h5 : ∀ p ∈ ps, 5 ≤ p) : maxCover ps ≤ 4 := by
  have hcases : ps.length = 0 ∨ ps.length = 1 ∨ ps.length = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have he : ps = [] := List.length_eq_zero_iff.mp h0
    simp [he, maxCover_empty]
  · have := cover_atLeastFive_one.1 ps hps h1 h5; omega
  · exact cover_atLeastFive_two.1 ps hps h2 h5

theorem maxCover_atMost_one {ps : List ℕ} (hps : PrimeSupport ps)
    (hlen : ps.length ≤ 1) (h5 : ∀ p ∈ ps, 5 ≤ p) : maxCover ps ≤ 2 := by
  have hcases : ps.length = 0 ∨ ps.length = 1 := by omega
  rcases hcases with h0 | h1
  · have he : ps = [] := List.length_eq_zero_iff.mp h0
    simp [he, maxCover_empty]
  · exact cover_atLeastFive_one.1 ps hps h1 h5

theorem goldbach_nonvanishing_of_uniform_cover_bound {ps : List ℕ} (hps : PrimeSupport ps)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {C N : ℕ} (hC : maxCover ps ≤ C)
    (heven : N % 2 = 0) (hN : 6 * C + 6 ≤ N) : 0 < goldbachCount ps.prod N := by
  have h2 : 2 ∉ ps := by intro h; have := h5 2 h; omega
  have h3 : 3 ∉ ps := by intro h; have := h5 3 h; omega
  apply goldbach_nonvanishing_maxCover hps h2 h3 heven
  omega

/-- The first threshold in Theorem 5.3(1), over every eligible prime support. -/
theorem goldbach_atMost_one {ps : List ℕ} (hps : PrimeSupport ps)
    (hlen : ps.length ≤ 1) (h5 : ∀ p ∈ ps, 5 ≤ p)
    {N : ℕ} (heven : N % 2 = 0) (hN : 18 ≤ N) : 0 < goldbachCount ps.prod N :=
  goldbach_nonvanishing_of_uniform_cover_bound hps h5
    (maxCover_atMost_one hps hlen h5) heven hN

theorem goldbach_atMost_two {ps : List ℕ} (hps : PrimeSupport ps)
    (hlen : ps.length ≤ 2) (h5 : ∀ p ∈ ps, 5 ≤ p)
    {N : ℕ} (heven : N % 2 = 0) (hN : 30 ≤ N) : 0 < goldbachCount ps.prod N :=
  goldbach_nonvanishing_of_uniform_cover_bound hps h5
    (maxCover_atMost_two hps hlen h5) heven hN

theorem goldbach_atMost_three {ps : List ℕ} (hps : PrimeSupport ps)
    (hlen : ps.length ≤ 3) (h5 : ∀ p ∈ ps, 5 ≤ p)
    {N : ℕ} (heven : N % 2 = 0) (hN : 66 ≤ N) : 0 < goldbachCount ps.prod N :=
  goldbach_nonvanishing_of_uniform_cover_bound hps h5
    (maxCover_atMost_three hps hlen h5) heven hN

end TwinJacobsthal
