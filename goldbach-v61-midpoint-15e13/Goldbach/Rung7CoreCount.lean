import Goldbach.Rung7PrefixLevels

/-! Eighth-stage counts from the actual truncated source levels. These counts
precede Richert, square, and common-factor deletions. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung7
open ArithmeticSupports SelbergCounting LogGridDP LogDP

theorem density_lower (M : ℕ) : (32805/164749 : ℝ)≤goldbachDensity M primes.toFinset := by
  rw [← density_exact]
  exact sieveDensity_le_goldbachDensity M (fun p hp => (primes_valid p hp).2)

theorem wheel_coprime_six : ∀ p ∈ primes.toFinset, Nat.Coprime 6 p := by decide +kernel

theorem wheel_coprime_two : ∀ p ∈ primes.toFinset, Nat.Coprime 2 p := by decide +kernel

theorem core_denominator_lower (M L : ℕ) (hL : 263523136≤L) :
    (263523136*(32805/164749) : ℝ)≤(L : ℝ)*goldbachDensity M primes.toFinset :=
  mul_le_mul (by exact_mod_cast hL) (density_lower M) (by norm_num) (Nat.cast_nonneg L)

theorem core_denominator_pos (M L : ℕ) (hL : 263523136≤L) :
    0<(L : ℝ)*goldbachDensity M primes.toFinset :=
  lt_of_lt_of_le (by norm_num) (core_denominator_lower M L hL)

theorem prefix_upsilon_bound (M q : ℕ) :
    goldbachUpsilon M (buchstabPrefix ∅ primes.toFinset q) (Wq q)≤
      (3 : ℝ)^(buchstabPrefix ∅ primes.toFinset q).card := by
  apply goldbachUpsilon_le_three_pow M
  · intro p hp
    exact primes_valid p (by simpa using buchstabPrefix_subset ∅ primes.toFinset q hp)
  · change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
    exact_mod_cast level_ge_one DFixed.toNat (10^15) q

theorem remainder_upper (M : ℕ) : buchstabRemainder M ∅ primes.toFinset Wq≤10761681 := by
  have hterm (q : ℕ) : (nu M q : ℝ)*
      (goldbachUpsilon M (buchstabPrefix ∅ primes.toFinset q) (Wq q))^2≤
      2*((3 : ℝ)^(buchstabPrefix ∅ primes.toFinset q).card)^2 := by
    have hu := prefix_upsilon_bound M q
    have hn := goldbachUpsilon_nonneg M (buchstabPrefix ∅ primes.toFinset q) (Wq q)
    have hs : (goldbachUpsilon M (buchstabPrefix ∅ primes.toFinset q) (Wq q))^2≤
        ((3 : ℝ)^(buchstabPrefix ∅ primes.toFinset q).card)^2 := by
      exact pow_le_pow_left₀ hn hu 2
    exact mul_le_mul (by exact_mod_cast (nu_bounds M q).2) hs (sq_nonneg _) (by norm_num)
  have hsum := Finset.sum_le_sum (s:=primes.toFinset) (fun q _ => hterm q)
  have he : (∑ q ∈ primes.toFinset, 2*((3 : ℝ)^(buchstabPrefix ∅ primes.toFinset q).card)^2)=10761680 := by
    norm_num [primes,buchstabPrefix,Finset.filter_insert,Finset.filter_singleton]
  rw [he] at hsum
  simpa only [buchstabRemainder,Finset.prod_empty, show (1 : ℝ)+10761680=10761681 from by norm_num] using add_le_add_left hsum 1

theorem core_survivor_lower (M c d r L : ℕ)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t<L, c*(d*t+r)≤M) :
    (L : ℝ)*goldbachDensity M primes.toFinset*(1-24461143022774884112/2969124185784504856437)-10761681≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ) := by
  have hp : ∀ p ∈ (∅ : Finset ℕ)∪primes.toFinset, p.Prime ∧ 5≤p := by
    simpa using primes_valid
  have hW : ∀ q ∈ primes.toFinset, 1≤Wq q := by
    intro q _
    change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
    exact_mod_cast level_ge_one DFixed.toNat (10^15) q
  have h := (buchstab_normalized_lower_le_selberg M L hp Wq hW).trans
    (buchstab_selberg_lower M c d r L hp (by simp) Wq hW
      (by simpa using hc) (by simpa using hd) hw)
  simp only [Finset.empty_union,baseline_loss_exact] at h
  exact (sub_le_sub_left (remainder_upper M) _).trans h

theorem relative_core_error (M L : ℕ) (hL : 263523136≤L) :
    10761681/((L : ℝ)*goldbachDensity M primes.toFinset)≤(2051/10000 : ℝ) := by
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤10761681)
    (by norm_num : (0 : ℝ)<263523136*(32805/164749)) (core_denominator_lower M L hL)
  exact h.trans (by norm_num)

theorem normalized_core_survivor_lower (M c d r L : ℕ) (hL : 263523136≤L)
    (hc : ∀ p ∈ primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ primes.toFinset, d.Coprime p)
    (hw : ∀ t<L, c*(d*t+r)≤M) :
    (393/500 : ℝ)≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad M c d r) : ℝ)/
        ((L : ℝ)*goldbachDensity M primes.toFinset) := by
  have hD := core_denominator_pos M L hL
  have h := div_le_div_of_nonneg_right (core_survivor_lower M c d r L hc hd hw) hD.le
  rw [sub_div,mul_div_cancel_left₀ _ hD.ne'] at h
  have he := relative_core_error M L hL
  linarith

theorem source_even_core_count {N : ℕ} (hN : sourceBottom≤(N : ℝ)) (he : N%2=0) :
    (393/500 : ℝ)≤
      (survivorCount (Finset.range (evenLength N)) primes.toFinset (fun _ => True)
        (productBad N 1 6 (6+evenRho N)) : ℝ)/
        ((evenLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  have hn : 1000000≤N := by
    have h : (1000000 : ℝ)≤N := (show (1000000 : ℝ)≤sourceBottom by norm_num [sourceBottom]).trans hN
    exact_mod_cast h
  exact normalized_core_survivor_lower N 1 6 (6+evenRho N) (evenLength N)
    (source_wheel_lengths hN).1 (fun p _ => Nat.coprime_one_left p)
    wheel_coprime_six (even_shifted_window (by omega) he)

theorem source_odd_core_count {N : ℕ} (hN : sourceBottom≤(N : ℝ)) (ho : N%2=1) :
    (393/500 : ℝ)≤
      (survivorCount (Finset.range (oddLength N)) primes.toFinset (fun _ => True)
        (productBad N 2 6 (6+oddRho N)) : ℝ)/
        ((oddLength N : ℝ)*goldbachDensity N primes.toFinset) := by
  have hn : 1000000≤N := by
    have h : (1000000 : ℝ)≤N := (show (1000000 : ℝ)≤sourceBottom by norm_num [sourceBottom]).trans hN
    exact_mod_cast h
  exact normalized_core_survivor_lower N 2 6 (6+oddRho N) (oddLength N)
    (source_wheel_lengths hN).2 wheel_coprime_two wheel_coprime_six
    (odd_shifted_window (by omega) ho)

end Rung7
end SourcePower
end Goldbach
