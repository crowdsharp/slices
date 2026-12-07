import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import Mathlib
/- Source: sharpe, module Collatz.Terras. Adapted as a single file; module scopes and private names adjusted.
MIT License

Copyright (c) 2026 M. Sharpe

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

section
-- Collatz.Basic
namespace Collatz

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def collatz_iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => collatz_iter t (collatz n)

def v2 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n % 2 = 1 then 0
  else 1 + v2 (n / 2)
termination_by n
decreasing_by
  apply Nat.div_lt_self <;> omega

@[simp]
theorem collatz_even (n : ℕ) (h : n % 2 = 0) : collatz n = n / 2 := by
  simp [collatz, h]

@[simp]
theorem collatz_odd (n : ℕ) (h : n % 2 = 1) : collatz n = 3 * n + 1 := by
  simp only [collatz]
  split_ifs with h'
  · omega
  · rfl

theorem collatz_iter_zero (n : ℕ) : collatz_iter 0 n = n := rfl

theorem collatz_iter_succ (t n : ℕ) :
  collatz_iter (t + 1) n = collatz_iter t (collatz n) := rfl

@[simp]
theorem v2_zero : v2 0 = 0 := by
  unfold v2
  simp

@[simp]
theorem v2_one : v2 1 = 0 := by
  unfold v2
  simp

theorem v2_odd (n : ℕ) (h : n % 2 = 1) (hn : n ≠ 0) : v2 n = 0 := by
  unfold v2
  simp [h, hn]

theorem v2_even (n : ℕ) (h : n % 2 = 0) (hn : n ≠ 0) : v2 n = 1 + v2 (n / 2) := by
  conv_lhs => unfold v2
  simp only [hn, ↓reduceIte]
  split_ifs with hodd
  · omega
  · rfl

theorem pow_v2_dvd (n : ℕ) (hn : n ≠ 0) : 2^(v2 n) ∣ n := by
  
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hodd : n % 2 = 1
    · 
      
      rw [v2_odd n hodd hn]
      simp
    · 
      
      have heven : n % 2 = 0 := by omega
      rw [v2_even n heven hn]

      rw [pow_add, pow_one]
      
      have hn2_pos : n / 2 ≠ 0 := by
        intro h
        have : n < 2 := by omega
        have hmod : n % 2 = n := Nat.mod_eq_of_lt this
        omega
      have hn2_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)
      have ih_n2 : 2^(v2 (n / 2)) ∣ (n / 2) := ih (n / 2) hn2_lt hn2_pos
      
      have h1 : 2 * 2^(v2 (n/2)) ∣ 2 * (n/2) := Nat.mul_dvd_mul_left 2 ih_n2
      have h2 : n = 2 * (n/2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)).symm
      have h3 : 2 * (n/2) / 2 = n / 2 := Nat.mul_div_cancel_left (n/2) (by omega)
      rw [h2]
      simp only [h3]
      exact h1

theorem three_r_plus_one_even (r : ℕ) (hr : r % 2 = 1) : (3 * r + 1) % 2 = 0 := by
  omega

theorem v2_three_r_plus_one_pos (r : ℕ) (hr : r % 2 = 1) :
  v2 (3 * r + 1) ≥ 1 := by
  have heven : (3 * r + 1) % 2 = 0 := three_r_plus_one_even r hr
  have hpos : 3 * r + 1 ≠ 0 := by omega
  rw [v2_even (3 * r + 1) heven hpos]
  omega

theorem v2_eq_of_div_odd (n v : ℕ) (hn : n ≠ 0)
    (hdiv : 2^v ∣ n) (hodd : (n / 2^v) % 2 = 1) : v2 n = v := by
  induction v generalizing n with
  | zero =>
    simp at hdiv hodd
    exact v2_odd n hodd hn
  | succ v ih =>

    have h2v1 : 2^(v+1) = 2 * 2^v := by ring
    obtain ⟨q, hq⟩ := hdiv
    
    have heven : n % 2 = 0 := by
      rw [hq, h2v1]
      simp [Nat.mul_mod]
    rw [v2_even n heven hn]
    
    have h2v_pos : 2^v > 0 := by positivity
    have h2v1_pos : 2^(v+1) > 0 := by positivity
    have hn2 : n / 2 = 2^v * q := by
      rw [hq, h2v1]
      have : 2 * 2^v * q = 2 * (2^v * q) := by ring
      rw [this]
      exact Nat.mul_div_cancel_left (2^v * q) (by norm_num : 2 > 0)
    
    have hgoal : v2 (n / 2) = v := by
      apply ih
      · 
        rw [hn2]
        intro h
        have : 2^v * q = 0 := h
        cases Nat.eq_zero_or_pos q with
        | inl hq0 =>
          rw [hq0, Nat.mul_zero] at hq
          exact hn hq
        | inr hqpos =>
          have : 2^v * q > 0 := Nat.mul_pos h2v_pos hqpos
          omega
      · 
        rw [hn2]; exact Nat.dvd_mul_right (2^v) q
      · 
        rw [hn2, Nat.mul_div_cancel_left q h2v_pos]
        have h3 : n / 2^(v+1) = q := by
          rw [hq]
          exact Nat.mul_div_cancel_left q h2v1_pos
        rw [← h3]; exact hodd
    omega

theorem two_not_dvd_div_pow_v2 (n : ℕ) (hn : n ≠ 0) : (n / 2^(v2 n)) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hodd : n % 2 = 1
    · 
      rw [v2_odd n hodd hn]
      simp [hodd]
    · 
      have heven : n % 2 = 0 := by omega
      rw [v2_even n heven hn]

      have h1 : 2^(1 + v2 (n/2)) = 2 * 2^(v2 (n/2)) := by ring
      rw [h1]
      have hdiv : n / (2 * 2^(v2 (n/2))) = n / 2 / 2^(v2 (n/2)) := by
        rw [Nat.div_div_eq_div_mul]
      rw [hdiv]
      have hn2_pos : n / 2 ≠ 0 := by
        intro h
        have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
        obtain ⟨k, hk⟩ := hdvd
        rw [hk] at h
        simp at h
        rw [h, Nat.mul_zero] at hk
        exact hn hk
      have hn2_lt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num)
      exact ih (n / 2) hn2_lt hn2_pos

theorem v2_of_mod_eq (a b k : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hmod : a % (2^k) = b % (2^k)) (hv : v2 b < k) : v2 a = v2 b := by
  set v := v2 b with hv_def
  have hv_dvd_b : 2^v ∣ b := pow_v2_dvd b hb
  have hb_div_odd : (b / 2^v) % 2 = 1 := two_not_dvd_div_pow_v2 b hb
  have hv1_le_k : v + 1 ≤ k := hv
  have h2v1_dvd_2k : 2^(v+1) ∣ 2^k := Nat.pow_dvd_pow 2 hv1_le_k
  have hmod_v1 : a % (2^(v+1)) = b % (2^(v+1)) := by
    calc a % (2^(v+1)) = (a % 2^k) % (2^(v+1)) := (Nat.mod_mod_of_dvd a h2v1_dvd_2k).symm
      _ = (b % 2^k) % (2^(v+1)) := by rw [hmod]
      _ = b % (2^(v+1)) := Nat.mod_mod_of_dvd b h2v1_dvd_2k

  have h2v_pos : 2^v > 0 := by positivity
  have h2v1_pos : 2^(v+1) > 0 := by positivity
  have hb_eq : b = 2^v * (b / 2^v) := (Nat.mul_div_cancel' hv_dvd_b).symm
  
  set m := b / 2^v with hm_def
  have hm_odd : m % 2 = 1 := hb_div_odd
  
  have hm_form : m = 2 * (m / 2) + 1 := by
    have := Nat.div_add_mod m 2
    omega

  have hb_form : b = 2^(v+1) * (m / 2) + 2^v := by
    
    rw [hb_eq]

    have hpow : 2^(v+1) = 2 * 2^v := by ring
    
    set q := m / 2 with hq_def
    have hm_eq_2q1 : m = 2 * q + 1 := hm_form
    calc 2^v * m = 2^v * (2 * q + 1) := by rw [hm_eq_2q1]
      _ = 2^v * 2 * q + 2^v := by ring
      _ = 2 * 2^v * q + 2^v := by ring
      _ = 2^(v+1) * q + 2^v := by rw [← hpow]
  
  have h2v_lt_2v1 : 2^v < 2^(v+1) := by
    have : 2^(v+1) = 2 * 2^v := by ring
    omega
  have hb_mod : b % 2^(v+1) = 2^v := by
    rw [hb_form]
    have h1 : (2^(v+1) * (m / 2) + 2^v) % 2^(v+1) = 2^v % 2^(v+1) := by
      have h2 : 2^(v+1) * (m / 2) % 2^(v+1) = 0 := Nat.mul_mod_right _ _
      simp [Nat.add_mod, h2]
    rw [h1, Nat.mod_eq_of_lt h2v_lt_2v1]
  
  have ha_mod : a % 2^(v+1) = 2^v := by rw [hmod_v1, hb_mod]

  have ha_form : ∃ q, a = 2^(v+1) * q + 2^v := by
    use a / 2^(v+1)
    have := Nat.div_add_mod a (2^(v+1))
    omega
  obtain ⟨q, hq⟩ := ha_form
  
  have hv_dvd_a : 2^v ∣ a := by
    rw [hq]
    have : 2^(v+1) * q + 2^v = 2^v * (2 * q + 1) := by ring
    rw [this]
    exact Nat.dvd_mul_right (2^v) (2 * q + 1)
  
  have ha_div : a / 2^v = 2 * q + 1 := by
    rw [hq]
    have h1 : 2^(v+1) * q + 2^v = 2^v * (2 * q + 1) := by ring
    rw [h1]
    exact Nat.mul_div_cancel_left (2 * q + 1) h2v_pos
  have ha_div_odd : (a / 2^v) % 2 = 1 := by
    rw [ha_div]
    omega
  
  exact v2_eq_of_div_odd a v ha hv_dvd_a ha_div_odd

theorem v2_matching' (m k r : ℕ) (hk : k ≥ 1)
    (hm_res : m % (2^k) = r) (hm_odd : m % 2 = 1) (hr_odd : r % 2 = 1)
    (hr_bound : r < 2^k)
    (hv_bound : v2 (3 * r + 1) < k) :
    v2 (3 * m + 1) = v2 (3 * r + 1) := by
  
  have hmod : (3 * m + 1) % (2^k) = (3 * r + 1) % (2^k) := by
    have h1 : (3 * m) % (2^k) = (3 * r) % (2^k) := by
      have h2 : 3 * m % 2^k = (3 % 2^k) * (m % 2^k) % 2^k := Nat.mul_mod 3 m (2^k)
      have h3 : 3 * r % 2^k = (3 % 2^k) * (r % 2^k) % 2^k := Nat.mul_mod 3 r (2^k)
      rw [h2, h3, hm_res]
      have hr_mod : r % 2^k = r := Nat.mod_eq_of_lt hr_bound
      rw [hr_mod]
    calc (3 * m + 1) % (2^k)
      = ((3 * m) % (2^k) + 1 % (2^k)) % (2^k) := Nat.add_mod (3 * m) 1 (2^k)
      _ = ((3 * r) % (2^k) + 1 % (2^k)) % (2^k) := by rw [h1]
      _ = (3 * r + 1) % (2^k) := (Nat.add_mod (3 * r) 1 (2^k)).symm
  have hm_pos : 3 * m + 1 ≠ 0 := by omega
  have hr_pos : 3 * r + 1 ≠ 0 := by omega
  exact v2_of_mod_eq (3 * m + 1) (3 * r + 1) k hm_pos hr_pos hmod hv_bound

def syracuse (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ n ≠ 0 then
    (3 * n + 1) / 2^(v2 (3 * n + 1))
  else
    n  

def syracuse_step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else if n = 0 then 0
  else (3 * n + 1) / 2^(v2 (3 * n + 1))

def syracuse_iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => syracuse_iter t (syracuse_step n)

@[simp]
theorem syracuse_step_even (n : ℕ) (h : n % 2 = 0) : syracuse_step n = n / 2 := by
  simp [syracuse_step, h]

@[simp]
theorem syracuse_step_odd (n : ℕ) (h : n % 2 = 1) (hn : n ≠ 0) :
    syracuse_step n = (3 * n + 1) / 2^(v2 (3 * n + 1)) := by
  simp only [syracuse_step]
  have hne : ¬(n % 2 = 0) := by omega
  simp [hne, hn]

theorem syracuse_iter_zero (n : ℕ) : syracuse_iter 0 n = n := rfl

theorem syracuse_iter_succ (t n : ℕ) :
    syracuse_iter (t + 1) n = syracuse_iter t (syracuse_step n) := rfl

theorem syracuse_step_pos (n : ℕ) (hn : n > 0) : syracuse_step n > 0 := by
  simp only [syracuse_step]
  split_ifs with heven h0
  · 
    omega
  · 
    omega
  · 
    have hv_pos : 2^(v2 (3 * n + 1)) > 0 := by positivity
    have h3n1_pos : 3 * n + 1 > 0 := by omega
    have hdvd : 2^(v2 (3 * n + 1)) ∣ (3 * n + 1) := pow_v2_dvd (3 * n + 1) (by omega)
    exact Nat.div_pos (Nat.le_of_dvd h3n1_pos hdvd) hv_pos

theorem syracuse_iter_pos (t n : ℕ) (hn : n > 0) : syracuse_iter t n > 0 := by
  induction t generalizing n with
  | zero => simp [syracuse_iter]; exact hn
  | succ t ih =>
    simp only [syracuse_iter]
    apply ih
    exact syracuse_step_pos n hn

theorem collatz_iter_div2_pow (m v : ℕ) (hm : m ≠ 0) (hdvd : 2^v ∣ m) (hodd : (m / 2^v) % 2 = 1) :
    collatz_iter v m = m / 2^v := by
  induction v generalizing m with
  | zero => simp [collatz_iter]
  | succ v ih =>
    
    have h2v1 : 2^(v+1) = 2 * 2^v := by ring
    have h2_dvd : 2 ∣ m := by
      have h1 : 2 ∣ 2^(v+1) := by
        have : 2^1 ∣ 2^(v+1) := Nat.pow_dvd_pow 2 (by omega : 1 ≤ v + 1)
        simpa using this
      exact Nat.dvd_trans h1 hdvd
    have hm_even : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd
    have hc : collatz m = m / 2 := collatz_even m hm_even
    simp only [collatz_iter_succ, hc]
    
    have h2v_dvd_m2 : 2^v ∣ (m / 2) := by
      rw [h2v1] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have : m / 2 = 2^v * q := by
        rw [hq]
        have : 2 * 2^v * q / 2 = 2^v * q := by
          have h4 : 2 * 2^v * q = 2 * (2^v * q) := by ring
          rw [h4]
          exact Nat.mul_div_cancel_left (2^v * q) (by norm_num)
        exact this
      rw [this]
      exact Nat.dvd_mul_right (2^v) q
    have hodd_m2 : (m / 2 / 2^v) % 2 = 1 := by
      have h5 : m / 2 / 2^v = m / (2 * 2^v) := Nat.div_div_eq_div_mul m 2 (2^v)
      rw [h5, ← h2v1]
      exact hodd
    have hm2_pos : m / 2 ≠ 0 := by
      intro h
      have : m < 2 := by omega
      have hmod : m % 2 = m := Nat.mod_eq_of_lt this
      omega
    rw [ih (m / 2) hm2_pos h2v_dvd_m2 hodd_m2]
    rw [Nat.div_div_eq_div_mul, h2v1]

theorem syracuse_step_eq_collatz_iter (n : ℕ) (hn : n > 0) :
    ∃ steps ≥ 1, collatz_iter steps n = syracuse_step n := by
  by_cases heven : n % 2 = 0
  · 
    use 1
    constructor
    · omega
    · simp [collatz_iter, collatz, heven, syracuse_step]
  · 
    have hodd : n % 2 = 1 := by omega
    have hn0 : n ≠ 0 := by omega
    let v := v2 (3 * n + 1)
    use v + 1
    constructor
    · have hv_ge_1 : v ≥ 1 := v2_three_r_plus_one_pos n hodd
      omega
    · 
      have h1 : collatz n = 3 * n + 1 := collatz_odd n hodd
      have hdvd : 2^v ∣ (3 * n + 1) := pow_v2_dvd (3 * n + 1) (by omega)
      have hodd_after : ((3 * n + 1) / 2^v) % 2 = 1 := two_not_dvd_div_pow_v2 (3 * n + 1) (by omega)
      have hgoal : collatz_iter (v + 1) n = (3 * n + 1) / 2^v := by
        simp only [collatz_iter_succ, h1]
        exact collatz_iter_div2_pow (3 * n + 1) v (by omega) hdvd hodd_after
      simp only [syracuse_step]
      have hne : ¬(n % 2 = 0) := by omega
      simp [hne, hn0]
      exact hgoal

theorem collatz_iter_add' (s t n : ℕ) :
    collatz_iter (s + t) n = collatz_iter t (collatz_iter s n) := by
  induction s generalizing n with
  | zero => simp [collatz_iter]
  | succ s ih =>
    simp only [collatz_iter_succ, Nat.succ_add]
    exact ih (collatz n)

theorem syracuse_iter_eq_collatz_iter (t n : ℕ) (hn : n > 0) :
    ∃ T, collatz_iter T n = syracuse_iter t n := by
  induction t generalizing n with
  | zero =>
    use 0
    simp [collatz_iter, syracuse_iter]
  | succ t ih =>
    simp only [syracuse_iter]
    obtain ⟨s, _, hs_eq⟩ := syracuse_step_eq_collatz_iter n hn
    have hstep_pos : syracuse_step n > 0 := syracuse_step_pos n hn
    obtain ⟨T', hT'⟩ := ih (syracuse_step n) hstep_pos
    use s + T'
    rw [collatz_iter_add', hs_eq, hT']

def CollatzConjecture : Prop :=
  ∀ n : ℕ, n ≥ 1 → ∃ t : ℕ, collatz_iter t n = 1

end Collatz
end

section
-- Collatz.NoGo
namespace Collatz

def terras (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def terras_iter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => terras_iter t (terras n)

theorem terras_iter_add (s t n : ℕ) :
    terras_iter t (terras_iter s n) = terras_iter (s + t) n := by
  induction s generalizing n with
  | zero => simp [terras_iter]
  | succ s ih =>
    have h : s + 1 + t = (s + t) + 1 := by omega
    rw [h]
    simp only [terras_iter]
    exact ih (terras n)

theorem terras_iter_succ' (t n : ℕ) :
    terras_iter (t + 1) n = terras (terras_iter t n) := by
  rw [← terras_iter_add t 1 n]
  rfl

theorem lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 0 < 2 ^ n := by positivity
    rw [pow_succ]
    omega

theorem terras_mersenne (L : ℕ) : ∀ j, j ≤ L →
    terras_iter j (2 ^ L - 1) = 3 ^ j * 2 ^ (L - j) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp [terras_iter]
  | succ j ih =>
    intro hj
    have hjL : j < L := by omega
    have hprev := ih (by omega)
    rw [terras_iter_succ', hprev]
    have hsplit : L - j = (L - (j + 1)) + 1 := by omega
    have hA : 0 < 3 ^ j * 2 ^ (L - (j + 1)) := by positivity
    have h2 : 3 ^ j * 2 ^ (L - j) = 2 * (3 ^ j * 2 ^ (L - (j + 1))) := by
      rw [hsplit, pow_succ]; ring
    have h3 : 3 ^ (j + 1) * 2 ^ (L - (j + 1)) = 3 * (3 ^ j * 2 ^ (L - (j + 1))) := by
      rw [pow_succ]; ring
    rw [h2, h3]
    unfold terras
    rw [if_neg (by omega : ¬(2 * (3 ^ j * 2 ^ (L - (j + 1))) - 1) % 2 = 0)]
    omega

theorem terras_mersenne_ge (L j : ℕ) (h : j ≤ L) :
    2 ^ L - 1 ≤ terras_iter j (2 ^ L - 1) := by
  rw [terras_mersenne L j h]
  have h1 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have h2 : 2 ^ j * 2 ^ (L - j) = 2 ^ L := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : 2 ^ L ≤ 3 ^ j * 2 ^ (L - j) := by
    calc 2 ^ L = 2 ^ j * 2 ^ (L - j) := h2.symm
      _ ≤ 3 ^ j * 2 ^ (L - j) := Nat.mul_le_mul h1 (le_refl _)
  omega

theorem mersenne_iter_odd (L j : ℕ) (h : j < L) :
    (terras_iter j (2 ^ L - 1)) % 2 = 1 := by
  rw [terras_mersenne L j (le_of_lt h)]
  have hsplit : L - j = (L - (j + 1)) + 1 := by omega
  have hA : 0 < 3 ^ j * 2 ^ (L - (j + 1)) := by positivity
  have h2 : 3 ^ j * 2 ^ (L - j) = 2 * (3 ^ j * 2 ^ (L - (j + 1))) := by
    rw [hsplit, pow_succ]; ring
  omega

theorem no_uniform_descent_bound (B N₀ : ℕ) :
    ∃ n, N₀ ≤ n ∧ ∀ t ≤ B, n ≤ terras_iter t n := by
  refine ⟨2 ^ (B + N₀ + 1) - 1, ?_, fun t ht => terras_mersenne_ge _ t (by omega)⟩
  have := lt_two_pow' (B + N₀ + 1)
  omega

theorem collatz_iter_two (m : ℕ) : collatz_iter 2 m = collatz (collatz m) := rfl

theorem collatz_two_eq_terras (m : ℕ) (hm : m % 2 = 1) :
    collatz_iter 2 m = terras m := by
  rw [collatz_iter_two, collatz_odd m hm, collatz_even (3 * m + 1) (by omega)]
  unfold terras
  rw [if_neg (by omega : ¬m % 2 = 0)]

theorem collatz_mersenne_even_steps (L : ℕ) : ∀ j, j ≤ L →
    collatz_iter (2 * j) (2 ^ L - 1) = terras_iter j (2 ^ L - 1) := by
  intro j
  induction j with
  | zero => intro _; simp [collatz_iter, terras_iter]
  | succ j ih =>
    intro hj
    have hjL : j < L := by omega
    have h2j : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [h2j, collatz_iter_add' (2 * j) 2, ih (by omega), terras_iter_succ']
    exact collatz_two_eq_terras _ (mersenne_iter_odd L j hjL)

theorem uniform_descent_53_false :
    ¬(∀ n : ℕ, n > 300 → ∃ t : ℕ, t ≤ 53 ∧ collatz_iter t n < n) := by
  intro h
  obtain ⟨t, ht53, hlt⟩ := h (2 ^ 28 - 1) (by norm_num)
  have key : 2 ^ 28 - 1 ≤ collatz_iter t (2 ^ 28 - 1) := by
    have hj : t / 2 < 28 := by omega
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · have ht' : t = 2 * (t / 2) := by omega
      rw [ht', collatz_mersenne_even_steps 28 (t / 2) (by omega)]
      exact terras_mersenne_ge 28 (t / 2) (by omega)
    · have ht' : t = 2 * (t / 2) + 1 := by omega
      rw [ht', collatz_iter_add' (2 * (t / 2)) 1]
      have h1 : collatz_iter 1 (collatz_iter (2 * (t / 2)) (2 ^ 28 - 1)) =
          collatz (collatz_iter (2 * (t / 2)) (2 ^ 28 - 1)) := rfl
      rw [h1, collatz_mersenne_even_steps 28 (t / 2) (by omega),
        collatz_odd _ (mersenne_iter_odd 28 (t / 2) hj)]
      have := terras_mersenne_ge 28 (t / 2) (by omega)
      omega
  omega

theorem no_finite_certificate
    (W : ℕ → ℚ) (lo hi : ℚ) (hlo : 0 < lo)
    (hW : ∀ n, lo ≤ W n ∧ W n ≤ hi)
    (B N₀ : ℕ) (ρ : ℚ) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hcert : ∀ n, N₀ ≤ n → ∃ t, 1 ≤ t ∧ t ≤ B ∧
      (terras_iter t n : ℚ) * W (terras_iter t n) ≤ (n : ℚ) * W n * ρ) :
    False := by
  
  have hhi_pos : 0 < hi := lt_of_lt_of_le hlo (le_trans (hW 0).1 (hW 0).2)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hlo hhi_pos) hρ
  have hk_bound : hi * ρ ^ k < lo := by
    have h1 : hi * ρ ^ k < hi * (lo / hi) := mul_lt_mul_of_pos_left hk hhi_pos
    have h2 : hi * (lo / hi) = lo := by field_simp
    linarith
  
  have hL : ∀ τ ≤ k * B, τ ≤ k * B + N₀ + 1 := by omega
  have hN₀ : N₀ ≤ 2 ^ (k * B + N₀ + 1) - 1 := by
    have := lt_two_pow' (k * B + N₀ + 1)
    omega
  have hn₀_pos : 0 < 2 ^ (k * B + N₀ + 1) - 1 := by
    have := lt_two_pow' (k * B + N₀ + 1)
    omega
  
  have chain : ∀ i, i ≤ k → ∃ τ, τ ≤ i * B ∧
      (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1) : ℚ) *
        W (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1)) ≤
      ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * W (2 ^ (k * B + N₀ + 1) - 1) * ρ ^ i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, by omega, by simp [terras_iter]⟩
    | succ i ih =>
      intro hik
      obtain ⟨τ, hτB, hval⟩ := ih (by omega)
      have hiB : i * B ≤ k * B := Nat.mul_le_mul (by omega) (le_refl B)
      have hτL : τ ≤ k * B + N₀ + 1 := by omega
      have hge : 2 ^ (k * B + N₀ + 1) - 1 ≤
          terras_iter τ (2 ^ (k * B + N₀ + 1) - 1) :=
        terras_mersenne_ge _ τ hτL
      obtain ⟨t, ht1, htB, hstep⟩ :=
        hcert (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1)) (by omega)
      rw [terras_iter_add τ t] at hstep
      refine ⟨τ + t, ?_, ?_⟩
      · have : (i + 1) * B = i * B + B := by ring
        omega
      · calc (terras_iter (τ + t) (2 ^ (k * B + N₀ + 1) - 1) : ℚ) *
              W (terras_iter (τ + t) (2 ^ (k * B + N₀ + 1) - 1))
            ≤ (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1) : ℚ) *
              W (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1)) * ρ := hstep
          _ ≤ ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) *
              W (2 ^ (k * B + N₀ + 1) - 1) * ρ ^ i * ρ :=
              mul_le_mul_of_nonneg_right hval hρ₀
          _ = ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) *
              W (2 ^ (k * B + N₀ + 1) - 1) * ρ ^ (i + 1) := by ring
  
  obtain ⟨τ, hτkB, hfinal⟩ := chain k le_rfl
  have hτL : τ ≤ k * B + N₀ + 1 := by omega
  have hge : 2 ^ (k * B + N₀ + 1) - 1 ≤
      terras_iter τ (2 ^ (k * B + N₀ + 1) - 1) :=
    terras_mersenne_ge _ τ hτL
  have hn₀_posQ : (0 : ℚ) < ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) := by
    exact_mod_cast hn₀_pos
  have hlow : ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * lo ≤
      (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1) : ℚ) *
        W (terras_iter τ (2 ^ (k * B + N₀ + 1) - 1)) :=
    mul_le_mul (by exact_mod_cast hge) (hW _).1 (le_of_lt hlo) (by positivity)
  have hup : ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) *
      W (2 ^ (k * B + N₀ + 1) - 1) * ρ ^ k ≤
      ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * (hi * ρ ^ k) := by
    have h1 : ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * W (2 ^ (k * B + N₀ + 1) - 1) ≤
        ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * hi :=
      mul_le_mul_of_nonneg_left (hW _).2 (le_of_lt hn₀_posQ)
    calc ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) *
          W (2 ^ (k * B + N₀ + 1) - 1) * ρ ^ k
        ≤ ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * hi * ρ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ₀ k)
      _ = ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * (hi * ρ ^ k) := by ring
  have hstrict : ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * (hi * ρ ^ k) <
      ((2 ^ (k * B + N₀ + 1) - 1 : ℕ) : ℚ) * lo :=
    mul_lt_mul_of_pos_left hk_bound hn₀_posQ
  linarith

theorem no_finite_state_certificate
    (Q : Type) [Fintype Q] (S : ℕ → Q) (w : Q → ℚ) (hw : ∀ q, 0 < w q)
    (B N₀ : ℕ) (ρ : ℚ) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hcert : ∀ n, N₀ ≤ n → ∃ t, 1 ≤ t ∧ t ≤ B ∧
      (terras_iter t n : ℚ) * w (S (terras_iter t n)) ≤
        (n : ℚ) * w (S n) * ρ) :
    False := by
  have hne : Nonempty Q := ⟨S 0⟩
  obtain ⟨qmin, hqmin⟩ := Finite.exists_min w
  obtain ⟨qmax, hqmax⟩ := Finite.exists_max w
  exact no_finite_certificate (fun n => w (S n)) (w qmin) (w qmax) (hw qmin)
    (fun n => ⟨hqmin (S n), hqmax (S n)⟩) B N₀ ρ hρ₀ hρ hcert

end Collatz
end

section
-- Collatz.Density
namespace Collatz

def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | T + 1, n => (if n % 2 = 1 then 1 else 0) + oddSteps T (terras n)

@[simp]
theorem oddSteps_zero (n : ℕ) : oddSteps 0 n = 0 := rfl

theorem oddSteps_succ_odd (T n : ℕ) (h : n % 2 = 1) :
    oddSteps (T + 1) n = oddSteps T (terras n) + 1 := by
  simp [oddSteps, h, Nat.add_comm]

theorem oddSteps_succ_even (T n : ℕ) (h : n % 2 = 0) :
    oddSteps (T + 1) n = oddSteps T (terras n) := by
  have h' : ¬ n % 2 = 1 := by omega
  simp [oddSteps, h']

theorem oddSteps_le (T : ℕ) : ∀ n, oddSteps T n ≤ T := by
  induction T with
  | zero => intro n; simp
  | succ T ih =>
    intro n
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [oddSteps_succ_even T n h]
      exact le_trans (ih (terras n)) (by omega)
    · rw [oddSteps_succ_odd T n h]
      have := ih (terras n)
      omega

theorem two_mul_terras_odd (n : ℕ) (h : n % 2 = 1) :
    2 * terras n = 3 * n + 1 := by
  unfold terras
  rw [if_neg (by omega : ¬ n % 2 = 0)]
  omega

theorem two_mul_terras_even (n : ℕ) (h : n % 2 = 0) :
    2 * terras n = n := by
  unfold terras
  rw [if_pos h]
  omega

theorem terras_growth_bound (T : ℕ) : ∀ n : ℕ,
    2 ^ T * (terras_iter T n + 1) ≤
      3 ^ oddSteps T n * (n + 2 ^ (T - oddSteps T n)) := by
  induction T with
  | zero => intro n; simp [terras_iter]
  | succ T ih =>
    intro n
    have hj : oddSteps T (terras n) ≤ T := oddSteps_le T (terras n)
    have hit : terras_iter (T + 1) n = terras_iter T (terras n) := rfl
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · 
      have hodd : oddSteps (T + 1) n = oddSteps T (terras n) :=
        oddSteps_succ_even T n hpar
      have hexp : T + 1 - oddSteps T (terras n) =
          (T - oddSteps T (terras n)) + 1 := by omega
      rw [hit, hodd, hexp]
      calc 2 ^ (T + 1) * (terras_iter T (terras n) + 1)
          = 2 * (2 ^ T * (terras_iter T (terras n) + 1)) := by ring
        _ ≤ 2 * (3 ^ oddSteps T (terras n) *
              (terras n + 2 ^ (T - oddSteps T (terras n)))) :=
            Nat.mul_le_mul (le_refl 2) (ih (terras n))
        _ = 3 ^ oddSteps T (terras n) *
              (2 * terras n + 2 ^ ((T - oddSteps T (terras n)) + 1)) := by ring
        _ = 3 ^ oddSteps T (terras n) *
              (n + 2 ^ ((T - oddSteps T (terras n)) + 1)) := by
            rw [two_mul_terras_even n hpar]
    · 
      have hodd : oddSteps (T + 1) n = oddSteps T (terras n) + 1 :=
        oddSteps_succ_odd T n hpar
      have hexp : T + 1 - (oddSteps T (terras n) + 1) =
          T - oddSteps T (terras n) := by omega
      have hp : 0 < 2 ^ (T - oddSteps T (terras n)) := Nat.two_pow_pos _
      rw [hit, hodd, hexp]
      calc 2 ^ (T + 1) * (terras_iter T (terras n) + 1)
          = 2 * (2 ^ T * (terras_iter T (terras n) + 1)) := by ring
        _ ≤ 2 * (3 ^ oddSteps T (terras n) *
              (terras n + 2 ^ (T - oddSteps T (terras n)))) :=
            Nat.mul_le_mul (le_refl 2) (ih (terras n))
        _ = 3 ^ oddSteps T (terras n) *
              (2 * terras n + 2 * 2 ^ (T - oddSteps T (terras n))) := by ring
        _ = 3 ^ oddSteps T (terras n) *
              (3 * n + 1 + 2 * 2 ^ (T - oddSteps T (terras n))) := by
            rw [two_mul_terras_odd n hpar]
        _ ≤ 3 ^ oddSteps T (terras n) *
              (3 * (n + 2 ^ (T - oddSteps T (terras n)))) :=
            Nat.mul_le_mul (le_refl _) (by omega)
        _ = 3 ^ (oddSteps T (terras n) + 1) *
              (n + 2 ^ (T - oddSteps T (terras n))) := by ring

theorem oddSteps_eq_of_all_odd (T : ℕ) : ∀ n,
    (∀ j, j < T → terras_iter j n % 2 = 1) → oddSteps T n = T := by
  induction T with
  | zero => intro n _; rfl
  | succ T ih =>
    intro n hall
    have h0 : n % 2 = 1 := hall 0 (by omega)
    have hshift : ∀ j, j < T → terras_iter j (terras n) % 2 = 1 :=
      fun j hj => hall (j + 1) (by omega)
    rw [oddSteps_succ_odd T n h0, ih (terras n) hshift]

theorem oddSteps_mersenne (L : ℕ) : oddSteps L (2 ^ L - 1) = L :=
  oddSteps_eq_of_all_odd L (2 ^ L - 1) (fun j hj => mersenne_iter_odd L j hj)

theorem terras_growth_bound_sharp (L : ℕ) :
    2 ^ L * (terras_iter L (2 ^ L - 1) + 1) =
      3 ^ oddSteps L (2 ^ L - 1) *
        ((2 ^ L - 1) + 2 ^ (L - oddSteps L (2 ^ L - 1))) := by
  rw [oddSteps_mersenne, terras_mersenne L L (le_refl L), Nat.sub_self]
  have h3 : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by norm_num)
  have h2 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
  simp only [pow_zero, mul_one]
  rw [Nat.sub_add_cancel h3, Nat.sub_add_cancel h2]
  ring

theorem no_descent_dichotomy (T n : ℕ) (h : n ≤ terras_iter T n) :
    2 ^ T < 2 * 3 ^ oddSteps T n ∨ n < 2 ^ (T - oddSteps T n) := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := hc
  
  have hb : 2 ^ T * (n + 1) ≤
      3 ^ oddSteps T n * (n + 2 ^ (T - oddSteps T n)) :=
    le_trans (Nat.mul_le_mul (le_refl (2 ^ T)) (by omega : n + 1 ≤ terras_iter T n + 1))
      (terras_growth_bound T n)
  
  have hcap : n + 2 ^ (T - oddSteps T n) ≤ 2 * n := by
    have := Nat.add_le_add_left h2 n
    calc n + 2 ^ (T - oddSteps T n) ≤ n + n := this
      _ = 2 * n := by ring
  have hA : 3 ^ oddSteps T n * (n + 2 ^ (T - oddSteps T n)) ≤
      2 * 3 ^ oddSteps T n * n :=
    calc 3 ^ oddSteps T n * (n + 2 ^ (T - oddSteps T n))
        ≤ 3 ^ oddSteps T n * (2 * n) := Nat.mul_le_mul (le_refl _) hcap
      _ = 2 * 3 ^ oddSteps T n * n := by ring
  
  have hB : 2 * 3 ^ oddSteps T n * n ≤ 2 ^ T * n :=
    Nat.mul_le_mul h1 (le_refl n)
  have hchain : 2 ^ T * (n + 1) ≤ 2 ^ T * n := le_trans hb (le_trans hA hB)
  have h6 : 2 ^ T * n + 2 ^ T ≤ 2 ^ T * n + 0 := by
    calc 2 ^ T * n + 2 ^ T = 2 ^ T * (n + 1) := by ring
      _ ≤ 2 ^ T * n := hchain
      _ = 2 ^ T * n + 0 := by rw [Nat.add_zero]
  have h7 : 2 ^ T ≤ 0 := Nat.le_of_add_le_add_left h6
  exact absurd h7 (Nat.two_pow_pos T).not_ge

theorem early_no_descent_forces_density (T n : ℕ)
    (h : n ≤ terras_iter T n) (hearly : 2 ^ (T - oddSteps T n) ≤ n) :
    2 ^ T < 2 * 3 ^ oddSteps T n := by
  rcases no_descent_dichotomy T n h with h' | h'
  · exact h'
  · exact absurd hearly h'.not_ge

theorem terras_pos (n : ℕ) (hn : 0 < n) : 0 < terras n := by
  unfold terras
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [if_pos h]; omega
  · rw [if_neg (by omega : ¬ n % 2 = 0)]; omega

theorem terras_iter_pos (t : ℕ) : ∀ n, 0 < n → 0 < terras_iter t n := by
  induction t with
  | zero => intro n hn; exact hn
  | succ t ih => intro n hn; exact ih (terras n) (terras_pos n hn)

theorem exists_collatz_iter_eq_terras_iter (t : ℕ) : ∀ n, 0 < n →
    ∃ s, collatz_iter s n = terras_iter t n := by
  induction t with
  | zero => exact fun n _ => ⟨0, rfl⟩
  | succ t ih =>
    intro n hn
    obtain ⟨s, hs⟩ := ih (terras n) (terras_pos n hn)
    rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · refine ⟨1 + s, ?_⟩
      rw [collatz_iter_add' 1 s n]
      have h1 : collatz_iter 1 n = terras n := by
        show collatz n = terras n
        rw [collatz_even n hpar]
        unfold terras
        rw [if_pos hpar]
      rw [h1, hs]
      rfl
    · refine ⟨2 + s, ?_⟩
      rw [collatz_iter_add' 2 s n, collatz_two_eq_terras n hpar, hs]
      rfl

theorem descent_implies_collatz
    (hdesc : ∀ n, 2 ≤ n → ∃ t, terras_iter t n < n) :
    CollatzConjecture := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with h1 | h2
    · exact ⟨0, h1.symm⟩
    · obtain ⟨t, ht⟩ := hdesc n (by omega)
      have hpos : 0 < terras_iter t n := terras_iter_pos t n (by omega)
      obtain ⟨s, hs⟩ := exists_collatz_iter_eq_terras_iter t n (by omega)
      obtain ⟨T₂, hT₂⟩ := ih (terras_iter t n) ht (by omega)
      exact ⟨s + T₂, by rw [collatz_iter_add' s T₂ n, hs, hT₂]⟩

theorem collatz_one_implies_terras_one : ∀ s, ∀ n, 0 < n →
    collatz_iter s n = 1 → ∃ t, terras_iter t n = 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro n hn h1
    match s, h1 with
    | 0, h1 => exact ⟨0, h1⟩
    | s' + 1, h1 =>
      rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
      · 
        have hc : collatz n = terras n := by
          rw [collatz_even n hpar]
          unfold terras
          rw [if_pos hpar]
        have h2 : collatz_iter s' (terras n) = 1 := by
          have e : collatz_iter (s' + 1) n = collatz_iter s' (collatz n) := rfl
          rw [e, hc] at h1
          exact h1
        obtain ⟨t, ht⟩ := ih s' (by omega) (terras n) (terras_pos n hn) h2
        exact ⟨t + 1, ht⟩
      · 
        match s', h1 with
        | 0, h1 =>
          exfalso
          have hcn : collatz n = 1 := h1
          rw [collatz_odd n hpar] at hcn
          omega
        | s'' + 1, h1 =>
          have e2 : collatz (collatz n) = terras n :=
            collatz_two_eq_terras n hpar
          have h2 : collatz_iter s'' (terras n) = 1 := by
            have e : collatz_iter (s'' + 1 + 1) n =
                collatz_iter s'' (collatz (collatz n)) := rfl
            rw [e, e2] at h1
            exact h1
          obtain ⟨t, ht⟩ := ih s'' (by omega) (terras n) (terras_pos n hn) h2
          exact ⟨t + 1, ht⟩

theorem collatz_implies_descent (hc : CollatzConjecture) :
    ∀ n, 2 ≤ n → ∃ t, terras_iter t n < n := by
  intro n hn
  obtain ⟨s, hs⟩ := hc n (by omega)
  obtain ⟨t, ht⟩ := collatz_one_implies_terras_one s n (by omega) hs
  exact ⟨t, by omega⟩

theorem collatz_iff_descent :
    CollatzConjecture ↔ (∀ n, 2 ≤ n → ∃ t, terras_iter t n < n) :=
  ⟨collatz_implies_descent, descent_implies_collatz⟩

end Collatz
end

section
-- Collatz.Parity
namespace Collatz

theorem modEq_of_two_mul {a b m : ℕ} (h : 2 * a ≡ 2 * b [MOD 2 * m]) :
    a ≡ b [MOD m] := by
  have h1 : 2 * a % (2 * m) = 2 * b % (2 * m) := h
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1

theorem parity_of_modEq (k : ℕ) : ∀ n m, n ≡ m [MOD 2 ^ k] → ∀ t, t < k →
    terras_iter t n % 2 = terras_iter t m % 2 := by
  induction k with
  | zero => intro n m _ t ht; omega
  | succ k ih =>
    intro n m h t ht
    have hpar : n % 2 = m % 2 := by
      have hdvd : (2 : ℕ) ∣ 2 ^ (k + 1) := ⟨2 ^ k, by ring⟩
      exact Nat.ModEq.of_dvd hdvd h
    rcases t with _ | t'
    · exact hpar
    · have hstep : terras n ≡ terras m [MOD 2 ^ k] := by
        have hsplit : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
        rcases Nat.mod_two_eq_zero_or_one n with hp | hp
        · have hmp : m % 2 = 0 := by omega
          apply modEq_of_two_mul
          rw [two_mul_terras_even n hp, two_mul_terras_even m hmp, ← hsplit]
          exact h
        · have hmp : m % 2 = 1 := by omega
          apply modEq_of_two_mul
          rw [two_mul_terras_odd n hp, two_mul_terras_odd m hmp, ← hsplit]
          exact (h.mul_left 3).add_right 1
      exact ih (terras n) (terras m) hstep t' (by omega)

theorem modEq_of_parity (k : ℕ) : ∀ n m,
    (∀ t, t < k → terras_iter t n % 2 = terras_iter t m % 2) →
    n ≡ m [MOD 2 ^ k] := by
  induction k with
  | zero =>
    intro n m _
    have h1 : (2 : ℕ) ^ 0 = 1 := pow_zero 2
    rw [h1]
    exact Nat.modEq_one
  | succ k ih =>
    intro n m hv
    have hpar : n % 2 = m % 2 := hv 0 (by omega)
    have hrec : terras n ≡ terras m [MOD 2 ^ k] :=
      ih (terras n) (terras m) (fun t ht => hv (t + 1) (by omega))
    have hdouble : 2 * terras n ≡ 2 * terras m [MOD 2 ^ (k + 1)] := by
      have h2 := Nat.ModEq.mul_left' (c := 2) hrec
      have hsplit : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
      rwa [hsplit] at h2
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · have hmp : m % 2 = 0 := by omega
      rwa [two_mul_terras_even n hp, two_mul_terras_even m hmp] at hdouble
    · have hmp : m % 2 = 1 := by omega
      rw [two_mul_terras_odd n hp, two_mul_terras_odd m hmp] at hdouble
      have h3 : 3 * n ≡ 3 * m [MOD 2 ^ (k + 1)] :=
        Nat.ModEq.add_right_cancel' 1 hdouble
      have hco : Nat.Coprime (2 ^ (k + 1)) 3 :=
        Nat.Coprime.pow_left (k + 1) (by norm_num)
      exact Nat.ModEq.cancel_left_of_coprime hco h3

theorem oddSteps_eq_sum (T : ℕ) : ∀ n,
    oddSteps T n = ∑ t ∈ Finset.range T, terras_iter t n % 2 := by
  induction T with
  | zero => intro n; simp
  | succ T ih =>
    intro n
    rw [Finset.sum_range_succ']
    have hshift : (∑ t ∈ Finset.range T, terras_iter (t + 1) n % 2)
        = ∑ t ∈ Finset.range T, terras_iter t (terras n) % 2 :=
      Finset.sum_congr rfl (fun t _ => rfl)
    rw [hshift, ← ih (terras n)]
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · rw [oddSteps_succ_even T n hp]
      have h0 : terras_iter 0 n % 2 = 0 := hp
      rw [h0]
      exact (Nat.add_zero _).symm
    · rw [oddSteps_succ_odd T n hp]
      have h0 : terras_iter 0 n % 2 = 1 := hp
      rw [h0]

theorem oddSteps_modEq (k : ℕ) {n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    oddSteps k n = oddSteps k m := by
  rw [oddSteps_eq_sum, oddSteps_eq_sum]
  exact Finset.sum_congr rfl
    (fun t ht => parity_of_modEq k n m h t (Finset.mem_range.mp ht))

def parities (k n : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun t => terras_iter t n % 2 = 1

theorem oddSteps_eq_card (k n : ℕ) : oddSteps k n = (parities k n).card := by
  unfold parities
  rw [oddSteps_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one (terras_iter t n) with h | h <;> simp [h]

theorem parities_inj (k : ℕ) {r s : ℕ} (hr : r < 2 ^ k) (hs : s < 2 ^ k)
    (h : parities k r = parities k s) : r = s := by
  have hpv : ∀ t, t < k → terras_iter t r % 2 = terras_iter t s % 2 := by
    intro t ht
    have hmem : (t ∈ parities k r) ↔ (t ∈ parities k s) := by rw [h]
    simp only [parities, Finset.mem_filter, Finset.mem_range] at hmem
    rcases Nat.mod_two_eq_zero_or_one (terras_iter t r) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (terras_iter t s) with h2 | h2 <;>
      omega
  have hmod : r % 2 ^ k = s % 2 ^ k := modEq_of_parity k r s hpv
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hmod

theorem parity_pattern_realized (k : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.range k) :
    ∃ r < 2 ^ k, parities k r = S := by
  have hsurj := Finset.surj_on_of_inj_on_of_card_le
    (s := Finset.range (2 ^ k)) (t := (Finset.range k).powerset)
    (f := fun r _ => parities k r)
    (hf := fun r _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    (hinj := fun r s hr hs h =>
      parities_inj k (Finset.mem_range.mp hr) (Finset.mem_range.mp hs) h)
    (hst := by rw [Finset.card_powerset, Finset.card_range, Finset.card_range])
  obtain ⟨r, hr, hpr⟩ := hsurj S (Finset.mem_powerset.mpr hS)
  exact ⟨r, Finset.mem_range.mp hr, hpr.symm⟩

theorem card_oddSteps (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun r => oddSteps k r = j)).card
      = Nat.choose k j := by
  have hcard : ((Finset.range k).powersetCard j).card = Nat.choose k j := by
    rw [Finset.card_powersetCard, Finset.card_range]
  rw [← hcard]
  apply Finset.card_bij (fun r _ => parities k r)
  · 
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    rw [← oddSteps_eq_card]
    exact hr.2
  · 
    intro r hr s hs h
    simp only [Finset.mem_filter, Finset.mem_range] at hr hs
    exact parities_inj k hr.1 hs.1 h
  · 
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨r, hr, hpr⟩ := parity_pattern_realized k S hS.1
    refine ⟨r, ?_, hpr⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hr, ?_⟩
    rw [oddSteps_eq_card, hpr]
    exact hS.2

end Collatz
end

section
-- Collatz.Terras
namespace Collatz

theorem tail_exponent (k j : ℕ) (h : 2 ^ k < 2 * 3 ^ j) :
    17 * (k - 1) / 27 ≤ j := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · have hk1 : k = (k - 1) + 1 := by omega
    have e : (2 : ℕ) ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [hk1]
      rw [pow_succ]
      ring
    have h1 : 2 ^ (k - 1) ≤ 3 ^ j := by omega
    have h17 : (2 : ℕ) ^ ((k - 1) * 17) ≤ 2 ^ (27 * j) := by
      calc (2 : ℕ) ^ ((k - 1) * 17) = (2 ^ (k - 1)) ^ 17 := pow_mul 2 (k - 1) 17
        _ ≤ (3 ^ j) ^ 17 := Nat.pow_le_pow_left h1 17
        _ = (3 ^ 17) ^ j := by rw [← pow_mul, Nat.mul_comm j 17, pow_mul]
        _ ≤ (2 ^ 27) ^ j := Nat.pow_le_pow_left (by norm_num) j
        _ = 2 ^ (27 * j) := (pow_mul 2 27 j).symm
    have h2 : (k - 1) * 17 ≤ 27 * j :=
      (Nat.pow_le_pow_iff_right (by norm_num)).mp h17
    have h3 : 17 * (k - 1) ≤ 27 * j := by omega
    calc 17 * (k - 1) / 27 ≤ 27 * j / 27 := Nat.div_le_div_right h3
      _ = j := by omega

theorem choose_tail_bound (k m : ℕ) :
    2 ^ m * ∑ j ∈ (Finset.range (k + 1)).filter (fun j => m ≤ j), k.choose j
      ≤ 3 ^ k := by
  have hbinom : (3 : ℕ) ^ k = ∑ j ∈ Finset.range (k + 1), 2 ^ j * k.choose j := by
    have h := add_pow (2 : ℕ) 1 k
    simp only [one_pow, mul_one, Nat.cast_id] at h
    norm_num at h
    exact h
  calc 2 ^ m * ∑ j ∈ (Finset.range (k + 1)).filter (fun j => m ≤ j), k.choose j
      = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => m ≤ j),
          2 ^ m * k.choose j := by rw [Finset.mul_sum]
    _ ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j => m ≤ j),
          2 ^ j * k.choose j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        simp only [Finset.mem_filter] at hj
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hj.2)
    _ ≤ ∑ j ∈ Finset.range (k + 1), 2 ^ j * k.choose j :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 3 ^ k := hbinom.symm

theorem card_window_supercritical (k : ℕ) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => 2 ^ k < 2 * 3 ^ oddSteps k n)).card
    = ((Finset.range (2 ^ k)).filter
      (fun r => 2 ^ k < 2 * 3 ^ oddSteps k r)).card := by
  have h2k : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  apply Finset.card_bij (fun n _ => n - 2 ^ k)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨ha, hb⟩, hc⟩ := hn
    have hmod : oddSteps k (n - 2 ^ k) = oddSteps k n := by
      apply oddSteps_modEq
      show (n - 2 ^ k) % 2 ^ k = n % 2 ^ k
      have e : n - 2 ^ k + 2 ^ k = n := Nat.sub_add_cancel ha
      calc (n - 2 ^ k) % 2 ^ k
          = (n - 2 ^ k + 2 ^ k) % 2 ^ k := (Nat.add_mod_right _ _).symm
        _ = n % 2 ^ k := by rw [e]
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [hmod]; exact hc
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨r + 2 ^ k, ?_, by omega⟩
    have hmod : oddSteps k (r + 2 ^ k) = oddSteps k r := by
      apply oddSteps_modEq
      show (r + 2 ^ k) % 2 ^ k = r % 2 ^ k
      exact Nat.add_mod_right r (2 ^ k)
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by rw [hmod]; exact hr.2⟩

theorem card_supercritical_residues (k : ℕ) :
    ((Finset.range (2 ^ k)).filter
      (fun r => 2 ^ k < 2 * 3 ^ oddSteps k r)).card
    = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ^ k < 2 * 3 ^ j),
        k.choose j := by
  have H : Set.MapsTo (fun r => oddSteps k r)
      ((Finset.range (2 ^ k)).filter
        (fun r => 2 ^ k < 2 * 3 ^ oddSteps k r) : Finset ℕ)
      ((Finset.range (k + 1)).filter
        (fun j => 2 ^ k < 2 * 3 ^ j) : Finset ℕ) := by
    intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    have := oddSteps_le k r
    exact ⟨by omega, hr.2⟩
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  rw [Finset.filter_filter]
  have hset : (Finset.range (2 ^ k)).filter
      (fun r => 2 ^ k < 2 * 3 ^ oddSteps k r ∧ oddSteps k r = j)
      = (Finset.range (2 ^ k)).filter (fun r => oddSteps k r = j) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hj.2, h⟩
  rw [hset, card_oddSteps]

theorem no_descent_window_bound (k : ℕ) :
    2 ^ (17 * (k - 1) / 27) *
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t, t ≤ k → n ≤ terras_iter t n)).card
      ≤ 3 ^ k := by

  have hsub : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t, t ≤ k → n ≤ terras_iter t n) ⊆
      (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => 2 ^ k < 2 * 3 ^ oddSteps k n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine ⟨⟨h1, h2⟩, ?_⟩
    apply early_no_descent_forces_density k n (h3 k le_rfl)
    have hp : 2 ^ (k - oddSteps k n) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k _)
    omega
  have h1 : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t, t ≤ k → n ≤ terras_iter t n)).card ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ^ k < 2 * 3 ^ j),
        k.choose j := by
    calc ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t, t ≤ k → n ≤ terras_iter t n)).card
        ≤ ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => 2 ^ k < 2 * 3 ^ oddSteps k n)).card :=
          Finset.card_le_card hsub
      _ = ((Finset.range (2 ^ k)).filter
          (fun r => 2 ^ k < 2 * 3 ^ oddSteps k r)).card :=
          card_window_supercritical k
      _ = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ^ k < 2 * 3 ^ j),
            k.choose j := card_supercritical_residues k
  have h2 : (∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ^ k < 2 * 3 ^ j),
        k.choose j) ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 17 * (k - 1) / 27 ≤ j),
        k.choose j := by
    refine Finset.sum_le_sum_of_subset ?_
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, tail_exponent k j hj.2⟩
  calc 2 ^ (17 * (k - 1) / 27) *
        ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun n => ∀ t, t ≤ k → n ≤ terras_iter t n)).card
      ≤ 2 ^ (17 * (k - 1) / 27) *
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j => 2 ^ k < 2 * 3 ^ j),
          k.choose j := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ (17 * (k - 1) / 27) *
        ∑ j ∈ (Finset.range (k + 1)).filter
          (fun j => 17 * (k - 1) / 27 ≤ j), k.choose j :=
        Nat.mul_le_mul_left _ h2
    _ ≤ 3 ^ k := choose_tail_bound k (17 * (k - 1) / 27)

open scoped Classical in

theorem divergent_window_bound (k : ℕ) :
    2 ^ (17 * (k - 1) / 27) *
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
        (fun n => ∀ t, n ≤ terras_iter t n)).card
      ≤ 3 ^ k := by
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    (no_descent_window_bound k)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, fun t _ => hn.2 t⟩

end Collatz
end

open scoped Classical
namespace SharpBounds

/-- Airtight Mathlib-bound spec: Korec (1994) almost-all Collatz descent exponent `θ`.
    The natural density of integers `n ≥ 2` whose Collatz orbit drops below `n^θ` is `1`
    (Korec proved every `θ > log(3)/log(4) ≈ 0.79248`; Tao 2019 proved every `f(n) → ∞`). -/
def B22CollatzKorecExponent07925Bound (θ : ℝ) : Prop :=
  let T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    1 - ε ≤ (((Finset.Icc 2 N).filter
      (fun n => by classical exact ∃ k : ℕ, ((T^[k] n : ℕ) : ℝ) < (n : ℝ) ^ θ)).card : ℝ) / (N : ℝ)

end SharpBounds

namespace SharpBounds
open Filter
open scoped Topology
private theorem density_of_windows (P : ℕ → Prop) [DecidablePred P]
    (est : ∀ e : ℝ, 0 < e → ∃ K : ℕ, ∀ k, K ≤ k →
       ((((Finset.Ico (2^k) (2^(k+1))).filter (fun n => ¬P n)).card : ℕ):ℝ) ≤ e * 2^k) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      1 - ε ≤ (((Finset.Icc 2 N).filter P).card : ℝ)/N := by
  intro ε he
  let B (x : ℕ) := ((Finset.range x).filter (fun n => ¬P n)).card
  let W (k : ℕ) := ((Finset.Ico (2^k) (2^(k+1))).filter (fun n => ¬P n)).card
  obtain ⟨K,win⟩ := est (ε/4) (by linarith)
  have pref (k : ℕ) (hk : K ≤ k) : (B (2^k) : ℝ) ≤ 2^K + ε/4*2^k := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h : B (2^K) ≤ 2^K := (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
      exact (show (B (2^K):ℝ) ≤ 2^K by exact_mod_cast h).trans (le_add_of_nonneg_right (by positivity))
    | succ k hk ih =>
      have hun : Finset.range (2^(k+1)) = Finset.range (2^k) ∪ Finset.Ico (2^k) (2^(k+1)) := by
        ext x
        simp only [Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
        rw [pow_succ]
        omega
      have hs : B (2^(k+1)) ≤ B (2^k)+W k := by
        dsimp only [B,W]; rw [hun,Finset.filter_union]; exact Finset.card_union_le .. 
      have hh : (B (2^(k+1)):ℝ) ≤ B (2^k)+(W k:ℝ) := by exact_mod_cast hs
      rw [pow_succ (2:ℝ)]
      linarith only [hh,ih,(show (W k : ℝ) ≤ ε/4 * 2^k from win k hk)]
  obtain ⟨M,hM⟩ := exists_nat_ge ((2^K+1 : ℝ)/(ε/4))
  refine ⟨max 2 (max (2^K) M), ?_⟩
  intro N hN
  have h2 := (le_max_left _ _).trans hN
  have hK := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hm := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let k := Nat.log 2 N
  have hk : K ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hK
  have hl : 2^k ≤ N := Nat.pow_log_le_self _ (by omega)
  have hu : N < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hb : (((Finset.Icc 2 N).filter (fun n => ¬ P n)).card : ℝ) ≤ B (2^(k+1)) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (show Finset.Icc 2 N ⊆ Finset.range (2^(k+1)) from fun i hi => Finset.mem_range.mpr ((Finset.mem_Icc.mp hi).2.trans_lt hu)))
  have comb := Finset.card_filter_add_card_filter_not (s := Finset.Icc 2 N) P
  rw [Nat.card_Icc] at comb
  have hsum : ((Finset.Icc 2 N).filter P).card + ((Finset.Icc 2 N).filter (fun n => ¬P n)).card + 1 = N := by omega
  have hh : ((((Finset.Icc 2 N).filter P).card : ℝ) + (((Finset.Icc 2 N).filter (fun n => ¬P n)).card:ℝ)) + 1 = N := by exact_mod_cast hsum
  have hlarge := (div_le_iff₀ (by linarith : 0 < ε/4)).mp (hM.trans (show (M:ℝ) ≤ (N:ℝ) by exact_mod_cast hm))
  have hpow : (2:ℝ)^(k+1) ≤ 2*(N:ℝ) := by rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by norm_num)
  have hw := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ ε/4)
  apply (le_div_iff₀ (by exact_mod_cast (by omega : 0<N))).mpr
  nlinarith only [hh,hb,pref (k+1) (by omega),hlarge,hw,mul_nonneg he.le (Nat.cast_nonneg N)]
end SharpBounds
namespace SharpBounds
open Collatz
private theorem window_where (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => P (oddSteps k n))).card
    = ((Finset.range (2 ^ k)).filter
      (fun r => P (oddSteps k r))).card := by
  have h2k : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  apply Finset.card_bij (fun n _ => n - 2 ^ k)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨ha, hb⟩, hc⟩ := hn
    have hmod : oddSteps k (n - 2 ^ k) = oddSteps k n := by
      apply oddSteps_modEq
      show (n - 2 ^ k) % 2 ^ k = n % 2 ^ k
      have e : n - 2 ^ k + 2 ^ k = n := Nat.sub_add_cancel ha
      calc (n - 2 ^ k) % 2 ^ k
          = (n - 2 ^ k + 2 ^ k) % 2 ^ k := (Nat.add_mod_right _ _).symm
        _ = n % 2 ^ k := by rw [e]
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [hmod]; exact hc
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨r + 2 ^ k, ?_, by omega⟩
    have hmod : oddSteps k (r + 2 ^ k) = oddSteps k r := by
      apply oddSteps_modEq
      show (r + 2 ^ k) % 2 ^ k = r % 2 ^ k
      exact Nat.add_mod_right r (2 ^ k)
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by rw [hmod]; exact hr.2⟩

/-- Supercritical residues mod 2^k number exactly the binomial tail
    ∑_{j : 2^k < 2·3^j} C(k, j). -/
private theorem residues_where (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ k)).filter
      (fun r => P (oddSteps k r))).card
    = ∑ j ∈ (Finset.range (k + 1)).filter (fun j => P j),
        k.choose j := by
  have H : Set.MapsTo (fun r => oddSteps k r)
      ((Finset.range (2 ^ k)).filter
        (fun r => P (oddSteps k r)) : Finset ℕ)
      ((Finset.range (k + 1)).filter
        (fun j => P j) : Finset ℕ) := by
    intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr ⊢
    have := oddSteps_le k r
    exact ⟨by omega, hr.2⟩
  rw [Finset.card_eq_sum_card_fiberwise H]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hj
  rw [Finset.filter_filter]
  have hset : (Finset.range (2 ^ k)).filter
      (fun r => P (oddSteps k r) ∧ oddSteps k r = j)
      = (Finset.range (2 ^ k)).filter (fun r => oddSteps k r = j) := by
    apply Finset.filter_congr
    intro r _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hj.2, h⟩
  rw [hset, card_oddSteps]


end SharpBounds
namespace SharpBounds
open Collatz
private theorem accelerated_orbit (k n : ℕ) : ∃ j, Nat.iterate collatz j n = terras_iter k n := by
  induction k generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih (terras n)
    by_cases hn : n % 2 = 0
    · exact ⟨j+1,by simpa only [Nat.iterate,Function.comp_apply,terras_iter,terras,collatz,hn,if_true] using hj⟩
    · have h2 : Nat.iterate collatz 2 n = terras n := by
        change collatz (collatz n) = _
        rw [collatz_odd n (by omega),collatz_even _ (by omega)]
        simp [terras,hn]
      exact ⟨j+2,by simpa only [Function.iterate_add_apply,h2,terras_iter] using hj⟩
end SharpBounds
namespace SharpBounds
open Filter Collatz
open scoped Topology
private noncomputable def beta : ℝ := 50000000001/100000000000
private noncomputable def tilt : ℝ := 1000000000001/1000000000000
private noncomputable def theta : ℝ := 792481251/1000000000
private theorem tilting : ((1+tilt)/2) / tilt^beta < 1 := by
  have hq : 0 < tilt := by norm_num [tilt]
  have hβ : 0 ≤ beta := by norm_num [beta]
  have hl := Real.log_le_sub_one_of_pos (show 0 < (1+tilt)/2 by positivity)
  have hr := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq) hβ
  apply (div_lt_one (Real.rpow_pos_of_pos hq _)).mpr
  apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hq _)).mp
  rw [Real.log_rpow hq]
  exact hl.trans_lt ((show (1+tilt)/2-1 < beta*(1-tilt⁻¹) by norm_num [tilt,beta]).trans_le hr)
private theorem contraction : (3:ℝ)^beta / (2:ℝ)^theta < 1 := by
  apply (div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)).mpr
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)).mp
  rw [Real.log_rpow (by norm_num : (0:ℝ)<3), Real.log_rpow (by norm_num : (0:ℝ)<2)]
  dsimp [beta,theta]
  linarith only [Real.log_three_lt_d9,Real.log_two_gt_d9]

private theorem tilted_count (k : ℕ) :
  ((((Finset.Ico (2^k) (2^(k+1))).filter (fun n => beta*k < oddSteps k n)).card : ℕ):ℝ) ≤
    (((1+tilt)/2) / tilt^beta)^k * 2^k := by
  classical
  let P (j : ℕ) := beta*k < (j:ℝ)
  let S := (Finset.range (k+1)).filter P
  have h0 : 0 < tilt := by norm_num [tilt]
  have hq : 1 ≤ tilt := by norm_num [tilt]
  have hbin : (∑ j ∈ Finset.range (k+1), tilt^j * (k.choose j : ℝ)) = (1+tilt)^k := by
    simpa [add_comm] using (add_pow tilt (1:ℝ) k).symm
  have hw : (tilt^beta)^k*(∑ j ∈ S, (k.choose j:ℝ)) ≤ (1+tilt)^k := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun j => tilt^j * (k.choose j:ℝ)) ?_).trans ?_
    · intro j hj
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← Real.rpow_mul_natCast h0.le, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hq
      simpa [mul_comm] using (show beta*k < (j:ℝ) from (Finset.mem_filter.mp hj).2).le
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P _) (by intros; positivity)).trans hbin.le
  rw [window_where k P, residues_where k P, Nat.cast_sum]
  change (∑ j ∈ S, (k.choose j:ℝ)) ≤ _
  calc
    _ ≤ (1+tilt)^k / (tilt^beta)^k := by
      apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos h0 _) k)).mpr
      rwa [mul_comm]
    _ = _ := by rw [div_pow,div_pow]; field_simp

private theorem iterate_le (k n : ℕ) (hn : n < 2^(k+1)) : terras_iter k n ≤ 3*3^(oddSteps k n) := by
  have hv := terras_growth_bound k n
  have hsub : 2^(k-oddSteps k n) ≤ 2^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have he : n + 2^(k-oddSteps k n) ≤ 3*2^k := by rw [pow_succ] at hn; omega
  have hh := hv.trans (Nat.mul_le_mul_left _ he)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^k by positivity)
  nlinarith only [hh, Nat.zero_le (2^k)]

theorem target_bound : B22CollatzKorecExponent07925Bound (792481251/1000000000) := by
  classical
  apply density_of_windows
  intro ε hε
  have hq : 0 < tilt := by norm_num [tilt]
  have hconv := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1+tilt)/2 / tilt^beta by positivity) tilting
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hconv.eventually_lt_const hε)
  have hgconv := (tendsto_const_nhds (x := (3:ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) contraction)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hgconv.eventually_lt_const (show (3:ℝ)*0 < 1 by norm_num))
  refine ⟨max J K,?_⟩
  intro k hk
  apply le_trans _ ((tilted_count k).trans (mul_le_mul_of_nonneg_right (hJ k ((le_max_left _ _).trans hk)).le (by positivity)))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  by_contra! hb
  have hr : (3:ℝ)^(oddSteps k n) ≤ ((3:ℝ)^beta)^k := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3), ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa [mul_comm] using hb
  have hsmall := hK k ((le_max_right _ _).trans hk)
  rw [div_pow] at hsmall
  have hscaled : 3*((3:ℝ)^beta)^k < ((2:ℝ)^theta)^k := by
    have hpos := pow_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) theta) k
    rw [← mul_div_assoc, div_lt_one hpos] at hsmall
    exact hsmall
  obtain ⟨j,hj⟩ := accelerated_orbit k n
  apply hn
  refine ⟨j,?_⟩
  change ((Nat.iterate collatz j n : ℕ):ℝ) < (n:ℝ)^theta
  rw [hj]
  calc
    _ ≤ 3*(3:ℝ)^oddSteps k n := by exact_mod_cast iterate_le k n (Finset.mem_Ico.mp hi).2
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤3)
    _ < _ := hscaled
    _ = ((2:ℝ)^k)^theta := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2), ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]; rw [mul_comm]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Finset.mem_Ico.mp hi).1) (by norm_num [theta])
end SharpBounds
#print axioms SharpBounds.target_bound
