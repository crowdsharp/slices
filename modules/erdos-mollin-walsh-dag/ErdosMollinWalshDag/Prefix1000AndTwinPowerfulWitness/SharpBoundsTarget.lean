import ErdosMollinWalshDag.Specs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace ErdosMollinWalshDag.Prefix1000AndTwinPowerfulWitness

private theorem reject {a p : ℕ} (h : Specs.IsPowerfulNat a)
    (hp : p.Prime) (hd : p ∣ a) (hn : ¬p^2 ∣ a) : False := hn (h.2 p hp hd)

private theorem modFour (n : ℕ) (h₀ : Specs.IsPowerfulNat n)
    (h₁ : Specs.IsPowerfulNat (n+1)) (h₂ : Specs.IsPowerfulNat (n+2)) :
    n % 4 = 3 := by
  have divFour (a : ℕ) (h : Specs.IsPowerfulNat a) (he : 2 ∣ a) : 4 ∣ a :=
    h.2 2 Nat.prime_two he
  have hp : ¬ 2 ∣ n := by
    intro he
    have h₀' := divFour n h₀ he
    have h₂' := divFour (n+2) h₂ (by omega)
    omega
  have hm := divFour (n+1) h₁ (by omega)
  omega

private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p101 : Nat.Prime 101 := by norm_num
private theorem p107 : Nat.Prime 107 := by norm_num
private theorem p431 : Nat.Prime 431 := by norm_num
private theorem p677 : Nat.Prime 677 := by norm_num

private theorem range0 (a : ℕ) (hl : 0 ≤ a) (hu : a ≤ 15)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p7 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p7 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)

private theorem range16 (a : ℕ) (hl : 16 ≤ a) (hu : a ≤ 31)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p71 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p11 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p107 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)

private theorem range32 (a : ℕ) (hl : 32 ≤ a) (hu : a ≤ 47)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p17 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p19 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p7 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)

private theorem range48 (a : ℕ) (hl : 48 ≤ a) (hu : a ≤ 63)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p11 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p7 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p7 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)

private theorem range64 (a : ℕ) (hl : 64 ≤ a) (hu : a ≤ 79)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p7 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)

private theorem range80 (a : ℕ) (hl : 80 ≤ a) (hu : a ≤ 95)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h2 p13 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p37 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p11 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p23 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)

private theorem range96 (a : ℕ) (hl : 96 ≤ a) (hu : a ≤ 111)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h0 p43 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p17 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p431 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)

private theorem range112 (a : ℕ) (hl : 112 ≤ a) (hu : a ≤ 127)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p7 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p7 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p7 (by decide) (by decide)

private theorem range128 (a : ℕ) (hl : 128 ≤ a) (hu : a ≤ 143)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p7 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p61 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p7 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p23 (by decide) (by decide)

private theorem range144 (a : ℕ) (hl : 144 ≤ a) (hu : a ≤ 159)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p13 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)

private theorem range160 (a : ℕ) (hl : 160 ≤ a) (hu : a ≤ 175)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p11 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p677 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p7 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)

private theorem range176 (a : ℕ) (hl : 176 ≤ a) (hu : a ≤ 191)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p23 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p7 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p7 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)

private theorem range192 (a : ℕ) (hl : 192 ≤ a) (hu : a ≤ 207)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p7 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p17 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p23 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)

private theorem range208 (a : ℕ) (hl : 208 ≤ a) (hu : a ≤ 223)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h0 p13 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p11 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)

private theorem range224 (a : ℕ) (hl : 224 ≤ a) (hu : a ≤ 239)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h2 p17 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p101 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h1 p29 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h0 p5 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)

private theorem range240 (a : ℕ) (hl : 240 ≤ a) (hu : a ≤ 249)
    (h0 : Specs.IsPowerfulNat (4*a+3)) (h1 : Specs.IsPowerfulNat (4*a+3+1))
    (h2 : Specs.IsPowerfulNat (4*a+3+2)) : False := by
  interval_cases a
  · exact reject h2 p5 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h2 p7 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h1 p5 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h0 p3 (by decide) (by decide)
  · exact reject h2 p3 (by decide) (by decide)
  · exact reject h1 p3 (by decide) (by decide)
  · exact reject h2 p7 (by decide) (by decide)

theorem prefix_1000_emw_ok : ErdosMollinWalshDag.Specs.Prefix1000AndTwinPowerfulWitnessSpec := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨by decide, ?_⟩
    intro p hp hd
    change p ∣ 2^3 at hd
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
    subst p
    decide
  · refine ⟨by decide, ?_⟩
    intro p hp hd
    change p ∣ 3^2 at hd
    have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow hd)
    subst p
    decide
  · intro n _ hu ⟨h0, h1, h2⟩
    have hr := modFour n h0 h1 h2
    let a := n / 4
    have ha : a ≤ 249 := by dsimp [a]; omega
    have he : n = 4*a+3 := by dsimp [a]; omega
    rw [he] at h0 h1 h2
    by_cases hp0_15 : a ≤ 127
    · by_cases hp0_7 : a ≤ 63
      · by_cases hp0_3 : a ≤ 31
        · by_cases hp0_1 : a ≤ 15
          · exact range0 a (by omega) (by omega) h0 h1 h2
          · exact range16 a (by omega) (by omega) h0 h1 h2
        · by_cases hp2_3 : a ≤ 47
          · exact range32 a (by omega) (by omega) h0 h1 h2
          · exact range48 a (by omega) (by omega) h0 h1 h2
      · by_cases hp4_7 : a ≤ 95
        · by_cases hp4_5 : a ≤ 79
          · exact range64 a (by omega) (by omega) h0 h1 h2
          · exact range80 a (by omega) (by omega) h0 h1 h2
        · by_cases hp6_7 : a ≤ 111
          · exact range96 a (by omega) (by omega) h0 h1 h2
          · exact range112 a (by omega) (by omega) h0 h1 h2
    · by_cases hp8_15 : a ≤ 191
      · by_cases hp8_11 : a ≤ 159
        · by_cases hp8_9 : a ≤ 143
          · exact range128 a (by omega) (by omega) h0 h1 h2
          · exact range144 a (by omega) (by omega) h0 h1 h2
        · by_cases hp10_11 : a ≤ 175
          · exact range160 a (by omega) (by omega) h0 h1 h2
          · exact range176 a (by omega) (by omega) h0 h1 h2
      · by_cases hp12_15 : a ≤ 223
        · by_cases hp12_13 : a ≤ 207
          · exact range192 a (by omega) (by omega) h0 h1 h2
          · exact range208 a (by omega) (by omega) h0 h1 h2
        · by_cases hp14_15 : a ≤ 239
          · exact range224 a (by omega) (by omega) h0 h1 h2
          · exact range240 a (by omega) (by omega) h0 h1 h2

end ErdosMollinWalshDag.Prefix1000AndTwinPowerfulWitness
