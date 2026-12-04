import Pass95.FiniteThreshold

/-! Recover the wheel condition from the two factors in each Pass 93 ladder row. -/
namespace Subcubic.Pass95
open Upgraded225

private theorem ladder_witness {p q : ℕ} {x : ℝ} (hx : 2026533621420 ≤ x)
    (hs : p ≤ 4000000000000000000) (hc : Nat.Coprime p 30030) (hq : q.Prime)
    (hm : InPowerInterval (9/4) x ((p : ℝ) * q)) (hp : OddSquarefreeAlmostPrime 2 (p*q)) :
    RoughWitness (9/4) x := by
  have hmem : InPowerInterval (9/4) x (↑(p*q) : ℝ) := by simpa only [Nat.cast_mul] using hm
  have hlarge : 13 < q := by
    by_contra! hsmall
    have hbound := Nat.mul_le_mul hs hsmall
    have hreal : (↑(p*q) : ℝ) ≤ 4000000000000000000 * 13 := by exact_mod_cast hbound
    have hpow := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx] : 1 ≤ x)
      (by norm_num : (2 : ℝ) ≤ 9/4)
    rw [Real.rpow_two] at hpow
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2026533621420) hx 2
    linarith only [hsq, hpow, hmem.1, hreal]
  exact ⟨p*q, hmem, hp, hc.mul (coprime_wheel_of_prime hq hlarge)⟩

theorem ladder_base_rough (hgap : Oppermann.GapBound 1724 (68*10^18))
    {x : ℝ} (hx : 2026533621420 ≤ x) (hhi : x ≤ 85939142283436634) :
    RoughWitness (9/4) x := by
  by_cases h1 : x ≤ (234086098362038 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_1 hgap hx h1
    exact ladder_witness (p := 3152000220641) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h2 : x ≤ (3277169828431820 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_2 hgap (by linarith only [h1]) h2
    exact ladder_witness (p := 1194988483649189) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h3 : x ≤ (13969612945628685 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_3 hgap (by linarith only [h2]) h3
    exact ladder_witness (p := 31200095784006553) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h4 : x ≤ (31600873073553063 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_4 hgap (by linarith only [h3]) h4
    exact ladder_witness (p := 195800601106041119) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h5 : x ≤ (49603565135613833 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_5 hgap (by linarith only [h4]) h5
    exact ladder_witness (p := 540001657800113401) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h6 : x ≤ (64164086641960974 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_6 hgap (by linarith only [h5]) h6
    exact ladder_witness (p := 963602958252202357) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h7 : x ≤ (73995225534353522 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_7 hgap (by linarith only [h6]) h7
    exact ladder_witness (p := 1328004076960278881) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h8 : x ≤ (80205005112644289 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_8 hgap (by linarith only [h7]) h8
    exact ladder_witness (p := 1592004887440334321) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h9 : x ≤ (83773097482625274 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_9 hgap (by linarith only [h8]) h9
    exact ladder_witness (p := 1755805390306368719) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_base_row_10 hgap (by linarith only [h9]) hhi
  exact ladder_witness (p := 1859605708972390517) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp

theorem ladder_extension_rough (hgap : Oppermann.GapBound 1724 (10^20))
    {x : ℝ} (hx : 85939142283436634 ≤ x) (hhi : x ≤ 127451549925576716) :
    RoughWitness (9/4) x := by
  by_cases h1 : x ≤ (103385356540056257 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_extension_row_1 hgap hx h1
    exact ladder_witness (p := 1916605883962402487) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h2 : x ≤ (114638492573312485 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_extension_row_2 hgap (by linarith only [h1]) h2
    exact ladder_witness (p := 2418207423874507823) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h3 : x ≤ (121262596265603743 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_extension_row_3 hgap (by linarith only [h2]) h3
    exact ladder_witness (p := 2744008424080576241) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  by_cases h4 : x ≤ (125106552519095002 : ℝ)
  · obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_extension_row_4 hgap (by linarith only [h3]) h4
    exact ladder_witness (p := 2943609036852618157) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp
  obtain ⟨q, hq, _, hm, hp, _⟩ := ladder_extension_row_5 hgap (by linarith only [h4]) hhi
  exact ladder_witness (p := 3069209422444644533) (by linarith only [hx]) (by decide) (by decide) hq
      (by simpa only [Nat.cast_ofNat] using hm) hp

theorem finite_base_rough_iff (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (68*10^18)) {x : ℝ}
    (hx : 1 ≤ x) (hhi : x ≤ 85939142283436634) :
    RoughWitness (9/4) x ↔ cutoff < x := by
  constructor
  · rintro ⟨a, hm, _, hc⟩
    exact cutoff_necessary hx hm hc
  · intro ht
    by_cases h : x ≤ 2026533621420
    · exact finite_prime_rough hleg hx ht h
    · exact ladder_base_rough hgap (le_of_not_ge h) hhi

theorem finite_extended_rough_iff (hleg : FiniteLegendreInput 70000000000000)
    (hgap : Oppermann.GapBound 1724 (10^20)) {x : ℝ}
    (hx : 1 ≤ x) (hhi : x ≤ 127451549925576716) :
    RoughWitness (9/4) x ↔ cutoff < x := by
  by_cases h : x ≤ 85939142283436634
  · exact finite_base_rough_iff hleg (gap_68e18_of_gap_1e20 hgap) hx h
  constructor
  · rintro ⟨a, hm, _, hc⟩
    exact cutoff_necessary hx hm hc
  · intro _
    exact ladder_extension_rough hgap (le_of_not_ge h) hhi

end Subcubic.Pass95
