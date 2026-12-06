import BrunTitchmarsh.SelbergMajorant
import BrunTitchmarsh.WheelDivisors

/-! Divisibility counts on a single wheel board, and the concrete Λ² bound. -/
namespace BrunTitchmarsh
open Finset

def coprimesLE (Q N : ℕ) : Finset ℕ :=
  ((range N).filter (fun i => (i + 1).Coprime Q)).image (fun i => i + 1)

theorem mem_coprimesLE {Q N n : ℕ} :
    n ∈ coprimesLE Q N ↔ 0 < n ∧ n ≤ N ∧ n.Coprime Q := by
  simp only [coprimesLE, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hc⟩, rfl⟩
    exact ⟨by omega, by omega, hc⟩
  · rintro ⟨hn, hN, hc⟩
    refine ⟨n - 1, ⟨by omega, ?_⟩, by omega⟩
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hc

theorem coprimesLE_card (Q N : ℕ) : ((coprimesLE Q N).card : ℤ) = prefixCount Q N := by
  rw [coprimesLE, card_image_of_injective _ (by intro a b h; dsimp only at h; omega)]
  simp only [prefixCount, unitIndicator, sum_boole]

noncomputable def wheelInterval (Q : ℕ) (α β : ℝ) : Finset ℕ :=
  coprimesLE Q ⌊β⌋₊ \ coprimesLE Q ⌊α⌋₊

theorem mem_wheelInterval {Q n : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    n ∈ wheelInterval Q α β ↔ α < (n : ℝ) ∧ (n : ℝ) ≤ β ∧ n.Coprime Q := by
  simp only [wheelInterval, mem_sdiff, mem_coprimesLE]
  constructor
  · rintro ⟨⟨hn, hN, hc⟩, hnot⟩
    have hl : ⌊α⌋₊ < n := by
      by_contra h
      exact hnot ⟨hn, by omega, hc⟩
    exact ⟨(Nat.floor_lt hα).mp hl, (Nat.le_floor_iff hβ).mp hN, hc⟩
  · rintro ⟨hl, hu, hc⟩
    have hn : 0 < n := by exact_mod_cast lt_of_le_of_lt hα hl
    refine ⟨⟨hn, Nat.le_floor hu, hc⟩, ?_⟩
    rintro ⟨_, hN, _⟩
    have hlt := (Nat.floor_lt hα).mpr hl
    omega

theorem wheelInterval_card {Q : ℕ} {α β : ℝ} (hab : α ≤ β) :
    ((wheelInterval Q α β).card : ℝ) = realCount Q β - realCount Q α := by
  have hs : coprimesLE Q ⌊α⌋₊ ⊆ coprimesLE Q ⌊β⌋₊ := by
    intro n hn
    obtain ⟨hn0, hle, hc⟩ := mem_coprimesLE.mp hn
    exact mem_coprimesLE.mpr ⟨hn0, hle.trans (Nat.floor_mono hab), hc⟩
  have hcard : ((wheelInterval Q α β).card : ℤ) = prefixCount Q ⌊β⌋₊ - prefixCount Q ⌊α⌋₊ := by
    rw [wheelInterval, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs), coprimesLE_card, coprimesLE_card]
  unfold realCount
  exact_mod_cast hcard

theorem wheel_multiple_filter_eq_image {Q L : ℕ} (hL : 0 < L) (hcop : L.Coprime Q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (wheelInterval Q α β).filter (fun n => L ∣ n) =
      (wheelInterval Q (α / L) (β / L)).image (fun n => L * n) := by
  have hLr : (0 : ℝ) < L := by positivity
  have hα' : 0 ≤ α / (L : ℝ) := div_nonneg hα hLr.le
  have hβ' : 0 ≤ β / (L : ℝ) := div_nonneg hβ hLr.le
  ext n
  rw [mem_filter, mem_wheelInterval hα hβ, mem_image]
  constructor
  · rintro ⟨⟨hl, hu, hc⟩, ⟨m, rfl⟩⟩
    refine ⟨m, ?_, rfl⟩
    rw [mem_wheelInterval hα' hβ']
    refine ⟨(div_lt_iff₀ hLr).mpr ?_, (le_div_iff₀ hLr).mpr ?_, ?_⟩
    · push_cast at hl
      nlinarith
    · push_cast at hu
      nlinarith
    · exact (Nat.coprime_mul_iff_left.mp hc).2
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hl, hu, hc⟩ := (mem_wheelInterval hα' hβ').mp hm
    refine ⟨⟨?_, ?_, Nat.coprime_mul_iff_left.mpr ⟨hcop, hc⟩⟩, dvd_mul_right L m⟩
    · have h := (div_lt_iff₀ hLr).mp hl
      push_cast
      nlinarith
    · have h := (le_div_iff₀ hLr).mp hu
      push_cast
      nlinarith

theorem wheel_multipleCount_eq {Q L : ℕ} (hL : 0 < L) (hcop : L.Coprime Q)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α ≤ β) :
    (multipleCount (wheelInterval Q α β) L : ℝ) =
      realCount Q (β / L) - realCount Q (α / L) := by
  rw [multipleCount, wheel_multiple_filter_eq_image hL hcop hα hβ,
    card_image_of_injective _ (fun _ _ h => Nat.mul_left_cancel hL h)]
  exact wheelInterval_card (div_le_div_of_nonneg_right hab (Nat.cast_nonneg L))

theorem wheel_multiple_discrepancy {Q L : ℕ} (hQ : 0 < Q) (hdiv : Q ∣ 210)
    (hL : 0 < L) (hcop : L.Coprime Q) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α ≤ β) :
    |(multipleCount (wheelInterval Q α β) L : ℝ) -
      density Q * (β - α) / L| < (106 : ℝ) / 35 := by
  rw [wheel_multipleCount_eq hL hcop hα hβ hab]
  have h := interval_discrepancy_divisor_210 hQ hdiv
    (div_nonneg hα (Nat.cast_nonneg L)) (div_nonneg hβ (Nat.cast_nonneg L))
  unfold intervalError at h
  convert h using 1
  congr 1
  ring

/-- Transfer any certified wheel discrepancy into the quadratic sieve bound. -/
theorem wheeled_selberg_bound_of_error {Q : ℕ} {ρ : ℝ}
    (herror : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |intervalError Q a b| ≤ ρ)
    {D : Finset ℕ} (h1 : 1 ∈ D) (hpos : ∀ d ∈ D, 0 < d)
    (hcop : ∀ d ∈ D, d.Coprime Q) {w : ℕ → ℝ} (hw : w 1 = 1)
    {α β : ℝ} (hα : 0 ≤ α) (hab : α ≤ β) :
    ((siftedSet (wheelInterval Q α β) D).card : ℝ) ≤
      density Q * (β - α) * selbergEnergy D w + ρ * (weightL1 D w) ^ 2 := by
  apply finite_selberg_bound h1 hw
  intro d hd e he
  have hlcop : (Nat.lcm d e).Coprime Q :=
    (Nat.coprime_mul_iff_left.mpr ⟨hcop d hd, hcop e he⟩).of_dvd_left (Nat.lcm_dvd_mul d e)
  have hlpos := Nat.lcm_pos (hpos d hd) (hpos e he)
  rw [wheel_multipleCount_eq hlpos hlcop hα (hα.trans hab) hab]
  have h := herror (α / Nat.lcm d e) (β / Nat.lcm d e)
    (div_nonneg hα (Nat.cast_nonneg _)) (div_nonneg (hα.trans hab) (Nat.cast_nonneg _))
  unfold intervalError at h
  convert h using 1
  congr 1
  ring

/-- Single-board wheel bound for arbitrary normalized weights, before optimization. -/
theorem wheeled_selberg_bound {Q : ℕ} (hQ : 0 < Q) (hdiv : Q ∣ 210)
    {D : Finset ℕ} (h1 : 1 ∈ D) (hpos : ∀ d ∈ D, 0 < d)
    (hcop : ∀ d ∈ D, d.Coprime Q) {w : ℕ → ℝ} (hw : w 1 = 1)
    {α β : ℝ} (hα : 0 ≤ α) (hab : α ≤ β) :
    ((siftedSet (wheelInterval Q α β) D).card : ℝ) ≤
      density Q * (β - α) * selbergEnergy D w + (106 : ℝ) / 35 * (weightL1 D w) ^ 2 := by
  apply finite_selberg_bound h1 hw
  intro d hd e he
  have hlcop : (Nat.lcm d e).Coprime Q :=
    (Nat.coprime_mul_iff_left.mpr ⟨hcop d hd, hcop e he⟩).of_dvd_left (Nat.lcm_dvd_mul d e)
  exact (wheel_multiple_discrepancy hQ hdiv (Nat.lcm_pos (hpos d hd) (hpos e he))
    hlcop hα (hα.trans hab) hab).le

end BrunTitchmarsh
