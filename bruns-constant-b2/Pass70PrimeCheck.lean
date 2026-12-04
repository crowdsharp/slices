import Pass70CertificateData
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic

namespace TwinBrunSieve.Certificate70

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem table00 : ∀ d : Fin 25, ((d:ℕ)+0).Prime → (d:ℕ)+0 ∈ smallPrimes := by decide
private theorem table01 : ∀ d : Fin 25, ((d:ℕ)+25).Prime → (d:ℕ)+25 ∈ smallPrimes := by decide
private theorem table02 : ∀ d : Fin 25, ((d:ℕ)+50).Prime → (d:ℕ)+50 ∈ smallPrimes := by decide
private theorem table03 : ∀ d : Fin 25, ((d:ℕ)+75).Prime → (d:ℕ)+75 ∈ smallPrimes := by decide
private theorem table04 : ∀ d : Fin 25, ((d:ℕ)+100).Prime → (d:ℕ)+100 ∈ smallPrimes := by decide
private theorem table05 : ∀ d : Fin 25, ((d:ℕ)+125).Prime → (d:ℕ)+125 ∈ smallPrimes := by decide
private theorem table06 : ∀ d : Fin 25, ((d:ℕ)+150).Prime → (d:ℕ)+150 ∈ smallPrimes := by decide
private theorem table07 : ∀ d : Fin 25, ((d:ℕ)+175).Prime → (d:ℕ)+175 ∈ smallPrimes := by decide
private theorem table08 : ∀ d : Fin 25, ((d:ℕ)+200).Prime → (d:ℕ)+200 ∈ smallPrimes := by decide
private theorem table09 : ∀ d : Fin 25, ((d:ℕ)+225).Prime → (d:ℕ)+225 ∈ smallPrimes := by decide
private theorem table10 : ∀ d : Fin 25, ((d:ℕ)+250).Prime → (d:ℕ)+250 ∈ smallPrimes := by decide
private theorem table11 : ∀ d : Fin 25, ((d:ℕ)+275).Prime → (d:ℕ)+275 ∈ smallPrimes := by decide
private theorem table12 : ∀ d : Fin 25, ((d:ℕ)+300).Prime → (d:ℕ)+300 ∈ smallPrimes := by decide
private theorem table13 : ∀ d : Fin 25, ((d:ℕ)+325).Prime → (d:ℕ)+325 ∈ smallPrimes := by decide
private theorem table14 : ∀ d : Fin 25, ((d:ℕ)+350).Prime → (d:ℕ)+350 ∈ smallPrimes := by decide
private theorem table15 : ∀ d : Fin 25, ((d:ℕ)+375).Prime → (d:ℕ)+375 ∈ smallPrimes := by decide
private theorem table16 : ∀ d : Fin 25, ((d:ℕ)+400).Prime → (d:ℕ)+400 ∈ smallPrimes := by decide

private theorem smallPrimeTableCheck (n : ℕ) (hn : n < 425) (hp : n.Prime) : n ∈ smallPrimes := by
  by_cases h00 : n < 25
  · let d : Fin 25 := ⟨n-0, by omega⟩
    have he : (d:ℕ)+0 = n := by dsimp [d] <;> omega
    exact he ▸ table00 d (he.symm ▸ hp)
  by_cases h01 : n < 50
  · let d : Fin 25 := ⟨n-25, by omega⟩
    have he : (d:ℕ)+25 = n := by dsimp [d] <;> omega
    exact he ▸ table01 d (he.symm ▸ hp)
  by_cases h02 : n < 75
  · let d : Fin 25 := ⟨n-50, by omega⟩
    have he : (d:ℕ)+50 = n := by dsimp [d] <;> omega
    exact he ▸ table02 d (he.symm ▸ hp)
  by_cases h03 : n < 100
  · let d : Fin 25 := ⟨n-75, by omega⟩
    have he : (d:ℕ)+75 = n := by dsimp [d] <;> omega
    exact he ▸ table03 d (he.symm ▸ hp)
  by_cases h04 : n < 125
  · let d : Fin 25 := ⟨n-100, by omega⟩
    have he : (d:ℕ)+100 = n := by dsimp [d] <;> omega
    exact he ▸ table04 d (he.symm ▸ hp)
  by_cases h05 : n < 150
  · let d : Fin 25 := ⟨n-125, by omega⟩
    have he : (d:ℕ)+125 = n := by dsimp [d] <;> omega
    exact he ▸ table05 d (he.symm ▸ hp)
  by_cases h06 : n < 175
  · let d : Fin 25 := ⟨n-150, by omega⟩
    have he : (d:ℕ)+150 = n := by dsimp [d] <;> omega
    exact he ▸ table06 d (he.symm ▸ hp)
  by_cases h07 : n < 200
  · let d : Fin 25 := ⟨n-175, by omega⟩
    have he : (d:ℕ)+175 = n := by dsimp [d] <;> omega
    exact he ▸ table07 d (he.symm ▸ hp)
  by_cases h08 : n < 225
  · let d : Fin 25 := ⟨n-200, by omega⟩
    have he : (d:ℕ)+200 = n := by dsimp [d] <;> omega
    exact he ▸ table08 d (he.symm ▸ hp)
  by_cases h09 : n < 250
  · let d : Fin 25 := ⟨n-225, by omega⟩
    have he : (d:ℕ)+225 = n := by dsimp [d] <;> omega
    exact he ▸ table09 d (he.symm ▸ hp)
  by_cases h10 : n < 275
  · let d : Fin 25 := ⟨n-250, by omega⟩
    have he : (d:ℕ)+250 = n := by dsimp [d] <;> omega
    exact he ▸ table10 d (he.symm ▸ hp)
  by_cases h11 : n < 300
  · let d : Fin 25 := ⟨n-275, by omega⟩
    have he : (d:ℕ)+275 = n := by dsimp [d] <;> omega
    exact he ▸ table11 d (he.symm ▸ hp)
  by_cases h12 : n < 325
  · let d : Fin 25 := ⟨n-300, by omega⟩
    have he : (d:ℕ)+300 = n := by dsimp [d] <;> omega
    exact he ▸ table12 d (he.symm ▸ hp)
  by_cases h13 : n < 350
  · let d : Fin 25 := ⟨n-325, by omega⟩
    have he : (d:ℕ)+325 = n := by dsimp [d] <;> omega
    exact he ▸ table13 d (he.symm ▸ hp)
  by_cases h14 : n < 375
  · let d : Fin 25 := ⟨n-350, by omega⟩
    have he : (d:ℕ)+350 = n := by dsimp [d] <;> omega
    exact he ▸ table14 d (he.symm ▸ hp)
  by_cases h15 : n < 400
  · let d : Fin 25 := ⟨n-375, by omega⟩
    have he : (d:ℕ)+375 = n := by dsimp [d] <;> omega
    exact he ▸ table15 d (he.symm ▸ hp)
  let d : Fin 25 := ⟨n-400, by omega⟩
  have he : (d:ℕ)+400 = n := by dsimp [d] <;> omega
  exact he ▸ table16 d (he.symm ▸ hp)

theorem certifiedPrime_sound {p : ℕ} (h : certifiedPrime p = true) : p.Prime := by
  simp only [certifiedPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  by_contra hn
  have hpos : 0 < p := by omega
  have hsq := Nat.minFac_sq_le_self hpos hn
  have hmin := Nat.minFac_prime (show p ≠ 1 by omega)
  have hu : p.minFac < 425 := by nlinarith [h.1.2]
  have hm := h.2 p.minFac (smallPrimeTableCheck _ hu hmin)
  obtain he | hm := hm
  · rw [he] at hsq
    nlinarith [h.1.1]
  · exact hm (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

end TwinBrunSieve.Certificate70
