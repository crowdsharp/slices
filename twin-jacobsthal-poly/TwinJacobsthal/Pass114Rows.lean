import TwinJacobsthal.Pass114Count

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass114
open Goldbach.ArithmeticSupports Pass112 Pass113
noncomputable section

def rowCutoff : Fin 5 → ℝ := ![43/10,9/2,5,6,8]
def rowExponent : Fin 5 → ℝ := ![961/100,1001/100,1101/100,1301/100,1701/100]
def rowCoefficient : Fin 5 → ℝ :=
  ![6371/1000000,219759/1000000,529229/1000000,781427/1000000,925364/1000000]

theorem row_certificates (i : Fin 5) :
    3 ≤ rowCutoff i ∧ 8 < cubicDenominator (rowCutoff i) ∧
    2*rowCutoff i+101/100 = rowExponent i ∧
    0 < rowCoefficient i ∧
    rowCoefficient i ≤ mainCoefficient (rowCutoff i)-1/1000000 := by
  fin_cases i <;>
    norm_num [rowCutoff,rowExponent,rowCoefficient,mainCoefficient,cubicDenominator]

/-- Five explicit lower levels, with every rational comparison kernel checked. -/
theorem survivor_lower_row (i : Fin 5) {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : rowExponent i ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*rowCoefficient i ≤ (survivorCount z B L:ℝ) := by
  obtain ⟨hk,hd,he,hpos,hcoef⟩ := row_certificates i
  exact survivor_lower_certified hz hk hd (he.trans_le hs) hcoef B hc hcard L hL

theorem survivor_lower_961 {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 961/100 ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(6371/1000000) ≤ (survivorCount z B L:ℝ) :=
  survivor_lower_row 0 hz hs B hc hcard L hL

theorem exists_survivor_row (i : Fin 5) {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : rowExponent i ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    ∃ t < L, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ B p := by
  have z0 : 0 < z := (Real.exp_pos _).trans_le hz
  have hLp : (0:ℝ) < L := (Real.rpow_pos_of_pos z0 s).trans_le hL
  have hmain := mul_pos (mul_pos hLp (sieveV_pos z)) (row_certificates i).2.2.2.1
  have hR := hmain.trans_le (survivor_lower_row i hz hs B hc hcard L hL)
  have hN : 0 < survivorCount z B L := by exact_mod_cast hR
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hN
  have h := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_range.mp h.1,h.2⟩

end
end TwinJacobsthal.Pass114
