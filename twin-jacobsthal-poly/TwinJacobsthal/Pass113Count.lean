import TwinJacobsthal.Pass113Scale
import TwinJacobsthal.Pass112Residues

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass113
open Goldbach.ArithmeticSupports Pass110
noncomputable section

def survivorCount (z : ℝ) (B : ℕ → Finset ℕ) (L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter fun t =>
    ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ B p).card

theorem survivorCount_antitone {z : ℝ} {A B : ℕ → Finset ℕ} (L : ℕ)
    (hAB : ∀ p ∈ roughPrimes ⌈z⌉₊, B p ⊆ A p) :
    survivorCount z A L ≤ survivorCount z B L := by
  apply Finset.card_le_card
  intro t ht
  have h := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h.1,fun p hp hb => h.2 p hp (hAB p hp hb)⟩

/-- Every residue system with at most two forbidden residues has the same
upper-level lower count, even when its residues coincide or are absent. -/
theorem survivor_lower_global {z : ℝ} (hz : 19 ≤ z) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(999921/1000000)-2*z^23*(Real.log z)^2 ≤
      (survivorCount z B L:ℝ) := by
  obtain ⟨A,hA⟩ := Pass112.extend_residues B hc hcard
  have hlo := survivor_lower_top hz A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2) L
  change _ ≤ (survivorCount z A L:ℝ) at hlo
  have hmono : (survivorCount z A L:ℝ) ≤ (survivorCount z B L:ℝ) := by
    exact_mod_cast survivorCount_antitone L (fun p hp => (hA p hp).1)
  linarith only [hlo,hmono,top_remainder_power hz]

/-- A near-full main-term lower bound with no unevaluated remainder hypothesis. -/
theorem survivor_lower_high {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 47/2 ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(12499/12500) ≤ (survivorCount z B L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  obtain ⟨A,hA⟩ := Pass112.extend_residues B hc hcard
  have hlo := survivor_lower_top hz19 A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2) L
  change _ ≤ (survivorCount z A L:ℝ) at hlo
  have hmono : (survivorCount z A L:ℝ) ≤ (survivorCount z B L:ℝ) := by
    exact_mod_cast survivorCount_antitone L (fun p hp => (hA p hp).1)
  have hr := high_remainder_relative hz hs L hL
  linarith only [hlo,hmono,hr]

theorem survivor_lower_high_absolute {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 51/2 ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(999921/1000000)-(1/z^2)*z^s/(Real.log z)^2 ≤
      (survivorCount z B L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  obtain ⟨A,hA⟩ := Pass112.extend_residues B hc hcard
  have hlo := survivor_lower_top hz19 A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2) L
  change _ ≤ (survivorCount z A L:ℝ) at hlo
  have hmono : (survivorCount z A L:ℝ) ≤ (survivorCount z B L:ℝ) := by
    exact_mod_cast survivorCount_antitone L (fun p hp => (hA p hp).1)
  linarith only [hlo,hmono,high_remainder_absolute hz hs]

theorem exists_survivor_high {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 47/2 ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    ∃ t < L, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ B p := by
  have hz0 : 0 < z := (Real.exp_pos _).trans_le hz
  have hLp : (0:ℝ) < L := (Real.rpow_pos_of_pos hz0 s).trans_le hL
  have hmain : 0 < (L:ℝ)*sieveV z*(12499/12500) :=
    mul_pos (mul_pos hLp (sieveV_pos z)) (by norm_num)
  have hR := hmain.trans_le (survivor_lower_high hz hs B hc hcard L hL)
  have hN : 0 < survivorCount z B L := by exact_mod_cast hR
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hN
  have h := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_range.mp h.1,h.2⟩

end
end TwinJacobsthal.Pass113
