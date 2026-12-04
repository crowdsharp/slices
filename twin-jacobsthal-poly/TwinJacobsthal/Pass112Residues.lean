import TwinJacobsthal.Pass112Family

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
open Goldbach.ArithmeticSupports
noncomputable section

theorem extend_residues {z : ℝ} (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) :
    ∃ A : ℕ → Finset ℕ, ∀ p ∈ roughPrimes ⌈z⌉₊,
      B p ⊆ A p ∧ A p ⊆ Finset.range p ∧ (A p).card = 2 := by
  classical
  have H (p : ℕ) : ∃ A : Finset ℕ, p ∈ roughPrimes ⌈z⌉₊ →
      B p ⊆ A ∧ A ⊆ Finset.range p ∧ A.card = 2 := by
    by_cases hp : p ∈ roughPrimes ⌈z⌉₊
    · obtain ⟨A,ha⟩ := Finset.exists_subsuperset_card_eq
        (show B p ⊆ Finset.range p from fun a h => Finset.mem_range.mpr (hc p hp a h))
        (hcard p hp) (show 2 ≤ (Finset.range p).card by
          have := (mem_roughPrimes.mp hp).2.1
          simpa only [Finset.card_range] using (show 2 ≤ p by omega))
      exact ⟨A,fun _ => ha⟩
    · exact ⟨∅,fun hp' => False.elim (hp hp')⟩
  choose A hA using H
  exact ⟨A,hA⟩

theorem exists_survivor_le_two {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 812/25 < cubicDenominator k) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) :
    ∃ t < explicitLength z k, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ B p := by
  obtain ⟨A,hA⟩ := extend_residues B hc hcard
  obtain ⟨t,ht,hs⟩ := exists_survivor hz hk hd A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2)
  exact ⟨t,ht,fun p hp hb => hs p hp ((hA p hp).1 hb)⟩

end
end TwinJacobsthal.Pass112
