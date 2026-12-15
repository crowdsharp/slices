import PolyaBurnsideDag.Specs

open PolyaBurnsideDag.Specs

namespace PolyaBurnsideDag.GcdGroupingSumAdapter

theorem gcd_grouping_sum_ok : GcdGroupingSumAdapterSpec := by
  intro n k hn
  classical
  have hMap : (↑(Finset.range n) : Set ℕ).MapsTo (Nat.gcd n) (↑n.divisors : Set ℕ) := by
    intro r _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n r, by omega⟩
  unfold necklaceBurnsideSum
  simp_rw [Nat.gcd_comm _ n]
  calc
    _ = ∑ d ∈ n.divisors, ∑ r ∈ (Finset.range n).filter (fun r => n.gcd r = d),
        k ^ n.gcd r := (Finset.sum_fiberwise_of_maps_to hMap _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
      exact Finset.sum_const_nat (fun r hr => by rw [(Finset.mem_filter.mp hr).2])

#print axioms gcd_grouping_sum_ok

end PolyaBurnsideDag.GcdGroupingSumAdapter
