import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Multi-Prime Legendre Floor min_{10≤n≤50} #{n² < p < (n + 1)² : p Prime} ≥ C (Exact Minimum 4 at n = 11) (`min_{10 <= n <= 50} |{n^2 < p < (n + 1)^2 : p prime}| >= C  (2 -> sharp 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 10 50, C ≤ ((((Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
namespace Upper

private def witnesses : ℕ → Finset ℕ
  | 2 => {5}
  | 3 => {11}
  | 4 => {17}
  | 5 => {29}
  | 6 => {37}
  | 7 => {53}
  | 8 => {67}
  | 9 => {83}
  | 10 => {101}
  | 11 => {127}
  | 12 => {149}
  | 13 => {173}
  | 14 => {197}
  | 15 => {227}
  | 16 => {257}
  | 17 => {293}
  | 18 => {331}
  | 19 => {367}
  | 20 => {401}
  | 21 => {443}
  | 22 => {487}
  | 23 => {541}
  | 24 => {577}
  | 25 => {631}
  | 26 => {677}
  | 27 => {733}
  | 28 => {787}
  | 29 => {853}
  | 30 => {907}
  | 31 => {967}
  | 32 => {1031}
  | 33 => {1091}
  | 34 => {1163}
  | 35 => {1229}
  | 36 => {1297}
  | 37 => {1373}
  | 38 => {1447}
  | 39 => {1523}
  | 40 => {1601}
  | 41 => {1693}
  | 42 => {1777}
  | 43 => {1861}
  | 44 => {1949}
  | 45 => {2027}
  | 46 => {2129}
  | 47 => {2213}
  | 48 => {2309}
  | 49 => {2411}
  | 50 => {2503}
  | _ => ∅
set_option maxRecDepth 4000 in
theorem upper_half_count : ∀ n ∈ Finset.Icc 2 50, 1 ≤ ((Finset.Icc (n ^ 2 + 1) (n * (n + 1) - 1)).filter Nat.Prime).card := by
  have cert : ∀ n ∈ Finset.Icc 2 50, (witnesses n).card = 1 ∧ ∀ p ∈ witnesses n,
      n^2+1 ≤ p ∧ p ≤ n*(n+1)-1 ∧ Nat.Prime p := by
    intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    interval_cases n <;> norm_num [witnesses]
  intro n hn
  apply le_trans (le_of_eq (cert n hn).1.symm)
  exact Finset.card_le_card (fun p hp => by
    obtain ⟨hl,hu,pp⟩ := (cert n hn).2 p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu⟩,pp⟩)


end Upper
private def companions : ℕ → Finset ℕ
  | 10 => {101, 103, 107, 109}
  | 11 => {127, 131, 137, 139}
  | 12 => {157, 163, 167}
  | 13 => {173, 179, 181, 191}
  | 14 => {197, 199, 211, 223}
  | 15 => {227, 229, 233, 239}
  | 16 => {277, 281, 283}
  | 17 => {307, 311, 313}
  | 18 => {347, 349, 353}
  | 19 => {383, 389, 397}
  | 20 => {421, 431, 433}
  | 21 => {463, 467, 479}
  | 22 => {509, 521, 523}
  | 23 => {557, 563, 569}
  | 24 => {601, 607, 613}
  | 25 => {653, 659, 661}
  | 26 => {709, 719, 727}
  | 27 => {757, 761, 769}
  | 28 => {821, 823, 827}
  | 29 => {877, 881, 883}
  | 30 => {937, 941, 947}
  | 31 => {997, 1009, 1013}
  | 32 => {1061, 1063, 1069}
  | 33 => {1123, 1129, 1151}
  | 34 => {1193, 1201, 1213}
  | 35 => {1277, 1279, 1283}
  | 36 => {1297, 1301, 1303, 1307}
  | 37 => {1409, 1423, 1427}
  | 38 => {1483, 1487, 1489}
  | 39 => {1567, 1571, 1579}
  | 40 => {1657, 1663, 1667}
  | 41 => {1723, 1733, 1741}
  | 42 => {1811, 1823, 1831}
  | 43 => {1901, 1907, 1913}
  | 44 => {1987, 1993, 1997}
  | 45 => {2081, 2083, 2087}
  | 46 => {2179, 2203, 2207}
  | 47 => {2267, 2269, 2273}
  | 48 => {2357, 2371, 2377}
  | 49 => {2459, 2467, 2473}
  | 50 => {2551, 2557, 2579}
  | _ => ∅

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
private theorem companion_certificate (n : ℕ) (h : n ∈ Finset.Icc 10 50) :
    ((companions n).card = 3 ∧ ∀ p ∈ companions n, n*(n+1) ≤ p ∧ p ≤ (n+1)^2-1 ∧ Nat.Prime p) ∨
    ((companions n).card = 4 ∧ ∀ p ∈ companions n, n^2+1 ≤ p ∧ p ≤ (n+1)^2-1 ∧ Nat.Prime p) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
  interval_cases n
  · apply Or.inr
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inr
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inr
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inr
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inr
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inr
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]
  · apply Or.inl
    constructor
    · decide
    · norm_num [companions, Finset.forall_mem_insert]

theorem target_bound : target_pred 4 := by
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  let F := (Finset.Icc (n^2+1) ((n+1)^2-1)).filter Nat.Prime
  suffices hc : 4 ≤ F.card by exact_mod_cast hc
  have hmid : n^2+1 ≤ n*(n+1) := by nlinarith
  have hend : n*(n+1) ≤ (n+1)^2-1 := by
    have : n*(n+1)+1 ≤ (n+1)^2 := by nlinarith
    omega
  rcases companion_certificate n hn with ⟨sz,h⟩ | ⟨sz,h⟩
  · have upper := Upper.upper_half_count n (Finset.mem_Icc.mpr ⟨by omega,hi⟩)
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < _ from upper)
    obtain ⟨hq,hprime⟩ := Finset.mem_filter.mp hq
    obtain ⟨ql,qu⟩ := Finset.mem_Icc.mp hq
    have qlt : q < n*(n+1) := by omega
    have fresh : q ∉ companions n := fun hq => (not_le.mpr qlt) (h q hq).1
    have sub : insert q (companions n) ⊆ F := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ql,qlt.le.trans hend⟩,hprime⟩
      · obtain ⟨a,b,c⟩ := h p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmid.trans a,b⟩,c⟩
    simpa only [Finset.card_insert_of_notMem fresh,sz] using Finset.card_le_card sub
  · have sub : companions n ⊆ F := by
      intro p hp
      obtain ⟨a,b,c⟩ := h p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨a,b⟩,c⟩
    simpa only [sz] using Finset.card_le_card sub
end SharpBounds
#print axioms SharpBounds.target_bound
