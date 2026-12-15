import DvirKakeyaDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

namespace DvirKakeyaDag.ReductionGate
open DvirKakeyaDag.Specs
open scoped Classical

private theorem mem_box {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialBox n d ↔ (∑ i, α i) ≤ d := by
  simp only [monomialBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨fun i => Nat.lt_succ_of_le ((
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h), h⟩⟩

private theorem mem_slice {n d : ℕ} {α : Fin n → ℕ} (h : (∑ i, α i) = d) :
    α ∈ monomialSlice n d := by
  obtain ⟨hbox, _⟩ := Finset.mem_filter.mp (mem_box.mpr h.le)
  exact Finset.mem_filter.mpr ⟨hbox, h⟩

theorem reduction_gate_ok : ReductionGateSpec := by
  intro dimension interpolate topSlice q n hq hn K hK
  have hq₀ : 0 < q := (Fact.out : Nat.Prime q).pos
  have heq : q + n - 1 = (q - 1) + n := by omega
  rw [heq, ← dimension n (q - 1) hn]
  by_contra h
  obtain ⟨c, ⟨α, hα, hαc⟩, vanish⟩ := interpolate q n hn K (Nat.lt_of_not_ge h)
  let support := (monomialBox n (q - 1)).filter fun β => c β ≠ 0
  let deg (β : Fin n → ℕ) : ℕ := ∑ i, β i
  have hsupport : support.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hα, hαc⟩⟩
  obtain ⟨β, hβ, hmax⟩ := Finset.exists_mem_eq_sup' hsupport deg
  have hbound (γ : Fin n → ℕ) (hγ : γ ∈ support) : deg γ ≤ deg β :=
    hmax ▸ Finset.le_sup' deg hγ
  have hβdata := Finset.mem_filter.mp hβ
  by_cases hpos : 1 ≤ deg β
  · apply hβdata.2
    apply topSlice q n (deg β) hn hpos (mem_box.mp hβdata.1) K c hK vanish
    · intro γ hγ hd
      by_contra hz
      exact (not_le_of_gt hd) (hbound γ (Finset.mem_filter.mpr ⟨hγ, hz⟩))
    · exact mem_slice rfl
  · have hz (γ : Fin n → ℕ) (hγ : γ ∈ support) (i : Fin n) : γ i = 0 := by
      have hsingle : γ i ≤ deg γ :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
      have := hbound γ hγ
      omega
    let i : Fin n := ⟨0, by omega⟩
    obtain ⟨x, hall⟩ := hK (fun _ => 1) ⟨i, one_ne_zero⟩
    have hx : x ∈ K := by simpa using hall 0
    have hm := vanish x hx
    unfold evalPoly at hm
    rw [Finset.sum_eq_single β] at hm
    · have hprod : (∏ i : Fin n, x i ^ β i) = 1 := by simp [hz β hβ]
      exact hβdata.2 (by simpa [hprod] using hm)
    · intro γ hγ hne
      have hc : c γ = 0 := by
        by_contra hw
        have hγs : γ ∈ support := Finset.mem_filter.mpr ⟨hγ, hw⟩
        apply hne
        funext j
        rw [hz γ hγs, hz β hβ]
      simp [hc]
    · exact fun nh => (nh hβdata.1).elim

#print axioms reduction_gate_ok
end DvirKakeyaDag.ReductionGate
