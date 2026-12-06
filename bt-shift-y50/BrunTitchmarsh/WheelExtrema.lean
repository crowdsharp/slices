import BrunTitchmarsh.ExactWheelEnvelope
import BrunTitchmarsh.RealDiscrepancy

/-! Exact finite prefix extrema and the maximum integer-block discrepancy. -/
namespace BrunTitchmarsh
open Finset

def maxScaledPrefix (Q : ℕ) : ℕ :=
  (range Q).sup (fun a => (scaledError Q a).toNat)

def scaledBlockError (Q a n : ℕ) : ℤ := (Q : ℤ) * block Q a n - mass Q * n

def maxScaledBlockError (Q : ℕ) : ℕ :=
  ((range Q) ×ˢ (range Q)).sup (fun p => (scaledBlockError Q p.1 p.2).natAbs)

theorem mass_pos {Q : ℕ} (hQ : 0 < Q) : 0 < mass Q := by
  rw [mass_eq_totient]
  exact_mod_cast Nat.totient_pos.mpr hQ

theorem scaledError_le_max {Q : ℕ} (hQ : 0 < Q) (N : ℕ) :
    scaledError Q N ≤ (maxScaledPrefix Q : ℤ) := by
  apply Int.toNat_le.mp
  have h := Finset.le_sup (f := fun a => (scaledError Q a).toNat)
    (mem_range.mpr (Nat.mod_lt N hQ))
  simpa only [scaledError_mod, maxScaledPrefix] using h

theorem maxScaledPrefix_attained {Q : ℕ} (hQ : 0 < Q) :
    ∃ a < Q, scaledError Q a = (maxScaledPrefix Q : ℤ) := by
  by_cases hz : maxScaledPrefix Q = 0
  · exact ⟨0, hQ, by simp [scaledError, hz]⟩
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup (range Q) ⟨0, mem_range.mpr hQ⟩
    (fun a => (scaledError Q a).toNat)
  have he' : maxScaledPrefix Q = (scaledError Q a).toNat := he
  have hn : 0 ≤ scaledError Q a := by omega
  refine ⟨a, mem_range.mp ha, ?_⟩
  rw [he', Int.toNat_of_nonneg hn]

theorem scaledError_lower_of_palindrome {Q : ℕ} (hQ : 2 ≤ Q) (N : ℕ) :
    mass Q - (maxScaledPrefix Q : ℤ) ≤ scaledError Q N := by
  have hm : N % Q < Q := Nat.mod_lt _ (by omega)
  have h := scaledError_le_max (by omega : 0 < Q) (Q - 1 - N % Q)
  rw [scaledError_palindrome hQ hm, scaledError_mod] at h
  linarith

theorem minScaledPrefix_attained {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ a < Q, scaledError Q a = mass Q - (maxScaledPrefix Q : ℤ) := by
  obtain ⟨a, ha, he⟩ := maxScaledPrefix_attained (by omega : 0 < Q)
  refine ⟨Q - 1 - a, by omega, ?_⟩
  rw [scaledError_palindrome hQ ha, he]

theorem mass_le_maxScaledPrefix {Q : ℕ} (hQ : 2 ≤ Q) :
    mass Q ≤ (maxScaledPrefix Q : ℤ) := by
  have h := scaledError_lower_of_palindrome hQ 0
  norm_num [scaledError] at h
  linarith

theorem scaledBlockError_eq_sub (Q a n : ℕ) :
    scaledBlockError Q a n = scaledError Q (a + n) - scaledError Q a := by
  simp only [scaledBlockError, scaledError, block_eq_prefix_sub, Nat.cast_add]
  ring

theorem scaledBlockError_abs_le {Q : ℕ} (hQ : 2 ≤ Q) (a n : ℕ) :
    |scaledBlockError Q a n| ≤ 2 * (maxScaledPrefix Q : ℤ) - mass Q := by
  rw [scaledBlockError_eq_sub, abs_le]
  have ha := scaledError_le_max (by omega : 0 < Q) a
  have hb := scaledError_le_max (by omega : 0 < Q) (a+n)
  have ha' := scaledError_lower_of_palindrome hQ a
  have hb' := scaledError_lower_of_palindrome hQ (a+n)
  constructor <;> linarith

theorem residue_forward_step {Q a b : ℕ} (_hQ : 0 < Q) (ha : a < Q) (hb : b < Q) :
    ∃ n < Q, (a + n) % Q = b := by
  by_cases hab : a ≤ b
  · refine ⟨b-a, by omega, ?_⟩
    rw [Nat.add_sub_of_le hab, Nat.mod_eq_of_lt hb]
  · refine ⟨b+Q-a, by omega, ?_⟩
    rw [Nat.add_sub_of_le (by omega : a ≤ b+Q), Nat.add_mod_right,
      Nat.mod_eq_of_lt hb]

theorem scaledBlockError_max_attained {Q : ℕ} (hQ : 2 ≤ Q) :
    ∃ a < Q, ∃ n < Q,
      scaledBlockError Q a n = 2 * (maxScaledPrefix Q : ℤ) - mass Q := by
  obtain ⟨a, ha, he⟩ := minScaledPrefix_attained hQ
  obtain ⟨b, hb, hf⟩ := maxScaledPrefix_attained (by omega : 0 < Q)
  obtain ⟨n, hn, hm⟩ := residue_forward_step (by omega) ha hb
  refine ⟨a, ha, n, hn, ?_⟩
  have h := scaledError_mod Q (a+n)
  rw [hm, hf] at h
  rw [scaledBlockError_eq_sub, ← h, he]
  ring

theorem maxScaledBlockError_eq {Q : ℕ} (hQ : 2 ≤ Q) :
    (maxScaledBlockError Q : ℤ) = 2 * (maxScaledPrefix Q : ℤ) - mass Q := by
  have hnon : 0 ≤ 2 * (maxScaledPrefix Q : ℤ) - mass Q := by
    have h := mass_le_maxScaledPrefix hQ
    have hm := mass_pos (by omega : 0 < Q)
    linarith
  apply le_antisymm
  · have hb : maxScaledBlockError Q ≤ (2 * (maxScaledPrefix Q : ℤ) - mass Q).toNat := by
      apply Finset.sup_le
      rintro ⟨a,n⟩ hp
      have h := scaledBlockError_abs_le hQ a n
      have ht : (|(scaledBlockError Q a n)| : ℤ) ≤
          (((2 * (maxScaledPrefix Q : ℤ) - mass Q).toNat : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hnon]
        exact h
      apply Int.ofNat_le.mp
      simpa only [Int.natCast_natAbs] using ht
    have ht : (maxScaledBlockError Q : ℤ) ≤
        (((2 * (maxScaledPrefix Q : ℤ) - mass Q).toNat : ℕ) : ℤ) := by exact_mod_cast hb
    rwa [Int.toNat_of_nonneg hnon] at ht
  · obtain ⟨a, ha, n, hn, he⟩ := scaledBlockError_max_attained hQ
    have hp : (a,n) ∈ (range Q) ×ˢ (range Q) := mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hn⟩
    have h := Finset.le_sup (f := fun p : ℕ × ℕ => (scaledBlockError Q p.1 p.2).natAbs) hp
    change (scaledBlockError Q a n).natAbs ≤ maxScaledBlockError Q at h
    rw [he] at h
    have ht : (((2 * (maxScaledPrefix Q : ℤ) - mass Q).natAbs : ℕ) : ℤ) ≤
        (maxScaledBlockError Q : ℤ) := by exact_mod_cast h
    simpa only [Int.natCast_natAbs, abs_of_nonneg hnon] using ht

theorem maxScaledPrefix_of_certificate {Q : ℕ} {hi : ℤ} {a : ℕ}
    (hc : ∀ r : Fin Q, scaledError Q r ≤ hi) (ha : a < Q)
    (he : scaledError Q a = hi) : maxScaledPrefix Q = hi.toNat := by
  apply le_antisymm
  · apply Finset.sup_le
    intro b hb
    exact Int.toNat_le_toNat (hc ⟨b, mem_range.mp hb⟩)
  · have h := Finset.le_sup (f := fun b => (scaledError Q b).toNat) (mem_range.mpr ha)
    simpa only [he, maxScaledPrefix] using h

end BrunTitchmarsh
