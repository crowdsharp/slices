import ScholzAdditionChainsDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace ScholzAdditionChainsDag.SmallExponentsScholzShard8

private theorem ceiling : ScholzAdditionChainsDag.Specs.ChainDoublingCeilingAdapterSpec := by
  intro h target c hc
  obtain ⟨hzero, hend, hstep⟩ := hc
  have cap : ∀ i, i ≤ h → c i ≤ 2 ^ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      cases i with
      | zero => simp [hzero]
      | succ i =>
        obtain ⟨j, k, hj, hk, he⟩ := hstep i (by omega)
        have hj' := Nat.le_trans (ih j (by omega) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
        have hk' := Nat.le_trans (ih k (by omega) (by omega))
          (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
        rw [he, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add hj' hk'
  exact hend ▸ cap h (Nat.le_refl _)


private theorem chain1 :
    Specs.IsAddChain 0 (fun i => ([1] : List ℕ)[i]?.getD 1) (2^1-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  omega

private theorem chain2 :
    Specs.IsAddChain 2 (fun i => ([1, 2, 3] : List ℕ)[i]?.getD 1) (2^2-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩

private theorem chain3 :
    Specs.IsAddChain 4 (fun i => ([1, 2, 3, 5, 7] : List ℕ)[i]?.getD 1) (2^3-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩
  · exact ⟨1, 2, by decide, by decide, rfl⟩
  · exact ⟨1, 3, by decide, by decide, rfl⟩

private theorem chain4 :
    Specs.IsAddChain 5 (fun i => ([1, 2, 3, 6, 12, 15] : List ℕ)[i]?.getD 1) (2^4-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩
  · exact ⟨2, 2, by decide, by decide, rfl⟩
  · exact ⟨3, 3, by decide, by decide, rfl⟩
  · exact ⟨2, 4, by decide, by decide, rfl⟩

private theorem chain5 :
    Specs.IsAddChain 7 (fun i => ([1, 2, 3, 6, 12, 24, 30, 31] : List ℕ)[i]?.getD 1) (2^5-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩
  · exact ⟨2, 2, by decide, by decide, rfl⟩
  · exact ⟨3, 3, by decide, by decide, rfl⟩
  · exact ⟨4, 4, by decide, by decide, rfl⟩
  · exact ⟨3, 5, by decide, by decide, rfl⟩
  · exact ⟨0, 6, by decide, by decide, rfl⟩

private theorem chain6 :
    Specs.IsAddChain 8 (fun i => ([1, 2, 3, 5, 7, 14, 28, 56, 63] : List ℕ)[i]?.getD 1) (2^6-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩
  · exact ⟨1, 2, by decide, by decide, rfl⟩
  · exact ⟨1, 3, by decide, by decide, rfl⟩
  · exact ⟨4, 4, by decide, by decide, rfl⟩
  · exact ⟨5, 5, by decide, by decide, rfl⟩
  · exact ⟨6, 6, by decide, by decide, rfl⟩
  · exact ⟨4, 7, by decide, by decide, rfl⟩

private theorem chain7 :
    Specs.IsAddChain 10 (fun i => ([1, 2, 3, 5, 10, 15, 30, 60, 120, 125, 127] : List ℕ)[i]?.getD 1) (2^7-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩
  · exact ⟨1, 2, by decide, by decide, rfl⟩
  · exact ⟨3, 3, by decide, by decide, rfl⟩
  · exact ⟨3, 4, by decide, by decide, rfl⟩
  · exact ⟨5, 5, by decide, by decide, rfl⟩
  · exact ⟨6, 6, by decide, by decide, rfl⟩
  · exact ⟨7, 7, by decide, by decide, rfl⟩
  · exact ⟨3, 8, by decide, by decide, rfl⟩
  · exact ⟨1, 9, by decide, by decide, rfl⟩

private theorem chain8 :
    Specs.IsAddChain 10 (fun i => ([1, 2, 3, 6, 12, 15, 30, 60, 120, 240, 255] : List ℕ)[i]?.getD 1) (2^8-1) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  interval_cases i
  · exact ⟨0, 0, by decide, by decide, rfl⟩
  · exact ⟨0, 1, by decide, by decide, rfl⟩
  · exact ⟨2, 2, by decide, by decide, rfl⟩
  · exact ⟨3, 3, by decide, by decide, rfl⟩
  · exact ⟨2, 4, by decide, by decide, rfl⟩
  · exact ⟨5, 5, by decide, by decide, rfl⟩
  · exact ⟨6, 6, by decide, by decide, rfl⟩
  · exact ⟨7, 7, by decide, by decide, rfl⟩
  · exact ⟨8, 8, by decide, by decide, rfl⟩
  · exact ⟨5, 9, by decide, by decide, rfl⟩
theorem small_exponents_scholz_8_ok : ScholzAdditionChainsDag.Specs.SmallExponentsScholzShard8Spec := by
  intro n h c hn h8 hc
  have b := ceiling h n c hc
  have minLen (k : ℕ) (hk : 2^k < n) : k < h := by
    by_contra! hh
    have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  have hseven (hn7 : n = 7) : 4 ≤ h := by
    by_contra! hh
    have h3 : h = 3 := by
      interval_cases h <;> omega
    obtain ⟨h0, he, hstep⟩ := hc
    rw [h3, hn7] at he
    obtain ⟨j₀, k₀, hj₀, hk₀, he₀⟩ := hstep 0 (by omega)
    have h1 : c 1 = 2 := by
      have hj : j₀ = 0 := by omega
      have hk : k₀ = 0 := by omega
      rw [hj, hk, h0] at he₀
      exact he₀
    obtain ⟨j₁, k₁, hj₁, hk₁, he₁⟩ := hstep 1 (by omega)
    change c 2 = c j₁ + c k₁ at he₁
    have h2 : c 2 ≤ 4 := by
      interval_cases j₁ <;> interval_cases k₁ <;> omega
    obtain ⟨j₂, k₂, hj₂, hk₂, he₂⟩ := hstep 2 (by omega)
    change c 3 = c j₂ + c k₂ at he₂
    interval_cases j₂ <;> interval_cases k₂ <;> omega
  interval_cases n
  · exact ⟨0, _, by omega, chain1⟩
  · have hh := minLen 0 (by decide)
    exact ⟨2, _, by omega, chain2⟩
  · have hh := minLen 1 (by decide)
    exact ⟨4, _, by omega, chain3⟩
  · have hh := minLen 1 (by decide)
    exact ⟨5, _, by omega, chain4⟩
  · have hh := minLen 2 (by decide)
    exact ⟨7, _, by omega, chain5⟩
  · have hh := minLen 2 (by decide)
    exact ⟨8, _, by omega, chain6⟩
  · refine ⟨10, _, ?_, chain7⟩
    have := hseven rfl
    omega
  · have hh := minLen 2 (by decide)
    exact ⟨10, _, by omega, chain8⟩

end ScholzAdditionChainsDag.SmallExponentsScholzShard8
