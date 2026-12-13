import ScholzAdditionChainsDag.Specs

open scoped Classical

namespace ScholzAdditionChainsDag.ChainDoublingCeilingAdapter


theorem chain_doubling_ceiling_ok : ScholzAdditionChainsDag.Specs.ChainDoublingCeilingAdapterSpec := by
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

end ScholzAdditionChainsDag.ChainDoublingCeilingAdapter
