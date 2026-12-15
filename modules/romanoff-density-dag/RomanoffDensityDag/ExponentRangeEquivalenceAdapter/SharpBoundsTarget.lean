import RomanoffDensityDag.Specs
namespace RomanoffDensityDag.ExponentRangeEquivalenceAdapter
open RomanoffDensityDag.Specs
theorem exponent_range_equiv_ok : ExponentRangeEquivalenceAdapterSpec := by
  intro N n p k hn hN hp heq
  have hlo := hp.two_le
  have hk : k ≤ Nat.log 2 N :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).2 (by omega)
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le k, by omega⟩, by omega,
    by rwa [heq, Nat.add_sub_cancel]⟩
#print axioms exponent_range_equiv_ok
end RomanoffDensityDag.ExponentRangeEquivalenceAdapter
