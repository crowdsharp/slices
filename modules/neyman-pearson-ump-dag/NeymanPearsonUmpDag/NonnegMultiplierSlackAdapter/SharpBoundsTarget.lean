import NeymanPearsonUmpDag.Specs

namespace NeymanPearsonUmpDag.NonnegMultiplierSlackAdapter

theorem nonneg_mult_slack_ok : Specs.NonnegMultiplierSlackAdapterSpec := by
  intro k e0 s0 e1 s1 hk h0 h
  exact sub_nonneg.mp ((mul_nonneg hk (sub_nonneg.mpr h0)).trans h)

#print axioms nonneg_mult_slack_ok
end NeymanPearsonUmpDag.NonnegMultiplierSlackAdapter
