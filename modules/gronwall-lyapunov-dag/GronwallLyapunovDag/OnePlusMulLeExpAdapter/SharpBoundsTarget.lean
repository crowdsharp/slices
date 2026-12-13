import GronwallLyapunovDag.Specs

namespace GronwallLyapunovDag.OnePlusMulLeExpAdapter

theorem one_plus_mul_exp_ok : Specs.OnePlusMulLeExpAdapterSpec := by
  intro a u hu
  simpa only [add_comm 1 a] using mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) hu

#print axioms one_plus_mul_exp_ok
end GronwallLyapunovDag.OnePlusMulLeExpAdapter
