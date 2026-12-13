import ErdosKoRadoDag.Specs
import Mathlib.Data.Nat.Choose.Basic

namespace ErdosKoRadoDag.BinomialStarFactorialIdentityAdapter

theorem binom_star_fact_id_ok : Specs.BinomialStarFactorialIdentityAdapterSpec := by
  intro n k hk hkn
  have hn' : n - 1 + 1 = n := by omega
  have hk' : k - 1 + 1 = k := by omega
  have hchoose := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [hn', hk'] at hchoose
  calc
    _ = k * (n.choose k * k.factorial * (n - k).factorial) := by
      rw [Nat.choose_mul_factorial_mul_factorial hkn]
    _ = (n.choose k * k) * (k.factorial * (n - k).factorial) := by ac_rfl
    _ = _ := by rw [← hchoose]; ac_rfl

#print axioms binom_star_fact_id_ok
end ErdosKoRadoDag.BinomialStarFactorialIdentityAdapter
