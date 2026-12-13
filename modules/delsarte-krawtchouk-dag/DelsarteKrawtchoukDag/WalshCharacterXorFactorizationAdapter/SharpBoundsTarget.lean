import DelsarteKrawtchoukDag.Specs

namespace DelsarteKrawtchoukDag.WalshCharacterXorFactorizationAdapter

theorem walsh_xor_factor_ok : Specs.WalshCharacterXorFactorizationAdapterSpec := by
  intro n S u v
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases u i <;> cases v i <;> simp

#print axioms walsh_xor_factor_ok
end DelsarteKrawtchoukDag.WalshCharacterXorFactorizationAdapter
