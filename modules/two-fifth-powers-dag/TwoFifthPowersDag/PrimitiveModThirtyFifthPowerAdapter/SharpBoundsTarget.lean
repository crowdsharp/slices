import TwoFifthPowersDag.Specs

open scoped Classical

namespace TwoFifthPowersDag.PrimitiveModThirtyFifthPowerAdapter


theorem prim_mod30_5th_ok : TwoFifthPowersDag.Specs.PrimitiveModThirtyFifthPowerAdapterSpec := by
  rintro ⟨a,b,c,d,_,hac,_,hbd,he⟩
  have h1 : a^5 < c^5 := Nat.pow_lt_pow_left hac (by decide)
  have h2 : b^5 < d^5 := Nat.pow_lt_pow_left hbd (by decide)
  have hsum := Nat.add_lt_add h1 h2
  exact (Nat.ne_of_lt hsum he).elim

end TwoFifthPowersDag.PrimitiveModThirtyFifthPowerAdapter
