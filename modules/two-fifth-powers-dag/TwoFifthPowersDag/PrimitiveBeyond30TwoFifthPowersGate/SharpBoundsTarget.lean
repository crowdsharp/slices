import TwoFifthPowersDag.Specs

open scoped Classical

namespace TwoFifthPowersDag.PrimitiveBeyond30TwoFifthPowersGate


theorem beyond30_two_5th_gate_ok : TwoFifthPowersDag.Specs.PrimitiveBeyond30TwoFifthPowersGateSpec := by
  intro horder hprimitive hsmall htail hex
  obtain ⟨a,b,c,d,ha,hab,hc,hcd,hneq,he⟩ := hex
  have hs : ∃ a b c d : ℕ, 1 ≤ a ∧ a < c ∧ c < b ∧ b < d ∧ a^5+b^5 = c^5+d^5 := by
    rcases horder a b c d ha hab hc hcd hneq he with h | h
    · exact ⟨a,b,c,d,ha,h.1,h.2.1,h.2.2,he⟩
    · exact ⟨c,d,a,b,hc,h.1,h.2.1,h.2.2,he.symm⟩
  obtain ⟨w,x,y,z,hw,hwy,hyx,hxz,hg,hm,heq⟩ := hprimitive hs
  by_cases hz : z ≤ 30
  · exact hsmall ⟨w,x,y,z,hw,by omega,by omega,by omega,by omega,hz,Or.inl (by omega),heq⟩
  · exact htail ⟨w,x,y,z,hw,hwy,hyx,hxz,by omega,hg,hm,heq⟩

end TwoFifthPowersDag.PrimitiveBeyond30TwoFifthPowersGate
