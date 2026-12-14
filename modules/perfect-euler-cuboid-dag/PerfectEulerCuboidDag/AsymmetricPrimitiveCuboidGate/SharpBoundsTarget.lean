import PerfectEulerCuboidDag.Specs

open scoped Classical

namespace PerfectEulerCuboidDag.AsymmetricPrimitiveCuboidGate


private theorem swapFirst {a b c : ℕ} (h : Specs.IsPerfectCuboid a b c) :
    Specs.IsPerfectCuboid b a c := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hg⟩ := h
  exact ⟨hb,ha,hc,by simpa only [Nat.add_comm] using hab,hbc,hac,
    by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hg⟩

private theorem swapLast {a b c : ℕ} (h : Specs.IsPerfectCuboid a b c) :
    Specs.IsPerfectCuboid a c b := by
  obtain ⟨ha,hb,hc,hab,hac,hbc,hg⟩ := h
  exact ⟨ha,hc,hb,hac,hab,by simpa only [Nat.add_comm] using hbc,
    by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hg⟩

private theorem swapLastGcd (a b c : ℕ) :
    Nat.gcd (Nat.gcd a c) b = Nat.gcd (Nat.gcd a b) c := by
  rw [Nat.gcd_assoc,Nat.gcd_comm c b,← Nat.gcd_assoc]

theorem asymmetric_primitive_cuboid_gate_ok : PerfectEulerCuboidDag.Specs.AsymmetricPrimitiveCuboidGateSpec := by

  intro reduce parity unequal frontier
  rintro ⟨a,b,c,d₁,d₂,d₃,g,ha,hb,hc,hab,hac,hbc,hg⟩
  have hex : ∃ a b c, Specs.IsPerfectCuboid a b c :=
    ⟨a,b,c,ha,hb,hc,⟨d₁,hab⟩,⟨d₂,hac⟩,⟨d₃,hbc⟩,⟨g,hg⟩⟩
  obtain ⟨a,b,c,h,hPrim⟩ := reduce hex
  have oddFirst (u v w : ℕ) (hc : Specs.IsPerfectCuboid u v w)
      (hg : Nat.gcd (Nat.gcd u v) w = 1) (hu : u%2=1) (hv : 4∣v) (hw : 4∣w) : False := by
    have hne := (unequal u v w hc).2.2
    rcases lt_trichotomy v w with hLt | hEq | hGt
    · exact frontier u v w hg hu hv hw hLt hc
    · exact hne hEq
    · exact frontier u w v ((swapLastGcd u v w).trans hg) hu hw hv hGt (swapLast hc)
  rcases (parity a b c h hPrim).2 with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · exact oddFirst a b c h hPrim h₁ h₂ h₃
  · exact oddFirst b a c (swapFirst h) (by simpa only [Nat.gcd_comm b a] using hPrim) h₁ h₂ h₃
  · have hG : Nat.gcd (Nat.gcd c a) b = 1 := by
      rw [Nat.gcd_comm c a,swapLastGcd a b c]
      exact hPrim
    exact oddFirst c a b (swapFirst (swapLast h)) hG h₁ h₂ h₃


end PerfectEulerCuboidDag.AsymmetricPrimitiveCuboidGate
