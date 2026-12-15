import CatalanMihailescuDag.Specs

open CatalanMihailescuDag.Specs

namespace CatalanMihailescuDag.ReductionGate

theorem reduction_gate_ok : ReductionGateSpec := by
  intro hSquare hKo hOdd x y p q hx hy hp hq heq
  obtain ⟨r, hr, u, hpu⟩ := Nat.exists_prime_and_dvd (n := p) (by omega)
  have hxp : x ^ p = (x ^ u) ^ r := by
    rw [hpu, Nat.mul_comm r u, pow_mul]
  have hxpos : 1 ≤ x ^ u := Nat.one_le_pow _ _ hx
  by_cases hr2 : r = 2
  · have hs : (x ^ u) ^ 2 = y ^ q + 1 := by simpa only [← hr2, ← hxp] using heq
    obtain ⟨h3, hy2, hq3⟩ := hSquare.1 (x ^ u) y q hxpos hy hq hs
    obtain ⟨hx3, hu1⟩ := Nat.prime_three.pow_eq_iff.mp h3
    exact ⟨hx3, by simp [hpu, hr2, hu1], hy2, hq3⟩
  · have hr3 : 3 ≤ r := by have := hr.two_le; omega
    obtain ⟨s, hs, v, hqv⟩ := Nat.exists_prime_and_dvd (n := q) (by omega)
    have hyq : y ^ q = (y ^ v) ^ s := by
      rw [hqv, Nat.mul_comm s v, pow_mul]
    have hypos : 1 ≤ y ^ v := Nat.one_le_pow _ _ hy
    rw [hxp, hyq] at heq
    by_cases hs2 : s = 2
    · subst s
      exact (hKo (x ^ u) (y ^ v) r hxpos hypos hr hr3 heq).elim
    · have hs3 : 3 ≤ s := by have := hs.two_le; omega
      exact (hOdd (x ^ u) (y ^ v) r s hxpos hypos hr hs hr3 hs3 heq).elim

#print axioms reduction_gate_ok

end CatalanMihailescuDag.ReductionGate
