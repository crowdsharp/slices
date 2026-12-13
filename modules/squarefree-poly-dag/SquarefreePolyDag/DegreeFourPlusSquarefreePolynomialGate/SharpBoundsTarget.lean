import SquarefreePolyDag.Specs

namespace SquarefreePolyDag.DegreeFourPlusSquarefreePolynomialGate

theorem deg4_sqfree_poly_gate_ok : Specs.DegreeFourPlusSquarefreePolynomialGateSpec := by
  intro _ small symmetry large P hP hpos hlocal N
  by_cases hd : P.natDegree ≤ 3
  · exact small P hP hpos hd hlocal N
  have h₄ : 4 ≤ P.natDegree := by omega
  by_cases hsign : 0 < P.leadingCoeff
  · exact large P hP h₄ hsign hlocal N
  have hc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero
  have hn : (-P).leadingCoeff > 0 := by
    rw [Polynomial.leadingCoeff_neg]
    omega
  have hirr : Irreducible (-P) :=
    (show Associated P (-P) from ⟨-1, by simp⟩).irreducible hP
  have hdneg : 4 ≤ (-P).natDegree := (symmetry P 0).2.symm ▸ h₄
  have hlocal' : ∀ p : ℕ, Nat.Prime p → ∃ n : ℤ, ¬ ((p : ℤ)^2 ∣ (-P).eval n) := by
    intro p hp
    obtain ⟨n, hn⟩ := hlocal p hp
    exact ⟨n, by simpa only [Polynomial.eval_neg, dvd_neg] using hn⟩
  obtain ⟨n, hn, hs⟩ := large (-P) hirr hdneg hn hlocal' N
  exact ⟨n, hn, (symmetry P n).1 ▸ hs⟩

#print axioms deg4_sqfree_poly_gate_ok
end SquarefreePolyDag.DegreeFourPlusSquarefreePolynomialGate
