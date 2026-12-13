import BerlekampWelchRsDag.Specs

namespace BerlekampWelchRsDag.AgreementSetRootVanishingWitness

theorem agreement_roots_bw_ok : Specs.AgreementSetRootVanishingWitnessSpec := by
  classical
  intro n k e x y P E Q hn herr hrel
  let G := Finset.univ.filter (fun i => y i = P.eval (x i))
  have hcount := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => y i = P.eval (x i))
  rw [Finset.card_univ, Fintype.card_fin] at hcount
  change G.card + (Finset.univ.filter (fun i => y i ≠ P.eval (x i))).card = n at hcount
  refine ⟨G, by omega, ?_⟩
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [Polynomial.eval_sub, Polynomial.eval_mul, hrel i, h, sub_self]

end BerlekampWelchRsDag.AgreementSetRootVanishingWitness

#print axioms BerlekampWelchRsDag.AgreementSetRootVanishingWitness.agreement_roots_bw_ok
