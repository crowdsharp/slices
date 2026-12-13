import ShamirSecretDag.Specs

open scoped Classical

namespace ShamirSecretDag.BijectionFiberCardAdapter


theorem bijection_fiber_card_ok : ShamirSecretDag.Specs.BijectionFiberCardAdapterSpec := by
  classical
  intro p m _ L hL y s
  obtain ⟨a, ha⟩ := hL.2 (fun i => y i - s)
  have hf : (Finset.univ.filter
      (fun b : Fin m → ZMod p => ∀ i : Fin m, s + L b i = y i)) = {a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply hL.1
      funext i
      calc
        L b i = y i - s := eq_sub_iff_add_eq'.2 (h i)
        _ = L a i := (congrFun ha i).symm
    · rintro rfl i
      exact eq_sub_iff_add_eq'.1 (congrFun ha i)
  simp [hf]

end ShamirSecretDag.BijectionFiberCardAdapter
