import GardamKaplanskyDag.Specs

namespace GardamKaplanskyDag.ReductionGate
open GardamKaplanskyDag.Specs

private abbrev groupOfAxioms (h : HWGroupAxiomsSpec) : Group HWEl where
  mul := hwMul
  mul_assoc := h.1
  one := hwOne
  one_mul a := (h.2.1 a).1
  mul_one a := (h.2.1 a).2
  inv := hwInv
  inv_mul_cancel := h.2.2

theorem reduction_gate_ok : ReductionGateSpec := by
  intro axioms torsionFree witness
  letI : Group HWEl := groupOfAxioms axioms
  have hp (g : HWEl) (n : ℕ) : g ^ n = hwPow g n := by
    induction n with
    | zero => exact pow_zero g
    | succ n ih =>
      rw [pow_succ, ih]
      rfl
  refine ⟨HWEl, inferInstance, ?_, ?_⟩
  · intro g hg n hn
    rw [hp]
    exact torsionFree g hg n hn
  · obtain ⟨S, T, hlo, hhi, hST⟩ := witness
    refine ⟨S, T, hlo, hhi, ?_⟩
    intro h
    convert hST h using 1 <;> congr

#print axioms reduction_gate_ok
end GardamKaplanskyDag.ReductionGate
