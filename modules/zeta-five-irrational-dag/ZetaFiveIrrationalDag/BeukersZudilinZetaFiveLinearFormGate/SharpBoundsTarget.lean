import ZetaFiveIrrationalDag.Specs

namespace ZetaFiveIrrationalDag.BeukersZudilinZetaFiveLinearFormGate

theorem zeta5_linear_form_gate_ok : Specs.BeukersZudilinZetaFiveLinearFormGateSpec := by
  intro _ criterion _ h
  exact criterion Specs.zetaFiveReal h

#print axioms zeta5_linear_form_gate_ok
end ZetaFiveIrrationalDag.BeukersZudilinZetaFiveLinearFormGate
