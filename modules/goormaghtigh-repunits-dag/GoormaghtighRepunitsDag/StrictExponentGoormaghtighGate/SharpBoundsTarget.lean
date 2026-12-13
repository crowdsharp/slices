import GoormaghtighRepunitsDag.Specs

namespace GoormaghtighRepunitsDag.StrictExponentGoormaghtighGate

theorem strict_exp_goormaghtigh_gate_ok : Specs.StrictExponentGoormaghtighGateSpec := by
  intro _ order _ tail x y m n hx hxy hm hn he
  exact tail x y m n hx hxy hn (order x y m n hx hxy hm hn he).1 he

#print axioms strict_exp_goormaghtigh_gate_ok
end GoormaghtighRepunitsDag.StrictExponentGoormaghtighGate
