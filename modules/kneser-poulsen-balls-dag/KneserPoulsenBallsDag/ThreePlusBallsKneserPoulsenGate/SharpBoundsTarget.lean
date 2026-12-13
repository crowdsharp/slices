import KneserPoulsenBallsDag.Specs

namespace KneserPoulsenBallsDag.ThreePlusBallsKneserPoulsenGate

open Specs

theorem n3_plus_kneser_poulsen_gate_ok : ThreePlusBallsKneserPoulsenGateSpec := by
  intro one two larger d n p q r hd hn hr hcontract
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn
  · exact one d p q r hd hr
  · exact two d p q r hd hr hcontract
  · exact larger d n p q r hd hn hr hcontract

#print axioms n3_plus_kneser_poulsen_gate_ok

end KneserPoulsenBallsDag.ThreePlusBallsKneserPoulsenGate
