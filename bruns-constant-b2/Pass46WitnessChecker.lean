import Pass46TraceChecker
import Pass46BatchJoin

namespace TwinBrunSieve.Certificate46
open Certificate43 Certificate44 Certificate45

structure Witness where
  left : Endpoint
  right : Endpoint
  row : Row

abbrev WitnessInequalities (a b : Endpoint) (r : Row) : Prop :=
  a.k=r.k ∧ b.k=r.k+1 ∧
  1 ≤ r.k ∧ r.k ≤ 9999 ∧
  0 < a.sinBox.lo ∧ 0 < b.sinBox.lo ∧
  0 < (mul candidateScale b.sinBox b.sinBox).lo ∧
  0 < (meshV (r.k+1)).lo ∧
  r.lowerJ ≤ (profileEval candidateScale candidatePi (meshV (r.k+1)) b.sinBox b.cosBox).lo ∧
  (profileEval candidateScale candidatePi (meshV r.k) a.sinBox a.cosBox).hi ≤ r.upperJ ∧
  (ratioEval candidateScale candidatePi (meshV (r.k+1)) b.sinBox b.cosBox).hi ≤ r.upperQ ∧
  0 ≤ r.lowerJ ∧ r.upperJ ≤ candidateScale ∧ r.upperQ ≤ 0 ∧
  0 < (sub (point candidateScale 1) (meshV r.k)).lo ∧
  (meshCellUpper r.k r.lowerJ r.upperJ r.upperQ).hi ≤ r.upperIntegral

def checkWitness (w : Witness) : Bool :=
  checkEndpoint w.left && checkEndpoint w.right &&
  decide (WitnessInequalities w.left w.right w.row)

theorem checkWitness_sound {w : Witness} (h : checkWitness w = true) :
    checkRow w.row = true := by
  simp only [checkWitness,Bool.and_eq_true] at h
  obtain ⟨⟨ha,hb⟩,hi⟩ := h
  have hA := checkEndpoint_sound ha
  have hB := checkEndpoint_sound hb
  have hh : WitnessInequalities w.left w.right w.row := of_decide_eq_true hi
  obtain ⟨hk,hk',hh⟩ := hh
  simp only [hk] at hA
  simp only [hk'] at hB
  simp only [hA.1,hA.2,hB.1,hB.2] at hh
  exact decide_eq_true (show MeshCellCheck w.row.k w.row.lowerJ w.row.upperJ
    w.row.upperQ w.row.upperIntegral from hh)

end TwinBrunSieve.Certificate46
