import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Planar Euler Edge Bound Implies Minimum Degree ≤ 5 (E ≤ 3V − 6 ⟹ 2E / V < 6) (`lemma-planar-euler-forces-min-degree-five`): Proves from the handshaking inequality V · δ ≤ 2E and Euler's planar edge bound E ≤ 3V − 6 (V ≥ 3) that every simple planar graph has a vertex of degree at most 5 (and hence degeneracy ≤ 5 and list-chromatic number ≤ 6 before Thomassen's upgrade to 5). -/
def lemma_planar_euler_forces_min_degree_five_spec : Prop :=
  ∀ (V E delta : ℕ), 3 ≤ V → E ≤ 3 * V - 6 → V * delta ≤ 2 * E → delta ≤ 5

theorem target_lemma : lemma_planar_euler_forces_min_degree_five_spec := by
  intro V E delta hV hE hD
  by_cases h : delta ≤ 5
  · exact h
  · have hd : 6 ≤ delta := by omega
    have hl : V * 6 ≤ V * delta := Nat.mul_le_mul_left V hd
    omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
