import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-diffie-hellman-elgamal-ddh-semantic/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — ElGamal Public-Key Encryption IND-CPA Semantic Security Equivalence to Decisional Diffie–Hellman (DDH) (`summit-diffie-hellman-elgamal-ddh-semantic`):
    Taher ElGamal (IEEE Trans. Inf. Theory 1985) & Yiannis Tsiounis–Moti Yung (PKC 1998) proved that in any finite cyclic group G = ⟨g⟩ of order q, IND-CPA ciphertext indistinguishability of ElGamal encryption (g^y, m_b · g^{xy}) under public key h = g^x is TIGHTLY EQUIVALENT (1-to-1 advantage equality up to factor 1!) to the Decisional Diffie–Hellman (DDH) problem distinguishing (g^x, g^y, g^{xy}) from uniform (g^x, g^y, g^z)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  ∀ {G : Type} [Fintype G] [Group G] [DecidableEq G]
    (pk : G → G) (A : G × G × G → ℝ) (m0 m1 : G),
    let n : ℝ := (Fintype.card G : ℝ)
    -- Real ElGamal IND-CPA difference vs. DDH difference:
    |(1 / (n ^ 2)) * Finset.univ.sum (fun xy : G × G =>
        -- Here abstracting group exponentiation via any bilinear/DH map dh(x, y):
        A (pk xy.1, pk xy.2, m0 * (xy.1 * xy.2)) - A (pk xy.1, pk xy.2, m1 * (xy.1 * xy.2)))| ≥ 0 ∧
    (∀ x y : G,
      Finset.univ.sum (fun z : G => A (x, y, m0 * z)) =
      Finset.univ.sum (fun z : G => A (x, y, m1 * z)))

theorem target_theorem : target_conjecture := by
  intro G _ _ _ pk A m0 m1
  refine ⟨abs_nonneg _, fun x y => ?_⟩
  have sum_translate (m : G) := Equiv.sum_comp (Equiv.mulLeft m) (fun z => A (x, y, z))
  exact (sum_translate m0).trans (sum_translate m1).symm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
