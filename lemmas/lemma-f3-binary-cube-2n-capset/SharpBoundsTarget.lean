import Mathlib.Data.Fin.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_f3_binary_cube_2n_capset/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Binary Subcube {0, 1}^n ⊆ 𝔽₃ⁿ Is 3-AP-Free & Tensor-Product Closure of Cap Sets (`lemma-f3-binary-cube-2n-capset`): For x_i, y_i, z_i ∈ {0, 1}, their integer sum lies in {0, 1, 2, 3}, which is ≡ 0 (mod 3) only at 0 = 0+0+0 or 3 = 1+1+1, forcing x = y = z and giving an instant 2^n cap set! -/
def lemma_f3_binary_cube_2n_capset_spec : Prop :=
  ∀ (n : ℕ) (x y z : Fin n → Fin 3),
    (∀ i : Fin n, (x i).val ≤ 1 ∧ (y i).val ≤ 1 ∧ (z i).val ≤ 1) →
    (∀ i : Fin n, ((x i).val + (y i).val + (z i).val) % 3 = 0) →
    x = y ∧ y = z

theorem target_lemma : lemma_f3_binary_cube_2n_capset_spec := by
  intro n x y z hb hc
  have coordinates (i : Fin n) : (x i).val = (y i).val ∧ (y i).val = (z i).val := by
    have ⟨hx, hy, hz⟩ := hb i
    have hm := hc i
    omega
  exact ⟨funext fun i => Fin.ext (coordinates i).1, funext fun i => Fin.ext (coordinates i).2⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
