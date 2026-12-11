import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_unit_worm_bounding_radius_half/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Midpoint Radius-1/2 Ball Universal Worm Cover Lemma (Every Length-≤-1 Chain Fits Inside a Disk of Radius 1/2) (`lemma-unit-worm-bounding-radius-half`): For any polygonal chain w₀..w_m of total length ≤ 1, the midpoint m* = (w₀ + w_m)/2 of its endpoints satisfies 2 ‖w_k − m*‖ = ‖(w_k − w₀) + (w_k − w_m)‖ ≤ ‖w_k − w₀‖ + ‖w_m − w_k‖ ≤ totalLength ≤ 1 by triangle inequality!! (3-line proof of Chakerian–Klamkin!) -/
def lemma_unit_worm_bounding_radius_half_spec : Prop :=
  ∀ (m : ℕ) (w : Fin (m + 1) → Fin 2 → ℝ),
    (∑ j : Fin m,
      Real.sqrt (((w j.succ 0 - w j.castSucc 0) ^ 2) + ((w j.succ 1 - w j.castSucc 1) ^ 2))) ≤ 1 →
    let cx := (w 0 0 + w (Fin.last m) 0) / 2
    let cy := (w 0 1 + w (Fin.last m) 1) / 2
    ∀ k : Fin (m + 1), ((w k 0 - cx) ^ 2) + ((w k 1 - cy) ^ 2) ≤ (1 / 4 : ℝ)

private def wormZ {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) (k : ℕ) : ℂ :=
  if hk : k < m+1 then ⟨w ⟨k,hk⟩ 0,w ⟨k,hk⟩ 1⟩ else 0

private theorem wormZ_at {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) (k : Fin (m+1)) :
    wormZ w k.val = ⟨w k 0, w k 1⟩ := dif_pos k.isLt

private theorem wormZ_length {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) :
    (∑ j ∈ Finset.range m, dist (wormZ w j) (wormZ w (j+1))) =
      ∑ j : Fin m, Real.sqrt ((w j.succ 0-w j.castSucc 0)^2+(w j.succ 1-w j.castSucc 1)^2) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change dist (wormZ w j.castSucc.val) (wormZ w j.succ.val) = _
  rw [wormZ_at, wormZ_at, dist_comm, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re, Complex.im]
  rw [pow_two,pow_two]

theorem target_lemma : lemma_unit_worm_bounding_radius_half_spec := by
  intro m w hlen cx cy k
  let z := wormZ w
  let c := (z 0 + z m)/2
  have hlen' : (∑ j ∈ Finset.range m, dist (z j) (z (j+1))) ≤ 1 :=
    (wormZ_length w).trans_le hlen
  have h₁ := dist_le_range_sum_dist z k.val
  have h₂ := dist_le_Ico_sum_dist z (show k.val ≤ m by omega)
  have hsplit := Finset.sum_range_add_sum_Ico (fun j => dist (z j) (z (j+1))) (show k.val ≤ m by omega)
  have hd : dist (z 0) (z k.val) + dist (z k.val) (z m) ≤ 1 := by linarith
  have hnorm : ‖z k.val - c‖ ≤ 1/2 := by
    rw [show z k.val-c = ((z k.val-z 0)+(z k.val-z m))/2 by dsimp only [c]; ring, Complex.norm_div]
    simp only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hh := norm_add_le (z k.val-z 0) (z k.val-z m)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm (z k.val) (z 0)] at hh
    linarith
  have hsq : ‖z k.val-c‖^2 ≤ (1/2:ℝ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hnorm
  rw [Complex.sq_norm,Complex.normSq_apply] at hsq
  have hfirst : z 0 = ⟨w 0 0,w 0 1⟩ := wormZ_at w 0
  have hlast : z m = ⟨w (Fin.last m) 0,w (Fin.last m) 1⟩ := wormZ_at w (Fin.last m)
  have hk : z k.val = ⟨w k 0,w k 1⟩ := wormZ_at w k
  change (w k 0 - (w 0 0 + w (Fin.last m) 0)/2)^2 +
    (w k 1 - (w 0 1 + w (Fin.last m) 1)/2)^2 ≤ (1/4:ℝ)
  dsimp only [c] at hsq
  rw [hk,hfirst,hlast] at hsq
  rw [show (1/2:ℝ)^2 = 1/4 by norm_num] at hsq
  simpa [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] using hsq

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
