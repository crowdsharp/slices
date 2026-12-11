import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fa/b58-fano-binary-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Fano Inequality:
    for a joint distribution on `Fin 2 × Fin 2` with error probability `pe = p 0 1 + p 1 0 ∈ (0, 1)`,
    `H(X | Y) ≤ C · H_2(pe)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : Fin 2 → Fin 2 → ℝ,
    (∀ i j, 0 < p i j) → (∑ i : Fin 2, ∑ j : Fin 2, p i j) = 1 →
    let py := fun j : Fin 2 => ∑ i : Fin 2, p i j
    let hxy := -(∑ i : Fin 2, ∑ j : Fin 2, p i j * Real.log (p i j))
    let hy := -(∑ j : Fin 2, py j * Real.log (py j))
    let pe := p 0 1 + p 1 0
    hxy - hy ≤ C * (-(pe * Real.log pe + (1 - pe) * Real.log (1 - pe)))

private theorem log_ratio_lower (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*Real.log (x/y) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [Real.log_div hy.ne' hx.ne'] at h
  have he : x*(y/x-1) = y-x := by field_simp [hx.ne'] <;> ring
  rw [he] at h
  rw [Real.log_div hx.ne' hy.ne']
  linarith only [h]

theorem target_bound : target_pred (1) := by
  intro p hp hm
  simp only [Fin.sum_univ_two] at hm
  dsimp only
  simp only [Fin.sum_univ_two,one_mul]
  let x := p 0 0
  let y := p 0 1
  let z := p 1 0
  let w := p 1 1
  let a := x+z
  let b := y+w
  let e := y+z
  let f := 1-e
  have hx : 0<x := hp 0 0
  have hy : 0<y := hp 0 1
  have hz : 0<z := hp 1 0
  have hw : 0<w := hp 1 1
  have ha : 0<a := add_pos hx hz
  have hb : 0<b := add_pos hy hw
  have he : 0<e := add_pos hy hz
  have hf : 0<f := by
    change 0 < 1-(y+z)
    change x+y+(z+w)=1 at hm
    linarith only [hm,hx,hw]
  change -(x*Real.log x+y*Real.log y+(z*Real.log z+w*Real.log w)) -
    -(a*Real.log a+b*Real.log b) ≤ -(e*Real.log e+f*Real.log f)
  have hxx := log_ratio_lower x (a*f) hx (mul_pos ha hf)
  have hyy := log_ratio_lower y (b*e) hy (mul_pos hb he)
  have hzz := log_ratio_lower z (a*e) hz (mul_pos ha he)
  have hww := log_ratio_lower w (b*f) hw (mul_pos hb hf)
  rw [Real.log_div hx.ne' (mul_pos ha hf).ne', Real.log_mul ha.ne' hf.ne'] at hxx
  rw [Real.log_div hy.ne' (mul_pos hb he).ne', Real.log_mul hb.ne' he.ne'] at hyy
  rw [Real.log_div hz.ne' (mul_pos ha he).ne', Real.log_mul ha.ne' he.ne'] at hzz
  rw [Real.log_div hw.ne' (mul_pos hb hf).ne', Real.log_mul hb.ne' hf.ne'] at hww
  have hs : a*f+b*e+a*e+b*f=1 := by
    change x+y+(z+w) = 1 at hm
    dsimp only [f,e,a,b]
    linarith only [hm]
  have hsum : x+w=f := by
    change x+y+(z+w) = 1 at hm
    dsimp only [f,e]
    linarith only [hm]
  have hs' := congrArg (fun u : ℝ => u*Real.log f) hsum
  change x+y+(z+w)=1 at hm
  dsimp only [a,b,e] at hxx hyy hzz hww hs ⊢
  linarith only [hxx,hyy,hzz,hww,hs,hs',hm]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
