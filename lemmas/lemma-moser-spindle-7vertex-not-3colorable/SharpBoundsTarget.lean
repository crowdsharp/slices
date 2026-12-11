/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_moser_spindle_7vertex_not_3colorable/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Moser 7-Vertex Unit-Distance Spindle Theorem (χ(ℝ²) ≥ 4) (`lemma-moser-spindle-7vertex-not-3colorable`): Two coupled rhombi of unit triangles (7 vertices, 11 unit edges) force two outer tips to share vertex 0's color under any 3-coloring while lying at unit distance 1 apart! -/
def lemma_moser_spindle_7vertex_not_3colorable_spec : Prop :=
  ∃ pts : Fin 7 → Fin 2 → ℝ,
    ¬ ∃ col : Fin 7 → Fin 3,
      ∀ i j : Fin 7,
        (pts i 0 - pts j 0) ^ 2 + (pts i 1 - pts j 1) ^ 2 = 1 → col i ≠ col j

private theorem rhombusColor (o a b t : Fin 3)
    (hoa : o ≠ a) (hob : o ≠ b) (hab : a ≠ b) (hta : t ≠ a) (htb : t ≠ b) :
    o = t := by
  by_contra hot
  have h₁ := fun h : o.val = a.val => hoa (Fin.ext h)
  have h₂ := fun h : o.val = b.val => hob (Fin.ext h)
  have h₃ := fun h : a.val = b.val => hab (Fin.ext h)
  have h₄ := fun h : t.val = a.val => hta (Fin.ext h)
  have h₅ := fun h : t.val = b.val => htb (Fin.ext h)
  have h₆ := fun h : o.val = t.val => hot (Fin.ext h)
  have := o.isLt
  have := a.isLt
  have := b.isLt
  have := t.isLt
  omega

theorem target_lemma : lemma_moser_spindle_7vertex_not_3colorable_spec := by
  let s := Real.sqrt 3
  let c : ℝ := 5/6
  let d := Real.sqrt 11 / 6
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : d^2 = 11 / 36 := by
    dsimp [d]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)]
    norm_num
  have hc : c^2 + d^2 = 1 := by norm_num [c, hd]
  let rot (x y : ℝ) : Fin 2 → ℝ := ![c*x-d*y,d*x+c*y]
  have hrot (x y u v : ℝ) :
      (rot x y 0 - rot u v 0)^2 + (rot x y 1 - rot u v 1)^2 =
        (x-u)^2+(y-v)^2 := by
    simp [rot]
    calc
      _ = (c^2+d^2) * ((x-u)^2+(y-v)^2) := by ring
      _ = _ := by rw [hc, one_mul]
  let pts : Fin 7 → Fin 2 → ℝ :=
    ![![0,0], ![s/2,1/2], ![s/2,-1/2], ![s,0],
       rot (s/2) (1/2), rot (s/2) (-1/2), rot s 0]
  refine ⟨pts, ?_⟩
  rintro ⟨col, hp⟩
  have h01 := hp 0 1 (by norm_num [pts]; nlinarith only [hs])
  have h02 := hp 0 2 (by norm_num [pts]; nlinarith only [hs])
  have h12 := hp 1 2 (by norm_num [pts])
  have h31 := hp 3 1 (by norm_num [pts]; nlinarith only [hs])
  have h32 := hp 3 2 (by norm_num [pts]; nlinarith only [hs])
  have horigin : pts 0 = rot 0 0 := by
    ext i
    fin_cases i <;> simp [pts, rot]
  have h04 := hp 0 4 (by
    change (pts 0 0 - rot (s/2) (1/2) 0)^2 + (pts 0 1 - rot (s/2) (1/2) 1)^2 = 1
    rw [horigin, hrot]
    nlinarith only [hs])
  have h05 := hp 0 5 (by
    change (pts 0 0 - rot (s/2) (-1/2) 0)^2 + (pts 0 1 - rot (s/2) (-1/2) 1)^2 = 1
    rw [horigin, hrot]
    nlinarith only [hs])
  have h45 := hp 4 5 (by change (rot (s/2) (1/2) 0 - rot (s/2) (-1/2) 0)^2 +
    (rot (s/2) (1/2) 1 - rot (s/2) (-1/2) 1)^2 = 1; rw [hrot]; norm_num)
  have h64 := hp 6 4 (by change (rot s 0 0 - rot (s/2) (1/2) 0)^2 +
    (rot s 0 1 - rot (s/2) (1/2) 1)^2 = 1; rw [hrot]; nlinarith only [hs])
  have h65 := hp 6 5 (by change (rot s 0 0 - rot (s/2) (-1/2) 0)^2 +
    (rot s 0 1 - rot (s/2) (-1/2) 1)^2 = 1; rw [hrot]; nlinarith only [hs])
  have h36 := hp 3 6 (by
    change (s - rot s 0 0)^2 + (0 - rot s 0 1)^2 = 1
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    calc
      _ = (1-2*c+(c^2+d^2))*s^2 := by ring
      _ = _ := by rw [hc, hs]; norm_num [c])
  exact h36 ((rhombusColor _ _ _ _ h01 h02 h12 h31 h32).symm.trans
    (rhombusColor _ _ _ _ h04 h05 h45 h64 h65))

#print axioms target_lemma

end CrowdSharp.Lemmas
