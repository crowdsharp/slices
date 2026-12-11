import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Abs

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b52-erdos-mordell-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Erdős–Mordell Inequality:
    for any triangle `A, B, C_pt` and convex interior point `P = u A + v B + w C_pt`,
    `C · (d_a + d_b + d_c) ≤ ‖P - A‖ + ‖P - B‖ + ‖P - C_pt‖` (sharp `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (A B Q : ℝ × ℝ) (u v w : ℝ),
    0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
    let det := |(B.1 - A.1) * (Q.2 - A.2) - (Q.1 - A.1) * (B.2 - A.2)|
    0 < det →
    let P : ℝ × ℝ := (u * A.1 + v * B.1 + w * Q.1, u * A.2 + v * B.2 + w * Q.2)
    let da := u * det / Real.sqrt ((B.1 - Q.1) ^ 2 + (B.2 - Q.2) ^ 2)
    let db := v * det / Real.sqrt ((Q.1 - A.1) ^ 2 + (Q.2 - A.2) ^ 2)
    let dc := w * det / Real.sqrt ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2)
    let ra := Real.sqrt ((P.1 - A.1) ^ 2 + (P.2 - A.2) ^ 2)
    let rb := Real.sqrt ((P.1 - B.1) ^ 2 + (P.2 - B.2) ^ 2)
    let rc := Real.sqrt ((P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2)
    C * (da + db + dc) ≤ ra + rb + rc

/- The determinant argument implements the angle-bisector proof of
   Kazarinoff, A Simple Proof of the Erdős–Mordell Inequality for Triangles (1957). -/
private noncomputable def lengthBetween (A B : ℝ×ℝ) : ℝ :=
  Real.sqrt ((A.1-B.1)^2+(A.2-B.2)^2)

private def triangleDet (A B Q : ℝ×ℝ) : ℝ :=
  |(B.1-A.1)*(Q.2-A.2)-(Q.1-A.1)*(B.2-A.2)|

private theorem detCycle (A B Q : ℝ×ℝ) : triangleDet A B Q = triangleDet B Q A := by
  unfold triangleDet
  congr 1
  ring

private theorem sidePos (A B Q : ℝ×ℝ) (hd : 0 < triangleDet A B Q) :
    0 < lengthBetween B Q := by
  apply Real.sqrt_pos.2
  by_contra! h
  have h1 : B.1=Q.1 := by nlinarith only [h,sq_nonneg (B.1-Q.1),sq_nonneg (B.2-Q.2)]
  have h2 : B.2=Q.2 := by nlinarith only [h,sq_nonneg (B.1-Q.1),sq_nonneg (B.2-Q.2)]
  simp only [triangleDet,h1,h2,mul_comm,sub_self,abs_zero,lt_irrefl] at hd

private theorem vertexEstimate (A B Q P : ℝ×ℝ) (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hP1 : P.1-A.1 = v*(B.1-A.1)+w*(Q.1-A.1))
    (hP2 : P.2-A.2 = v*(B.2-A.2)+w*(Q.2-A.2))
    (hd : 0 < triangleDet A B Q) :
    (lengthBetween A B/lengthBetween B Q)*(v*triangleDet A B Q/lengthBetween Q A) +
    (lengthBetween Q A/lengthBetween B Q)*(w*triangleDet A B Q/lengthBetween A B) ≤
    lengthBetween P A := by
  let x := B.1-A.1
  let y := B.2-A.2
  let z := Q.1-A.1
  let t := Q.2-A.2
  let a := lengthBetween B Q
  let b := lengthBetween Q A
  let c := lengthBetween A B
  let r := lengthBetween P A
  let D := triangleDet A B Q
  have ha : 0 < a := sidePos A B Q hd
  have hb : 0 < b := sidePos B Q A ((detCycle A B Q) ▸ hd)
  have hc : 0 < c := sidePos Q A B ((detCycle Q A B).symm ▸ hd)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs (X Y : ℝ×ℝ) : lengthBetween X Y ^ 2 = (X.1-Y.1)^2+(X.2-Y.2)^2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hA : a^2 = (x-z)^2+(y-t)^2 := by dsimp only [a]; rw [hs]; dsimp [x,y,z,t]; ring
  have hB : b^2 = z^2+t^2 := hs Q A
  have hC : c^2 = x^2+y^2 := by dsimp only [c]; rw [hs]; dsimp [x,y]; ring
  have hR : r^2 = (v*x+w*z)^2+(v*y+w*t)^2 := by dsimp only [r]; rw [hs,hP1,hP2]
  have hDs : D^2 = (x*t-z*y)^2 := sq_abs _
  let m := v*c^2*z+w*b^2*x
  let n := v*c^2*t+w*b^2*y
  have hnorm : m^2+n^2 = (b*c*r)^2 := by
    dsimp only [m,n]
    calc
      _ = c^4*v^2*(z^2+t^2)+b^4*w^2*(x^2+y^2)+2*v*w*c^2*b^2*(z*x+t*y) := by ring
      _ = (b*c)^2*(v^2*(x^2+y^2)+w^2*(z^2+t^2)+2*v*w*(x*z+y*t)) := by
        rw [← hB,← hC]
        ring
      _ = _ := by simp only [mul_pow,hR]; ring
  have hcross : m*(y-t)-n*(x-z) = -((v*c^2+w*b^2)*(x*t-z*y)) := by
    dsimp only [m,n]
    ring
  have hsq : ((v*c^2+w*b^2)*D)^2 ≤ (a*(b*c*r))^2 := by
    rw [mul_pow _ D, hDs, ← mul_pow, ← neg_sq, ← hcross, mul_pow a, hA, ← hnorm]
    nlinarith only [sq_nonneg (m*(x-z)+n*(y-t))]
  have hnum : (v*c^2+w*b^2)*D ≤ a*(b*c*r) :=
    (sq_le_sq₀ (mul_nonneg (add_nonneg (mul_nonneg hv (sq_nonneg _))
      (mul_nonneg hw (sq_nonneg _))) hd.le)
      (mul_nonneg ha.le (mul_nonneg (mul_nonneg hb.le hc.le) hr))).1 hsq
  change (c/a)*(v*D/b)+(b/a)*(w*D/c) ≤ r
  calc
    _ = ((v*c^2+w*b^2)*D)/(a*b*c) := by field_simp [ha.ne',hb.ne',hc.ne'] <;> ring
    _ ≤ _ := (div_le_iff₀ (mul_pos (mul_pos ha hb) hc)).2 (by
      calc
        _ ≤ a*(b*c*r) := hnum
        _ = _ := by ring)

theorem target_bound : target_pred (2) := by
  intro A B Q u v w hu hv hw hsum det hdet P da db dc ra rb rc
  let a := lengthBetween B Q
  let b := lengthBetween Q A
  let c := lengthBetween A B
  have hD : det = triangleDet A B Q := rfl
  have ha : 0 < a := sidePos A B Q (by rwa [← hD])
  have hb : 0 < b := sidePos B Q A ((detCycle A B Q) ▸ (hD ▸ hdet))
  have hc : 0 < c := sidePos Q A B ((detCycle Q A B).symm ▸ (hD ▸ hdet))
  have hPa : ra = lengthBetween P A := rfl
  have hPb : rb = lengthBetween P B := rfl
  have hPc : rc = lengthBetween P Q := rfl
  have hda : da = u*det/a := rfl
  have hdb : db = v*det/b := rfl
  have hdc : dc = w*det/c := rfl
  have hA := vertexEstimate A B Q P v w hv hw
    (by dsimp [P]; nlinarith only [congrArg (fun k : ℝ => k*A.1) hsum])
    (by dsimp [P]; nlinarith only [congrArg (fun k : ℝ => k*A.2) hsum])
    (by rwa [← hD])
  have hB := vertexEstimate B Q A P w u hw hu
    (by dsimp [P]; nlinarith only [congrArg (fun k : ℝ => k*B.1) hsum])
    (by dsimp [P]; nlinarith only [congrArg (fun k : ℝ => k*B.2) hsum])
    (by rw [← detCycle A B Q,← hD]; exact hdet)
  have hC := vertexEstimate Q A B P u v hu hv
    (by dsimp [P]; nlinarith only [congrArg (fun k : ℝ => k*Q.1) hsum])
    (by dsimp [P]; nlinarith only [congrArg (fun k : ℝ => k*Q.2) hsum])
    (by rw [detCycle Q A B,← hD]; exact hdet)
  rw [← hPa,← hD] at hA
  rw [← hPb,← detCycle A B Q,← hD] at hB
  rw [← hPc,detCycle Q A B,← hD] at hC
  change (c/a)*db + (b/a)*dc ≤ ra at hA
  change (a/b)*dc + (c/b)*da ≤ rb at hB
  change (b/c)*da + (a/c)*db ≤ rc at hC
  have hda0 : 0 ≤ da := div_nonneg (mul_nonneg hu hdet.le) ha.le
  have hdb0 : 0 ≤ db := div_nonneg (mul_nonneg hv hdet.le) hb.le
  have hdc0 : 0 ≤ dc := div_nonneg (mul_nonneg hw hdet.le) hc.le
  have hAM (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 2 ≤ x/y + y/x := by
    have h : 2*(x*y) ≤ x^2+y^2 := by nlinarith only [sq_nonneg (x-y)]
    calc
      _ ≤ (x^2+y^2)/(x*y) := (le_div_iff₀ (mul_pos hx hy)).2 h
      _ = _ := by field_simp [hx.ne',hy.ne'] <;> ring
  have h1 := mul_le_mul_of_nonneg_right (hAM b c hb hc) hda0
  have h2 := mul_le_mul_of_nonneg_right (hAM a c ha hc) hdb0
  have h3 := mul_le_mul_of_nonneg_right (hAM a b ha hb) hdc0
  simp only [add_mul] at h1 h2 h3
  linarith only [hA,hB,hC,h1,h2,h3]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
