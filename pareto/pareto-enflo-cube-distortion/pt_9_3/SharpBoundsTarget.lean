import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Enflo Cube Distortion Frontier: Dimension m vs. c_2(Q_m) = √m -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 1 < y ∧ ∃ (m : ℕ), 2 ≤ m ∧ x ≤ (m : ℝ) ∧ ∀ (f : (Fin m → Bool) → (Fin m → ℝ)) (s D : ℝ), 0 < s → 0 < D → (∀ u v : Fin m → Bool, let dH := ((Finset.univ.filter (fun i => u i ≠ v i)).card : ℝ); s ^ 2 * dH ^ 2 ≤ (∑ j, (f u j - f v j) ^ 2) ∧ (∑ j, (f u j - f v j) ^ 2) ≤ (D * s) ^ 2 * dH ^ 2) → y ≤ D

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

/- @donor: enflo-hypercube-quadrilateral-inequality | Sums of squared antipodal distances on a Boolean cube are bounded by the sum over single-coordinate edges. -/

private def opposite {n : ℕ} (u : Fin n → Bool) : Fin n → Bool :=
  fun j => !u j

private def flip {n : ℕ} (i : Fin n) (u : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i then !u j else u j

private theorem opposite_cons {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    opposite (Fin.cons b u) = Fin.cons (!b) (opposite u) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [opposite]

private theorem flip_cons_zero {n : ℕ} (b : Bool) (u : Fin n → Bool) :
    flip 0 (Fin.cons b u) = Fin.cons (!b) u := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [flip]

private theorem flip_cons_succ {n : ℕ} (i : Fin n) (b : Bool) (u : Fin n → Bool) :
    flip i.succ (Fin.cons b u) = Fin.cons b (flip i u) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [flip, (Fin.succ_ne_zero i).symm]
  · simp [flip]

private theorem cube_sum_cons {n : ℕ} (g : (Fin (n+1) → Bool) → ℝ) :
    ∑ u, g u = ∑ u : Fin n → Bool, (g (Fin.cons false u) + g (Fin.cons true u)) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  calc
    _ = ∑ p : Bool × (Fin n → Bool), g (e p) := (Fintype.sum_equiv e (fun p => g (e p)) g (by simp)).symm
    _ = ∑ u : Fin n → Bool, ∑ b : Bool, g (Fin.cons b u) := by
      rw [Fintype.sum_prod_type_right]
      rfl
    _ = _ := by simp [Fintype.sum_bool, add_comm]

private theorem cube_sum_opposite {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ u, g (opposite u) = ∑ u, g u := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := opposite
      invFun := opposite
      left_inv := fun u => by ext j; simp [opposite]
      right_inv := fun u => by ext j; simp [opposite] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

set_option maxHeartbeats 500000 in
private theorem scalar_cube_energy {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ u, (f u - f (opposite u))^2) ≤ ∑ u, ∑ i : Fin n, (f u - f (flip i u))^2 := by
  classical
  induction n with
  | zero =>
    have h (u : Fin 0 → Bool) : opposite u = u := Subsingleton.elim _ _
    simp [h]
  | succ n ih =>
    let f₀ := fun u : Fin n → Bool => f (Fin.cons false u)
    let f₁ := fun u : Fin n → Bool => f (Fin.cons true u)
    let head := fun u : Fin n → Bool => (f₀ u-f₁ u)^2
    let d₀ := fun u : Fin n → Bool => (f₀ u-f₀ (opposite u))^2
    let d₁ := fun u : Fin n → Bool => (f₁ u-f₁ (opposite u))^2
    let e₀ := fun u : Fin n → Bool => ∑ i : Fin n, (f₀ u-f₀ (flip i u))^2
    let e₁ := fun u : Fin n → Bool => ∑ i : Fin n, (f₁ u-f₁ (flip i u))^2
    have h₀ : (∑ u, d₀ u) ≤ ∑ u, e₀ u := ih f₀
    have h₁ : (∑ u, d₁ u) ≤ ∑ u, e₁ u := ih f₁
    calc
      _ = ∑ u : Fin n → Bool, ((f₀ u-f₁ (opposite u))^2+(f₁ u-f₀ (opposite u))^2) := by
        rw [cube_sum_cons]; simp [f₀,f₁,opposite_cons]
      _ ≤ ∑ u, (d₀ u+d₁ u+(head u+head (opposite u))) := by
        apply Finset.sum_le_sum
        intro u hu
        dsimp [d₀,d₁,head]
        nlinarith only [sq_nonneg (f₀ u + f₁ (opposite u) - f₁ u - f₀ (opposite u))]
      _ = ((∑ u, d₀ u)+(∑ u,d₁ u)) + ((∑ u,head u)+(∑ u,head u)) := by
        simp [Finset.sum_add_distrib, cube_sum_opposite]
      _ ≤ ((∑ u,e₀ u)+(∑ u,e₁ u)) + ((∑ u,head u)+(∑ u,head u)) :=
        add_le_add (add_le_add h₀ h₁) le_rfl
      _ = _ := by
        rw [cube_sum_cons]
        simp only [Fin.sum_univ_succ, flip_cons_zero, flip_cons_succ,
          Bool.not_false, Bool.not_true]
        change _ = ∑ u : Fin n → Bool, (head u + e₀ u + ((f₁ u-f₀ u)^2+e₁ u))
        have hh (u : Fin n → Bool) : (f₁ u-f₀ u)^2 = head u := by dsimp [head]; ring
        simp only [hh,Finset.sum_add_distrib]
        ring

example : (∑ u : Fin 1 → Bool, ((if u 0 then (1:ℝ) else 0) -
    (if (opposite u) 0 then (1:ℝ) else 0))^2) ≤
    ∑ u : Fin 1 → Bool, ∑ i : Fin 1, ((if u 0 then (1:ℝ) else 0) -
    (if (flip i u) 0 then (1:ℝ) else 0))^2 :=
  scalar_cube_energy (fun u => if u 0 then 1 else 0)

/- @end_donor -/

private theorem hamming_opposite {n : ℕ} (u : Fin n → Bool) :
    (Finset.univ.filter (fun i => u i ≠ opposite u i)).card = n := by
  have h : ∀ i : Fin n, u i ≠ opposite u i := by
    intro i; cases h : u i <;> simp [opposite,h]
  simp [h]

private theorem hamming_flip {n : ℕ} (i : Fin n) (u : Fin n → Bool) :
    (Finset.univ.filter (fun j => u j ≠ flip i u j)).card = 1 := by
  have h : Finset.univ.filter (fun j => u j ≠ flip i u j) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      cases hb : u i <;> simp [flip,hb]
    · simp [flip,h]
  rw [h,Finset.card_singleton]

private theorem cube_distortion_lower {m : ℕ} (hm : 0 < m)
    (f : (Fin m → Bool) → (Fin m → ℝ)) {s D : ℝ} (hs : 0 < s)
    (h : ∀ u v : Fin m → Bool,
      let dH := ((Finset.univ.filter (fun i => u i ≠ v i)).card : ℝ)
      s ^ 2 * dH ^ 2 ≤ (∑ j, (f u j - f v j) ^ 2) ∧
      (∑ j, (f u j - f v j) ^ 2) ≤ (D * s) ^ 2 * dH ^ 2) :
    (m : ℝ) ≤ D^2 := by
  classical
  have lower (u : Fin m → Bool) : s^2*(m:ℝ)^2 ≤ ∑ j, (f u j - f (opposite u) j)^2 := by
    simpa only [hamming_opposite] using (h u (opposite u)).1
  have upper (u : Fin m → Bool) (i : Fin m) :
      (∑ j, (f u j-f (flip i u) j)^2) ≤ (D*s)^2 := by
    simpa only [hamming_flip, Nat.cast_one, one_pow, mul_one] using (h u (flip i u)).2
  have energy :
      (∑ u, ∑ j, (f u j-f (opposite u) j)^2) ≤ ∑ u, ∑ i : Fin m, ∑ j, (f u j-f (flip i u) j)^2 := by
    rw [Finset.sum_comm]
    have hr :
        (∑ j, ∑ u, ∑ i : Fin m, (f u j-f (flip i u) j)^2) =
        ∑ u, ∑ i : Fin m, ∑ j, (f u j-f (flip i u) j)^2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
    rw [← hr]
    exact Finset.sum_le_sum (fun j _ => scalar_cube_energy (fun u => f u j))
  have hbounded :
      (∑ _u : Fin m → Bool, s^2*(m:ℝ)^2) ≤ ∑ _u : Fin m → Bool, ∑ _i : Fin m, (D*s)^2 :=
    (Finset.sum_le_sum (fun u _ => lower u)).trans <|
      energy.trans (Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun i _ => upper u i)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hbounded
  have hcard : 0 < (Fintype.card (Fin m → Bool):ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin m → Bool))
  have hsq := (mul_le_mul_iff_right₀ hcard).mp hbounded
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)*s^2 by positivity)).mp
  calc
    _ = s^2*(m:ℝ)^2 := by ring
    _ ≤ (m:ℝ)*(D*s)^2 := hsq
    _ = _ := by ring

theorem target_point : pareto_pred (9 : ℝ) (3 : ℝ) := by
  refine ⟨by norm_num,by norm_num,9,by decide,le_rfl,?_⟩
  intro f s D hs hD h
  have hb := cube_distortion_lower (m := 9) (by decide) f hs h
  norm_num at hb
  by_contra! hlt
  have hsmall : D^2 < (3:ℝ)^2 := by gcongr
  norm_num at hsmall
  linarith

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
