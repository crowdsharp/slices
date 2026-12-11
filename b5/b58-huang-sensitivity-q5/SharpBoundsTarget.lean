import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b58-huang-sensitivity-q5/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Huang's Sensitivity Theorem (2019) on the `5`-Cube `Q_5`:
    every subset `S ⊆ (Fin 5 → Bool)` of size `17` has a vertex with at least `C` neighbors inside `S`
    (exact `⌈√5⌉`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Fin 5 → Bool),
    S.card = 17 →
    ∃ x ∈ S, C ≤ ((Finset.univ.filter (fun i : Fin 5 => Function.update x i (!x i) ∈ S)).card : ℝ)

private abbrev Vertex (n : ℕ) := Fin n → Bool

private def cubeAction : (n : ℕ) → (Vertex n → ℝ) → Vertex n → ℝ
  | 0, _, _ => 0
  | n+1, f, x =>
    if x 0 then f (Fin.cons false (Fin.tail x)) -
      cubeAction n (fun y => f (Fin.cons true y)) (Fin.tail x)
    else cubeAction n (fun y => f (Fin.cons false y)) (Fin.tail x) +
      f (Fin.cons true (Fin.tail x))

private theorem action_false {n : ℕ} (f : Vertex (n+1) → ℝ) (x : Vertex n) :
    cubeAction (n+1) f (Fin.cons false x) =
      cubeAction n (fun y => f (Fin.cons false y)) x + f (Fin.cons true x) := by
  simp only [cubeAction,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false]

private theorem action_true {n : ℕ} (f : Vertex (n+1) → ℝ) (x : Vertex n) :
    cubeAction (n+1) f (Fin.cons true x) =
      f (Fin.cons false x) - cubeAction n (fun y => f (Fin.cons true y)) x := by
  simp only [cubeAction,Fin.cons_zero,Fin.tail_cons,ite_true]

private theorem action_add (n : ℕ) (f g : Vertex n → ℝ) (x : Vertex n) :
    cubeAction n (fun y => f y+g y) x = cubeAction n f x + cubeAction n g x := by
  induction n with
  | zero => simp only [cubeAction,add_zero]
  | succ n ih =>
    nth_rw 1 2 3 [← Fin.cons_self_tail x]
    cases h : x 0 <;> simp only [action_false,action_true,ih] <;> ring

private theorem action_sub (n : ℕ) (f g : Vertex n → ℝ) (x : Vertex n) :
    cubeAction n (fun y => f y-g y) x = cubeAction n f x - cubeAction n g x := by
  induction n with
  | zero => simp only [cubeAction,sub_zero]
  | succ n ih =>
    nth_rw 1 2 3 [← Fin.cons_self_tail x]
    cases h : x 0 <;> simp only [action_false,action_true,ih] <;> ring

private theorem action_smul (n : ℕ) (c : ℝ) (f : Vertex n → ℝ) (x : Vertex n) :
    cubeAction n (fun y => c*f y) x = c*cubeAction n f x := by
  induction n with
  | zero => simp only [cubeAction,mul_zero]
  | succ n ih =>
    nth_rw 1 2 [← Fin.cons_self_tail x]
    cases h : x 0 <;> simp only [action_false,action_true,ih] <;> ring

private theorem action_square (n : ℕ) (f : Vertex n → ℝ) (x : Vertex n) :
    cubeAction n (cubeAction n f) x = (n:ℝ)*f x := by
  induction n with
  | zero => simp only [cubeAction,Nat.cast_zero,zero_mul]
  | succ n ih =>
    nth_rw 1 2 [← Fin.cons_self_tail x]
    cases h : x 0 <;>
      simp only [action_false,action_true,action_add,action_sub,ih,Nat.cast_succ] <;> ring

private theorem action_abs_le (n : ℕ) (f : Vertex n → ℝ) (x : Vertex n) :
    |cubeAction n f x| ≤ ∑ i, |f (Function.update x i (!x i))| := by
  induction n with
  | zero => simp only [cubeAction,abs_zero,Fin.sum_univ_zero,le_rfl]
  | succ n ih =>
    generalize hv : Fin.tail x = v
    have hx : x = Fin.cons (x 0) v := by rw [← hv,Fin.cons_self_tail]
    nth_rw 1 2 3 [hx]
    cases h : x 0
    · simp only [action_false,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Bool.not_false,
        Fin.update_cons_zero,← Fin.cons_update]
      calc
        _ ≤ |cubeAction n (fun y => f (Fin.cons false y)) v|+|f (Fin.cons true v)| := abs_add_le _ _
        _ ≤ _ := by rw [add_comm]; exact add_le_add_right (ih _ _) _
    · simp only [action_true,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Bool.not_true,
        Fin.update_cons_zero,← Fin.cons_update]
      calc
        _ ≤ |f (Fin.cons false v)|+|cubeAction n (fun y => f (Fin.cons true y)) v| := by
          simpa only [sub_eq_add_neg,abs_neg] using
            (abs_add_le (f (Fin.cons false v)) (-cubeAction n (fun y => f (Fin.cons true y)) v))
        _ ≤ _ := add_le_add_right (ih _ _) _

private def eigVector {n : ℕ} (r : ℝ) (f : Vertex n → ℝ) (x : Vertex (n+1)) : ℝ :=
  if x 0 then r * f (Fin.tail x) - cubeAction n f (Fin.tail x) else f (Fin.tail x)

private theorem eig_false {n : ℕ} (r : ℝ) (f : Vertex n → ℝ) (x : Vertex n) :
    eigVector r f (Fin.cons false x) = f x := by
  simp only [eigVector,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false]

private theorem eig_true {n : ℕ} (r : ℝ) (f : Vertex n → ℝ) (x : Vertex n) :
    eigVector r f (Fin.cons true x) = r*f x-cubeAction n f x := by
  simp only [eigVector,Fin.cons_zero,Fin.tail_cons,ite_true]

private theorem eig_eigen {n : ℕ} (r : ℝ) (hr : r^2=(n:ℝ)+1)
    (f : Vertex n → ℝ) (x : Vertex (n+1)) :
    cubeAction (n+1) (eigVector r f) x = r*eigVector r f x := by
  nth_rw 1 2 [← Fin.cons_self_tail x]
  cases h : x 0 <;> simp only [action_false,action_true,eig_false,eig_true,action_sub,
    action_smul,action_square]
  · ring
  · linear_combination -f (Fin.tail x) * hr

private noncomputable def restriction {n : ℕ} (r : ℝ) (S : Finset (Vertex (n+1))) :
    (Vertex n → ℝ) →ₗ[ℝ] (↥S → ℝ) where
  toFun f x := eigVector r f x.val
  map_add' f g := by
    funext x
    change eigVector r (fun y => f y+g y) x.val = eigVector r f x.val+eigVector r g x.val
    unfold eigVector
    split <;> simp only [action_add] ; ring
  map_smul' c f := by
    funext x
    change eigVector r (fun y => c*f y) x.val = c*eigVector r f x.val
    unfold eigVector
    split <;> simp only [action_smul] ; ring

private theorem supported_eigenvector {n : ℕ} (S : Finset (Vertex (n+1)))
    (hS : S.card=2^n+1) (r : ℝ) :
    ∃ f : Vertex n → ℝ, f≠0 ∧ ∀ x ∉ S, eigVector r f x = 0 := by
  classical
  let L := restriction r Sᶜ
  have hni : ¬ Function.Injective L := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    change Module.finrank ℝ (Vertex n → ℝ) ≤
      Module.finrank ℝ (↥(Sᶜ : Finset (Vertex (n+1))) → ℝ) at h
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,Finset.card_compl,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,hS,pow_succ] at h
    have hp : 0 < (2:ℕ)^n := by positivity
    omega
  obtain ⟨a,b,he,hn⟩ := Function.not_injective_iff.mp hni
  refine ⟨a-b,sub_ne_zero.mpr hn,fun x hx => ?_⟩
  have hz : L (a-b)=0 := by rw [map_sub,he,sub_self]
  exact congrFun hz ⟨x,Finset.mem_compl.mpr hx⟩

private theorem cube_max_degree {n : ℕ} (S : Finset (Vertex (n+1))) (hS : S.card=2^n+1) :
    ∃ x ∈ S, Real.sqrt (n+1 : ℝ) ≤
      ((Finset.univ.filter (fun i => Function.update x i (!x i) ∈ S)).card : ℝ) := by
  classical
  let r := Real.sqrt (n+1 : ℝ)
  have hr : r^2=(n:ℝ)+1 := Real.sq_sqrt (by positivity)
  obtain ⟨u,hu,hoff⟩ := supported_eigenvector S hS r
  let f := eigVector r u
  have hne : f≠0 := by
    intro he
    apply hu
    funext x
    exact (eig_false r u x).symm.trans (congrFun he (Fin.cons false x))
  have hnz : ∃ z, f z≠0 := by
    by_contra h
    apply hne
    funext z
    by_contra hz
    exact h ⟨z,hz⟩
  obtain ⟨z,hz⟩ := hnz
  have hzS : z ∈ S := by
    by_contra h
    exact hz (hoff _ h)
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image S (fun y => |f y|) ⟨z,hzS⟩
  have hxpos : 0 < |f x| := (abs_pos.mpr hz).trans_le (hmax z hzS)
  let T := Finset.univ.filter (fun i => Function.update x i (!x i) ∈ S)
  have hsum : (∑ i, |f (Function.update x i (!x i))|) =
      ∑ i ∈ T, |f (Function.update x i (!x i))| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hi' : Function.update x i (!x i) ∉ S := by
      simpa only [T,Finset.mem_filter,Finset.mem_univ,true_and] using hi
    exact (congrArg abs (hoff _ hi')).trans abs_zero
  refine ⟨x,hx,(le_of_mul_le_mul_right ?_ hxpos)⟩
  have hb := action_abs_le (n+1) f x
  rw [show cubeAction (n+1) f x=r*f x from eig_eigen r hr u x,
    abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),hsum] at hb
  refine hb.trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  exact hmax _ (Finset.mem_filter.mp hi).2

theorem target_bound : target_pred (3) := by
  intro S hS
  obtain ⟨x,hx,hd⟩ := cube_max_degree (n:=4) S hS
  refine ⟨x,hx,?_⟩
  rw [show (↑(4:ℕ) : ℝ)+1 = 5 by norm_num] at hd
  have h : (2:ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  let D := (Finset.univ.filter (fun i : Fin 5 => Function.update x i (!x i) ∈ S)).card
  change Real.sqrt 5 ≤ (D:ℝ) at hd
  have hm : 3 ≤ D := by
    by_contra hn
    have hc : (D:ℝ) ≤ 2 := by exact_mod_cast (show D ≤ 2 by omega)
    exact (not_lt_of_ge (hd.trans hc)) h
  exact_mod_cast hm

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
