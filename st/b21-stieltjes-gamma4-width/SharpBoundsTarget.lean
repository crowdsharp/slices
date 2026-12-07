import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Archimedean
namespace SharpBounds

/-- Airtight Mathlib-bound spec: fourth Stieltjes constant `γ₄` lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21StieltjesGamma4WidthBound (W : ℝ) : Prop :=
  ∃ (γ₄ : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Finset.Icc 1 n, (Real.log (k : ℝ)) ^ 4 / (k : ℝ)) -
          (Real.log (n : ℝ)) ^ 5 / 5)
      Filter.atTop (nhds γ₄) ∧
    (lo : ℝ) ≤ γ₄ ∧ γ₄ ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds
namespace SharpBounds
open Filter Set
private noncomputable def f (j : ℕ) (x : ℝ) := (Real.log x)^(j+1)/x
private noncomputable def F (j : ℕ) (x : ℝ) := (Real.log x)^(j+2)/(j+2:ℕ)
private noncomputable def S (j n : ℕ) := (∑ k ∈ Finset.Icc 1 n, f j k) - F j n
private theorem primitive (j : ℕ) {x : ℝ} (hx : 0<x) : HasDerivAt (F j) (f j x) x := by
  unfold F f
  convert (((Real.hasDerivAt_log hx.ne').pow (j+2)).div_const ((j:ℝ)+2)) using 1 <;>
    simp [Nat.cast_add] <;> field_simp <;> ring
private theorem slope (j : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (f j) ((Real.log x)^j*((j+1:ℕ)-Real.log x)/x^2) x := by
  unfold f
  convert (((Real.hasDerivAt_log hx.ne').pow (j+1)).div (hasDerivAt_id x) hx.ne') using 1 <;> (try funext y) <;>
    simp [Pi.div_apply,Pi.mul_apply,Pi.pow_apply,id_eq,pow_succ,Nat.cast_add] <;> field_simp <;> ring
private theorem bracket (j N : ℕ) (hN : 1≤N) (hlog : (j+1:ℕ) ≤ Real.log N) :
    ∃ g : ℝ, Tendsto (S j) atTop (nhds g) ∧ S j N - f j N ≤ g ∧ g ≤ S j N := by
  have pos (x : ℝ) (h : (N:ℝ)≤x) : 0<x := lt_of_lt_of_le (by exact_mod_cast (show 0<N by omega)) h
  have anti : AntitoneOn (f j) (Ici (N:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun x hx => (slope j (pos x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (slope j (pos x (interior_subset hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : (N:ℝ)≤x := interior_subset hx
      rw [(slope j (pos x hx')).deriv]
      have hl := hlog.trans (Real.log_le_log (pos _ le_rfl) hx')
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (pow_nonneg (by have := Nat.cast_nonneg (α:=ℝ) (j+1); linarith) _) (sub_nonpos.mpr hl)) (sq_nonneg _)
  have step (n : ℕ) (hn : N≤n) :
      S j (n+1) ≤ S j n ∧ S j n - f j n ≤ S j (n+1) - f j (n+1) := by
    have hnr : (N:ℝ)≤n := by exact_mod_cast hn
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (F j) (f j) (a:=(n:ℝ)) (b:=(n:ℝ)+1) (by linarith)
      (fun x hx => (primitive j (pos x (hnr.trans hx.1))).continuousAt.continuousWithinAt)
      (fun x hx => primitive j (pos x (hnr.trans hx.1.le)))
    have ha := anti hnr (hnr.trans hc.1.le) hc.1.le
    have hb := anti (hnr.trans hc.1.le) (hnr.trans (by linarith : (n:ℝ)≤n+1)) hc.2.le
    simp only [add_sub_cancel_left,div_one] at he
    simp only [S,Finset.sum_Icc_succ_top (by omega : 1≤n+1),Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  let seq (i : ℕ) := S j (i+N)
  have down : Antitone seq := antitone_nat_of_succ_le (fun i => by simpa [seq,Nat.add_right_comm] using (step (i+N) (by omega)).1)
  have up : Monotone (fun i : ℕ => S j (i+N)-f j ((i+N:ℕ):ℝ)) := monotone_nat_of_le_succ (fun i => by simpa only [Nat.succ_eq_add_one,Nat.add_right_comm i 1 N,Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using (step (i+N) (by omega)).2)
  have lower (i : ℕ) : S j N - f j N ≤ seq i := by
    have h := up (Nat.zero_le i)
    simp only [zero_add] at h
    have hp : 0 ≤ f j ((i+N:ℕ):ℝ) := by
      unfold f
      apply div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤ i+N by omega))) _) (Nat.cast_nonneg _)
    dsimp [seq]
    linarith
  have bd : BddBelow (range seq) := ⟨_, by rintro _ ⟨i,rfl⟩; exact lower i⟩
  refine ⟨⨅ i, seq i,(tendsto_add_atTop_iff_nat N).mp (tendsto_atTop_ciInf down bd),le_ciInf lower,?_⟩
  simpa [seq] using (ciInf_le bd 0)
private theorem grid (a g e : ℝ) (hl : a-e ≤ g) (hu : g ≤ a) (he : e ≤ 1/1000000000000) :
    ∃ l h : ℚ, (l:ℝ) ≤ g ∧ g ≤ (h:ℝ) ∧ (h:ℝ)-(l:ℝ) ≤ 1/500000000000 := by
  let z : ℤ := ⌊1000000000000*a⌋
  have zlo : (z:ℝ) ≤ 1000000000000*a := Int.floor_le _
  have zhi := Int.lt_floor_add_one (1000000000000*a)
  change 1000000000000*a < (z:ℝ)+1 at zhi
  refine ⟨((z:ℚ)-1)/1000000000000,((z:ℚ)+1)/1000000000000,?_,?_,?_⟩ <;> push_cast <;> linarith
theorem target_bound : B21StieltjesGamma4WidthBound (1/500000000000) := by
  let N : ℕ := 10^32
  have h10 : 1 ≤ Real.log 10 := (Real.le_log_iff_exp_le (by norm_num)).mpr (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hN : Real.log (N:ℝ) = 32*Real.log 10 := by
    change Real.log (((10:ℕ)^32:ℕ):ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    norm_num
  obtain ⟨g,hg,hl,hu⟩ := bracket 3 N (by decide) (by rw [hN]; norm_num; linarith)
  have bound : f 3 N ≤ 1/1000000000000 := by
    unfold f
    have le288 : Real.log (N:ℝ) ≤ 288 := by rw [hN]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
    have hpow := pow_le_pow_left₀ (by rw [hN]; positivity : 0≤Real.log (N:ℝ)) le288 (3+1)
    apply (div_le_iff₀ (by norm_num [N] : 0<(N:ℝ))).mpr
    norm_num [N] at hpow ⊢ <;> linarith
  obtain ⟨l,h,cert⟩ := grid _ _ _ hl hu bound
  exact ⟨g,l,h,by
    apply hg.congr'
    filter_upwards [Filter.Eventually.of_forall (fun _ : ℕ => True.intro)] with n _
    norm_num [S,F,f],cert⟩
end SharpBounds
#print axioms SharpBounds.target_bound
