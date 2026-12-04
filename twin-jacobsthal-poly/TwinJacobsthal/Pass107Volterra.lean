import TwinJacobsthal.Pass107Integral

namespace TwinJacobsthal.Pass107
open Set MeasureTheory Filter
noncomputable section

def node (i : ℕ) : ℝ := (i:ℝ)/32

private theorem node_succ (i : ℕ) : node (i+1)=node i+1/32 := by unfold node; push_cast; ring

private theorem cell_integral {E : ℝ → ℝ} (hint : ∀ a b, IntervalIntegrable E volume a b)
    {i : ℕ} {B : ℝ} (h : ∀ x∈Icc (node i) (node (i+1)), E x≤B) :
    (∫ u in node i..node (i+1),E u)≤B/32 := by
  have hh := intervalIntegral.integral_mono_on (show node i≤node (i+1) by rw [node_succ]; linarith)
    (hint ..) (g:=fun _ => B) intervalIntegrable_const h
  rw [intervalIntegral.integral_const,node_succ] at hh
  simp only [smul_eq_mul] at hh
  rw [node_succ]; linarith only [hh]

/-- A positive Volterra comparison on 160 closed intervals. The current cell's
supremum is absorbed on the left, so jumps of the arithmetic CDF are allowed. -/
theorem stability (allowance : ℕ → ℝ)
    (seed0 : ∀ {i : ℕ}, (i < 32) → allowance i=357/1000000)
    (seed1 : ∀ {i : ℕ}, (32 ≤ i) → (i < 64) → allowance i=2251/1000000)
    (allowance_step : ∀ {i : ℕ}, (64 ≤ i) → (i < 160) →
      32*(1151/1000000)+(∑ j ∈ Finset.range i,allowance j)+2*(∑ j ∈ Finset.range 32,allowance (i-32+j))+3*allowance i ≤ (i:ℝ)*allowance i)
    {E : ℝ → ℝ} (hn : ∀ x,0≤E x)
    (hint : ∀ a b, IntervalIntegrable E volume a b)
    (hbound : ∀ x∈Icc (0:ℝ) 5,E x≤2)
    (h0 : ∀ x∈Icc (0:ℝ) 1,E x≤357/1000000)
    (h1 : ∀ x∈Icc (1:ℝ) 2,E x≤2251/1000000)
    (hres : ∀ x∈Icc (2:ℝ) 5,x*E x≤1151/1000000+
      (∫ u in (0:ℝ)..x,E u)+2*(∫ u in (x-1)..x,E u)) :
    ∀ i<160,∀ x∈Icc (node i) (node (i+1)),E x≤allowance i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hiR : (i:ℝ)≤159 := by exact_mod_cast (show i≤159 by omega)
    by_cases hsmall : i<32
    · intro x hx; rw [seed0 hsmall]
      apply h0 _; have hh := hx.2; rw [node_succ] at hh
      have hr : (i:ℝ)≤31 := by exact_mod_cast (show i≤31 by omega)
      exact ⟨(by unfold node; positivity : 0≤node i).trans hx.1,by unfold node at hh; linarith⟩
    by_cases hmid : i<64
    · intro x hx; rw [seed1 (by omega) hmid]
      apply h1 _; have hh := hx.2; rw [node_succ] at hh
      have hr : (32:ℝ) ≤ i := by exact_mod_cast (show 32 ≤ i by omega)
      have hr' : (i:ℝ)≤63 := by exact_mod_cast (show i≤63 by omega)
      have hl := hx.1; unfold node at hh hl; constructor <;> linarith
    let a := node i
    let b := node (i+1)
    have hr : (64:ℝ) ≤ i := by exact_mod_cast (show 64 ≤ i by omega)
    have ha : 2≤a := by dsimp [a,node]; linarith
    have hb : b≤5 := by change node (i+1)≤5; rw [node_succ]; unfold node; linarith
    have hab : a≤b := by change node i≤node (i+1); rw [node_succ]; linarith
    let S := E '' Icc a b
    let M := sSup S
    have bounded : BddAbove S := ⟨2,by rintro _ ⟨x,hx,rfl⟩; exact hbound x ⟨by linarith [hx.1],hx.2.trans hb⟩⟩
    have member (x : ℝ) (hx : x∈Icc a b) : E x≤M := le_csSup bounded ⟨x,hx,rfl⟩
    have cur := cell_integral hint member
    have previous (s k : ℕ) (hsk : s+k ≤ i) :
        (∫ u in node s..node (s+k),E u)≤(∑ j ∈ Finset.range k,allowance (s+j))/32 := by
      induction k with
      | zero => simp
      | succ k ih' =>
        have prv := ih' (by omega)
        have nxt := cell_integral hint (ih (s+k) (by omega) (by omega))
        have sum := intervalIntegral.integral_add_adjacent_intervals (hint (node s) (node (s+k))) (hint (node (s+k)) (node (s+k+1)))
        rw [Nat.add_succ,←sum,Finset.sum_range_succ]; linarith only [prv,nxt]
    have full := previous 0 i (by omega)
    simp only [Nat.zero_add,show node 0=0 by norm_num [node]] at full
    have past := previous (i-32) 32 (by omega)
    rw [Nat.sub_add_cancel (by omega : 32 ≤ i)] at past
    have lag : node (i-32)=a-1 := by dsimp [node,a]; rw [Nat.cast_sub (by omega : 32 ≤ i)]; push_cast; ring
    rw [lag] at past
    let c := 32*(1151/1000000:ℝ)+(∑ j ∈ Finset.range i,allowance j)+2*(∑ j ∈ Finset.range 32,allowance (i-32+j))
    have all (x : ℝ) (hx : x∈Icc a b) : E x≤(c+3*M)/(i:ℝ) := by
      have H := hres x ⟨ha.trans hx.1,hx.2.trans hb⟩
      have pos : ∀ {μ : Measure ℝ},0≤ᵐ[μ] E := fun {_} => Eventually.of_forall hn
      have A := intervalIntegral.integral_mono_interval (c:=(0:ℝ)) (a:=(0:ℝ)) (b:=x) (d:=b)
        le_rfl (by linarith [hx.1]) hx.2 pos (hint ..)
      have B := intervalIntegral.integral_mono_interval (c:=a-1) (a:=x-1) (b:=x) (d:=b)
        (by linarith [hx.1]) (by linarith) hx.2 pos (hint ..)
      have A' := intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)
      have B' := intervalIntegral.integral_add_adjacent_intervals (hint (a-1) a) (hint a b)
      have ax := mul_le_mul_of_nonneg_right hx.1 (hn x)
      change (∫ u in (0:ℝ)..a,E u)≤_ at full
      change (∫ u in (a-1)..a,E u)≤_ at past
      change (∫ u in a..b,E u)≤M/32 at cur
      apply (le_div_iff₀ (by linarith : 0<(i:ℝ))).mpr
      change (i:ℝ)/32*E x≤x*E x at ax
      dsimp [c]
      linarith only [ax,H,A,B,A',B',full,past,cur]
    have m := csSup_le (s:=S) (show S.Nonempty from ⟨E a,a,⟨le_rfl,hab⟩,rfl⟩) (by
      rintro _ ⟨x,hx,rfl⟩; exact all x hx)
    change M≤(c+3*M)/(i:ℝ) at m
    have hmul := (le_div_iff₀ (by linarith : 0<(i:ℝ))).mp m
    have step := allowance_step (by omega : 64 ≤ i) hi
    change c+3*allowance i≤(i:ℝ)*allowance i at step
    have hm : M≤allowance i := by
      apply le_of_mul_le_mul_left _ (show 0<(i:ℝ)-3 by linarith)
      linarith only [hmul,step]
    exact fun x hx => (member x hx).trans hm

end
end TwinJacobsthal.Pass107
