import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Kusmin-Landau first-derivative exponential sum inequality.
    For any `a < b`, `0 < λ ≤ 1/2`, and `f : ℝ → ℝ` with monotonic difference `λ ≤ f(n+1) - f(n) ≤ 1 - λ`,
    `‖∑_{n=a+1}^b exp(2πi f(n))‖ ≤ C / λ` (sharp constant `C = 2/π ≈ 0.63662`). -/
def B23WeylVanDerCorputBProcessBound (C : ℝ) : Prop :=
  ∀ (a b : ℤ) (lam : ℝ) (f : ℤ → ℝ),
    a < b → 0 < lam → lam ≤ 1 / 2 →
    (∀ n : ℤ, a < n → n < b → lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam) →
    (∀ n : ℤ, a < n → n + 1 < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) →
    ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * Complex.I * (f n : ℂ))‖ ≤ C / lam

end SharpBounds

namespace SharpBounds
private noncomputable def unit (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

private theorem unit_norm (t : ℝ) : ‖unit t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

private noncomputable def cotHalf (t : ℝ) : ℝ := Real.cos t / (2 * Real.sin t)

private noncomputable def weight (t : ℝ) : ℂ := 1/2 + (cotHalf t : ℂ)*Complex.I

private theorem reciprocalChord (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi) :
    (1-unit (2*t))*weight t = 1 := by
  have hs : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht ht').ne'
  have sq := Real.sin_sq_add_cos_sq t
  unfold unit weight cotHalf
  rw [Complex.exp_ofReal_mul_I, Real.cos_two_mul, Real.sin_two_mul]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; norm_num]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
      Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      Complex.one_re,Complex.one_im,zero_mul,mul_zero,mul_one,one_mul,sub_zero,zero_sub,
      zero_add,add_zero]
  · field_simp
    nlinarith only [sq, congrArg (fun x => x * Real.sin t) sq]
  · field_simp
    nlinarith only [sq, congrArg (fun x => x * Real.cos t) sq]

private theorem cotHalfReverse {s t : ℝ} (hs : 0 < s) (ht : t < Real.pi) (hst : s ≤ t) :
    cotHalf t ≤ cotHalf s := by
  unfold cotHalf
  have sn := Real.sin_pos_of_pos_of_lt_pi hs (hst.trans_lt ht)
  have tn := Real.sin_pos_of_pos_of_lt_pi (hs.trans_le hst) ht
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have d := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤t-s by linarith) (show t-s≤Real.pi by linarith)
  rw [Real.sin_sub] at d
  linarith

private theorem normWeights (t : ℝ) (ht : 0 < t) (ht' : t < Real.pi) :
    ‖weight t‖ = 1/(2 * Real.sin t) ∧ ‖1-weight t‖ = 1/(2 * Real.sin t) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have hsub : weight t - unit (2*t)*weight t = 1 := by
    simpa only [sub_mul,one_mul] using reciprocalChord t ht ht'
  have e : 1-weight t = -(unit (2*t) * weight t) := by linear_combination -hsub
  have chord : ‖1-unit (2*t)‖ = 2*Real.sin t := by
    rw [norm_sub_rev]
    have h := Complex.norm_exp_I_mul_ofReal_sub_one (2*t)
    simpa [unit,mul_comm Complex.I,Real.norm_eq_abs,abs_of_nonneg hs.le] using h
  have w := congrArg (fun z : ℂ => ‖z‖) (reciprocalChord t ht ht')
  rw [norm_mul,chord,norm_one] at w
  have hn : ‖weight t‖ = 1/(2*Real.sin t) := by
    apply (eq_div_iff (by positivity)).2
    simpa only [mul_comm] using w
  exact ⟨hn,by rw [e,norm_neg,norm_mul,unit_norm,one_mul,hn]⟩

private theorem diffWeight {s t : ℝ} (hs : 0 < s) (ht : t < Real.pi) (hst : s ≤ t) :
    ‖weight t - weight s‖ = cotHalf s - cotHalf t := by
  have h : weight t - weight s = ((cotHalf t - cotHalf s : ℝ):ℂ)*Complex.I := by
    unfold weight
    push_cast
    ring
  rw [h,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (cotHalfReverse hs ht hst))]
  ring

private theorem telescope (u w : ℕ → ℂ) (n : ℕ)
    (h : ∀ k ≤ n, (u k-u (k+1))*w k = u k) :
    (∑ k ∈ Finset.range (n+2), u k) =
    w 0*u 0 + (1-w n)*u (n+1) + ∑ k ∈ Finset.range n, (w (k+1)-w k)*u (k+1) := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,add_zero]
    have h0 := h 0 (by omega)
    linear_combination -h0
  | succ n ih =>
    rw [show n+1+2 = (n+2)+1 by omega,Finset.sum_range_succ, ih (fun k hk => h k (by omega)),
      Finset.sum_range_succ]
    have hn := h (n+1) (by omega)
    linear_combination -hn

private theorem variation (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f k-f (k+1))) = f 0-f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

private theorem boundWeights (u : ℕ → ℂ) (t : ℕ → ℝ) (τ : ℝ) (n : ℕ)
    (hτ : 0 < τ) (hmid : τ ≤ Real.pi/2)
    (ht : ∀ k ≤ n, τ ≤ t k ∧ t k ≤ Real.pi-τ)
    (hm : ∀ k < n, t k ≤ t (k+1))
    (hu : ∀ k, ‖u k‖ = 1)
    (he : ∀ k ≤ n, u (k+1) = u k*unit (2*t k)) :
    ‖∑ k ∈ Finset.range (n+2), u k‖ ≤ 1/Real.sin τ + 2*cotHalf τ := by
  have hp (k) (hk : k≤n) : 0<t k := hτ.trans_le (ht k hk).1
  have hp' (k) (hk : k≤n) : t k<Real.pi := by linarith [(ht k hk).2]
  have hteles (k) (hk:k≤n) : (u k-u (k+1))*weight (t k) = u k := by
    let g := unit (2*t k)
    rw [he k hk]
    calc
      _ = u k*((1-g)*weight (t k)) := by dsimp [g]; ring
      _ = _ := by rw [reciprocalChord _ (hp k hk) (hp' k hk),mul_one]
  have lowSin (k) (hk:k≤n) : Real.sin τ ≤ Real.sin (t k) := by
    by_cases e : t k ≤ Real.pi/2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) e (ht k hk).1
    · rw [← Real.sin_pi_sub (t k)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [(ht k hk).2])
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτ (by linarith)
  have end0 := (normWeights _ (hp 0 (by omega)) (hp' 0 (by omega))).1
  have endN := (normWeights _ (hp n le_rfl) (hp' n le_rfl)).2
  have denom (k) (hk:k≤n) : 1/(2*Real.sin (t k)) ≤ 1/(2*Real.sin τ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [lowSin k hk])
  rw [telescope u (fun k => weight (t k)) n hteles]
  have val : (∑ k ∈ Finset.range n, ‖(weight (t (k+1))-weight (t k))*u (k+1)‖) =
      cotHalf (t 0)-cotHalf (t n) := by
    calc
      _ = ∑ k ∈ Finset.range n, (cotHalf (t k)-cotHalf (t (k+1))) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp hk
        rw [norm_mul,hu, mul_one,diffWeight (hp k (by omega)) (hp' (k+1) (by omega)) (hm k hkn)]
      _ = _ := variation (fun k => cotHalf (t k)) n
  have hlo := cotHalfReverse hτ (hp' 0 (by omega)) (ht 0 (by omega)).1
  have hhi := cotHalfReverse (hp n le_rfl) (show Real.pi-τ < Real.pi by linarith) (ht n le_rfl).2
  have href : cotHalf (Real.pi-τ) = -cotHalf τ := by
    simp [cotHalf,Real.cos_pi_sub,Real.sin_pi_sub,neg_div]
  rw [href] at hhi
  have hsum := norm_sum_le (Finset.range n) (fun k => (weight (t (k+1))-weight (t k))*u (k+1))
  rw [val] at hsum
  apply (norm_add_le _ _).trans
  have hpair := norm_add_le (weight (t 0)*u 0) ((1-weight (t n))*u (n+1))
  rw [norm_mul, norm_mul, hu, hu, mul_one, mul_one,end0,endN] at hpair
  have htwo : 1/(2*Real.sin τ) + 1/(2*Real.sin τ) = 1/Real.sin τ := by field_simp; ring
  linarith only [hpair,hsum,denom 0 (by omega),denom n le_rfl,hlo,hhi,htwo]

private theorem halfAngleCap (τ : ℝ) (ht : 0 < τ) (ht' : τ ≤ Real.pi/2) :
    1 / Real.sin τ + 2*cotHalf τ ≤ 2 / τ := by
  have hq : 0 < τ/2 := by linarith
  have hq' : τ/2 < Real.pi/2 := by linarith [Real.pi_pos]
  have s := Real.sin_pos_of_pos_of_lt_pi hq (by linarith)
  have c := Real.cos_pos_of_mem_Ioo (x:=τ/2) ⟨by linarith, hq'⟩
  have d : 1/Real.sin τ + 2*cotHalf τ = Real.cos (τ/2)/Real.sin (τ/2) := by
    unfold cotHalf
    rw [show τ=2*(τ/2) by ring,Real.sin_two_mul,Real.cos_two_mul]
    ring_nf
    field_simp <;> nlinarith [Real.sin_sq_add_cos_sq (τ/2)]
  rw [d]
  have tg := Real.le_tan hq.le hq'
  rw [Real.tan_eq_sin_div_cos] at tg
  apply (div_le_div_iff₀ s ht).2
  have ht0 := (le_div_iff₀ c).1 tg
  linarith

set_option maxHeartbeats 800000 in
theorem target_bound : B23WeylVanDerCorputBProcessBound (636619773 / 1000000000) := by
  intro a b lam f ab lp lh hd hm
  let N := (b-a).toNat
  let A (k : ℕ) := a+1+(k:ℤ)
  let u (k : ℕ) := unit (2 * Real.pi * f (A k))
  have per (k : ℕ) : ‖u k‖ = 1 := unit_norm _
  have ally : b-a = (N:ℤ) := by dsimp [N]; omega
  let e : ℕ ↪ ℤ := ⟨A,by intro x y hh; dsimp [A] at hh; omega⟩
  have idx : (Finset.range N).map e = Finset.Ioc a b := by
    ext x
    simp only [Finset.mem_map,Finset.mem_range,Finset.mem_Ioc]
    change (∃ i : ℕ, i<N ∧ A i = x) ↔ a < x ∧ x ≤ b
    dsimp [A]
    constructor
    · rintro ⟨i,hi,rfl⟩
      omega
    · intro h
      exact ⟨(x-a-1).toNat,by omega,by omega⟩
  rw [← idx,Finset.sum_map]
  change ‖∑ n ∈ Finset.range N, Complex.exp (2*Real.pi*Complex.I*(f (A n):ℂ))‖ ≤ _
  have calcU (k : ℕ) : Complex.exp (2*Real.pi*Complex.I*(f (A k):ℂ)) = u k := by
    dsimp [u,unit]
    congr 1
    push_cast
    ring
  simp_rw [calcU]
  have num : 2/Real.pi ≤ (636619773/1000000000 : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith only [Real.pi_gt_d20]
  by_cases one : N = 1
  · rw [one,Finset.sum_range_one,per]
    apply (le_div_iff₀ lp).2
    linarith
  · obtain ⟨n,hn⟩ : ∃ n : ℕ, N=n+2 := ⟨N-2,by omega⟩
    let τ := Real.pi*lam
    let t (k : ℕ) := Real.pi*(f (A (k+1))-f (A k))
    have τp : 0 < τ := by dsimp [τ]; positivity
    have τh : τ ≤ Real.pi/2 := by dsimp [τ]; nlinarith only [mul_le_mul_of_nonneg_left lh Real.pi_pos.le]
    have bounds (k) (hk:k≤n) : τ≤t k ∧ t k≤Real.pi-τ := by
      have trg := hd (A k) (by dsimp [A]; omega) (by dsimp [A]; omega)
      have step : A (k+1) = A k + 1 := by dsimp [A]; omega
      dsimp [t,τ]
      rw [step]
      exact ⟨mul_le_mul_of_nonneg_left trg.1 Real.pi_pos.le,by nlinarith only [mul_le_mul_of_nonneg_left trg.2 Real.pi_pos.le]⟩
    have mono (k) (hk:k<n) : t k ≤ t (k+1) := by
      have r := hm (A k) (by dsimp [A]; omega) (by dsimp [A]; omega)
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      have st (j : ℕ) : A (j+1) = A j + 1 := by dsimp [A]; omega
      rw [st (k+1),st k]
      simpa only [add_assoc, show (1+1:ℤ)=2 by norm_num] using r
    have step (k) (_:k≤n) : u (k+1) = u k * unit (2*t k) := by
      dsimp [u,unit,t]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hn]
    apply (boundWeights u t τ n τp τh bounds mono per step).trans
    apply (halfAngleCap τ τp τh).trans
    dsimp [τ]
    rw [← div_div]
    exact div_le_div_of_nonneg_right num lp.le
end SharpBounds

#print axioms SharpBounds.target_bound
