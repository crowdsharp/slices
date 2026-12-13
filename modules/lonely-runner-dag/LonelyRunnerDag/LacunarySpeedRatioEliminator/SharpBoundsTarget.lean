import LonelyRunnerDag.Specs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace LonelyRunnerDag.LacunarySpeedRatioEliminator

private theorem interval_distance (x δ : ℝ) (m : ℤ) (hl : δ ≤ x) (hu : x ≤ 1-δ) :
    δ ≤ |x-(m:ℝ)| := by
  by_cases hm : m ≤ 0
  · have h : (m:ℝ) ≤ 0 := by exact_mod_cast hm
    exact le_trans (by linarith : δ ≤ x-(m:ℝ)) (le_abs_self _)
  · have h : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    exact le_trans (by linarith : δ ≤ -(x-(m:ℝ))) (neg_le_abs _)

private theorem two_speeds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ∃ t : ℝ, 0 < t ∧ (∀ m : ℤ, (1:ℝ)/3 ≤ |t*a-(m:ℝ)|) ∧
      (∀ m : ℤ, (1:ℝ)/3 ≤ |t*b-(m:ℝ)|) := by
  have hd : 0 < a+b := by linarith
  have hN : ∃ n : ℤ, 0 < (n:ℝ) ∧ (1:ℝ)/3 ≤ (n:ℝ)*a/(a+b) ∧ (n:ℝ)*a/(a+b) ≤ 2/3 := by
    by_cases h : b ≤ 2*a
    · refine ⟨1, by norm_num, ?_, ?_⟩
      · apply (le_div_iff₀ hd).mpr
        push_cast
        linarith
      · apply (div_le_iff₀ hd).mpr
        push_cast
        linarith
    · let x := (a+b)/(3*a)
      let n := ⌈x⌉
      have hx : 0 < x := div_pos hd (by linarith)
      have hlow : x ≤ (n:ℝ) := Int.le_ceil x
      have hhigh : (n:ℝ) < x+1 := Int.ceil_lt_add_one x
      have h₀ : x*(3*a)=a+b := div_mul_cancel₀ _ (by linarith)
      refine ⟨n,hx.trans_le hlow,?_ ,?_⟩
      · apply (le_div_iff₀ hd).mpr
        have H := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 3*a by linarith)
        rw [h₀] at H
        nlinarith only [H]
      · apply (div_le_iff₀ hd).mpr
        have H := mul_lt_mul_of_pos_right hhigh (show 0 < 3*a by linarith)
        rw [add_mul, h₀, one_mul] at H
        nlinarith only [H, h]
  obtain ⟨n,hn,hl,hu⟩ := hN
  let t := (n:ℝ)/(a+b)
  have ht : 0 < t := div_pos hn hd
  have hta : t*a = (n:ℝ)*a/(a+b) := by dsimp [t]; ring
  have htSum : t*a+t*b = (n:ℝ) := by
    rw [← mul_add]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨t,ht, ?_, ?_⟩
  · intro m
    rw [hta]
    exact interval_distance _ _ m hl (by linarith)
  · intro m
    have H := interval_distance (t*a) (1/3) (n-m) (hta.symm ▸ hl) (by rw [hta]; linarith)
    push_cast at H
    have he : t*b-(m:ℝ) = -(t*a-((n:ℝ)-(m:ℝ))) := by linarith
    rw [he, abs_neg]
    exact H

private theorem one_two : LonelyRunnerDag.Specs.OneAndTwoRunnersExactWitnessSpec := by
  intro k v h₁ h₂ hv _
  interval_cases k
  · have hp : (0 : ℝ) < v 0 := by exact_mod_cast (show 0 < v 0 from hv 0)
    refine ⟨(1/2)/(v 0:ℝ), div_pos (by norm_num) hp, ?_⟩
    intro j m
    have e : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    rw [div_mul_cancel₀ _ hp.ne']
    norm_num
    exact interval_distance (1/2) (1/2) m (by norm_num) (by norm_num)
  · have ha : (0 : ℝ) < v 0 := by exact_mod_cast (show 0 < v 0 from hv 0)
    have hb : (0 : ℝ) < v 1 := by exact_mod_cast (show 0 < v 1 from hv 1)
    rcases le_total (v 0 : ℝ) (v 1 : ℝ) with h | h
    · obtain ⟨t,ht,hA,hB⟩ := two_speeds (v 0) (v 1) ha hb h
      refine ⟨t,ht,?_⟩
      intro j m
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hA m
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hB m
    · obtain ⟨t,ht,hB,hA⟩ := two_speeds (v 1) (v 0) hb ha h
      refine ⟨t,ht,?_⟩
      intro j m
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hj with rfl | rfl
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hA m
      · simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using hB m

private theorem shifted_distance {δ a t : ℝ} (m n : ℤ)
    (h₀ : a ≤ t) (h₁ : t ≤ a+1-2*δ) (ha : a = (n:ℝ)+δ) :
    δ ≤ |t-(m:ℝ)| := by
  have hlow : δ ≤ t-(n:ℝ) := by linarith
  have hhi : t-(n:ℝ) ≤ 1-δ := by linarith
  have H := interval_distance (t-(n:ℝ)) δ (m-n) hlow hhi
  push_cast at H
  have he : (t-(n:ℝ))-((m:ℝ)-(n:ℝ)) = t-(m:ℝ) := by ring
  rwa [he] at H

private theorem place_interval (δ A B u : ℝ)
    (hu : 0 < u) (hwide : (2-2*δ)/u ≤ B-A) :
    ∃ a b : ℝ, A ≤ a ∧ b ≤ B ∧ b-a = (1-2*δ)/u ∧
      ∀ t : ℝ, a ≤ t → t ≤ b → ∀ m : ℤ, δ ≤ |t*u-(m:ℝ)| := by
  let n := ⌈A*u-δ⌉
  have hn₀ : A*u-δ ≤ (n:ℝ) := Int.le_ceil _
  have hn₁ : (n:ℝ) < A*u-δ+1 := Int.ceil_lt_add_one _
  let a := ((n:ℝ)+δ)/u
  let b := ((n:ℝ)+1-δ)/u
  have hA : A ≤ a := (le_div_iff₀ hu).mpr (by linarith)
  have hB : b ≤ B := by
    apply (div_le_iff₀ hu).mpr
    have H := (div_le_iff₀ hu).mp hwide
    nlinarith [H, hn₁]
  have hlen : b-a = (1-2*δ)/u := by dsimp [a,b]; ring
  refine ⟨a,b,hA,hB,hlen,?_⟩
  intro t ht₀ ht₁ m
  have ha : a*u = (n:ℝ)+δ := div_mul_cancel₀ _ hu.ne'
  have hb : b*u = (n:ℝ)+1-δ := div_mul_cancel₀ _ hu.ne'
  have h₀ := mul_le_mul_of_nonneg_right ht₀ hu.le
  have h₁ := mul_le_mul_of_nonneg_right ht₁ hu.le
  exact shifted_distance m n h₀ (by rw [ha,hb] at *; linarith) ha

theorem lacunary_speed_runner_ok : LonelyRunnerDag.Specs.LacunarySpeedRatioEliminatorSpec := by
  intro k v hk hv hratio
  by_cases hsmall : k ≤ 2
  · apply one_two k v hk hsmall hv
    intro i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have h := hratio i j hij
      have hb : 2*v i ≤ (k+1)*v i := Nat.mul_le_mul_right _ (by omega)
      have hp := hv i
      omega
    · have h := hratio j i hji
      have hb : 2*v j ≤ (k+1)*v j := Nat.mul_le_mul_right _ (by omega)
      have hp := hv j
      omega
  let δ : ℝ := 1/((k:ℝ)+1)
  have hk₃ : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have hK : 0 < (k:ℝ)+1 := by linarith
  have hδ₀ : 0 < δ := div_pos (by norm_num) hK
  have hδmul : δ*((k:ℝ)+1)=1 := div_mul_cancel₀ _ hK.ne'
  have hδ₁ : δ ≤ 1/2 := by
    change 1/((k:ℝ)+1) ≤ 1/2
    apply (div_le_iff₀ hK).mpr
    linarith
  let W := 1-2*δ
  have hW₀ : 0 ≤ W := by dsimp [W]; linarith
  have grow : 2-2*δ ≤ W*((k:ℝ)+1) := by
    dsimp [W]
    have H : (1-2*δ)*((k:ℝ)+1) = (k:ℝ)-1 := by nlinarith only [hδmul]
    rw [H]
    linarith
  let speed (i : Fin k) : ℝ := v i
  have hpos (i : Fin k) : 0 < speed i := by dsimp [speed]; exact_mod_cast (show 0 < v i by have := hv i; omega)
  have safePrefix (n : ℕ) (hn : n < k) : ∃ A B : ℝ, 0 < A ∧ B-A = W/speed ⟨n,hn⟩ ∧
      ∀ t : ℝ, A ≤ t → t ≤ B → ∀ j : Fin k, j.val ≤ n → ∀ m : ℤ, δ ≤ |t*speed j-(m:ℝ)| := by
    induction n with
    | zero =>
      let i : Fin k := ⟨0,hn⟩
      refine ⟨δ/speed i,(1-δ)/speed i,div_pos hδ₀ (hpos i),?_ ,?_⟩
      · change (1-δ)/speed i - δ/speed i = W/speed i
        dsimp [W]
        ring
      · intro t hA hB j hj m
        have he : j = i := Fin.ext (by dsimp [i]; omega)
        subst j
        have h₀ := (div_le_iff₀ (hpos i)).mp hA
        have h₁ := (le_div_iff₀ (hpos i)).mp hB
        exact interval_distance _ _ m h₀ h₁
    | succ n ih =>
      have hn' : n < k := by omega
      let i : Fin k := ⟨n,hn'⟩
      let j : Fin k := ⟨n+1,hn⟩
      obtain ⟨A,B,hA,hAB,hprev⟩ := ih hn'
      have hr : ((k:ℝ)+1) * speed i ≤ speed j := by
        dsimp [speed]
        exact_mod_cast hratio i j (show i.val < j.val from Nat.lt_succ_self n)
      have hwide : (2-2*δ)/speed j ≤ B-A := by
        change B-A = W/speed i at hAB
        rw [hAB]
        apply (div_le_div_iff₀ (hpos j) (hpos i)).mpr
        calc
          _ ≤ (W*((k:ℝ)+1))*speed i := mul_le_mul_of_nonneg_right grow (hpos i).le
          _ = W*(((k:ℝ)+1)*speed i) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hr hW₀
      obtain ⟨a,b,ha,hb,hl,hnew⟩ := place_interval δ A B (speed j) (hpos j) hwide
      refine ⟨a,b,hA.trans_le ha,hl,?_⟩
      intro t hta htb l hl' m
      by_cases h : l.val ≤ n
      · exact hprev t (ha.trans hta) (htb.trans hb) l h m
      · have he : l = j := Fin.ext (by dsimp [j]; omega)
        subst l
        exact hnew t hta htb m
  obtain ⟨A,B,hA,hAB,hrest⟩ := safePrefix (k-1) (by omega)
  have hB : A ≤ B := by
    have h := div_nonneg hW₀ (hpos ⟨k-1,by omega⟩).le
    linarith
  exact ⟨A,hA,fun j m => hrest A le_rfl hB j (by have := j.isLt; omega) m⟩

end LonelyRunnerDag.LacunarySpeedRatioEliminator
