import TwinJacobsthal.Pass170RankinGrid
import TwinJacobsthal.Pass170Taylor

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section

def logEndpoint (n : ℕ) : ℝ := (n:ℝ)/10^7

def RankinCovered (blocks : List (Array RankinBox)) (a b : ℕ) : Prop :=
  ∀ L : ℝ, logEndpoint a ≤ L → L ≤ logEndpoint b →
    ∃ block ∈ blocks, ∃ k : ℕ, ∃ box : RankinBox,
      block[k]? = some box ∧ checkRankinBoxAlgebra box = true ∧
        logEndpoint (RankinBox.lna1e7 box) ≤ L ∧ L ≤ logEndpoint (RankinBox.lnb1e7 box)

theorem RankinCovered.append {xs ys : List (Array RankinBox)} {a b c : ℕ}
    (hx : RankinCovered xs a b) (hy : RankinCovered ys b c) :
    RankinCovered (xs++ys) a c := by
  intro l ha hc
  by_cases h : l ≤ logEndpoint b
  · obtain ⟨block,hblock,box⟩ := hx l ha h
    exact ⟨block,List.mem_append_left _ hblock,box⟩
  · obtain ⟨block,hblock,box⟩ := hy l (le_of_not_ge h) hc
    exact ⟨block,List.mem_append_right _ hblock,box⟩

private theorem cover_prefix (block : Array RankinBox) (n a c : ℕ)
    (hboxes : ∀ k ≤ n, ∃ box : RankinBox, block[k]? = some box ∧ checkRankinBoxAlgebra box = true)
    (hlink : ∀ k < n, (block[k]?).map RankinBox.lnb1e7 = (block[k+1]?).map RankinBox.lna1e7)
    (hlo : (block[0]?).map RankinBox.lna1e7 = some a)
    (hhi : (block[n]?).map RankinBox.lnb1e7 = some c) : RankinCovered [block] a c := by
  induction n generalizing c with
  | zero =>
    intro L ha hc
    obtain ⟨box,hbox,hcheck⟩ := hboxes 0 le_rfl
    rw [hbox] at hlo hhi
    have h₀ : (RankinBox.lna1e7 box) = a := Option.some.inj hlo
    have h₁ : (RankinBox.lnb1e7 box) = c := Option.some.inj hhi
    exact ⟨block,by simp,0,box,hbox,hcheck,by rwa [h₀],by rwa [h₁]⟩
  | succ n ih =>
    intro L ha hc
    obtain ⟨box,hbox,hcheck⟩ := hboxes (n+1) le_rfl
    obtain ⟨prev,hprev,_⟩ := hboxes n (Nat.le_succ n)
    have hjoin := hlink n (Nat.lt_succ_self n)
    rw [hprev,hbox] at hjoin
    have hj : (RankinBox.lnb1e7 prev) = (RankinBox.lna1e7 box) := Option.some.inj hjoin
    by_cases h : L ≤ logEndpoint (RankinBox.lnb1e7 prev)
    · exact ih (RankinBox.lnb1e7 prev) (fun k hk => hboxes k (hk.trans (Nat.le_succ n)))
        (fun k hk => hlink k (hk.trans (Nat.lt_succ_self n)))
        (by rw [hprev]; rfl) L ha h
    · rw [hbox] at hhi
      have h₁ : (RankinBox.lnb1e7 box) = c := Option.some.inj hhi
      exact ⟨block,by simp,n+1,box,hbox,hcheck,
        by rw [← hj]; exact le_of_not_ge h,
        by rwa [h₁]⟩

theorem cover_rankin_block (block : Array RankinBox) {n a c : ℕ}
    (hboxes : (List.range (n+1)).all (fun k => match block[k]? with
      | some box => checkRankinBoxAlgebra box | none => false) = true)
    (hlinks : (List.range n).all (fun k => match block[k]?, block[k+1]? with
      | some p, some q => decide ((RankinBox.lnb1e7 p) = (RankinBox.lna1e7 q)) | _, _ => false) = true)
    (hlo : (block[0]?).map RankinBox.lna1e7 = some a)
    (hhi : (block[n]?).map RankinBox.lnb1e7 = some c) : RankinCovered [block] a c := by
  have hasBox (k : ℕ) (hk : k ≤ n) :
      ∃ b : RankinBox, block[k]? = some b ∧ checkRankinBoxAlgebra b = true := by
    have h := List.all_eq_true.mp hboxes k (List.mem_range.mpr (by omega))
    cases hopt : block[k]? with
    | none => simp [hopt] at h
    | some b => exact ⟨b,rfl,by simpa only [hopt] using h⟩
  refine cover_prefix block n a c hasBox (fun k hk => ?_) hlo hhi
  obtain ⟨p,hp,_⟩ := hasBox k hk.le
  obtain ⟨q,hq,_⟩ := hasBox (k+1) (by omega)
  have h := List.all_eq_true.mp hlinks k (List.mem_range.mpr hk)
  rw [hp,hq] at h ⊢
  exact congrArg some (of_decide_eq_true h)

theorem rankin_first_endpoint_le_log_power : logEndpoint 575646270 ≤ Real.log ((10:ℝ)^25) := by
  let r : ℚ := 575646270/(10^7*64)
  have h := (exp_taylor_range_reduction r 64 (by decide +kernel) (by decide +kernel)).2
  have hq : (expTaylorHi r)^64 ≤ (10:ℚ)^25 := by decide +kernel
  have hR : ((expTaylorHi r)^64:ℝ) ≤ (10:ℝ)^25 := by exact_mod_cast hq
  have he : (64:ℝ)*(r:ℝ) = logEndpoint 575646270 := by norm_num [r,logEndpoint]
  change Real.exp ((64:ℝ)*(r:ℝ)) ≤ _ at h
  rw [he] at h
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (h.trans hR)

end
end TwinJacobsthal.Pass178
