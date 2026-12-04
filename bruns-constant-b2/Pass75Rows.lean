import TwinBrunSieve.H6FactorCertificates
import TwinBrunSieve.CompanionPrimeLists
import TwinBrunSieve.H6BlockCertificates
import TwinBrunSieve.SmallPrimeLogs

namespace TwinBrunSieve.Certificate75
open scoped BigOperators
set_option maxHeartbeats 1000000

structure H6FactorRow where
  p : ℕ
  root : ℚ
  upper : ℚ

def H6FactorRow.check (r : H6FactorRow) : Bool :=
  decide (r.p.Prime ∧ 0 ≤ r.root ∧ (r.p : ℚ)^2 ≤ r.root^5 ∧
    rationalH6Factor r.p r.root ≤ r.upper)

theorem H6FactorRow.sound {r : H6FactorRow} (h : r.check=true) :
    1+h6LocalExcess r.p ≤ (r.upper : ℝ) := by
  have hc : r.p.Prime ∧ 0 ≤ r.root ∧ (r.p : ℚ)^2 ≤ r.root^5 ∧
      rationalH6Factor r.p r.root ≤ r.upper := of_decide_eq_true h
  exact h6LocalFactor_rational_bound hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

theorem h6FactorRows_product_bound (rs : List H6FactorRow)
    (h : rs.all H6FactorRow.check=true) :
    (rs.map (fun r => 1+h6LocalExcess r.p)).prod ≤ ((rs.map H6FactorRow.upper).prod : ℚ) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have hr : r.check=true := (Bool.and_eq_true_iff.mp h).1
    have ht : rs.all H6FactorRow.check=true := (Bool.and_eq_true_iff.mp h).2
    have hb := H6FactorRow.sound hr
    have h0 : (0 : ℝ) ≤ 1+h6LocalExcess r.p := by linarith [h6LocalExcess_nonneg r.p]
    have hp : 0 ≤ (rs.map (fun r => 1+h6LocalExcess r.p)).prod := by
      have hp' (xs : List H6FactorRow) : 0 ≤ (xs.map (fun r => 1+h6LocalExcess r.p)).prod := by
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons,List.prod_cons]
          exact mul_nonneg (by linarith [h6LocalExcess_nonneg x.p]) ih
      exact hp' rs
    simpa only [List.map_cons,List.prod_cons,Rat.cast_mul] using
      mul_le_mul hb (ih ht) hp (h0.trans hb)

theorem h6PartialProduct_eq_list {N : ℕ} {ps : List ℕ}
    (hc : ps.toFinset=primeBlock 0 N) (hn : ps.Nodup) :
    h6PartialProduct N = (ps.map (fun p => 1+h6LocalExcess p)).prod := by
  have he : (Finset.range (N+1)).filter Nat.Prime = primeBlock 0 N := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_range,mem_primeBlock]
    constructor
    · rintro ⟨hp,hprime⟩
      exact ⟨hprime.pos,by omega,hprime⟩
    · rintro ⟨hp,hn,hprime⟩
      exact ⟨by omega,hprime⟩
  unfold h6PartialProduct primeCutoff
  calc
    _ = ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, (1+h6LocalExcess p) :=
      Finset.prod_subtype_eq_prod_filter (s:=Finset.range (N+1)) (p:=Nat.Prime)
        (fun p : ℕ => 1+h6LocalExcess p)
    _ = _ := by
      rw [he,← hc]
      exact List.prod_toFinset _ hn

theorem h6PartialProduct_of_rows {N : ℕ} {rs : List H6FactorRow} {U : ℚ}
    (hc : (rs.map H6FactorRow.p).toFinset=primeBlock 0 N)
    (hn : (rs.map H6FactorRow.p).Nodup) (hv : rs.all H6FactorRow.check=true)
    (hu : (rs.map H6FactorRow.upper).prod ≤ U) : h6PartialProduct N ≤ (U : ℝ) := by
  rw [h6PartialProduct_eq_list hc hn,List.map_map]
  exact (h6FactorRows_product_bound rs hv).trans (by exact_mod_cast hu)

structure H6TailRow where
  a : ℕ
  b : ℕ
  root : ℚ
  count : ℕ
  k : ℕ
  m : ℕ
  upper : ℚ

private theorem log_nat_elementary_lower {n k m : ℕ} (hmlo : 16 ≤ m) (_ : m ≤ 31)
    (hscale : (2:ℚ)^k*((m:ℚ)/16) ≤ n) :
    ((k:ℚ)*(693147/10^6)+(1-((m:ℚ)/16)⁻¹) : ℚ) ≤ Real.log (n:ℝ) := by
  have hmR : (16:ℝ) ≤ m := by exact_mod_cast hmlo
  have hm0 : (0:ℝ) < (m:ℝ)/16 := by positivity
  have hs : (((2:ℚ)^k*((m:ℚ)/16) : ℚ) : ℝ) ≤ ((n:ℚ):ℝ) := Rat.cast_le.mpr hscale
  push_cast at hs
  have htwo := mul_le_mul_of_nonneg_left log_2_six_decimal.1 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  push_cast
  calc
    _ ≤ (k:ℝ)*Real.log 2 + Real.log ((m:ℝ)/16) :=
      add_le_add htwo (Real.one_sub_inv_le_log_of_pos hm0)
    _ = Real.log ((2:ℝ)^k*((m:ℝ)/16)) := by rw [Real.log_mul (by positivity) hm0.ne',Real.log_pow]
    _ ≤ _ := Real.log_le_log (by positivity) hs

def H6TailRow.logLower (r : H6TailRow) : ℚ :=
  (r.k : ℚ)*(693147/10^6)+(1-((r.m:ℚ)/16)⁻¹)

noncomputable def H6TailRow.check (r : H6TailRow) : Bool :=
  decide (4 ≤ r.a ∧ r.a ≤ r.b ∧ 0 < r.root ∧ r.root^5 ≤ r.a) &&
  if r.b ≤ 300000 then
    decide ((companionPrimeBlock r.a r.b).length ≤ r.count ∧
      (r.count : ℚ)*rationalH6RawUpper r.a r.root ≤ r.upper)
  else
    decide (50+r.a < r.b ∧ 16 ≤ r.m ∧ r.m ≤ 31 ∧
      (2 : ℚ)^r.k*((r.m : ℚ)/16) ≤ (r.b : ℚ)-r.a ∧ 0 < r.logLower+969/400 ∧
      rationalBtCount r.a r.b r.logLower*rationalH6RawUpper r.a r.root ≤ r.upper)

theorem H6TailRow.endpoints {r : H6TailRow} (h : r.check=true) : 4 ≤ r.a ∧ r.a ≤ r.b := by
  have h1 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  exact ⟨h1.1,h1.2.1⟩

theorem H6TailRow.sound {r : H6TailRow} (h : r.check=true) :
    (∑ p ∈ primeBlock r.a r.b, h6LocalExcess p) ≤ (r.upper : ℝ) := by
  have h1 : 4 ≤ r.a ∧ r.a ≤ r.b ∧ 0 < r.root ∧ r.root^5 ≤ r.a :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have h2 := (Bool.and_eq_true_iff.mp h).2
  by_cases hb : r.b ≤ 300000
  · simp only [if_pos hb] at h2
    have hc : (companionPrimeBlock r.a r.b).length ≤ r.count ∧
        (r.count : ℚ)*rationalH6RawUpper r.a r.root ≤ r.upper := of_decide_eq_true h2
    apply h6PrimeBlock_rational_count_bound h1.1 _ h1.2.2.1 h1.2.2.2 hc.2
    rw [companionPrimeBlock_length (by omega)] at hc
    exact_mod_cast hc.1
  · simp only [if_neg hb] at h2
    have hc : 50+r.a < r.b ∧ 16 ≤ r.m ∧ r.m ≤ 31 ∧
        (2 : ℚ)^r.k*((r.m : ℚ)/16) ≤ (r.b : ℚ)-r.a ∧ 0 < r.logLower+969/400 ∧
        rationalBtCount r.a r.b r.logLower*rationalH6RawUpper r.a r.root ≤ r.upper :=
      of_decide_eq_true h2
    have hs : (2 : ℚ)^r.k*((r.m : ℚ)/16) ≤ ((r.b-r.a : ℕ) : ℚ) := by
      simpa only [Nat.cast_sub h1.2.1] using hc.2.2.2.1
    have hl := log_nat_elementary_lower hc.2.1 hc.2.2.1 hs
    rw [Nat.cast_sub h1.2.1] at hl
    exact h6PrimeBlock_rational_bt_bound h1.1 hc.1 hc.2.2.2.2.1 hl h1.2.2.1 h1.2.2.2 hc.2.2.2.2.2

noncomputable def h6TailRowsCheck (N M : ℕ) : List H6TailRow → Bool
  | [] => decide (N=M)
  | r::rs => decide (N=r.a) && r.check && h6TailRowsCheck r.b M rs

theorem h6TailRowsCheck_sound {rs : List H6TailRow} {N M : ℕ}
    (h : h6TailRowsCheck N M rs=true) :
    h6PrimeTail N ≤ ((rs.map H6TailRow.upper).sum : ℚ)+h6PrimeTail M := by
  induction rs generalizing N with
  | nil =>
    have he : N=M := of_decide_eq_true h
    simp [he]
  | cons r rs ih =>
    have hs := Bool.and_eq_true_iff.mp h
    have hs1 := Bool.and_eq_true_iff.mp hs.1
    have he : N=r.a := of_decide_eq_true hs1.1
    subst N
    have hm := (H6TailRow.endpoints hs1.2).2
    have hb := H6TailRow.sound hs1.2
    have ht := ih hs.2
    rw [h6PrimeTail_add_block hm]
    simp only [List.map_cons,List.sum_cons,Rat.cast_add]
    linarith

theorem h6TailRowsCheck_cons {r : H6TailRow} {rs : List H6TailRow} {N M : ℕ}
    (hn : N=r.a) (hr : r.check=true) (ht : h6TailRowsCheck r.b M rs=true) :
    h6TailRowsCheck N M (r::rs)=true := by
  simp only [h6TailRowsCheck,hn,decide_true,hr,ht,Bool.true_and]

end TwinBrunSieve.Certificate75
