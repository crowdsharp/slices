module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

public section

namespace SharpBounds

/-- Airtight Mathlib-bound spec: every odd amicable pair `(m, n)` (`m ≠ n`, `σ(m) = σ(n) = m + n`)
    satisfies `ω(m * n) ≥ K` (Kanold 1953: `K = 4`). -/
def B22AmicableMinOddPrimeFactorsBound (K : ℝ) : Prop :=
  ∀ m n : ℕ, Odd m → Odd n → 1 ≤ m → 1 ≤ n → m ≠ n →
    (∑ d ∈ m.divisors, d) = m + n → (∑ d ∈ n.divisors, d) = m + n →
    K ≤ ((m * n).primeFactors.card : ℝ)

open Finset ArithmeticFunction
noncomputable section

-- Each coordinate is a reciprocal abundancy. Endpoints are pairs of naturals
-- so that all interval comparisons can be checked by kernel reduction.
private abbrev F := ℕ × ℕ
private def val (a : F) := (a.1:ℝ) / a.2
private def times (a b : F) : F := (a.1*b.1,a.2*b.2)
private def mix (a b c d e f : F) : F :=
  let x := times (times a b) c
  let y := times (times d e) f
  (x.1*y.2 + y.1*x.2, x.2*y.2)

private theorem mix_val {a b c d e f : F} (ha : 0 < a.2) (hb : 0 < b.2) (hc : 0 < c.2)
    (hd : 0 < d.2) (he : 0 < e.2) (hf : 0 < f.2) :
    val (mix a b c d e f) = val a * val b * val c + val d * val e * val f := by
  simp only [mix, times, val, Nat.cast_add, Nat.cast_mul]
  field_simp

private def endpoint (p k : ℕ) : F := ((p-1)*p^k, p^(k+1)-1)
private def bottom (p : ℕ) : F := (p-1,p)

private theorem ep_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : 0 < (endpoint p k).2 := by
  have h := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ k+1 by omega)
  rw [pow_one] at h
  exact Nat.sub_pos_of_lt (by omega : 1 < p^(k+1))

private theorem ep_real {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    val (endpoint p k) = ((p:ℝ)-1)*p^k / ((p:ℝ)^(k+1)-1) := by
  have h := ep_pos hp k
  change 0 < p^(k+1)-1 at h
  simp only [val, endpoint, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub (by omega : 1 ≤ p^(k+1)), Nat.cast_one, Nat.cast_pow]

private theorem ep_den {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : 0 < (p:ℝ)^(k+1)-1 := by
  have h := ep_pos hp k
  change 0 < p^(k+1)-1 at h
  exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < p^(k+1)))

private theorem ep_bottom {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    val (bottom p) < val (endpoint p k) := by
  have h : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [ep_real hp, val, bottom]
  simp only [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [div_lt_div_iff₀ (by linarith) (ep_den hp k), pow_succ]
  linarith

private theorem ep_anti {p i j : ℕ} (hp : 2 ≤ p) (h : i ≤ j) :
    val (endpoint p j) ≤ val (endpoint p i) := by
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  rw [ep_real hp, ep_real hp, div_le_div_iff₀ (ep_den hp j) (ep_den hp i),
    pow_succ, pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) (sub_nonneg.mpr h1)]

private structure Band where
  p : ℕ
  k : ℕ
  fixed : Bool

private def Band.low (a : Band) : F := if a.fixed then endpoint a.p a.k else bottom a.p
private def Band.high (a : Band) : F := endpoint a.p a.k
private def Band.pin (a : Band) : Band := ⟨a.p,a.k,true⟩
private def Band.inc (a : Band) : Band := ⟨a.p,a.k+1,false⟩
private def Fits (a : Band) (x : ℝ) : Prop :=
  2 ≤ a.p ∧ ∃ j, a.k ≤ j ∧ (a.fixed = true → j = a.k) ∧ x = val (endpoint a.p j)

private theorem split_band {a : Band} {x : ℝ} (h : Fits a x) :
    Fits a.pin x ∨ Fits a.inc x := by
  obtain ⟨hp,j,hj,_,rfl⟩ := h
  rcases eq_or_lt_of_le hj with e|l
  · exact Or.inl ⟨hp,j,hj,fun _ => e.symm,rfl⟩
  · exact Or.inr ⟨hp,j,l,by simp [Band.inc],rfl⟩

private theorem limits {a : Band} {x : ℝ} (h : Fits a x) :
    0 < a.low.2 ∧ 0 < a.high.2 ∧ 0 < val a.low ∧
    val a.low ≤ x ∧ x ≤ val a.high ∧ (a.fixed = false → val a.low < x) := by
  obtain ⟨hp,j,hj,hf,rfl⟩ := h
  have bot : 0 < val (bottom a.p) := by
    have h1 : 0 < a.p-1 := by omega
    simp only [val, bottom]
    positivity
  unfold Band.low Band.high
  cases h : a.fixed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨by exact (show 0 < a.p by omega), ep_pos hp _, bot, (ep_bottom hp j).le,
      ep_anti hp hj, fun _ => ep_bottom hp _⟩
  · rw [hf h]
    simp only [↓reduceIte, Bool.true_eq_false, false_implies, and_true]
    exact ⟨ep_pos hp _, ep_pos hp _, bot.trans (ep_bottom hp _), le_rfl, le_rfl⟩

private def Reject (a b c d e f : Band) : Prop :=
  ∀ (u v w x y z : ℝ), Fits a u → Fits b v → Fits c w → Fits d x → Fits e y → Fits f z →
    u*v*w + x*y*z ≠ 1

private theorem tooSmall {a b c d e f : Band}
    (test : let t := mix a.high b.high c.high d.high e.high f.high
            decide (t.1 < t.2) = true) : Reject a b c d e f := by
  intro u v w x y z hu hv hw hx hy hz
  obtain ⟨_,da,pa,la,ua,_⟩ := limits hu
  obtain ⟨_,db,pb,lb,ub,_⟩ := limits hv
  obtain ⟨_,dc,pc,lc,uc,_⟩ := limits hw
  obtain ⟨_,dd,pd,ld,ud,_⟩ := limits hx
  obtain ⟨_,de,pe,le,ue,_⟩ := limits hy
  obtain ⟨_,df,pf,lf,uf,_⟩ := limits hz
  let t := mix a.high b.high c.high d.high e.high f.high
  have small : t.1 < t.2 := of_decide_eq_true test
  have h : val t < 1 := (div_lt_one (by exact_mod_cast (Nat.zero_le _).trans_lt small)).mpr
    (by exact_mod_cast small)
  dsimp only [t] at h
  rw [mix_val da db dc dd de df] at h
  have pu := pa.trans_le la
  have pv := pb.trans_le lb
  have pw := pc.trans_le lc
  have px := pd.trans_le ld
  have py := pe.trans_le le
  have pz := pf.trans_le lf
  have ha := pu.trans_le ua
  have hb := pv.trans_le ub
  have hd := px.trans_le ud
  have he := py.trans_le ue
  exact (lt_of_le_of_lt (by gcongr) h).ne

private theorem tooLarge {a b c d e f : Band}
    (test : let t := mix a.low b.low c.low d.low e.low f.low
            decide (t.2 < t.1 ∨ t.2 ≤ t.1 ∧ a.fixed = false) = true) : Reject a b c d e f := by
  intro u v w x y z hu hv hw hx hy hz
  obtain ⟨da,_,pa,la,_,sa⟩ := limits hu
  obtain ⟨db,_,pb,lb,_,_⟩ := limits hv
  obtain ⟨dc,_,pc,lc,_,_⟩ := limits hw
  obtain ⟨dd,_,pd,ld,_,_⟩ := limits hx
  obtain ⟨de,_,pe,le,_,_⟩ := limits hy
  obtain ⟨df,_,pf,lf,_,_⟩ := limits hz
  let t := mix a.low b.low c.low d.low e.low f.low
  have big : t.2 < t.1 ∨ t.2 ≤ t.1 ∧ a.fixed = false := of_decide_eq_true test
  have pos : (0:ℝ) < t.2 := by dsimp only [t,mix,times]; positivity
  have eq : val t = _ := mix_val da db dc dd de df
  have pu := pa.trans_le la
  have pv := pb.trans_le lb
  have pw := pc.trans_le lc
  have px := pd.trans_le ld
  have py := pe.trans_le le
  have pz := pf.trans_le lf
  apply ne_of_gt
  rcases big with h|⟨h,hf⟩
  · have hh : 1 < val t := (one_lt_div pos).mpr (by exact_mod_cast h)
    rw [eq] at hh
    exact hh.trans_le (by gcongr)
  · have hh : 1 ≤ val t := (one_le_div pos).mpr (by exact_mod_cast h)
    rw [eq] at hh
    refine hh.trans_lt (add_lt_add_of_lt_of_le ?_ (by gcongr))
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
      (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sa hf) lb pa.le pv) lc (by positivity) pw

private theorem cut0 {a b c d e f : Band}
    (l : Reject a.pin b c d e f) (r : Reject a.inc b c d e f) :
    Reject a b c d e f := by
  intro u v w x y z ha hb hc hd he hf
  rcases split_band ha with h|h
  · exact l u v w x y z h hb hc hd he hf
  · exact r u v w x y z h hb hc hd he hf

private theorem cut1 {a b c d e f : Band}
    (l : Reject a b.pin c d e f) (r : Reject a b.inc c d e f) :
    Reject a b c d e f := by
  intro u v w x y z ha hb hc hd he hf
  rcases split_band hb with h|h
  · exact l u v w x y z ha h hc hd he hf
  · exact r u v w x y z ha h hc hd he hf

private theorem cut2 {a b c d e f : Band}
    (l : Reject a b c.pin d e f) (r : Reject a b c.inc d e f) :
    Reject a b c d e f := by
  intro u v w x y z ha hb hc hd he hf
  rcases split_band hc with h|h
  · exact l u v w x y z ha hb h hd he hf
  · exact r u v w x y z ha hb h hd he hf

private theorem cut3 {a b c d e f : Band}
    (l : Reject a b c d.pin e f) (r : Reject a b c d.inc e f) :
    Reject a b c d e f := by
  intro u v w x y z ha hb hc hd he hf
  rcases split_band hd with h|h
  · exact l u v w x y z ha hb hc h he hf
  · exact r u v w x y z ha hb hc h he hf

private theorem cut4 {a b c d e f : Band}
    (l : Reject a b c d e.pin f) (r : Reject a b c d e.inc f) :
    Reject a b c d e f := by
  intro u v w x y z ha hb hc hd he hf
  rcases split_band he with h|h
  · exact l u v w x y z ha hb hc hd h hf
  · exact r u v w x y z ha hb hc hd h hf

private theorem cut5 {a b c d e f : Band}
    (l : Reject a b c d e f.pin) (r : Reject a b c d e f.inc) :
    Reject a b c d e f := by
  intro u v w x y z ha hb hc hd he hf
  rcases split_band hf with h|h
  · exact l u v w x y z ha hb hc hd he h
  · exact r u v w x y z ha hb hc hd he h

-- The tables below split an exponent into its lowest possible value
-- and the entire remaining ray. Every leaf checks a rational inequality.
private theorem case7_0 :
    Reject ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨7, 0, true⟩ ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨7, 2, false⟩ :=
  (cut3 (cut5 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (cut5 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl)))) (cut4 (cut5 (cut1 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))) (cut5 (cut1 (cut4 (tooLarge rfl) (cut3 (cut4 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (cut4 (cut3 (cut1 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))

private theorem case7_1 :
    Reject ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨7, 0, true⟩ ⟨3, 3, true⟩ ⟨5, 2, true⟩ ⟨7, 2, false⟩ :=
  (cut0 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut0 (tooLarge rfl) (cut5 (tooLarge rfl) (cut0 (tooLarge rfl) (cut1 (tooLarge rfl) (cut0 (tooLarge rfl) (cut1 (cut5 (cut0 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))))))))

private theorem case7_2 :
    Reject ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨7, 0, true⟩ ⟨3, 3, true⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ :=
  (cut4 case7_1 (cut0 (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))) (cut1 (cut4 (cut5 (tooLarge rfl) (cut5 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))

private theorem case7_3 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, true⟩ ⟨7, 0, true⟩ ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ :=
  (cut4 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut5 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl))))) (cut0 (cut3 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))) (cut0 (cut3 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))

private theorem case7_4 :
    Reject ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨7, 0, true⟩ ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) case7_0))) (cut3 (cut1 (tooLarge rfl) case7_2) (cut1 case7_3 (cut4 (cut0 (cut3 (cut5 (cut1 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))))

private theorem case7_5 :
    Reject ⟨3, 3, true⟩ ⟨5, 2, true⟩ ⟨7, 2, false⟩ ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨7, 0, true⟩ :=
  (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut4 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut3 (tooLarge rfl) (cut4 (tooLarge rfl) (cut3 (tooLarge rfl) (cut4 (cut2 (cut3 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))))))))

private theorem case7_6 :
    Reject ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨7, 2, false⟩ ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨7, 0, true⟩ :=
  (cut4 (tooLarge rfl) (cut3 (cut2 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))) (cut1 (cut4 (cut2 (tooLarge rfl) (cut2 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))

private theorem case7_7 :
    Reject ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨7, 2, false⟩ ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨7, 0, true⟩ :=
  (cut0 (cut2 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (cut2 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut4 (cut2 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)))) (cut2 (cut1 (cut4 (tooLarge rfl) (cut0 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut4 (cut0 (cut1 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))

private theorem case7_8 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, true⟩ ⟨7, 2, false⟩ ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨7, 0, true⟩ :=
  (cut4 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl))))) (cut0 (cut3 (cut2 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))) (cut0 (cut3 (cut2 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))

private theorem case7_9 :
    Reject ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨7, 0, true⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) case7_5) case7_6)) (cut3 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) case7_7)) (cut1 case7_8 (cut4 (cut0 (cut3 (cut2 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))))

private theorem case7_10 :
    Reject ⟨3, 1, true⟩ ⟨5, 1, true⟩ ⟨7, 2, false⟩ ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ :=
  (cut3 (cut4 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (cut4 (tooLarge rfl) (cut2 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl)))) (tooSmall rfl)))) (cut4 (cut3 (cut2 (tooLarge rfl) (cut5 (cut2 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut2 (cut5 (cut3 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))

private theorem case7_11 :
    Reject ⟨3, 1, true⟩ ⟨5, 2, false⟩ ⟨7, 1, true⟩ ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ :=
  (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))))))))

private theorem case7_12 :
    Reject ⟨3, 1, true⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ :=
  (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut2 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (cut2 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut4 (cut2 (cut1 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))))) (tooSmall rfl))

private theorem case7_13 :
    Reject ⟨3, 1, true⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ ⟨3, 2, false⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ :=
  (cut3 (cut2 case7_11 case7_12) (cut2 (cut5 (cut3 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (cut1 (cut4 (cut3 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case7_14 :
    Reject ⟨3, 1, true⟩ ⟨5, 1, false⟩ ⟨7, 1, false⟩ ⟨3, 2, false⟩ ⟨5, 1, false⟩ ⟨7, 1, false⟩ :=
  (cut1 (cut4 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) case7_10)))) (cut4 (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut3 (cut1 (tooLarge rfl) (cut2 (cut5 (cut1 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl))))) case7_13))

private theorem case7_15 :
    Reject ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ ⟨3, 1, true⟩ ⟨5, 1, true⟩ ⟨7, 2, false⟩ :=
  (cut0 (cut1 (tooLarge rfl) (cut2 (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl))))) (cut5 (tooLarge rfl) (tooSmall rfl)))) (cut1 (cut0 (cut2 (cut5 (tooLarge rfl) (cut5 (tooLarge rfl) (tooSmall rfl))) (cut5 (tooLarge rfl) (tooSmall rfl))) (cut2 (cut5 (cut0 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))

private theorem case7_16 :
    Reject ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨7, 1, true⟩ ⟨3, 1, true⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ :=
  (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (cut5 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut4 (cut5 (cut1 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))))))

private theorem case7_17 :
    Reject ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨7, 2, false⟩ ⟨3, 1, true⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ :=
  (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut2 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut2 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))))))) (tooSmall rfl))

private theorem case7_18 :
    Reject ⟨3, 2, false⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ ⟨3, 1, true⟩ ⟨5, 2, false⟩ ⟨7, 1, false⟩ :=
  (cut0 (cut2 case7_16 case7_17) (cut2 (cut5 (cut0 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (cut1 (cut4 (cut0 (tooLarge rfl) (cut0 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case7_19 :
    Reject ⟨3, 2, false⟩ ⟨5, 1, false⟩ ⟨7, 1, false⟩ ⟨3, 1, true⟩ ⟨5, 1, false⟩ ⟨7, 1, false⟩ :=
  (cut1 (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut0 (cut4 (tooLarge rfl) (cut2 (cut5 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)))))) (cut4 (cut0 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) case7_15))) case7_18))

private theorem case7_20 :
    Reject ⟨3, 1, false⟩ ⟨5, 1, false⟩ ⟨7, 1, false⟩ ⟨3, 1, false⟩ ⟨5, 1, false⟩ ⟨7, 1, false⟩ :=
  (cut0 (cut3 (tooLarge rfl) case7_14) (cut3 case7_19 (cut1 (cut4 (cut0 (cut3 (cut2 (cut5 (tooLarge rfl) (cut5 (tooLarge rfl) (tooSmall rfl))) (cut5 (cut2 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))

private theorem case7_21 :
    Reject ⟨3, 1, false⟩ ⟨5, 1, false⟩ ⟨7, 0, false⟩ ⟨3, 1, false⟩ ⟨5, 1, false⟩ ⟨7, 0, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut5 (tooLarge rfl) case7_4)))))))) (cut5 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) case7_9))))))) case7_20))

private theorem exclude7 :
    Reject ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨7, 0, false⟩ ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨7, 0, false⟩ :=
  (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) case7_21))))

private theorem case11_0 :
    Reject ⟨3, 6, false⟩ ⟨5, 1, true⟩ ⟨11, 2, false⟩ ⟨3, 3, true⟩ ⟨5, 2, true⟩ ⟨11, 2, false⟩ :=
  (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut0 (tooLarge rfl) (cut0 (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut2 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))) (cut2 (cut5 (cut0 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))))

private theorem case11_1 :
    Reject ⟨3, 4, false⟩ ⟨5, 1, true⟩ ⟨11, 2, false⟩ ⟨3, 4, false⟩ ⟨5, 2, true⟩ ⟨11, 1, true⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut3 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (tooSmall rfl))))))) (cut3 (cut0 (tooLarge rfl) (cut2 (tooLarge rfl) (cut0 (tooLarge rfl) (cut0 (cut2 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))))) (tooSmall rfl)))

private theorem case11_2 :
    Reject ⟨3, 4, false⟩ ⟨5, 1, true⟩ ⟨11, 1, false⟩ ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut2 (cut5 (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut4 (cut0 (cut3 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))) (cut4 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (cut5 (cut4 case11_1 (tooSmall rfl)) (tooSmall rfl)))

private theorem case11_3 :
    Reject ⟨3, 3, false⟩ ⟨5, 1, true⟩ ⟨11, 1, false⟩ ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))))) (cut3 (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut4 (cut0 (tooLarge rfl) (cut0 (tooLarge rfl) case11_0)) (tooSmall rfl)))) case11_2))

private theorem case11_4 :
    Reject ⟨3, 3, true⟩ ⟨5, 2, true⟩ ⟨11, 2, false⟩ ⟨3, 6, false⟩ ⟨5, 1, true⟩ ⟨11, 2, false⟩ :=
  (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut3 (tooLarge rfl) (cut3 (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut2 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))) (cut2 (cut5 (cut3 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))))

private theorem case11_5 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, true⟩ ⟨11, 1, true⟩ ⟨3, 4, false⟩ ⟨5, 1, true⟩ ⟨11, 2, false⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut3 (tooLarge rfl) (cut5 (tooLarge rfl) (cut3 (tooLarge rfl) (cut3 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))))) (cut3 (cut0 (tooLarge rfl) (cut5 (tooLarge rfl) (cut0 (tooLarge rfl) (cut0 (tooLarge rfl) (cut5 (tooLarge rfl) (tooSmall rfl)))))) (tooSmall rfl)))

private theorem case11_6 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ ⟨3, 4, false⟩ ⟨5, 1, true⟩ ⟨11, 1, false⟩ :=
  (cut2 (cut5 (cut1 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut1 (cut0 (cut3 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))) (cut1 case11_5 (tooSmall rfl))) (cut5 (cut1 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case11_7 :
    Reject ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ ⟨3, 3, false⟩ ⟨5, 1, true⟩ ⟨11, 1, false⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (cut3 (tooLarge rfl) (cut3 (tooLarge rfl) case11_4)) (tooSmall rfl))))) (cut3 (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl)))) case11_6))

private theorem case11_8 :
    Reject ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ ⟨3, 3, true⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))))) (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))) (cut1 (cut4 (tooLarge rfl) (cut4 (cut2 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))) (tooSmall rfl))))

private theorem case11_9 :
    Reject ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut2 (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut3 (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut5 (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))

private theorem case11_10 :
    Reject ⟨3, 3, true⟩ ⟨5, 2, false⟩ ⟨11, 2, false⟩ ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)))) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (cut4 (cut1 (cut2 (cut5 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))

private theorem case11_11 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ ⟨3, 2, true⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut2 (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut0 (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))) (cut5 (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)))

private theorem case11_12 :
    Reject ⟨3, 2, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ ⟨3, 2, false⟩ ⟨5, 2, false⟩ ⟨11, 1, false⟩ :=
  (cut0 (cut3 (tooLarge rfl) (cut3 case11_8 case11_9)) (cut3 (cut0 (cut2 (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl))))) case11_10) case11_11) (tooSmall rfl)))

private theorem case11_13 :
    Reject ⟨3, 1, false⟩ ⟨5, 1, false⟩ ⟨11, 0, false⟩ ⟨3, 1, false⟩ ⟨5, 1, false⟩ ⟨11, 0, false⟩ :=
  (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut1 (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) case11_3))) (cut4 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) case11_7)) case11_12))))))

private theorem exclude11 :
    Reject ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨11, 0, false⟩ ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨11, 0, false⟩ :=
  (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) case11_13))))

private theorem case13_0 :
    Reject ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨13, 1, false⟩ ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨13, 1, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))))))) (cut5 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut2 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl)))))) (tooSmall rfl)))

private theorem case13_1 :
    Reject ⟨3, 3, true⟩ ⟨5, 2, true⟩ ⟨13, 1, false⟩ ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨13, 1, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut3 (cut4 (tooLarge rfl) (cut5 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (cut5 (cut3 (cut4 (tooLarge rfl) (cut2 (cut4 (tooLarge rfl) (cut4 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl)))) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case13_2 :
    Reject ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨13, 1, false⟩ ⟨3, 4, false⟩ ⟨5, 2, true⟩ ⟨13, 1, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut3 (cut1 (tooLarge rfl) (cut5 (cut1 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (tooSmall rfl))) (cut5 (cut3 (cut1 (tooLarge rfl) (cut2 (cut1 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case13_3 :
    Reject ⟨3, 3, true⟩ ⟨5, 2, false⟩ ⟨13, 1, false⟩ ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨13, 1, false⟩ :=
  (cut1 (cut4 (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl)))) case13_1) (cut4 case13_2 (cut2 (cut5 (cut3 (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))

private theorem case13_4 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, true⟩ ⟨13, 1, false⟩ ⟨3, 3, true⟩ ⟨5, 3, false⟩ ⟨13, 1, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut0 (cut4 (tooLarge rfl) (cut5 (cut4 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (tooSmall rfl))) (cut5 (cut0 (cut4 (tooLarge rfl) (cut2 (cut4 (tooLarge rfl) (cut4 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case13_5 :
    Reject ⟨3, 4, false⟩ ⟨5, 3, false⟩ ⟨13, 1, false⟩ ⟨3, 3, true⟩ ⟨5, 2, true⟩ ⟨13, 1, false⟩ :=
  (cut2 (cut5 (tooLarge rfl) (cut0 (cut1 (tooLarge rfl) (cut5 (cut1 (tooLarge rfl) (cut1 (tooLarge rfl) (cut1 (tooLarge rfl) (tooSmall rfl)))) (tooSmall rfl))) (tooSmall rfl))) (cut5 (cut0 (cut1 (tooLarge rfl) (cut2 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)))

private theorem case13_6 :
    Reject ⟨3, 4, false⟩ ⟨5, 2, false⟩ ⟨13, 1, false⟩ ⟨3, 3, true⟩ ⟨5, 2, false⟩ ⟨13, 1, false⟩ :=
  (cut1 (cut4 (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut0 (tooLarge rfl) (tooSmall rfl)))) case13_4) (cut4 case13_5 (cut2 (cut5 (cut0 (cut1 (cut4 (tooLarge rfl) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))

private theorem case13_7 :
    Reject ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨13, 1, false⟩ ⟨3, 3, false⟩ ⟨5, 2, false⟩ ⟨13, 1, false⟩ :=
  (cut0 (cut3 (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) case13_0)) case13_3) (cut3 case13_6 (cut1 (cut4 (cut2 (cut5 (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (tooSmall rfl))) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl)) (tooSmall rfl))))

private theorem case13_8 :
    Reject ⟨3, 1, false⟩ ⟨5, 0, false⟩ ⟨13, 0, false⟩ ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨13, 0, false⟩ :=
  (cut3 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) (cut2 (tooLarge rfl) (cut5 (tooLarge rfl) (cut1 (tooLarge rfl) (cut4 (tooLarge rfl) (cut0 (tooLarge rfl) (cut3 (tooLarge rfl) case13_7)))))))))))

private theorem exclude13 :
    Reject ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨13, 0, false⟩ ⟨3, 0, false⟩ ⟨5, 0, false⟩ ⟨13, 0, false⟩ :=
  (cut0 (tooLarge rfl) case13_8)

private theorem cover {m n : ℕ} (om : Odd m) (on' : Odd n)
    (hc : (m*n).primeFactors.card ≤ 3) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 2 < p ∧ p < q ∧ q < r ∧
      (m*n).primeFactors ⊆ {p,q,r} := by
  let A := (m*n).primeFactors
  let U := A ∪ {3,5,7}
  have h3 : 3 ≤ U.card := by
    have h := card_le_card (show ({3,5,7} : Finset ℕ) ⊆ U from subset_union_right)
    exact le_trans (by decide) h
  obtain ⟨s,hs,hu,hcard⟩ := exists_subsuperset_card_eq (show A ⊆ U from subset_union_left) hc h3
  have primes (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 2 < p := by
    rcases mem_union.mp (hu hp) with ha|ha
    · have pp := Nat.prime_of_mem_primeFactors ha
      have h2 : p ≠ 2 := by
        rintro rfl
        have hd := Nat.dvd_of_mem_primeFactors ha
        obtain ⟨k,hk⟩ := om.mul on'
        omega
      exact ⟨pp,lt_of_le_of_ne pp.two_le h2.symm⟩
    · simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> decide
  obtain ⟨p,hp,hpmin⟩ := exists_min_image s id (card_pos.mp (by omega))
  have hcard' : (s.erase p).card = 2 := by rw [card_erase_of_mem hp,hcard]
  obtain ⟨q,hq,hqmin⟩ := exists_min_image (s.erase p) id (card_pos.mp (by omega))
  have hcard'' : ((s.erase p).erase q).card = 1 := by rw [card_erase_of_mem hq,hcard']
  obtain ⟨r,hr⟩ := card_eq_one.mp hcard''
  have hmem : r ∈ (s.erase p).erase q := hr.symm ▸ mem_singleton_self _
  obtain ⟨hrq,hr'⟩ := mem_erase.mp hmem
  obtain ⟨hqp,hq'⟩ := mem_erase.mp hq
  refine ⟨p,q,r,(primes p hp).1,(primes q hq').1,
    (primes r (mem_erase.mp hr').2).1,(primes p hp).2,
    lt_of_le_of_ne (hpmin q hq') hqp.symm,lt_of_le_of_ne (hqmin r hr') hrq.symm,?_⟩
  rw [← hr, insert_erase hq, insert_erase hp]
  exact hs

private theorem represented {m p q r : ℕ} (hm : 0 < m) (sub : m.primeFactors ⊆ {p,q,r})
    (pq : p < q) (qr : q < r) :
    ∃ i j k : ℕ, m = p^i * q^j * r^k := by
  refine ⟨m.factorization p,m.factorization q,m.factorization r,?_⟩
  have h := prod_subset (f := fun t => t ^ m.factorization t) sub (by
    intro t _ ht
    have eq : m.factorization t = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      simp only [Nat.mem_primeFactors] at ht
      tauto
    rw [eq,pow_zero])
  rw [← Nat.prod_primeFactors_pow_factorization hm.ne'] at h
  simpa [pq.ne,qr.ne,(pq.trans qr).ne,mul_assoc] using h

private theorem ratio_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    val (endpoint p i) = (p:ℝ)^i / (sigma 1 (p^i) : ℝ) := by
  have h : (sigma 1 (p^i) : ℝ) * ((p:ℝ)-1) = (p:ℝ)^(i+1)-1 := by
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact geom_sum_mul (p:ℝ) (i+1)
  have nonzero : (p:ℝ)-1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).ne'
  rw [ep_real hp.two_le, ← h, mul_comm ((p:ℝ)-1), mul_div_mul_right _ _ nonzero]

private theorem factor_ratio {m p q r : ℕ} (pp : p.Prime) (qq : q.Prime) (rr : r.Prime)
    (pq : p < q) (qr : q < r) (hm : 0 < m) (sub : m.primeFactors ⊆ {p,q,r}) :
    ∃ u v w, Fits ⟨p,0,false⟩ u ∧ Fits ⟨q,0,false⟩ v ∧ Fits ⟨r,0,false⟩ w ∧
      (m:ℝ) / (sigma 1 m : ℝ) = u*v*w := by
  obtain ⟨i,j,k,rfl⟩ := represented hm sub pq qr
  refine ⟨val (endpoint p i),val (endpoint q j),val (endpoint r k),
    ⟨pp.two_le,i,Nat.zero_le _,by simp,rfl⟩,⟨qq.two_le,j,Nat.zero_le _,by simp,rfl⟩,
    ⟨rr.two_le,k,Nat.zero_le _,by simp,rfl⟩,?_⟩
  have h1 := ((Nat.coprime_primes pp qq).mpr pq.ne).pow i j
  have h2 := (((Nat.coprime_primes pp rr).mpr (pq.trans qr).ne).pow i k).mul_left
    (((Nat.coprime_primes qq rr).mpr qr.ne).pow j k)
  rw [isMultiplicative_sigma.map_mul_of_coprime h2, isMultiplicative_sigma.map_mul_of_coprime h1,
    ratio_pow pp,ratio_pow qq,ratio_pow rr,div_mul_div_comm,div_mul_div_comm]
  push_cast
  rfl

private theorem bottom_mono {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) :
    val (bottom p) ≤ val (bottom q) := by
  have hp' : 0 < p := by omega
  have hq : 0 < q := by omega
  simp only [val, bottom, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega),
    Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show (p:ℝ) ≤ q by exact_mod_cast h]

private theorem lower {p q r i j k : ℕ} {u v w : ℝ}
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k) (ip : i ≤ p) (jq : j ≤ q) (kr : k ≤ r)
    (hu : Fits ⟨p,0,false⟩ u) (hv : Fits ⟨q,0,false⟩ v) (hw : Fits ⟨r,0,false⟩ w) :
    val (bottom i) * val (bottom j) * val (bottom k) ≤ u*v*w := by
  have u1 := (bottom_mono hi ip).trans (limits hu).2.2.2.1
  have v1 := (bottom_mono hj jq).trans (limits hv).2.2.2.1
  have w1 := (bottom_mono hk kr).trans (limits hw).2.2.2.1
  have nneg (d : ℕ) : 0 ≤ val (bottom d) := by unfold val bottom; positivity
  have pu := (nneg i).trans u1
  have pv := (nneg j).trans v1
  have pw := (nneg k).trans w1
  exact mul_le_mul (mul_le_mul u1 v1 (nneg _) pu) w1 (nneg _) (mul_nonneg pu pv)

private theorem exclude {p q r : ℕ} (pp : p.Prime) (qq : q.Prime) (rr : r.Prime)
    (hp : 2 < p) (pq : p < q) (qr : q < r) :
    Reject ⟨p,0,false⟩ ⟨q,0,false⟩ ⟨r,0,false⟩ ⟨p,0,false⟩ ⟨q,0,false⟩ ⟨r,0,false⟩ := by
  intro u v w x y z a b c d e f eq
  have h (i j k : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
      (ip : i ≤ p) (jq : j ≤ q) (kr : k ≤ r) :
      2 * (val (bottom i) * val (bottom j) * val (bottom k)) ≤ 1 := by
    rw [two_mul, ← eq]
    exact add_le_add (lower hi hj hk ip jq kr a b c) (lower hi hj hk ip jq kr d e f)
  have h1 := pp.eq_two_or_odd
  have h2 := qq.eq_two_or_odd
  have h3 := rr.eq_two_or_odd
  have ep : p = 3 := by
    by_contra hne
    have l := h 5 7 9 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    norm_num [val,bottom] at l
  have eq5 : q = 5 := by
    by_contra hne
    have l := h 3 7 9 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    norm_num [val,bottom] at l
  have lt : r < 17 := by
    by_contra hne
    have l := h 3 5 17 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    norm_num [val,bottom] at l
  have ne9 : r ≠ 9 := fun he => (by decide : ¬Nat.Prime 9) (he ▸ rr)
  have ne15 : r ≠ 15 := fun he => (by decide : ¬Nat.Prime 15) (he ▸ rr)
  subst p q
  rcases (show r = 7 ∨ r = 11 ∨ r = 13 by omega) with rfl|rfl|rfl
  · exact exclude7 u v w x y z a b c d e f eq
  · exact exclude11 u v w x y z a b c d e f eq
  · exact exclude13 u v w x y z a b c d e f eq

end

theorem target_bound : B22AmicableMinOddPrimeFactorsBound (4/1) := by
  intro m n om on' hm hn _ hm' hn'
  rw [div_one]
  suffices 4 ≤ (m*n).primeFactors.card by exact_mod_cast this
  by_contra h
  obtain ⟨p,q,r,pp,qq,rr,hp,pq,qr,sub⟩ := cover om on' (by omega)
  have pos := Nat.mul_pos hm hn
  obtain ⟨u,v,w,a,b,c,l⟩ := factor_ratio pp qq rr pq qr hm
    ((Nat.primeFactors_mono (dvd_mul_right m n) pos.ne').trans sub)
  obtain ⟨x,y,z,d,e,f,g⟩ := factor_ratio pp qq rr pq qr hn
    ((Nat.primeFactors_mono (dvd_mul_left n m) pos.ne').trans sub)
  apply exclude pp qq rr hp pq qr u v w x y z a b c d e f
  rw [← l, ← g, sigma_one_apply, sigma_one_apply, hm', hn', ← add_div, Nat.cast_add]
  exact div_self (by positivity)

end SharpBounds

#print axioms SharpBounds.target_bound
