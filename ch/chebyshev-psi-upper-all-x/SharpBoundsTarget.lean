import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring

/- Adapted from jcobosmeta/lean-matveev-theorem at commit 3bb563d2a1dcf0fe2f340e1fbb8582d819c54b6f.
The upstream IEANTN Rosser–Schoenfeld strategy is credited to Håkon Lonmo and Akula.
Modifications tighten all verifier thresholds, change the certificate precision at n = 113,
and prove the CrowdSharp real-variable statement. Apache-2.0 license text is appended. -/

-- Adapted from Matveev.PackedCheck.
section
/-!
# A bitwise check that a floor sum is nonnegative over a whole period

Used for the bound `rosser_schoenfeld_psi` (`docs/blueprint/rosser-schoenfeld.md`).

Let `E(n) = Σ a ⌊n/d⌋` over a list of `(d, a)` with `d ∣ M` and `Σ a M/d = 0` ("balanced"). Pack the
values `E(n) + 2^w − b(n)`, `n < M`, into the digits of one number `X` in base `B = 2^{w+1}`.
* The geometric sums give `X` in closed form (`E_geom`), with one term for each `d`.
* By balance `|E| ≤ Σ|a|`, so the digits do not overflow (`abs_E_le`).
* `b(n) ≤ E(n)` for all `n < M` iff the top bit of every digit is set, which is one `&&&`.

`packed_sound`: the check is sound. Balance is needed: without it, a wrong list can pass the test.
-/

open Finset

namespace Matveev

namespace PackedCheck

/-- `Σ_{n<M} f(n) B^n`. -/
def pack (B M : ℕ) (f : ℕ → ℕ) : ℕ := ∑ n ∈ range M, f n * B ^ n

lemma pack_lt {B M : ℕ} (_hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ n < M, f n < B) : pack B M f < B ^ M := by
  induction M with
  | zero => simp [pack]
  | succ M ih =>
    have h1 := ih fun n hn ↦ hf n (by omega)
    have h2 := hf M (by omega)
    unfold pack at h1 ⊢
    rw [sum_range_succ, pow_succ]
    calc _ < B ^ M + f M * B ^ M := by omega
      _ = (f M + 1) * B ^ M := by ring
      _ ≤ B * B ^ M := Nat.mul_le_mul_right _ h2
      _ = B ^ M * B := mul_comm _ _

/-- The digits of `pack`. -/
lemma pack_div_mod {B M : ℕ} (hB : 0 < B) {f : ℕ → ℕ} (hf : ∀ n < M, f n < B) {n : ℕ} (hn : n < M) :
    pack B M f / B ^ n % B = f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  have hlow : pack B n f < B ^ n := pack_lt hB fun i hi ↦ hf i (by omega)
  have hsplit : pack B (n + k + 1) f =
      pack B n f + B ^ n * (f n + B * ∑ i ∈ range k, f (n + 1 + i) * B ^ i) := by
    unfold pack
    rw [show n + k + 1 = n + (k + 1) by ring, sum_range_add, sum_range_succ', mul_add, mul_sum,
      mul_sum]
    simp only [add_zero]
    rw [add_comm (∑ i ∈ range k, _), mul_comm (f n)]
    congr 2
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show n + (i + 1) = n + 1 + i by ring]
    ring
  rw [hsplit, Nat.add_mul_div_left _ _ (pow_pos hB n), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf n hn)]

/-- The bitwise test: all the digits are at least `2^w`. -/
lemma le_of_land_eq {w M : ℕ} {f : ℕ → ℕ} (hf : ∀ n < M, f n < 2 ^ (w + 1))
    (h : pack (2 ^ (w + 1)) M f &&& pack (2 ^ (w + 1)) M (fun _ ↦ 2 ^ w) =
      pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w) {n : ℕ} (hn : n < M) : 2 ^ w ≤ f n := by
  have key : ∀ g : ℕ → ℕ, (∀ n < M, g n < 2 ^ (w + 1)) →
      (pack (2 ^ (w + 1)) M g).testBit ((w + 1) * n + w) = (g n).testBit w := by
    intro g hg
    have h1 := pack_div_mod (pow_pos two_pos (w + 1)) hg hn
    rw [← pow_mul] at h1
    rw [← h1, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [add_comm]
  have hH : (2 : ℕ) ^ w < 2 ^ (w + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have e := congrArg (fun x ↦ x.testBit ((w + 1) * n + w)) h
  simp only [Nat.testBit_land] at e
  rw [key f hf, key _ fun _ _ ↦ hH, Nat.testBit_two_pow_self, Bool.and_true] at e
  exact Nat.ge_two_pow_of_testBit e

/-- `(B − 1) Σ_{n<dq} (⌊n/d⌋ + 1) B^n = q B^{dq} − Σ_{j<q} B^{dj}`. -/
lemma floor_geom (B : ℤ) {d : ℕ} (hd : 0 < d) (q : ℕ) :
    (B - 1) * ∑ n ∈ range (d * q), (((n / d : ℕ) : ℤ) + 1) * B ^ n =
      q * B ^ (d * q) - ∑ j ∈ range q, B ^ (d * j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hblock : ∑ i ∈ range d, (((d * q + i) / d : ℕ) + 1 : ℤ) * B ^ (d * q + i) =
        (q + 1) * B ^ (d * q) * ∑ i ∈ range d, B ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (mem_range.mp hi), add_zero, pow_add]
      ring
    rw [Nat.mul_succ, sum_range_add, mul_add, ih, sum_range_succ, hblock]
    have hg : (B - 1) * ∑ i ∈ range d, B ^ i = B ^ d - 1 := by
      rw [mul_comm]; exact geom_sum_mul B d
    have : (B - 1) * ((q + 1) * B ^ (d * q) * ∑ i ∈ range d, B ^ i) =
        (q + 1) * B ^ (d * q) * (B ^ d - 1) := by rw [← hg]; ring
    rw [this, pow_add]
    push_cast
    ring

/-- `E(n) = Σ a ⌊n/d⌋`. -/
def E (l : List (ℕ × ℤ)) (n : ℕ) : ℤ := (l.map fun t ↦ t.2 * ((n / t.1 : ℕ) : ℤ)).sum

/-- If `Σ a M/d = 0`, then `|E(n)| ≤ Σ |a|`. -/
lemma abs_E_le {l : List (ℕ × ℤ)} {M : ℕ} (hM : 0 < M) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    |E l n| ≤ (l.map fun t ↦ |t.2|).sum := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) →
      |E l n * M - n * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum| ≤
        (l.map fun t ↦ |t.2|).sum * M := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      have hdm : ((n : ℕ) : ℤ) = t.1 * ((n / t.1 : ℕ) : ℤ) + ((n % t.1 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod n t.1).symm
      have hr0 : (0 : ℤ) ≤ ((n % t.1 : ℕ) : ℤ) := Int.natCast_nonneg _
      have hrd : ((n % t.1 : ℕ) : ℤ) ≤ t.1 := by exact_mod_cast (Nat.mod_lt n hd).le
      have hMq : (M : ℤ) = t.1 * q := by exact_mod_cast hq
      have h2 : |t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ))| ≤ |t.2| * M := by
        have e : t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ)) =
            t.2 * -(((n % t.1 : ℕ) : ℤ) * q) := by
          rw [hMd, hMq]
          linear_combination (-(t.2 * (q : ℤ))) * hdm
        rw [e, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hr0 (Int.natCast_nonneg q)), hMq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrd (Int.natCast_nonneg q)) (abs_nonneg _)
      have h3 := abs_add_le
        (t.2 * ((n / t.1 : ℕ) : ℤ) * M - n * (t.2 * ((M / t.1 : ℕ) : ℤ)))
        ((l.map fun t ↦ t.2 * ((n / t.1 : ℕ) : ℤ)).sum * M -
          n * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum)
      refine (le_of_eq (congrArg abs ?_)).trans (h3.trans ((add_le_add h2 h1).trans (le_of_eq ?_)))
      · ring
      · ring
  have h := key l hl
  rw [hbal, mul_zero, sub_zero, abs_mul, Nat.abs_cast] at h
  exact le_of_mul_le_mul_right h (by exact_mod_cast hM)

/-- `(B − 1) Σ_{n<M} (E(n) + Σ a) B^n = B^M Σ a M/d − Σ a Σ_j B^{dj}`. -/
lemma E_geom (B : ℤ) {M : ℕ} {l : List (ℕ × ℤ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    (B - 1) * ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n =
      B ^ M * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum -
        (l.map fun t ↦ t.2 * ∑ j ∈ range (M / t.1), B ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
    have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
    have h2 := floor_geom B hd q
    rw [← hq] at h2
    have hs : ∑ n ∈ range M, (E (t :: l) n + ((t :: l).map Prod.snd).sum) * B ^ n =
        t.2 * ∑ n ∈ range M, (((n / t.1 : ℕ) : ℤ) + 1) * B ^ n +
          ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      simp only [E, List.map_cons, List.sum_cons]
      ring
    rw [hs, mul_add, h1, mul_left_comm, h2]
    simp only [List.map_cons, List.sum_cons, hMd]
    ring

/-- **The packed check is sound.** `X` is the number the kernel computes. -/
theorem packed_sound {w M : ℕ} (hM : 0 < M) {l : List (ℕ × ℤ)}
    (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) {c : ℕ} (b : ℕ → ℕ)
    (hb : ∀ n, b n ≤ c) (hsize : (l.map fun t ↦ |t.2|).sum + c < 2 ^ w) {X : ℕ}
    (hX : ((2 : ℤ) ^ (w + 1) - 1) * (X + pack (2 ^ (w + 1)) M b) =
      ((2 : ℤ) ^ (w + 1) - 1) * (pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w) -
        (l.map Prod.snd).sum * (((2 : ℤ) ^ (w + 1)) ^ M - 1) -
        (l.map fun t ↦ t.2 * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum)
    (hland : X &&& pack (2 ^ (w + 1)) M (fun _ ↦ 2 ^ w) = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w)
    {n : ℕ} (hn : n < M) : (b n : ℤ) ≤ E l n := by
  set B : ℤ := (2 : ℤ) ^ (w + 1) with hB
  have hE := fun n ↦ abs_E_le hM hl hbal n
  -- the digits
  have hpos : ∀ n, 0 ≤ E l n + 2 ^ w - b n := fun n ↦ by
    have h1 := (abs_le.mp (hE n)).1
    have h2 : (b n : ℤ) ≤ c := by exact_mod_cast hb n
    linarith
  set f : ℕ → ℕ := fun n ↦ (E l n + 2 ^ w - b n).toNat with hf
  have hfZ : ∀ n, (f n : ℤ) = E l n + 2 ^ w - b n := fun n ↦ Int.toNat_of_nonneg (hpos n)
  have hflt : ∀ n < M, f n < 2 ^ (w + 1) := fun n _ ↦ by
    have h1 := (abs_le.mp (hE n)).2
    have h2 : (0 : ℤ) ≤ b n := Int.natCast_nonneg _
    have h3 : (0 : ℤ) ≤ c := Int.natCast_nonneg _
    have h4 : (f n : ℤ) < 2 ^ (w + 1) := by rw [hfZ, pow_succ]; linarith
    exact_mod_cast h4
  have hB1 : B - 1 ≠ 0 := by
    have : (2 : ℤ) ^ 1 ≤ B := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hgeom : (B - 1) * ∑ n ∈ range M, B ^ n = B ^ M - 1 := by
    rw [mul_comm]; exact geom_sum_mul B M
  have hcast : ∀ g : ℕ → ℕ, ((pack (2 ^ (w + 1)) M g : ℕ) : ℤ) =
      ∑ n ∈ range M, (g n : ℤ) * B ^ n := fun g ↦ by simp [pack, hB]
  have hXf : X = pack (2 ^ (w + 1)) M f := by
    have hg := E_geom B hl
    rw [hbal, mul_zero, zero_sub] at hg
    have h1 : (X : ℤ) + (pack (2 ^ (w + 1)) M b : ℕ) =
        ((pack (2 ^ (w + 1)) M f : ℕ) : ℤ) + (pack (2 ^ (w + 1)) M b : ℕ) := by
      apply mul_left_cancel₀ hB1
      rw [hX, hcast f, hcast b, hcast, ← sum_add_distrib]
      have e : ∑ n ∈ range M, ((f n : ℤ) * B ^ n + (b n : ℤ) * B ^ n) =
          ∑ n ∈ range M, (E l n + (l.map Prod.snd).sum) * B ^ n +
            (∑ n ∈ range M, ((2 ^ w : ℕ) : ℤ) * B ^ n -
              (l.map Prod.snd).sum * ∑ n ∈ range M, B ^ n) := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [hfZ]; push_cast; ring
      rw [e, mul_add, hg]
      linear_combination (l.map Prod.snd).sum * hgeom
    exact_mod_cast add_right_cancel h1
  rw [hXf] at hland
  have h := le_of_land_eq hflt hland hn
  have h' : (2 : ℤ) ^ w ≤ f n := by exact_mod_cast h
  rw [hfZ] at h'
  linarith

end PackedCheck

end Matveev
end

-- Adapted from Matveev.PeriodCheck.
section
/-!
# The period check, in a form the kernel can evaluate

`check w M K c neg pos` is a `Bool` built from `ℕ` operations only, for the weights `−v` at `d`
(`(d, v) ∈ neg`) and `v` at `d` (`(d, v) ∈ pos`). If it is `true`, then
`c·[1 ≤ n < K] ≤ E(n)` for every `n < M` (`check_sound`), and `0 ≤ E(n)` for every `n`
(`check_nonneg`, by periodicity).

The theorems are about arbitrary lists, so that the elaborator never meets the large numbers; a
concrete check is evaluated with `decide +kernel`. Besides the bitwise test, `check` verifies that
the `d` divide `M`, that the weights are balanced, that the digits do not overflow, and the identity
(`hX` of `packed_sound`) that defines the packed number.
-/

open Finset

namespace Matveev

namespace PackedCheck

/-- `(B^M − 1)/(B^d − 1)`, `B = 2^{w+1}`. -/
def geo (w M d : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1)
    (Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) d)) 1)

/-- `Σ v · geo d`. -/
def geoSum (w M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (geo w M t.1)) r) 0

/-- `Σ v · M/d`. -/
def quotSum (M : ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  l.foldr (fun t r ↦ Nat.add (Nat.mul t.2 (Nat.div M t.1)) r) 0

/-- `Σ v`. -/
def valSum (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun t r ↦ Nat.add t.2 r) 0

/-- All the `d` are positive divisors of `M`. -/
def divs (M : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.foldr (fun t r ↦ and (and (Nat.ble 1 t.1) (Nat.beq (Nat.mod M t.1) 0)) r) true

/-- `B^M − 1`. -/
def top (w M : ℕ) : ℕ := Nat.sub (Nat.pow 2 (Nat.mul (Nat.succ w) M)) 1

/-- `Σ_{n<M} 2^w B^n`. -/
def hi (w M : ℕ) : ℕ := Nat.mul (Nat.pow 2 w) (geo w M 1)

/-- `Σ_{1≤n<K} c B^n`. -/
def ind (w K c : ℕ) : ℕ := Nat.mul c (Nat.sub (geo w K 1) 1)

/-- The packed number. -/
def packed (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : ℕ :=
  Nat.sub (Nat.add (Nat.div (Nat.sub
    (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))
    (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
      (Nat.sub (Nat.pow 2 (Nat.succ w)) 1)) (hi w M)) (ind w K c)

/-- The whole check, given the packed number `X`. -/
def checkAt (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) (X : ℕ) : Bool :=
  and (and (and (divs M neg) (divs M pos)) (and (Nat.beq (quotSum M neg) (quotSum M pos))
    (and (Nat.ble (Nat.succ (Nat.add (Nat.add (valSum neg) (valSum pos)) c)) (Nat.pow 2 w))
      (and (Nat.ble 1 K) (Nat.ble K M)))))
  (and (Nat.beq
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (Nat.add X (ind w K c)))
      (Nat.add (geoSum w M pos) (Nat.mul (valSum pos) (top w M))))
    (Nat.add (Nat.mul (Nat.sub (Nat.pow 2 (Nat.succ w)) 1) (hi w M))
      (Nat.add (geoSum w M neg) (Nat.mul (valSum neg) (top w M)))))
  (Nat.beq (Nat.land X (hi w M)) (hi w M)))

/-- The whole check. -/
def check (w M K c : ℕ) (neg pos : List (ℕ × ℕ)) : Bool :=
  checkAt w M K c neg pos (packed w M K c neg pos)

/-- The weights: `−v` for `neg`, `v` for `pos`. -/
def weights (neg pos : List (ℕ × ℕ)) : List (ℕ × ℤ) :=
  neg.map (fun t ↦ (t.1, -(t.2 : ℤ))) ++ pos.map fun t ↦ (t.1, (t.2 : ℤ))

lemma geo_eq (w : ℕ) {M d : ℕ} (hd : 0 < d) (h : d ∣ M) :
    geo w M d = ∑ j ∈ range (M / d), (2 ^ (w + 1)) ^ (d * j) := by
  obtain ⟨q, rfl⟩ := h
  have h2 : 2 ≤ (2 ^ (w + 1)) ^ d := by
    rw [← pow_mul]
    exact le_self_pow₀ (by norm_num) (Nat.mul_pos (Nat.succ_pos w) hd).ne'
  have e := Nat.geomSum_eq h2 q
  rw [Nat.mul_div_cancel_left q hd]
  simp only [pow_mul]
  rw [e]
  change (2 ^ ((w + 1) * (d * q)) - 1) / (2 ^ ((w + 1) * d) - 1) = _
  rw [pow_mul, pow_mul, pow_mul]

lemma divs_iff {M : ℕ} {l : List (ℕ × ℕ)} (h : divs M l = true) :
    ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [divs, List.foldr_cons, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h2)⟩
    · exact ih h3 s hs

lemma geoSum_eq (w : ℕ) {M : ℕ} {l : List (ℕ × ℕ)} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) :
    ((geoSum w M l : ℕ) : ℤ) = (l.map fun t ↦
      (t.2 : ℤ) * ∑ j ∈ range (M / t.1), ((2 : ℤ) ^ (w + 1)) ^ (t.1 * j)).sum := by
  induction l with
  | nil => simp [geoSum]
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have e : geoSum w M (t :: l) = t.2 * geo w M t.1 + geoSum w M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, h1, geo_eq w hd hdvd]
    simp

lemma quotSum_eq (M : ℕ) (l : List (ℕ × ℕ)) :
    ((quotSum M l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ) * ((M / t.1 : ℕ) : ℤ)).sum := by
  induction l with
  | nil => simp [quotSum]
  | cons t l ih =>
    have e : quotSum M (t :: l) = t.2 * (M / t.1) + quotSum M l := rfl
    rw [e, Nat.cast_add, Nat.cast_mul, ih]
    simp

lemma valSum_eq (l : List (ℕ × ℕ)) : ((valSum l : ℕ) : ℤ) = (l.map fun t ↦ (t.2 : ℤ)).sum := by
  induction l with
  | nil => simp [valSum]
  | cons t l ih =>
    have e : valSum (t :: l) = t.2 + valSum l := rfl
    rw [e, Nat.cast_add, ih]
    simp

lemma sum_map_neg' {α : Type*} (l : List α) (f : α → ℤ) :
    (l.map fun t ↦ -f t).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Sums over the weights. -/
lemma sum_weights (neg pos : List (ℕ × ℕ)) (g : ℕ → ℤ) :
    ((weights neg pos).map fun t ↦ t.2 * g t.1).sum =
      (pos.map fun t ↦ (t.2 : ℤ) * g t.1).sum - (neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
  rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map]
  have e : (neg.map ((fun t : ℕ × ℤ ↦ t.2 * g t.1) ∘ fun t ↦ (t.1, -(t.2 : ℤ)))).sum =
      -(neg.map fun t ↦ (t.2 : ℤ) * g t.1).sum := by
    rw [← sum_map_neg']
    congr 2
    funext t
    simp
  rw [e]
  simp only [Function.comp_def]
  ring

lemma checkAt_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} {X : ℕ}
    (h : checkAt w M K c neg pos X = true) :
    (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M) ∧
      ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 ∧ 0 < M ∧
      ∀ n < M, ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n := by
  simp only [checkAt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hp⟩, hbal, hsize, hK1, hKM⟩, hX, hland⟩ := h
  replace hn := divs_iff hn
  replace hp := divs_iff hp
  replace hbal := Nat.eq_of_beq_eq_true hbal
  replace hsize := Nat.le_of_ble_eq_true hsize
  replace hK1 := Nat.le_of_ble_eq_true hK1
  replace hKM := Nat.le_of_ble_eq_true hKM
  replace hX := Nat.eq_of_beq_eq_true hX
  replace hland := Nat.eq_of_beq_eq_true hland
  have hM : 0 < M := by omega
  have hl : ∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ M := by
    intro t ht
    rw [weights, List.mem_append, List.mem_map, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact hn s hs
    · exact hp s hs
  have hbal' : ((weights neg pos).map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0 := by
    rw [sum_weights neg pos fun d ↦ ((M / d : ℕ) : ℤ), ← quotSum_eq, ← quotSum_eq, hbal, sub_self]
  refine ⟨hl, hbal', hM, fun n hn' ↦ ?_⟩
  -- the size condition
  have habs : ((weights neg pos).map fun t ↦ |t.2|).sum = (valSum neg + valSum pos : ℕ) := by
    rw [weights, List.map_append, List.sum_append, List.map_map, List.map_map, Nat.cast_add,
      valSum_eq, valSum_eq]
    congr 1
    · congr 2; funext t; simp
    · congr 2; funext t; simp
  have hsum : ((weights neg pos).map Prod.snd).sum = (valSum pos : ℤ) - valSum neg := by
    have e := sum_weights neg pos fun _ ↦ 1
    simp only [mul_one] at e
    rw [valSum_eq, valSum_eq, ← e]
  set b : ℕ → ℕ := fun n ↦ if 1 ≤ n ∧ n < K then c else 0 with hb
  -- the packed constants
  have hB : 2 ≤ 2 ^ (w + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero w)
  have hgeo : ∀ N, geo w N 1 = ∑ j ∈ range N, (2 ^ (w + 1)) ^ j := fun N ↦ by
    have := geo_eq w one_pos (one_dvd N)
    simpa using this
  have hhi : hi w M = pack (2 ^ (w + 1)) M fun _ ↦ 2 ^ w := by
    change 2 ^ w * geo w M 1 = _
    rw [hgeo, pack, mul_sum]
  have hind : ind w K c = pack (2 ^ (w + 1)) M b := by
    change c * (geo w K 1 - 1) = _
    have h1 : pack (2 ^ (w + 1)) M b = ∑ n ∈ range K, b n * (2 ^ (w + 1)) ^ n := by
      rw [pack]
      refine (sum_subset (range_subset_range.mpr hKM) fun n _ hn ↦ ?_).symm
      have : ¬(1 ≤ n ∧ n < K) := fun h ↦ hn (mem_range.mpr h.2)
      simp [hb, this]
    rw [h1, hgeo]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hK1
    have e0 : b 0 = 0 := by simp [hb]
    rw [hk, sum_range_succ', sum_range_succ', pow_zero, Nat.add_sub_cancel, mul_sum, e0, zero_mul,
      add_zero]
    refine sum_congr rfl fun i hi ↦ ?_
    have : 1 ≤ i + 1 ∧ i + 1 < K := by have := mem_range.mp hi; omega
    simp only [hb]
    rw [ite_eq_left this]
  refine packed_sound (w := w) hM hl hbal' b (c := c) (fun n ↦ ?_) ?_ (X := X) ?_ ?_ hn'
  · simp only [hb]; split_ifs <;> omega
  · rw [habs]
    have hs : valSum neg + valSum pos + c < 2 ^ w := hsize
    exact_mod_cast hs
  · have h1 : (2 ^ (w + 1) - 1) * (X + ind w K c) + (geoSum w M pos + valSum pos * top w M) =
        (2 ^ (w + 1) - 1) * hi w M + (geoSum w M neg + valSum neg * top w M) := hX
    have ht : ((top w M : ℕ) : ℤ) = ((2 : ℤ) ^ (w + 1)) ^ M - 1 := by
      change ((2 ^ ((w + 1) * M) - 1 : ℕ) : ℤ) = _
      rw [Nat.cast_sub Nat.one_le_two_pow, ← pow_mul]
      push_cast
      ring
    have hZ := congrArg (fun x : ℕ ↦ (x : ℤ)) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ (w + 1)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one, ht] at hZ
    have hS := sum_weights neg pos fun d ↦ ∑ j ∈ range (M / d), ((2 : ℤ) ^ (w + 1)) ^ (d * j)
    rw [← geoSum_eq w hn, ← geoSum_eq w hp] at hS
    rw [hS, hsum, ← hind, ← hhi]
    linear_combination hZ
  · rw [← hhi]; exact hland

/-- **Soundness of the period check** on one period. -/
theorem check_sound {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    {n : ℕ} (hn : n < M) :
    ((if 1 ≤ n ∧ n < K then c else 0 : ℕ) : ℤ) ≤ E (weights neg pos) n :=
  (checkAt_sound h).2.2.2 n hn

lemma E_mod {l : List (ℕ × ℤ)} {M : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M)
    (hbal : (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum = 0) (n : ℕ) :
    E l n = E l (n % M) := by
  have key : ∀ l : List (ℕ × ℤ), (∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ M) → E l n =
      E l (n % M) + (n / M : ℕ) * (l.map fun t ↦ t.2 * ((M / t.1 : ℕ) : ℤ)).sum := by
    intro l
    induction l with
    | nil => simp [E]
    | cons t l ih =>
      intro hl
      have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
      obtain ⟨hd, q, hq⟩ := hl t List.mem_cons_self
      have hMd : M / t.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hd
      have e : n / t.1 = n % M / t.1 + n / M * q := by
        conv_lhs => rw [← Nat.mod_add_div n M]
        rw [show n % M + M * (n / M) = n % M + t.1 * (n / M * q) by
          conv_lhs => rw [show M * (n / M) = t.1 * q * (n / M) by rw [← hq]]
          ring]
        exact Nat.add_mul_div_left _ _ hd
      simp only [E, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, hMd, e]
      push_cast
      ring
  rw [key l hl, hbal, mul_zero, add_zero]

/-- **Soundness of the period check** for every `n`. -/
theorem check_nonneg {w M K c : ℕ} {neg pos : List (ℕ × ℕ)} (h : check w M K c neg pos = true)
    (n : ℕ) : 0 ≤ E (weights neg pos) n := by
  obtain ⟨hl, hbal, hM, hE⟩ := checkAt_sound h
  rw [E_mod hl hbal]
  exact (Int.natCast_nonneg _).trans (hE _ (Nat.mod_lt n hM))

end PackedCheck

end Matveev
end

-- Adapted from Matveev.RS12Weights.
section
/-
The list of weights in this file is
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the list: Akula, PNT+ contributors

Source: https://github.com/teorth/IEANTN, commit 6664139ccebea21ecdb9bd94539fc75d77564794,
`Solutions/RosserSchoenfeld1962.v1/RS12/Weights.lean` (`factorialWeights`), a port of hakonlonmo's
fork of PrimeNumberTheoremAnd.
Changes: the list is split by sign, into `(d, |weight|)`. The rest of this file is new.
-/

/-!
# The weights for the Rosser–Schoenfeld bound, and their period check

The weights `w(d)` (times `10⁶`) on divisors of `360360` are due to the authors named above. Here
`[1 ≤ n < 60]·10⁶ ≤ Σ w(d)⌊n/d⌋` for all `n < 360360`, and the sum is `≥ 0` for all `n`. The source
checks this with tables; here `PeriodCheck.check` is evaluated by the kernel (`decide +kernel`).
-/

namespace Matveev

namespace RS12

open PackedCheck

/-- The negative weights, as `(d, −w(d)·10⁶)`. -/
def neg : List (ℕ × ℕ) := [
  (2, 1000000), (3, 1000000), (5, 1000000), (7, 1000000), (11, 1000000), (13, 1000000),
  (18, 1000000), (20, 1000000), (24, 1000000), (30, 2000000), (42, 2000000), (44, 1000000),
  (63, 1000000), (70, 2000000), (78, 205578), (84, 277734), (104, 794422), (105, 2205578),
  (110, 2402378), (130, 2000000), (154, 219841), (156, 574581), (165, 1000000), (180, 483312),
  (182, 2000000), (195, 394321), (198, 1811257), (231, 2000000), (234, 196800), (252, 2722266),
  (273, 2205578), (286, 987431), (360, 1402378), (385, 718645), (420, 108788), (429, 819056),
  (440, 3277734), (455, 2000000), (495, 75412), (616, 1466477), (630, 4296847), (660, 2519652),
  (840, 2562012), (1001, 3172687), (1092, 1939152), (1540, 2707420), (1560, 1955096),
  (1638, 523470), (2145, 701158), (2310, 597013), (2730, 3063059), (2772, 43821), (3640, 2616536),
  (3960, 1589734), (4095, 298593), (4290, 1006349), (6006, 1836980), (6435, 234346),
  (6552, 434282), (12870, 428428), (18018, 870478), (20020, 587950), (27720, 1220010),
  (40040, 1327486), (45045, 1373945), (72072, 1595971), (120120, 1522774), (180180, 1088091),
  (360360, 3387801)]

/-- The positive weights, as `(d, w(d)·10⁶)`. -/
def pos : List (ℕ × ℕ) := [
  (1, 1000000), (6, 1000000), (10, 1000000), (14, 1000000), (15, 1000000), (21, 1000000),
  (22, 1000000), (26, 1000000), (35, 1000000), (36, 1000000), (39, 205578), (40, 794422),
  (55, 1000000), (65, 1000000), (88, 483312), (90, 1000000), (91, 2000000), (99, 1000000),
  (117, 311110), (120, 1091269), (126, 3000000), (140, 386522), (143, 1613478), (168, 1277734),
  (210, 5205578), (220, 3402378), (260, 1000000), (264, 516688), (280, 193009), (308, 219841),
  (312, 1369003), (315, 1205578), (330, 2607957), (390, 732601), (396, 191622), (462, 2588360),
  (468, 1000000), (504, 487053), (520, 1000000), (546, 4234004), (572, 373953), (585, 155368),
  (693, 1000000), (728, 1794422), (770, 1066094), (780, 1236301), (792, 619635), (819, 894468),
  (910, 1101056), (924, 264640), (1155, 633527), (1260, 1502425), (1287, 1063371), (1320, 929259),
  (1365, 1805477), (1386, 45745), (1430, 848487), (1980, 73427), (2002, 3207271), (2520, 218627),
  (2574, 91909), (3080, 1167780), (3465, 427269), (8008, 177542), (10920, 2466174)]

set_option maxHeartbeats 3200000 in
/-- The kernel evaluates the whole check. -/
theorem check_weights : check 29 360360 60 1000000 neg pos = true := by decide +kernel

/-- `0 ≤ Σ w(d)⌊n/d⌋`. -/
theorem E_nonneg (n : ℕ) : 0 ≤ E (weights neg pos) n := check_nonneg check_weights n

/-- `10⁶ ≤ Σ w(d)⌊n/d⌋·10⁶` for `1 ≤ n < 60`. -/
theorem le_E {n : ℕ} (h1 : 1 ≤ n) (h60 : n < 60) : 1000000 ≤ E (weights neg pos) n := by
  have h := check_sound check_weights (show n < 360360 by omega)
  rw [ite_eq_left ⟨h1, h60⟩] at h
  exact_mod_cast h

end RS12

end Matveev
end

-- Adapted from Matveev.PsiRecurrence.
section
/-!
# `ψ(n) ≤ 1.038820579 n` for all `n`, from the range `n ≤ 500000`

Chebyshev's method with the weights of `Matveev/RS12Weights.lean`. The strategy is that of
`RosserSchoenfeld1962.v1` in teorth/IEANTN (see `docs/blueprint/rosser-schoenfeld.md`); the proofs
here were written independently.

Let `T(N) = log N! = Σ_{m ≤ N} Λ(m)⌊N/m⌋`.
* `sum_weights_T`: `Σ w(d) T(⌊N/d⌋) = Σ_m Λ(m) E(⌊N/m⌋)`, and `E ≥ 0`, `E ≥ 1` on `[1, 60)`. So
  `ψ(N) − ψ(N/60) ≤ Σ w(d) T(⌊N/d⌋)` (`psi_sub_le`).
* `T(⌊y⌋) = y log y − y + O(log y + 1)` (Mathlib), and `Σ w(d)/d = 0`. So the sum is at most
  `A N + (Σ|w|)(log N + 1)`, `A = −Σ w(d) log d/d ≤ 1.0156` (`slope_le`).
* `psi_le_of_finite`: strong induction.
-/

open Finset Real
open ArithmeticFunction hiding log

namespace Matveev

namespace RS12

open PackedCheck

/-- `T(N) = Σ_{n ≤ N} log n`. -/
noncomputable def T (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, log n

lemma T_eq (N : ℕ) : T N = ∑ m ∈ Ioc 0 N, Λ m * ((N / m : ℕ) : ℝ) := by
  rw [T, ← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  rfl

lemma T_div {N d : ℕ} (hd : 0 < d) :
    T (N / d) = ∑ m ∈ Ioc 0 N, Λ m * ((N / m / d : ℕ) : ℝ) := by
  rw [T_eq]
  have e : ∀ m, N / d / m = N / m / d := fun m ↦ Nat.div_right_comm N d m
  simp only [e]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N d)) fun m hm hm' ↦ ?_
  have hlt : N / d < m := by
    by_contra h
    exact hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, not_lt.mp h⟩)
  rw [← e, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

lemma sum_T (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) (N : ℕ) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum =
      ∑ m ∈ Ioc 0 N, Λ m * ((E l (N / m) : ℤ) : ℝ) := by
  induction l with
  | nil => simp [E]
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons, ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs),
      T_div (hl t List.mem_cons_self), mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    simp only [E, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

lemma psi_nat (N : ℕ) : Chebyshev.psi N = ∑ m ∈ Ioc 0 N, Λ m := by
  rw [Chebyshev.psi, Nat.floor_natCast]

lemma weights_spec : (∀ t ∈ weights neg pos, 0 < t.1 ∧ t.1 ∣ 360360) ∧
    ((weights neg pos).map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum = 0 :=
  ⟨(checkAt_sound check_weights).1, (checkAt_sound check_weights).2.1⟩

/-- `ψ(N) − ψ(N/60) ≤ Σ w(d) T(⌊N/d⌋)`. -/
theorem psi_sub_le (N : ℕ) : 1000000 * (Chebyshev.psi N - Chebyshev.psi (N / 60 : ℕ)) ≤
    ((weights neg pos).map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum := by
  rw [sum_T _ fun t ht ↦ (weights_spec.1 t ht).1, psi_nat, psi_nat,
    ← sum_Ioc_consecutive _ (Nat.zero_le (N / 60)) (Nat.div_le_self N 60), add_sub_cancel_left,
    ← sum_Ioc_consecutive _ (Nat.zero_le (N / 60)) (Nat.div_le_self N 60), mul_sum]
  have h1 : 0 ≤ ∑ m ∈ Ioc 0 (N / 60), Λ m * ((E (weights neg pos) (N / m) : ℤ) : ℝ) :=
    sum_nonneg fun m _ ↦ mul_nonneg vonMangoldt_nonneg (Int.cast_nonneg (E_nonneg _))
  have h2 : ∑ m ∈ Ioc (N / 60) N, 1000000 * Λ m ≤
      ∑ m ∈ Ioc (N / 60) N, Λ m * ((E (weights neg pos) (N / m) : ℤ) : ℝ) := by
    refine sum_le_sum fun m hm ↦ ?_
    obtain ⟨hm1, hm2⟩ := mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hlo : 1 ≤ N / m := (Nat.one_le_div_iff hm0).mpr hm2
    have hhi : N / m < 60 := by
      rw [Nat.div_lt_iff_lt_mul hm0, mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mp hm1
    have hE : (1000000 : ℝ) ≤ ((E (weights neg pos) (N / m) : ℤ) : ℝ) := by
      exact_mod_cast le_E hlo hhi
    rw [mul_comm (1000000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hE vonMangoldt_nonneg
  linarith

/-- `|T(⌊N/d⌋) − (y log y − y)| ≤ log N + 1`, `y = N/d ≥ 1`. -/
lemma abs_T_sub_le {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    |T (N / d) - ((N / d : ℝ) * log (N / d) - N / d)| ≤ log N + 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN : (0 : ℝ) < N := hd'.trans_le (Nat.cast_le.mpr hdN)
  have hy : (1 : ℝ) ≤ N / d := (one_le_div hd').mpr (Nat.cast_le.mpr hdN)
  have hT : T (N / d) = ∑ n ∈ Ioc 0 ⌊(N / d : ℝ)⌋₊, log n := by
    rw [T, Nat.floor_div_eq_div]
  have hle : log (N / d : ℝ) ≤ log N :=
    log_le_log (by positivity) (div_le_self hN.le (by exact_mod_cast hd))
  have h1 := sum_log_le hy
  have h2 := le_sum_log hy
  rw [hT, abs_le]
  constructor <;> linarith

/-- The main term of the weighted sum. -/
lemma sum_main (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1) {N : ℕ} (hN : 0 < N) :
    (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum =
      (N * log N - N) * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum -
        N * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  induction l with
  | nil => simp
  | cons t l ih =>
    have hd : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hl t List.mem_cons_self).ne'
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs), log_div hN' hd]
    field_simp
    ring

lemma sum_T_le (l : List (ℕ × ℤ)) {N : ℕ} (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ≤ N) :
    (l.map fun t ↦ (t.2 : ℝ) * T (N / t.1)).sum ≤
      (l.map fun t ↦ (t.2 : ℝ) * ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)).sum +
        ((l.map fun t ↦ |t.2|).sum : ℤ) * (log N + 1) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨hd, hdN⟩ := hl t List.mem_cons_self
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    have h2 := abs_T_sub_le hd hdN
    have h3 : (t.2 : ℝ) * (T (N / t.1) - ((N / t.1 : ℝ) * log (N / t.1) - N / t.1)) ≤
        |(t.2 : ℝ)| * (log N + 1) :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_abs]
    rw [add_mul]
    linarith

/-- The exponent of `p` in `d` (for `d < p^16`). -/
def ex (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, d => if d % p = 0 then ex p k (d / p) + 1 else 0

/-- `d = 2^a 3^b 5^c 7^e 11^f 13^g`. -/
def smooth (d : ℕ) : ℕ :=
  2 ^ ex 2 16 d * 3 ^ ex 3 16 d * 5 ^ ex 5 16 d * 7 ^ ex 7 16 d * 11 ^ ex 11 16 d * 13 ^ ex 13 16 d

lemma weights_smooth : ∀ t ∈ weights neg pos, smooth t.1 = t.1 := by decide +kernel

lemma log_smooth (d : ℕ) : log (smooth d) = ex 2 16 d * log 2 + ex 3 16 d * log 3 +
    ex 5 16 d * log 5 + ex 7 16 d * log 7 + ex 11 16 d * log 11 + ex 13 16 d * log 13 := by
  unfold smooth
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  simp only [log_pow]

/-- `−Σ w(d) (M/d) e_p(d)`. -/
def coef (p : ℕ) (l : List (ℕ × ℤ)) : ℤ :=
  (l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ) * (ex p 16 t.1 : ℤ)).sum

lemma coefs : coef 2 (weights neg pos) = -139608067328 ∧ coef 3 (weights neg pos) = -84098083725 ∧
    coef 5 (weights neg pos) = -39896746735 ∧ coef 7 (weights neg pos) = -23873004470 ∧
    coef 11 (weights neg pos) = -20353713963 ∧ coef 13 (weights neg pos) = -6744808005 := by
  decide +kernel

lemma abs_sum : ((weights neg pos).map fun t ↦ |t.2|).sum ≤ 169200000 := by decide +kernel

lemma sum_log_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360)
    (hs : ∀ t ∈ l, smooth t.1 = t.1) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum =
      coef 2 l * log 2 + coef 3 l * log 3 + coef 5 l * log 5 + coef 7 l * log 7 +
        coef 11 l * log 11 + coef 13 l * log 13 := by
  induction l with
  | nil => simp [coef]
  | cons t l ih =>
    have h1 := ih (fun s hs ↦ hl s (List.mem_cons_of_mem _ hs))
      fun s h ↦ hs s (List.mem_cons_of_mem _ h)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    have hlog := log_smooth t.1
    rw [hs t List.mem_cons_self] at hlog
    simp only [coef, List.map_cons, List.sum_cons] at h1 ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, h1, hq, hlog]
    ring

lemma sum_inv_eq (l : List (ℕ × ℤ)) (hl : ∀ t ∈ l, 0 < t.1 ∧ t.1 ∣ 360360) :
    360360 * (l.map fun t ↦ (t.2 : ℝ) / t.1).sum =
      (((l.map fun t ↦ t.2 * ((360360 / t.1 : ℕ) : ℤ)).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have h1 := ih fun s hs ↦ hl s (List.mem_cons_of_mem _ hs)
    obtain ⟨hd, hdvd⟩ := hl t List.mem_cons_self
    have hd' : (t.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hq : ((360360 / t.1 : ℕ) : ℝ) = 360360 / t.1 := by
      rw [Nat.cast_div hdvd hd']; norm_num
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add, h1, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq]
    ring

/-- `p^k ≤ 2^m` gives `log p ≤ (m/k) log 2`. -/
lemma log_le_of_pow_le {p k m : ℕ} (hp : 0 < p) (h : p ^ k ≤ 2 ^ m) :
    (k : ℝ) * log p ≤ m * log 2 := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos hp' k) (by exact_mod_cast h)

/-- The slope: `−Σ w(d) log d/d ≤ 1.0156`. -/
lemma slope_le : -((weights neg pos).map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum ≤ 1015600 := by
  have h := sum_log_eq _ weights_spec.1 weights_smooth
  obtain ⟨c2, c3, c5, c7, c11, c13⟩ := coefs
  rw [c2, c3, c5, c7, c11, c13] at h
  push_cast at h
  have l2 := log_two_lt_d9
  have l3 := log_three_lt_d9
  have l5 := log_five_lt_d9
  have l7 : (26 : ℝ) * log 7 ≤ 73 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 7) (k := 26) (m := 73) (by norm_num) (by norm_num)
  have l11 : (37 : ℝ) * log 11 ≤ 128 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 11) (k := 37) (m := 128) (by norm_num) (by norm_num)
  have l13 : (57 : ℝ) * log 13 ≤ 211 * log 2 := by
    exact_mod_cast log_le_of_pow_le (p := 13) (k := 57) (m := 211) (by norm_num) (by norm_num)
  linarith

/-- **The recurrence**: `ψ(N) ≤ ψ(N/60) + 1.0156 N + 169.2 (log N + 1)` for `N ≥ 360360`. -/
theorem psi_recurrence {N : ℕ} (hN : 360360 ≤ N) :
    Chebyshev.psi N ≤ Chebyshev.psi (N / 60 : ℕ) + 1.0156 * N + 169.2 * (log N + 1) := by
  have hN0 : 0 < N := by omega
  have h1 := psi_sub_le N
  have h2 := sum_T_le (weights neg pos) (N := N) fun t ht ↦
    ⟨(weights_spec.1 t ht).1,
      (Nat.le_of_dvd (by norm_num) (weights_spec.1 t ht).2).trans hN⟩
  have h3 := sum_main (weights neg pos) (fun t ht ↦ (weights_spec.1 t ht).1) hN0
  have h4 := sum_inv_eq (weights neg pos) weights_spec.1
  rw [weights_spec.2, Int.cast_zero] at h4
  have h5 : ((weights neg pos).map fun t ↦ (t.2 : ℝ) / t.1).sum = 0 :=
    (mul_eq_zero.mp h4).resolve_left (by norm_num)
  rw [h5, mul_zero, zero_sub] at h3
  have h6 : (N : ℝ) * -((weights neg pos).map fun t ↦ (t.2 : ℝ) * log t.1 / t.1).sum ≤
      N * 1015600 := mul_le_mul_of_nonneg_left slope_le (Nat.cast_nonneg N)
  have hlog : 0 ≤ log N + 1 := by
    have : 0 ≤ log N := log_natCast_nonneg N
    linarith
  have h7 : ((((weights neg pos).map fun t ↦ |t.2|).sum : ℤ) : ℝ) * (log N + 1) ≤
      169200000 * (log N + 1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast abs_sum) hlog
  rw [h3] at h2
  linarith

/-- **Induction**: the bound for `n ≤ 500000` gives the bound for all `n`. -/
theorem psi_le_of_finite (hfin : ∀ n ≤ 500000, Chebyshev.psi (n : ℕ) ≤ 1.038820579 * n) (n : ℕ) :
    Chebyshev.psi n ≤ 1.038820579 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 500000 with hn | hn
    · exact hfin n hn
    · have h1 := psi_recurrence (show 360360 ≤ n by omega)
      have h2 := ih (n / 60) (by omega)
      have h3 : ((n / 60 : ℕ) : ℝ) ≤ n / 60 := by
        have := Nat.cast_div_le (α := ℝ) (m := n) (n := 60)
        simpa using this
      have hn' : (500000 : ℝ) < n := by exact_mod_cast hn
      -- `log n ≤ log 500000 + n/500000 − 1`
      have h4 : log n ≤ log 500000 + (n / 500000 - 1) := by
        have hpos : (0 : ℝ) < n / 500000 := by positivity
        have e : log (n / 500000 : ℝ) = log n - log 500000 :=
          log_div (by positivity) (by norm_num)
        have := log_le_sub_one_of_pos hpos
        linarith
      have h5 : log (500000 : ℝ) = 5 * log 2 + 6 * log 5 := by
        rw [show (500000 : ℝ) = 2 ^ 5 * 5 ^ 6 by norm_num, log_mul (by norm_num) (by norm_num),
          log_pow, log_pow]
        norm_num
      have l2 := log_two_lt_d9
      have l5 := log_five_lt_d9
      linarith

end RS12

end Matveev
end

-- Adapted from Matveev.PsiFinite.
section
/-!
# Checking `ψ(n) ≤ 1.038820579 n` on a finite range, without tables of primes

Generic soundness; the numbers are in `Matveev/PsiTable.lean`.

* **Small `n`** (`small_sound`): `ψ(n) = log lcm(1, …, n)`, and `L^k ≤ 2^u` gives `k log L ≤ u log 2`.
* **Blocks** (`chunk_sound`). Let `A` be a product of small primes (`A ∣ q!`, `q ≤ a`). In a block
  `(a, a + 2^j]` multiply the `n` with `gcd(n, A) = 1` (`blk`). Every prime of the block is among
  them, so `θ(a + 2^j) ≤ θ(a) + log blk`. The state is an integer `U` with `64 θ(a) ≤ U log 2`. Finally
  `ψ(e) ≤ θ(e) + ψ(√e) + ψ(∛e) + ψ(e^{1/5})` (Costa-Pereira, in Mathlib), and `ψ` is monotone.
-/

open Finset Real
open Chebyshev (psi theta)

namespace Matveev

namespace PsiFinite

/-- `n` if `gcd(n, A) = 1`, else `1`. -/
def keep (A n : ℕ) : ℕ := bif Nat.beq (Nat.gcd n A) 1 then n else 1

/-- The product of `keep A n` over `n ∈ (a, a + 2^j]`. -/
def blk (A : ℕ) : ℕ → ℕ → ℕ
  | 0, a => keep A (Nat.succ a)
  | j + 1, a => Nat.mul (blk A j a) (blk A j (Nat.add a (Nat.pow 2 j)))

/-- Theta only: the list consists of `(j, u)`, `blk^64 ≤ 2^u`. (The kernel does not accelerate
`Nat.log2`, so powers are compared instead.) -/
def thk (A e U' : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], b, U => and (Nat.beq b e) (Nat.beq U U')
  | t :: r, b, U => and (Nat.ble (Nat.pow (blk A t.1 b) 64) (Nat.pow 2 t.2))
      (thk A e U' r (Nat.add b (Nat.pow 2 t.1)) (Nat.add U t.2))

/-- The inequalities for `ψ` on each block; `K` is the sum of the three integer roots. -/
def ichk (K : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | t :: r, b, U => and (Nat.ble (Nat.add (Nat.mul (Nat.add U t.2) 6931471808)
      (Nat.mul 664845170560 K)) (Nat.mul 664845170560 (Nat.succ b)))
      (ichk K r (Nat.add b (Nat.pow 2 t.1)) (Nat.add U t.2))

/-- The integer roots of `e`. -/
def roots (a e s t v : ℕ) : Bool :=
  and (and (Nat.blt e (Nat.pow (Nat.succ s) 2)) (and (Nat.blt e (Nat.pow (Nat.succ t) 3))
    (Nat.blt e (Nat.pow (Nat.succ v) 5)))) (and (Nat.ble s a) (and (Nat.ble t a) (Nat.ble v a)))

/-- The state: the bound up to `a`, and a bound for `θ(a)`. -/
def P (a U : ℕ) : Prop := (∀ n ≤ a, psi (n : ℕ) ≤ 1.038820579 * n) ∧ 64 * theta (a : ℕ) ≤ U * log 2

lemma one_le_keep (A : ℕ) {n : ℕ} (hn : 0 < n) : 1 ≤ keep A n := by
  unfold keep
  cases Nat.beq (Nat.gcd n A) 1 <;> simp; omega

lemma keep_prime {A q p : ℕ} (hA : A ∣ q.factorial) (hp : p.Prime) (hq : q < p) : keep A p = p := by
  have h : Nat.gcd p A = 1 := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h ↦ ?_
    have := (Nat.Prime.dvd_factorial hp).mp (h.trans hA)
    omega
  simp [keep, h]

lemma blk_eq (A j a : ℕ) : blk A j a = ∏ n ∈ Ioc a (a + 2 ^ j), keep A n := by
  induction j generalizing a with
  | zero =>
    have : Ioc a (a + 2 ^ 0) = {a + 1} := by ext x; simp only [mem_Ioc, mem_singleton]; omega
    rw [this, prod_singleton]
    rfl
  | succ j ih =>
    change blk A j a * blk A j (a + 2 ^ j) = _
    rw [ih, ih, pow_succ, show a + 2 ^ j * 2 = a + 2 ^ j + 2 ^ j by ring,
      prod_Ioc_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

lemma theta_nat (n : ℕ) : theta n = ∑ p ∈ Ioc 0 n with p.Prime, log p := by
  rw [theta, Nat.floor_natCast]

lemma theta_blk {A q a : ℕ} (hA : A ∣ q.factorial) (hq : q ≤ a) (j : ℕ) :
    theta (a + 2 ^ j : ℕ) ≤ theta a + log (blk A j a) := by
  have h0 : ∀ n ∈ Ioc a (a + 2 ^ j), 1 ≤ keep A n := fun n hn ↦
    one_le_keep A ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1)
  rw [theta_nat, theta_nat, blk_eq, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le a) (Nat.le_add_right a (2 ^ j)), Nat.cast_prod,
    log_prod fun n hn ↦ Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (h0 n hn))]
  refine add_le_add le_rfl (sum_le_sum fun n hn ↦ ?_)
  split_ifs with hp
  · rw [keep_prime hA hp (hq.trans_lt (mem_Ioc.mp hn).1)]
  · exact log_nonneg (by exact_mod_cast h0 n hn)

/-- `Q^k ≤ 2^u` gives `k log Q ≤ u log 2`. -/
lemma mul_log_le {Q k u : ℕ} (hQ : 0 < Q) (h : Q ^ k ≤ 2 ^ u) : (k : ℝ) * log Q ≤ u * log 2 := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos hQ' k) (by exact_mod_cast h)

lemma blk_pos (A j a : ℕ) : 0 < blk A j a := by
  rw [blk_eq]
  exact prod_pos fun n hn ↦ one_le_keep A ((Nat.zero_le a).trans_lt (mem_Ioc.mp hn).1)

lemma theta_step {A q b U j u : ℕ} (hA : A ∣ q.factorial) (hq : q ≤ b)
    (hU : 64 * theta (b : ℕ) ≤ U * log 2) (h : blk A j b ^ 64 ≤ 2 ^ u) :
    64 * theta (b + 2 ^ j : ℕ) ≤ (U + u : ℕ) * log 2 := by
  have h1 := theta_blk hA hq j
  have h2 := mul_log_le (blk_pos A j b) h
  push_cast at h1 h2 ⊢
  linarith

lemma thk_sound {A q e U' : ℕ} (hA : A ∣ q.factorial) {l : List (ℕ × ℕ)} {b U : ℕ} (hq : q ≤ b)
    (hU : 64 * theta (b : ℕ) ≤ U * log 2) (h : thk A e U' l b U = true) :
    64 * theta (e : ℕ) ≤ U' * log 2 := by
  induction l generalizing b U with
  | nil =>
    simp only [thk, Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1, ← Nat.eq_of_beq_eq_true h.2]
    exact hU
  | cons t r ih =>
    simp only [thk, Bool.and_eq_true] at h
    exact ih (hq.trans (Nat.le_add_right b _))
      (theta_step hA hq hU (Nat.le_of_ble_eq_true h.1)) h.2

lemma thk_le {A e U' : ℕ} {l : List (ℕ × ℕ)} {b U : ℕ} (h : thk A e U' l b U = true) : b ≤ e := by
  induction l generalizing b U with
  | nil =>
    simp only [thk, Bool.and_eq_true] at h
    exact (Nat.eq_of_beq_eq_true h.1).le
  | cons t r ih =>
    simp only [thk, Bool.and_eq_true] at h
    exact (Nat.le_add_right b _).trans (ih h.2)

/-- `ψ(x^{1/k}) ≤ 1.038820579 s` if `x < (s + 1)^k`. -/
lemma psi_root_le {a s k x : ℕ} (hk : k ≠ 0) (hψ : ∀ n ≤ a, psi (n : ℕ) ≤ 1.038820579 * n)
    (hs : s ≤ a) (hx : x < (s + 1) ^ k) : psi ((x : ℝ) ^ ((k : ℝ)⁻¹)) ≤ 1.038820579 * s := by
  refine le_trans ?_ (hψ s hs)
  rw [Chebyshev.psi_eq_psi_coe_floor]
  refine Chebyshev.psi_mono (Nat.cast_le.mpr (Nat.lt_succ_iff.mp ?_))
  have hx' : (x : ℝ) < ((s : ℝ) + 1) ^ k := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ ((k : ℝ)⁻¹) < (((s : ℝ) + 1) ^ k) ^ ((k : ℝ)⁻¹) :=
    rpow_lt_rpow (Nat.cast_nonneg x) hx' (by positivity)
  rw [pow_rpow_inv_natCast (by positivity) hk] at h1
  rw [Nat.floor_lt (by positivity)]
  push_cast
  exact h1

/-- **Soundness of one chunk.** -/
theorem chunk_sound {A q a e U U' s t v : ℕ} {l : List (ℕ × ℕ)} (hA : A ∣ q.factorial) (hq : q ≤ a)
    (hP : P a U) (hr : roots a e s t v = true) (h : thk A e U' l a U = true)
    (hi : ichk (s + t + v) l a U = true) : P e U' := by
  simp only [roots, Bool.and_eq_true, Nat.blt] at hr
  obtain ⟨⟨hs, ht, hv⟩, hsa, hta, hva⟩ := hr
  replace hs : e < (s + 1) ^ 2 := Nat.le_of_ble_eq_true hs
  replace ht : e < (t + 1) ^ 3 := Nat.le_of_ble_eq_true ht
  replace hv : e < (v + 1) ^ 5 := Nat.le_of_ble_eq_true hv
  replace hsa := Nat.le_of_ble_eq_true hsa
  replace hta := Nat.le_of_ble_eq_true hta
  replace hva := Nat.le_of_ble_eq_true hva
  have hψ := hP.1
  -- `ψ ≤ θ + 1.038820579 (s + t + v)` up to `e`
  have hroot : ∀ x ≤ e, psi (x : ℕ) ≤ theta (x : ℕ) + 1.038820579 * (s + t + v) := fun x hx ↦ by
    have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x : ℝ)
    have h2 := psi_root_le two_ne_zero hψ hsa (hx.trans_lt hs)
    have h3 := psi_root_le three_ne_zero hψ hta (hx.trans_lt ht)
    have h5 := psi_root_le (k := 5) (by norm_num) hψ hva (hx.trans_lt hv)
    push_cast at h2 h3 h5
    linarith
  refine ⟨?_, thk_sound hA hq hP.2 h⟩
  -- walk along the list
  have key : ∀ (l : List (ℕ × ℕ)) (b U : ℕ), q ≤ b → (∀ n ≤ b, psi (n : ℕ) ≤ 1.038820579 * n) →
      64 * theta (b : ℕ) ≤ U * log 2 → thk A e U' l b U = true →
      ichk (s + t + v) l b U = true → ∀ n ≤ e, psi (n : ℕ) ≤ 1.038820579 * n := by
    intro l
    induction l with
    | nil =>
      intro b U _ hb _ h _ n hn
      simp only [thk, Bool.and_eq_true] at h
      exact hb n (hn.trans (Nat.eq_of_beq_eq_true h.1).ge)
    | cons c r ih =>
      intro b U hqb hb hU h hi
      simp only [thk, Bool.and_eq_true] at h
      simp only [ichk, Bool.and_eq_true] at hi
      have hU' := theta_step hA hqb hU (Nat.le_of_ble_eq_true h.1)
      have hle : b + 2 ^ c.1 ≤ e := thk_le h.2
      refine ih (b + 2 ^ c.1) (U + c.2) (hqb.trans (Nat.le_add_right b _)) (fun n hn ↦ ?_) hU'
        h.2 hi.2
      rcases le_or_gt n b with hnb | hnb
      · exact hb n hnb
      · have h1 : (U + c.2) * 6931471808 + 664845170560 * (s + t + v) ≤ 664845170560 * (b + 1) :=
          Nat.le_of_ble_eq_true hi.1
        have h1' : ((U + c.2 : ℕ) : ℝ) * 6931471808 + 664845170560 * ((s : ℝ) + t + v) ≤
            664845170560 * ((b : ℝ) + 1) := by exact_mod_cast h1
        have h2 : psi (n : ℕ) ≤ psi (b + 2 ^ c.1 : ℕ) :=
          Chebyshev.psi_mono (Nat.cast_le.mpr hn)
        have h3 := hroot _ hle
        have h4 : ((U + c.2 : ℕ) : ℝ) * log 2 ≤ (U + c.2 : ℕ) * 0.6931471808 :=
          mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
        have h5 : (b : ℝ) + 1 ≤ n := by exact_mod_cast hnb
        linarith
  exact key l a U hq hψ hP.2 h hi

/-! ### Small `n` -/

/-- The exponent used for `n`. -/
def kk (n : ℕ) : ℕ := bif Nat.beq n 113 then 7901 else 8

/-- `L` is a multiple of `lcm(1, …, n)`; check `n + 1, …, n + f`. -/
def small : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, L => and (Nat.ble (Nat.pow (Nat.lcm L (Nat.succ n)) (kk (Nat.succ n)))
      (Nat.pow 2 (Nat.div (Nat.mul (Nat.mul (kk (Nat.succ n)) 10388205790) (Nat.succ n))
        6931471808))) (small f (Nat.succ n) (Nat.lcm L (Nat.succ n)))

lemma kk_pos (n : ℕ) : 0 < kk n := by
  unfold kk
  cases Nat.beq n 113 <;> simp

lemma small_sound {f n L : ℕ} (hL : 0 < L) (hd : Nat.lcmUpto n ∣ L)
    (hn : ∀ m ≤ n, psi (m : ℕ) ≤ 1.038820579 * m) (h : small f n L = true) :
    ∀ m ≤ n + f, psi (m : ℕ) ≤ 1.038820579 * m := by
  induction f generalizing n L with
  | zero => simpa using hn
  | succ f ih =>
    simp only [small, Bool.and_eq_true] at h
    have hL' : 0 < Nat.lcm L (n + 1) := Nat.lcm_pos hL (Nat.succ_pos n)
    have hd' : Nat.lcmUpto (n + 1) ∣ Nat.lcm L (n + 1) := by
      refine Finset.lcm_dvd fun i hi ↦ ?_
      obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
      rcases Nat.lt_or_ge i (n + 1) with hlt | hge
      · have : i ∣ Nat.lcmUpto n :=
          Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hi1, Nat.lt_succ_iff.mp hlt⟩)
        exact (this.trans hd).trans (Nat.dvd_lcm_left _ _)
      · have : i = n + 1 := le_antisymm hi2 hge
        exact this ▸ Nat.dvd_lcm_right _ _
    have hnew : ∀ m ≤ n + 1, psi (m : ℕ) ≤ 1.038820579 * m := by
      intro m hm
      rcases Nat.lt_or_ge m (n + 1) with hlt | hge
      · exact hn m (Nat.lt_succ_iff.mp hlt)
      · have hmn : m = n + 1 := le_antisymm hm hge
        subst hmn
        have h1 := Nat.le_of_ble_eq_true h.1
        have hk : (0 : ℝ) < kk (n + 1) := Nat.cast_pos.mpr (kk_pos _)
        have h2 := mul_log_le (k := kk (n + 1)) hL' h1
        have h3 : psi ((n + 1 : ℕ) : ℝ) ≤ log (Nat.lcm L (n + 1) : ℕ) := by
          rw [Chebyshev.psi_eq_log_lcmUpto]
          exact log_le_log (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))
            (Nat.cast_le.mpr (Nat.le_of_dvd hL' hd'))
        set u := kk (n + 1) * 10388205790 * (n + 1) / 6931471808 with hu
        have h0 : u * 6931471808 ≤ kk (n + 1) * 10388205790 * (n + 1) := Nat.div_mul_le_self _ _
        have h1' : (u : ℝ) * 6931471808 ≤ kk (n + 1) * 10388205790 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast h0
        have h2 : (kk (n + 1) : ℝ) * log (Nat.lcm L (n + 1) : ℕ) ≤ u * log 2 := h2
        have h4 : (u : ℝ) * log 2 ≤ u * 0.6931471808 :=
          mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg _)
        have h5 : (kk (n + 1) : ℝ) * psi ((n + 1 : ℕ) : ℝ) ≤
            kk (n + 1) * (1.038820579 * ((n + 1 : ℕ) : ℝ)) := by
          have h6 := mul_le_mul_of_nonneg_left h3 hk.le
          linarith
        exact le_of_mul_le_mul_left h5 hk
    have := ih hL' hd' hnew h.2
    rwa [show n + 1 + f = n + (f + 1) by ring] at this

end PsiFinite

end Matveev
end

-- Adapted from Matveev.PsiTable.
section
/-!
# `ψ(n) ≤ 1.038820579 n` for `n ≤ 524288`: the numbers

Generated. Each `c_i` is one kernel check (`decide +kernel`) of a chunk of at most 4096 integers; see
`Matveev/PsiFinite.lean`. The entries `(j, u)` are: a block of length `2^j`, and the bit length of the
64th power of the product of its integers coprime to `A` (so that power is at most `2^u`).
-/

namespace Matveev

namespace PsiFinite

/-- The product of the primes up to `724`. -/
def A724 : ℕ :=
  9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824298784530

lemma A724_dvd : A724 ∣ Nat.factorial 1024 := by decide +kernel

set_option maxHeartbeats 3200000 in
lemma small_table : small 1024 0 1 = true := by decide +kernel

lemma psi_1024 : ∀ m ≤ 1024, Chebyshev.psi (m : ℕ) ≤ 1.038820579 * m := by
  have h := small_sound (f := 1024) (n := 0) (L := 1) one_pos (by decide) (fun m hm ↦ ?_) small_table
  · simpa using h
  · have : m = 0 := by omega
    subst this
    simp [Chebyshev.psi]

lemma theta_6 : 64 * Chebyshev.theta (6 : ℕ) ≤ (315 : ℕ) * Real.log 2 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, show primorial 6 = 30 by decide]
  have h : Nat.ble (Nat.pow 30 64) (Nat.pow 2 315) = true := by decide +kernel
  exact_mod_cast mul_log_le (Q := 30) (k := 64) (u := 315) (by norm_num) (Nat.le_of_ble_eq_true h)

lemma theta_36 : 64 * Chebyshev.theta (36 : ℕ) ≤ (2407 : ℕ) * Real.log 2 :=
  thk_sound (A := 30) (q := 6) (by decide) le_rfl theta_6 (l :=
    [(4, 1172), (3, 601), (2, 318), (1, 1)]) (by decide +kernel)

lemma theta_1024 : 64 * Chebyshev.theta (1024 : ℕ) ≤ (90857 : ℕ) * Real.log 2 :=
  thk_sound (A := 200560490130) (q := 36) (by decide +kernel) le_rfl theta_36 (l :=
    [(9, 44883), (8, 22804), (7, 11858), (6, 5709), (4, 1277), (3, 1279), (2, 640)]) (by decide +kernel)

lemma p_0 : P 1024 90857 := ⟨psi_1024, theta_1024⟩

lemma p_1 : P 2048 183414 :=
  chunk_sound (q := 1024) (s := 45) (t := 12) (v := 4) A724_dvd (by norm_num) p_0
    (by decide +kernel) (l :=
    [(3, 641), (3, 1283), (3, 1), (3, 1285), (3, 1287), (3, 644), (3, 1), (3, 646), (3, 1292),
     (3, 1294), (3, 648), (3, 649), (3, 649), (3, 650), (3, 1), (3, 651), (3, 651), (3, 652),
     (3, 653), (3, 654), (3, 654), (3, 655), (3, 655), (3, 656), (3, 1313), (3, 1314), (3, 658),
     (3, 1), (3, 659), (3, 660), (3, 1), (3, 1321), (3, 661), (3, 1323), (3, 1987), (3, 663),
     (3, 664), (3, 1328), (3, 1), (3, 1), (3, 1), (3, 1), (3, 1333), (3, 668), (3, 668), (3, 1),
     (3, 669), (3, 1), (3, 670), (3, 671), (3, 1342), (3, 1343), (3, 672), (3, 1345), (3, 673),
     (3, 674), (3, 1), (3, 2023), (3, 1350), (3, 676), (3, 676), (3, 1), (3, 677), (3, 678),
     (3, 678), (3, 679), (3, 1358), (3, 680), (3, 680), (3, 1361), (3, 1), (3, 682), (3, 1363),
     (3, 1364), (3, 1365), (3, 683), (3, 684), (3, 1), (3, 1), (3, 1370), (3, 1371), (3, 1),
     (3, 1), (3, 687), (3, 1374), (3, 688), (3, 1), (3, 1376), (3, 689), (3, 690), (3, 690),
     (3, 1380), (3, 1), (3, 1), (3, 1383), (3, 1383), (3, 1), (3, 693), (3, 693), (3, 694),
     (3, 694), (3, 1), (3, 695), (3, 1), (3, 696), (3, 1392), (3, 2088), (3, 1), (3, 697),
     (3, 698), (3, 698), (3, 698), (3, 1), (3, 1398), (3, 1), (3, 1399), (3, 1), (3, 1), (3, 701),
     (3, 701), (3, 702), (3, 2105), (3, 702), (3, 703), (3, 703), (3, 1407), (3, 704), (3, 1)])
    (by decide +kernel) (by decide +kernel)

lemma p_2 : P 4096 372015 :=
  chunk_sound (q := 1024) (s := 64) (t := 16) (v := 5) A724_dvd (by norm_num) p_1
    (by decide +kernel) (l :=
    [(4, 1409), (4, 705), (4, 2823), (4, 1414), (4, 707), (4, 3540), (4, 709), (4, 709), (4, 710),
     (4, 1422), (4, 1423), (4, 1425), (4, 1426), (4, 1427), (4, 2142), (4, 1430), (4, 1431),
     (4, 717), (4, 2866), (4, 717), (4, 2872), (4, 2156), (4, 720), (4, 1439), (4, 2161),
     (4, 721), (4, 2165), (4, 1), (4, 723), (4, 724), (4, 2172), (4, 2173), (4, 1), (4, 1452),
     (4, 726), (4, 2180), (4, 728), (4, 728), (4, 2913), (4, 2187), (4, 2188), (4, 2920),
     (4, 1462), (4, 1463), (4, 1464), (4, 733), (4, 2198), (4, 1466), (4, 734), (4, 2203),
     (4, 2205), (4, 736), (4, 736), (4, 2209), (4, 1474), (4, 738), (4, 1476), (4, 2215), (4, 1),
     (4, 1479), (4, 2220), (4, 741), (4, 1482), (4, 1483), (4, 1484), (4, 742), (4, 1486),
     (4, 743), (4, 744), (4, 1489), (4, 1489), (4, 1490), (4, 1491), (4, 2238), (4, 1), (4, 2988),
     (4, 748), (4, 1), (4, 2245), (4, 2246), (4, 2248), (4, 1500), (4, 2250), (4, 1502), (4, 751),
     (4, 752), (4, 752), (4, 753), (4, 3763), (4, 1), (4, 1507), (4, 1508), (4, 2263), (4, 2264),
     (4, 1510), (4, 2267), (4, 756), (4, 1513), (4, 2271), (4, 1515), (4, 758), (4, 2274),
     (4, 759), (4, 2277), (4, 1519), (4, 1520), (4, 1), (4, 2281), (4, 761), (4, 2284), (4, 1524),
     (4, 762), (4, 2287), (4, 763), (4, 1526), (4, 764), (4, 3056), (4, 2293), (4, 1530),
     (4, 766), (4, 1), (4, 766), (4, 3064), (4, 2299), (4, 1), (4, 2302), (4, 1536), (4, 1536)])
    (by decide +kernel) (by decide +kernel)

lemma p_3 : P 8192 744801 :=
  chunk_sound (q := 1024) (s := 90) (t := 20) (v := 6) A724_dvd (by norm_num) p_2
    (by decide +kernel) (l :=
    [(5, 2306), (5, 4615), (5, 770), (5, 3083), (5, 3856), (5, 3860), (5, 1545), (5, 3094),
     (5, 2322), (5, 2324), (5, 3102), (5, 2328), (5, 3107), (5, 3109), (5, 3112), (5, 3115),
     (5, 2339), (5, 3899), (5, 3122), (5, 3125), (5, 1564), (5, 3913), (5, 3132), (5, 784),
     (5, 2353), (5, 2355), (5, 4713), (5, 3144), (5, 5506), (5, 1575), (5, 3152), (5, 3942),
     (5, 790), (5, 3158), (5, 2371), (5, 3163), (5, 2374), (5, 3167), (5, 1585), (5, 1586),
     (5, 3968), (5, 3970), (5, 3178), (5, 3976), (5, 3978), (5, 1593), (5, 3187), (5, 798),
     (5, 5584), (5, 3193), (5, 2397), (5, 3197), (5, 2400), (5, 3202), (5, 4004), (5, 4808),
     (5, 1604), (5, 2407), (5, 1606), (5, 2410), (5, 3216), (5, 3218), (5, 2415), (5, 4026),
     (5, 2418), (5, 2419), (5, 3227), (5, 4036), (5, 3231), (5, 3233), (5, 4852), (5, 3236),
     (5, 1620), (5, 1620), (5, 3242), (5, 811), (5, 3246), (5, 4059), (5, 2437), (5, 1626),
     (5, 3252), (5, 4881), (5, 1628), (5, 3258), (5, 2445), (5, 4077), (5, 3263), (5, 3265),
     (5, 817), (5, 4902), (5, 4087), (5, 3272), (5, 2455), (5, 1638), (5, 3277), (5, 1640),
     (5, 2460), (5, 4102), (5, 3283), (5, 822), (5, 3286), (5, 3288), (5, 823), (5, 2469),
     (5, 1647), (5, 4118), (5, 3296), (5, 4946), (5, 4124), (5, 3301), (5, 2477), (5, 2478),
     (5, 4131), (5, 3307), (5, 2481), (5, 1655), (5, 2484), (5, 2485), (5, 4143), (5, 3316),
     (5, 3317), (5, 830), (5, 2490), (5, 2492), (5, 4154), (5, 3325), (5, 832), (5, 4159)])
    (by decide +kernel) (by decide +kernel)

lemma p_4 : P 12288 1120415 :=
  chunk_sound (q := 1024) (s := 110) (t := 23) (v := 6) A724_dvd (by norm_num) p_3
    (by decide +kernel) (l :=
    [(7, 13325), (7, 10846), (7, 9193), (7, 13392), (7, 13412), (7, 10915), (7, 11772),
     (7, 12634), (7, 12654), (7, 13518), (7, 9305), (7, 12708), (7, 13576), (7, 11895),
     (7, 11064), (7, 10224), (7, 14503), (7, 10253), (7, 10266), (7, 12848), (7, 10293),
     (7, 12023), (7, 11179), (7, 11192), (7, 10343), (7, 12945), (7, 8641), (7, 8650), (7, 14721),
     (7, 12137), (7, 13020), (7, 12167)])
    (by decide +kernel) (by decide +kernel)

lemma p_5 : P 16384 1501124 :=
  chunk_sound (q := 1024) (s := 128) (t := 25) (v := 6) A724_dvd (by norm_num) p_4
    (by decide +kernel) (l :=
    [(7, 11310), (7, 13935), (7, 13950), (7, 10474), (7, 12233), (7, 13120), (7, 12259),
     (7, 9641), (7, 10527), (7, 11416), (7, 12308), (7, 12318), (7, 13211), (7, 9698), (7, 10590),
     (7, 8834), (7, 13262), (7, 11505), (7, 11515), (7, 15071), (7, 12423), (7, 9770), (7, 11556),
     (7, 15124), (7, 12466), (7, 10695), (7, 14271), (7, 10712), (7, 12508), (7, 13414),
     (7, 10740), (7, 9853)])
    (by decide +kernel) (by decide +kernel)

lemma p_6 : P 20480 1874709 :=
  chunk_sound (q := 1024) (s := 143) (t := 27) (v := 7) A724_dvd (by norm_num) p_5
    (by decide +kernel) (l :=
    [(8, 21522), (8, 21555), (8, 24287), (8, 24326), (8, 24361), (8, 21687), (8, 26243),
     (8, 25374), (8, 20871), (8, 19084), (8, 20021), (8, 26428), (8, 23723), (8, 23756),
     (8, 26530), (8, 23817)])
    (by decide +kernel) (by decide +kernel)

lemma p_7 : P 24576 2256858 :=
  chunk_sound (q := 1024) (s := 156) (t := 29) (v := 7) A724_dvd (by norm_num) p_6
    (by decide +kernel) (l :=
    [(8, 20178), (8, 23876), (8, 25745), (8, 23016), (8, 25806), (8, 23069), (8, 24942),
     (8, 22196), (8, 26853), (8, 23176), (8, 24127), (8, 19509), (8, 26969), (8, 26999),
     (8, 23297), (8, 22391)])
    (by decide +kernel) (by decide +kernel)

lemma p_8 : P 28672 2632283 :=
  chunk_sound (q := 1024) (s := 169) (t := 30) (v := 7) A724_dvd (by norm_num) p_7
    (by decide +kernel) (l :=
    [(8, 18680), (8, 22437), (8, 24332), (8, 21545), (8, 25317), (8, 23465), (8, 24427),
     (8, 20687), (8, 28238), (8, 25438), (8, 16975), (8, 21709), (8, 27398), (8, 23640),
     (8, 20822), (8, 30315)])
    (by decide +kernel) (by decide +kernel)

lemma p_9 : P 32768 3002458 :=
  chunk_sound (q := 1024) (s := 181) (t := 32) (v := 8) A724_dvd (by norm_num) p_8
    (by decide +kernel) (l :=
    [(8, 23703), (8, 21826), (8, 25643), (8, 20912), (8, 19978), (8, 23804), (8, 20010),
     (8, 24796), (8, 22907), (8, 25791), (8, 21986), (8, 24875), (8, 17234), (8, 25871),
     (8, 28768), (8, 22071)])
    (by decide +kernel) (by decide +kernel)

lemma p_10 : P 36864 3384786 :=
  chunk_sound (q := 1024) (s := 192) (t := 33) (v := 8) A724_dvd (by norm_num) p_9
    (by decide +kernel) (l :=
    [(9, 48033), (9, 54842), (9, 45288), (9, 48246), (9, 46382), (9, 42575), (9, 47478),
     (9, 49484)])
    (by decide +kernel) (by decide +kernel)

lemma p_11 : P 40960 3755588 :=
  chunk_sound (q := 1024) (s := 202) (t := 34) (v := 8) A724_dvd (by norm_num) p_10
    (by decide +kernel) (l :=
    [(9, 48575), (9, 46693), (9, 44807), (9, 44865), (9, 50777), (9, 45953), (9, 42090),
     (9, 47042)])
    (by decide +kernel) (by decide +kernel)

lemma p_12 : P 45056 4139735 :=
  chunk_sound (q := 1024) (s := 212) (t := 35) (v := 8) A724_dvd (by norm_num) p_11
    (by decide +kernel) (l :=
    [(9, 48078), (9, 53047), (9, 54093), (9, 48245), (9, 39426), (9, 47365), (9, 47416),
     (9, 46477)])
    (by decide +kernel) (by decide +kernel)

lemma p_13 : P 49152 4510326 :=
  chunk_sound (q := 1024) (s := 221) (t := 36) (v := 8) A724_dvd (by norm_num) p_12
    (by decide +kernel) (l :=
    [(9, 44547), (9, 43602), (9, 47616), (9, 42698), (9, 49701), (9, 47759), (9, 45817),
     (9, 48851)])
    (by decide +kernel) (by decide +kernel)

lemma p_14 : P 53248 4891774 :=
  chunk_sound (q := 1024) (s := 230) (t := 37) (v := 8) A724_dvd (by norm_num) p_13
    (by decide +kernel) (l :=
    [(9, 48898), (9, 51942), (9, 43992), (9, 43034), (9, 52087), (9, 48124), (9, 45159),
     (9, 48212)])
    (by decide +kernel) (by decide +kernel)

lemma p_15 : P 57344 5276975 :=
  chunk_sound (q := 1024) (s := 239) (t := 38) (v := 8) A724_dvd (by norm_num) p_14
    (by decide +kernel) (l :=
    [(9, 45238), (9, 43263), (9, 53372), (9, 43340), (9, 46403), (9, 49468), (9, 52543),
     (9, 51574)])
    (by decide +kernel) (by decide +kernel)

lemma p_16 : P 61440 5647388 :=
  chunk_sound (q := 1024) (s := 247) (t := 39) (v := 9) A724_dvd (by norm_num) p_15
    (by decide +kernel) (l :=
    [(9, 48582), (9, 46594), (9, 41560), (9, 54783), (9, 47718), (9, 44709), (9, 47795),
     (9, 38672)])
    (by decide +kernel) (by decide +kernel)

lemma p_17 : P 65536 6018017 :=
  chunk_sound (q := 1024) (s := 256) (t := 40) (v := 9) A724_dvd (by norm_num) p_16
    (by decide +kernel) (l :=
    [(9, 47864), (9, 44843), (9, 46917), (9, 47974), (9, 51071), (9, 40887), (9, 42963),
     (9, 48110)])
    (by decide +kernel) (by decide +kernel)

lemma p_18 : P 69632 6391753 :=
  chunk_sound (q := 1024) (s := 263) (t := 41) (v := 9) A724_dvd (by norm_num) p_17
    (by decide +kernel) (l :=
    [(10, 96319), (10, 100565), (10, 88367), (10, 88485)])
    (by decide +kernel) (by decide +kernel)

lemma p_19 : P 73728 6778850 :=
  chunk_sound (q := 1024) (s := 271) (t := 41) (v := 9) A724_dvd (by norm_num) p_18
    (by decide +kernel) (l :=
    [(10, 95818), (10, 99035), (10, 98127), (10, 94117)])
    (by decide +kernel) (by decide +kernel)

lemma p_20 : P 77824 7160631 :=
  chunk_sound (q := 1024) (s := 278) (t := 42) (v := 9) A724_dvd (by norm_num) p_19
    (by decide +kernel) (l :=
    [(10, 93199), (10, 97459), (10, 88233), (10, 102890)])
    (by decide +kernel) (by decide +kernel)

lemma p_21 : P 81920 7535864 :=
  chunk_sound (q := 1024) (s := 286) (t := 43) (v := 9) A724_dvd (by norm_num) p_20
    (by decide +kernel) (l :=
    [(10, 87401), (10, 94795), (10, 94901), (10, 98136)])
    (by decide +kernel) (by decide +kernel)

lemma p_22 : P 86016 7906443 :=
  chunk_sound (q := 1024) (s := 293) (t := 44) (v := 9) A724_dvd (by norm_num) p_21
    (by decide +kernel) (l :=
    [(10, 98245), (10, 87891), (10, 94269), (10, 90174)])
    (by decide +kernel) (by decide +kernel)

lemma p_23 : P 90112 8289118 :=
  chunk_sound (q := 1024) (s := 300) (t := 44) (v := 9) A724_dvd (by norm_num) p_22
    (by decide +kernel) (l :=
    [(10, 94467), (10, 99821), (10, 86255), (10, 102132)])
    (by decide +kernel) (by decide +kernel)

lemma p_24 : P 94208 8669094 :=
  chunk_sound (q := 1024) (s := 306) (t := 45) (v := 9) A724_dvd (by norm_num) p_23
    (by decide +kernel) (l :=
    [(10, 89583), (10, 91780), (10, 106654), (10, 91959)])
    (by decide +kernel) (by decide +kernel)

lemma p_25 : P 98304 9042012 :=
  chunk_sound (q := 1024) (s := 313) (t := 46) (v := 9) A724_dvd (by norm_num) p_24
    (by decide +kernel) (l :=
    [(10, 98396), (10, 96368), (10, 91157), (10, 86997)])
    (by decide +kernel) (by decide +kernel)

lemma p_26 : P 102400 9431199 :=
  chunk_sound (q := 1024) (s := 320) (t := 46) (v := 10) A724_dvd (by norm_num) p_25
    (by decide +kernel) (l :=
    [(10, 99820), (10, 90343), (10, 95744), (10, 103280)])
    (by decide +kernel) (by decide +kernel)

lemma p_27 : P 106496 9800408 :=
  chunk_sound (q := 1024) (s := 326) (t := 47) (v := 10) A724_dvd (by norm_num) p_26
    (by decide +kernel) (l :=
    [(10, 86319), (10, 90661), (10, 97141), (10, 95088)])
    (by decide +kernel) (by decide +kernel)

lemma p_28 : P 110592 10172973 :=
  chunk_sound (q := 1024) (s := 332) (t := 48) (v := 10) A724_dvd (by norm_num) p_27
    (by decide +kernel) (l :=
    [(10, 90886), (10, 94176), (10, 98536), (10, 88967)])
    (by decide +kernel) (by decide +kernel)

lemma p_29 : P 114688 10545651 :=
  chunk_sound (q := 1024) (s := 338) (t := 48) (v := 10) A724_dvd (by norm_num) p_28
    (by decide +kernel) (l :=
    [(10, 92256), (10, 95549), (10, 93475), (10, 91398)])
    (by decide +kernel) (by decide +kernel)

lemma p_30 : P 118784 10922705 :=
  chunk_sound (q := 1024) (s := 344) (t := 49) (v := 10) A724_dvd (by norm_num) p_29
    (by decide +kernel) (l :=
    [(10, 90391), (10, 97995), (10, 95917), (10, 92751)])
    (by decide +kernel) (by decide +kernel)

lemma p_31 : P 122880 11309525 :=
  chunk_sound (q := 1024) (s := 350) (t := 49) (v := 10) A724_dvd (by norm_num) p_30
    (by decide +kernel) (l :=
    [(10, 92821), (10, 96129), (10, 98358), (10, 99512)])
    (by decide +kernel) (by decide +kernel)

lemma p_32 : P 126976 11684436 :=
  chunk_sound (q := 1024) (s := 356) (t := 50) (v := 10) A724_dvd (by norm_num) p_31
    (by decide +kernel) (l :=
    [(10, 94172), (10, 95321), (10, 94304), (10, 91114)])
    (by decide +kernel) (by decide +kernel)

lemma p_33 : P 131072 12065813 :=
  chunk_sound (q := 1024) (s := 362) (t := 50) (v := 10) A724_dvd (by norm_num) p_32
    (by decide +kernel) (l :=
    [(10, 94435), (10, 99931), (10, 91300), (10, 95711)])
    (by decide +kernel) (by decide +kernel)

lemma p_34 : P 135168 12434036 :=
  chunk_sound (q := 1024) (s := 367) (t := 51) (v := 10) A724_dvd (by norm_num) p_33
    (by decide +kernel) (l :=
    [(11, 189442), (11, 178781)])
    (by decide +kernel) (by decide +kernel)

lemma p_35 : P 139264 12818479 :=
  chunk_sound (q := 1024) (s := 373) (t := 51) (v := 10) A724_dvd (by norm_num) p_34
    (by decide +kernel) (l :=
    [(11, 205208), (11, 179235)])
    (by decide +kernel) (by decide +kernel)

lemma p_36 : P 143360 13199502 :=
  chunk_sound (q := 1024) (s := 378) (t := 52) (v := 10) A724_dvd (by norm_num) p_35
    (by decide +kernel) (l :=
    [(11, 201346), (11, 179677)])
    (by decide +kernel) (by decide +kernel)

lemma p_37 : P 147456 13574881 :=
  chunk_sound (q := 1024) (s := 384) (t := 52) (v := 10) A724_dvd (by norm_num) p_36
    (by decide +kernel) (l :=
    [(11, 178798), (11, 196581)])
    (by decide +kernel) (by decide +kernel)

lemma p_38 : P 151552 13961039 :=
  chunk_sound (q := 1024) (s := 389) (t := 53) (v := 10) A724_dvd (by norm_num) p_37
    (by decide +kernel) (l :=
    [(11, 193520), (11, 192638)])
    (by decide +kernel) (by decide +kernel)

lemma p_39 : P 155648 14341446 :=
  chunk_sound (q := 1024) (s := 394) (t := 53) (v := 10) A724_dvd (by norm_num) p_38
    (by decide +kernel) (l :=
    [(11, 195057), (11, 185350)])
    (by decide +kernel) (by decide +kernel)

lemma p_40 : P 159744 14711647 :=
  chunk_sound (q := 1024) (s := 399) (t := 54) (v := 10) A724_dvd (by norm_num) p_39
    (by decide +kernel) (l :=
    [(11, 187762), (11, 182439)])
    (by decide +kernel) (by decide +kernel)

lemma p_41 : P 163840 15084852 :=
  chunk_sound (q := 1024) (s := 404) (t := 54) (v := 11) A724_dvd (by norm_num) p_40
    (by decide +kernel) (l :=
    [(11, 191487), (11, 181718)])
    (by decide +kernel) (by decide +kernel)

lemma p_42 : P 167936 15456619 :=
  chunk_sound (q := 1024) (s := 409) (t := 55) (v := 11) A724_dvd (by norm_num) p_41
    (by decide +kernel) (l :=
    [(11, 186341), (11, 185426)])
    (by decide +kernel) (by decide +kernel)

lemma p_43 : P 172032 15830263 :=
  chunk_sound (q := 1024) (s := 414) (t := 55) (v := 11) A724_dvd (by norm_num) p_42
    (by decide +kernel) (l :=
    [(11, 178947), (11, 194697)])
    (by decide +kernel) (by decide +kernel)

lemma p_44 : P 176128 16201288 :=
  chunk_sound (q := 1024) (s := 419) (t := 56) (v := 11) A724_dvd (by norm_num) p_43
    (by decide +kernel) (l :=
    [(11, 192664), (11, 178361)])
    (by decide +kernel) (by decide +kernel)

lemma p_45 : P 180224 16596476 :=
  chunk_sound (q := 1024) (s := 424) (t := 56) (v := 11) A724_dvd (by norm_num) p_44
    (by decide +kernel) (l :=
    [(11, 189683), (11, 205505)])
    (by decide +kernel) (by decide +kernel)

lemma p_46 : P 184320 16968926 :=
  chunk_sound (q := 1024) (s := 429) (t := 56) (v := 11) A724_dvd (by norm_num) p_45
    (by decide +kernel) (l :=
    [(11, 181107), (11, 191343)])
    (by decide +kernel) (by decide +kernel)

lemma p_47 : P 188416 17352131 :=
  chunk_sound (q := 1024) (s := 434) (t := 57) (v := 11) A724_dvd (by norm_num) p_46
    (by decide +kernel) (l :=
    [(11, 200482), (11, 182723)])
    (by decide +kernel) (by decide +kernel)

lemma p_48 : P 192512 17730414 :=
  chunk_sound (q := 1024) (s := 438) (t := 57) (v := 11) A724_dvd (by norm_num) p_47
    (by decide +kernel) (l :=
    [(11, 188496), (11, 189787)])
    (by decide +kernel) (by decide +kernel)

lemma p_49 : P 196608 18107105 :=
  chunk_sound (q := 1024) (s := 443) (t := 58) (v := 11) A724_dvd (by norm_num) p_48
    (by decide +kernel) (l :=
    [(11, 187700), (11, 188991)])
    (by decide +kernel) (by decide +kernel)

lemma p_50 : P 200704 18483316 :=
  chunk_sound (q := 1024) (s := 448) (t := 58) (v := 11) A724_dvd (by norm_num) p_49
    (by decide +kernel) (l :=
    [(11, 194785), (11, 181426)])
    (by decide +kernel) (by decide +kernel)

lemma p_51 : P 204800 18854518 :=
  chunk_sound (q := 1024) (s := 452) (t := 58) (v := 11) A724_dvd (by norm_num) p_50
    (by decide +kernel) (l :=
    [(11, 188345), (11, 182857)])
    (by decide +kernel) (by decide +kernel)

lemma p_52 : P 208896 19242153 :=
  chunk_sound (q := 1024) (s := 457) (t := 59) (v := 11) A724_dvd (by norm_num) p_51
    (by decide +kernel) (l :=
    [(11, 189784), (11, 197851)])
    (by decide +kernel) (by decide +kernel)

lemma p_53 : P 212992 19621340 :=
  chunk_sound (q := 1024) (s := 461) (t := 59) (v := 11) A724_dvd (by norm_num) p_52
    (by decide +kernel) (l :=
    [(11, 202537), (11, 176650)])
    (by decide +kernel) (by decide +kernel)

lemma p_54 : P 217088 19989792 :=
  chunk_sound (q := 1024) (s := 465) (t := 60) (v := 11) A724_dvd (by norm_num) p_53
    (by decide +kernel) (l :=
    [(11, 190389), (11, 178063)])
    (by decide +kernel) (by decide +kernel)

lemma p_55 : P 221184 20374712 :=
  chunk_sound (q := 1024) (s := 470) (t := 60) (v := 11) A724_dvd (by norm_num) p_54
    (by decide +kernel) (l :=
    [(11, 194091), (11, 190829)])
    (by decide +kernel) (by decide +kernel)

lemma p_56 : P 225280 20754524 :=
  chunk_sound (q := 1024) (s := 474) (t := 60) (v := 11) A724_dvd (by norm_num) p_55
    (by decide +kernel) (l :=
    [(11, 189835), (11, 189977)])
    (by decide +kernel) (by decide +kernel)

lemma p_57 : P 229376 21137179 :=
  chunk_sound (q := 1024) (s := 478) (t := 61) (v := 11) A724_dvd (by norm_num) p_56
    (by decide +kernel) (l :=
    [(11, 185562), (11, 197093)])
    (by decide +kernel) (by decide +kernel)

lemma p_58 : P 233472 21513530 :=
  chunk_sound (q := 1024) (s := 483) (t := 61) (v := 11) A724_dvd (by norm_num) p_57
    (by decide +kernel) (l :=
    [(11, 197231), (11, 179120)])
    (by decide +kernel) (by decide +kernel)

lemma p_59 : P 237568 21871007 :=
  chunk_sound (q := 1024) (s := 487) (t := 61) (v := 11) A724_dvd (by norm_num) p_58
    (by decide +kernel) (l :=
    [(11, 183816), (11, 173661)])
    (by decide +kernel) (by decide +kernel)

lemma p_60 : P 241664 22256436 :=
  chunk_sound (q := 1024) (s := 491) (t := 62) (v := 11) A724_dvd (by norm_num) p_59
    (by decide +kernel) (l :=
    [(11, 193219), (11, 192210)])
    (by decide +kernel) (by decide +kernel)

lemma p_61 : P 245760 22641248 :=
  chunk_sound (q := 1024) (s := 495) (t := 62) (v := 11) A724_dvd (by norm_num) p_60
    (by decide +kernel) (l :=
    [(11, 192340), (11, 192472)])
    (by decide +kernel) (by decide +kernel)

lemma p_62 : P 249856 23026578 :=
  chunk_sound (q := 1024) (s := 499) (t := 62) (v := 12) A724_dvd (by norm_num) p_61
    (by decide +kernel) (l :=
    [(11, 188015), (11, 197315)])
    (by decide +kernel) (by decide +kernel)

lemma p_63 : P 253952 23402084 :=
  chunk_sound (q := 1024) (s := 503) (t := 63) (v := 12) A724_dvd (by norm_num) p_62
    (by decide +kernel) (l :=
    [(11, 189414), (11, 186092)])
    (by decide +kernel) (by decide +kernel)

lemma p_64 : P 258048 23770022 :=
  chunk_sound (q := 1024) (s := 507) (t := 63) (v := 12) A724_dvd (by norm_num) p_63
    (by decide +kernel) (l :=
    [(11, 191960), (11, 175978)])
    (by decide +kernel) (by decide +kernel)

lemma p_65 : P 262144 24140728 :=
  chunk_sound (q := 1024) (s := 512) (t := 64) (v := 12) A724_dvd (by norm_num) p_64
    (by decide +kernel) (l :=
    [(11, 192201), (11, 178505)])
    (by decide +kernel) (by decide +kernel)

lemma p_66 : P 266240 24523433 :=
  chunk_sound (q := 1024) (s := 515) (t := 64) (v := 12) A724_dvd (by norm_num) p_65
    (by decide +kernel) (l :=
    [(12, 382705)])
    (by decide +kernel) (by decide +kernel)

lemma p_67 : P 270336 24915839 :=
  chunk_sound (q := 1024) (s := 519) (t := 64) (v := 12) A724_dvd (by norm_num) p_66
    (by decide +kernel) (l :=
    [(12, 392406)])
    (by decide +kernel) (by decide +kernel)

lemma p_68 : P 274432 25285607 :=
  chunk_sound (q := 1024) (s := 523) (t := 64) (v := 12) A724_dvd (by norm_num) p_67
    (by decide +kernel) (l :=
    [(12, 369768)])
    (by decide +kernel) (by decide +kernel)

lemma p_69 : P 278528 25662757 :=
  chunk_sound (q := 1024) (s := 527) (t := 65) (v := 12) A724_dvd (by norm_num) p_68
    (by decide +kernel) (l :=
    [(12, 377150)])
    (by decide +kernel) (by decide +kernel)

lemma p_70 : P 282624 26048464 :=
  chunk_sound (q := 1024) (s := 531) (t := 65) (v := 12) A724_dvd (by norm_num) p_69
    (by decide +kernel) (l :=
    [(12, 385707)])
    (by decide +kernel) (by decide +kernel)

lemma p_71 : P 286720 26421859 :=
  chunk_sound (q := 1024) (s := 535) (t := 65) (v := 12) A724_dvd (by norm_num) p_70
    (by decide +kernel) (l :=
    [(12, 373395)])
    (by decide +kernel) (by decide +kernel)

lemma p_72 : P 290816 26793365 :=
  chunk_sound (q := 1024) (s := 539) (t := 66) (v := 12) A724_dvd (by norm_num) p_71
    (by decide +kernel) (l :=
    [(12, 371506)])
    (by decide +kernel) (by decide +kernel)

lemma p_73 : P 294912 27158306 :=
  chunk_sound (q := 1024) (s := 543) (t := 66) (v := 12) A724_dvd (by norm_num) p_72
    (by decide +kernel) (l :=
    [(12, 364941)])
    (by decide +kernel) (by decide +kernel)

lemma p_74 : P 299008 27521320 :=
  chunk_sound (q := 1024) (s := 546) (t := 66) (v := 12) A724_dvd (by norm_num) p_73
    (by decide +kernel) (l :=
    [(12, 363014)])
    (by decide +kernel) (by decide +kernel)

lemma p_75 : P 303104 27904534 :=
  chunk_sound (q := 1024) (s := 550) (t := 67) (v := 12) A724_dvd (by norm_num) p_74
    (by decide +kernel) (l :=
    [(12, 383214)])
    (by decide +kernel) (by decide +kernel)

lemma p_76 : P 307200 28300983 :=
  chunk_sound (q := 1024) (s := 554) (t := 67) (v := 12) A724_dvd (by norm_num) p_75
    (by decide +kernel) (l :=
    [(12, 396449)])
    (by decide +kernel) (by decide +kernel)

lemma p_77 : P 311296 28664001 :=
  chunk_sound (q := 1024) (s := 557) (t := 67) (v := 12) A724_dvd (by norm_num) p_76
    (by decide +kernel) (l :=
    [(12, 363018)])
    (by decide +kernel) (by decide +kernel)

lemma p_78 : P 315392 29042585 :=
  chunk_sound (q := 1024) (s := 561) (t := 68) (v := 12) A724_dvd (by norm_num) p_77
    (by decide +kernel) (l :=
    [(12, 378584)])
    (by decide +kernel) (by decide +kernel)

lemma p_79 : P 319488 29443784 :=
  chunk_sound (q := 1024) (s := 565) (t := 68) (v := 12) A724_dvd (by norm_num) p_78
    (by decide +kernel) (l :=
    [(12, 401199)])
    (by decide +kernel) (by decide +kernel)

lemma p_80 : P 323584 29824309 :=
  chunk_sound (q := 1024) (s := 568) (t := 68) (v := 12) A724_dvd (by norm_num) p_79
    (by decide +kernel) (l :=
    [(12, 380525)])
    (by decide +kernel) (by decide +kernel)

lemma p_81 : P 327680 30213424 :=
  chunk_sound (q := 1024) (s := 572) (t := 68) (v := 12) A724_dvd (by norm_num) p_80
    (by decide +kernel) (l :=
    [(12, 389115)])
    (by decide +kernel) (by decide +kernel)

lemma p_82 : P 331776 30592362 :=
  chunk_sound (q := 1024) (s := 576) (t := 69) (v := 12) A724_dvd (by norm_num) p_81
    (by decide +kernel) (l :=
    [(12, 378938)])
    (by decide +kernel) (by decide +kernel)

lemma p_83 : P 335872 30966970 :=
  chunk_sound (q := 1024) (s := 579) (t := 69) (v := 12) A724_dvd (by norm_num) p_82
    (by decide +kernel) (l :=
    [(12, 374608)])
    (by decide +kernel) (by decide +kernel)

lemma p_84 : P 339968 31338406 :=
  chunk_sound (q := 1024) (s := 583) (t := 69) (v := 12) A724_dvd (by norm_num) p_83
    (by decide +kernel) (l :=
    [(12, 371436)])
    (by decide +kernel) (by decide +kernel)

lemma p_85 : P 344064 31718433 :=
  chunk_sound (q := 1024) (s := 586) (t := 70) (v := 12) A724_dvd (by norm_num) p_84
    (by decide +kernel) (l :=
    [(12, 380027)])
    (by decide +kernel) (by decide +kernel)

lemma p_86 : P 348160 32099993 :=
  chunk_sound (q := 1024) (s := 590) (t := 70) (v := 12) A724_dvd (by norm_num) p_85
    (by decide +kernel) (l :=
    [(12, 381560)])
    (by decide +kernel) (by decide +kernel)

lemma p_87 : P 352256 32481906 :=
  chunk_sound (q := 1024) (s := 593) (t := 70) (v := 12) A724_dvd (by norm_num) p_86
    (by decide +kernel) (l :=
    [(12, 381913)])
    (by decide +kernel) (by decide +kernel)

lemma p_88 : P 356352 32868883 :=
  chunk_sound (q := 1024) (s := 596) (t := 70) (v := 12) A724_dvd (by norm_num) p_87
    (by decide +kernel) (l :=
    [(12, 386977)])
    (by decide +kernel) (by decide +kernel)

lemma p_89 : P 360448 33233775 :=
  chunk_sound (q := 1024) (s := 600) (t := 71) (v := 12) A724_dvd (by norm_num) p_88
    (by decide +kernel) (l :=
    [(12, 364892)])
    (by decide +kernel) (by decide +kernel)

lemma p_90 : P 364544 33609634 :=
  chunk_sound (q := 1024) (s := 603) (t := 71) (v := 12) A724_dvd (by norm_num) p_89
    (by decide +kernel) (l :=
    [(12, 375859)])
    (by decide +kernel) (by decide +kernel)

lemma p_91 : P 368640 33992914 :=
  chunk_sound (q := 1024) (s := 607) (t := 71) (v := 12) A724_dvd (by norm_num) p_90
    (by decide +kernel) (l :=
    [(12, 383280)])
    (by decide +kernel) (by decide +kernel)

lemma p_92 : P 372736 34341012 :=
  chunk_sound (q := 1024) (s := 610) (t := 71) (v := 13) A724_dvd (by norm_num) p_91
    (by decide +kernel) (l :=
    [(12, 348098)])
    (by decide +kernel) (by decide +kernel)

lemma p_93 : P 376832 34732065 :=
  chunk_sound (q := 1024) (s := 613) (t := 72) (v := 13) A724_dvd (by norm_num) p_92
    (by decide +kernel) (l :=
    [(12, 391053)])
    (by decide +kernel) (by decide +kernel)

lemma p_94 : P 380928 35100914 :=
  chunk_sound (q := 1024) (s := 617) (t := 72) (v := 13) A724_dvd (by norm_num) p_93
    (by decide +kernel) (l :=
    [(12, 368849)])
    (by decide +kernel) (by decide +kernel)

lemma p_95 : P 385024 35477195 :=
  chunk_sound (q := 1024) (s := 620) (t := 72) (v := 13) A724_dvd (by norm_num) p_94
    (by decide +kernel) (l :=
    [(12, 376281)])
    (by decide +kernel) (by decide +kernel)

lemma p_96 : P 389120 35847844 :=
  chunk_sound (q := 1024) (s := 623) (t := 73) (v := 13) A724_dvd (by norm_num) p_95
    (by decide +kernel) (l :=
    [(12, 370649)])
    (by decide +kernel) (by decide +kernel)

lemma p_97 : P 393216 36252092 :=
  chunk_sound (q := 1024) (s := 627) (t := 73) (v := 13) A724_dvd (by norm_num) p_96
    (by decide +kernel) (l :=
    [(12, 404248)])
    (by decide +kernel) (by decide +kernel)

lemma p_98 : P 397312 36623344 :=
  chunk_sound (q := 1024) (s := 630) (t := 73) (v := 13) A724_dvd (by norm_num) p_97
    (by decide +kernel) (l :=
    [(12, 371252)])
    (by decide +kernel) (by decide +kernel)

lemma p_99 : P 401408 36997275 :=
  chunk_sound (q := 1024) (s := 633) (t := 73) (v := 13) A724_dvd (by norm_num) p_98
    (by decide +kernel) (l :=
    [(12, 373931)])
    (by decide +kernel) (by decide +kernel)

lemma p_100 : P 405504 37356011 :=
  chunk_sound (q := 1024) (s := 636) (t := 74) (v := 13) A724_dvd (by norm_num) p_99
    (by decide +kernel) (l :=
    [(12, 358736)])
    (by decide +kernel) (by decide +kernel)

lemma p_101 : P 409600 37734113 :=
  chunk_sound (q := 1024) (s := 640) (t := 74) (v := 13) A724_dvd (by norm_num) p_100
    (by decide +kernel) (l :=
    [(12, 378102)])
    (by decide +kernel) (by decide +kernel)

lemma p_102 : P 413696 38106533 :=
  chunk_sound (q := 1024) (s := 643) (t := 74) (v := 13) A724_dvd (by norm_num) p_101
    (by decide +kernel) (l :=
    [(12, 372420)])
    (by decide +kernel) (by decide +kernel)

lemma p_103 : P 417792 38491186 :=
  chunk_sound (q := 1024) (s := 646) (t := 74) (v := 13) A724_dvd (by norm_num) p_102
    (by decide +kernel) (l :=
    [(12, 384653)])
    (by decide +kernel) (by decide +kernel)

lemma p_104 : P 421888 38871348 :=
  chunk_sound (q := 1024) (s := 649) (t := 75) (v := 13) A724_dvd (by norm_num) p_103
    (by decide +kernel) (l :=
    [(12, 380162)])
    (by decide +kernel) (by decide +kernel)

lemma p_105 : P 425984 39254189 :=
  chunk_sound (q := 1024) (s := 652) (t := 75) (v := 13) A724_dvd (by norm_num) p_104
    (by decide +kernel) (l :=
    [(12, 382841)])
    (by decide +kernel) (by decide +kernel)

lemma p_106 : P 430080 39633730 :=
  chunk_sound (q := 1024) (s := 655) (t := 75) (v := 13) A724_dvd (by norm_num) p_105
    (by decide +kernel) (l :=
    [(12, 379541)])
    (by decide +kernel) (by decide +kernel)

lemma p_107 : P 434176 40023130 :=
  chunk_sound (q := 1024) (s := 658) (t := 75) (v := 13) A724_dvd (by norm_num) p_106
    (by decide +kernel) (l :=
    [(12, 389400)])
    (by decide +kernel) (by decide +kernel)

lemma p_108 : P 438272 40402014 :=
  chunk_sound (q := 1024) (s := 662) (t := 75) (v := 13) A724_dvd (by norm_num) p_107
    (by decide +kernel) (l :=
    [(12, 378884)])
    (by decide +kernel) (by decide +kernel)

lemma p_109 : P 442368 40782379 :=
  chunk_sound (q := 1024) (s := 665) (t := 76) (v := 13) A724_dvd (by norm_num) p_108
    (by decide +kernel) (l :=
    [(12, 380365)])
    (by decide +kernel) (by decide +kernel)

lemma p_110 : P 446464 41171414 :=
  chunk_sound (q := 1024) (s := 668) (t := 76) (v := 13) A724_dvd (by norm_num) p_109
    (by decide +kernel) (l :=
    [(12, 389035)])
    (by decide +kernel) (by decide +kernel)

lemma p_111 : P 450560 41540309 :=
  chunk_sound (q := 1024) (s := 671) (t := 76) (v := 13) A724_dvd (by norm_num) p_110
    (by decide +kernel) (l :=
    [(12, 368895)])
    (by decide +kernel) (by decide +kernel)

lemma p_112 : P 454656 41901034 :=
  chunk_sound (q := 1024) (s := 674) (t := 76) (v := 13) A724_dvd (by norm_num) p_111
    (by decide +kernel) (l :=
    [(12, 360725)])
    (by decide +kernel) (by decide +kernel)

lemma p_113 : P 458752 42275245 :=
  chunk_sound (q := 1024) (s := 677) (t := 77) (v := 13) A724_dvd (by norm_num) p_112
    (by decide +kernel) (l :=
    [(12, 374211)])
    (by decide +kernel) (by decide +kernel)

lemma p_114 : P 462848 42634061 :=
  chunk_sound (q := 1024) (s := 680) (t := 77) (v := 13) A724_dvd (by norm_num) p_113
    (by decide +kernel) (l :=
    [(12, 358816)])
    (by decide +kernel) (by decide +kernel)

lemma p_115 : P 466944 43012396 :=
  chunk_sound (q := 1024) (s := 683) (t := 77) (v := 13) A724_dvd (by norm_num) p_114
    (by decide +kernel) (l :=
    [(12, 378335)])
    (by decide +kernel) (by decide +kernel)

lemma p_116 : P 471040 43411486 :=
  chunk_sound (q := 1024) (s := 686) (t := 77) (v := 13) A724_dvd (by norm_num) p_115
    (by decide +kernel) (l :=
    [(12, 399090)])
    (by decide +kernel) (by decide +kernel)

lemma p_117 : P 475136 43792744 :=
  chunk_sound (q := 1024) (s := 689) (t := 78) (v := 13) A724_dvd (by norm_num) p_116
    (by decide +kernel) (l :=
    [(12, 381258)])
    (by decide +kernel) (by decide +kernel)

lemma p_118 : P 479232 44181495 :=
  chunk_sound (q := 1024) (s := 692) (t := 78) (v := 13) A724_dvd (by norm_num) p_117
    (by decide +kernel) (l :=
    [(12, 388751)])
    (by decide +kernel) (by decide +kernel)

lemma p_119 : P 483328 44562046 :=
  chunk_sound (q := 1024) (s := 695) (t := 78) (v := 13) A724_dvd (by norm_num) p_118
    (by decide +kernel) (l :=
    [(12, 380551)])
    (by decide +kernel) (by decide +kernel)

lemma p_120 : P 487424 44917458 :=
  chunk_sound (q := 1024) (s := 698) (t := 78) (v := 13) A724_dvd (by norm_num) p_119
    (by decide +kernel) (l :=
    [(12, 355412)])
    (by decide +kernel) (by decide +kernel)

lemma p_121 : P 491520 45310594 :=
  chunk_sound (q := 1024) (s := 701) (t := 78) (v := 13) A724_dvd (by norm_num) p_120
    (by decide +kernel) (l :=
    [(12, 393136)])
    (by decide +kernel) (by decide +kernel)

lemma p_122 : P 495616 45696724 :=
  chunk_sound (q := 1024) (s := 704) (t := 79) (v := 13) A724_dvd (by norm_num) p_121
    (by decide +kernel) (l :=
    [(12, 386130)])
    (by decide +kernel) (by decide +kernel)

lemma p_123 : P 499712 46080674 :=
  chunk_sound (q := 1024) (s := 706) (t := 79) (v := 13) A724_dvd (by norm_num) p_122
    (by decide +kernel) (l :=
    [(12, 383950)])
    (by decide +kernel) (by decide +kernel)

lemma p_124 : P 503808 46441832 :=
  chunk_sound (q := 1024) (s := 709) (t := 79) (v := 13) A724_dvd (by norm_num) p_123
    (by decide +kernel) (l :=
    [(12, 361158)])
    (by decide +kernel) (by decide +kernel)

lemma p_125 : P 507904 46823829 :=
  chunk_sound (q := 1024) (s := 712) (t := 79) (v := 13) A724_dvd (by norm_num) p_124
    (by decide +kernel) (l :=
    [(12, 381997)])
    (by decide +kernel) (by decide +kernel)

lemma p_126 : P 512000 47203637 :=
  chunk_sound (q := 1024) (s := 715) (t := 80) (v := 13) A724_dvd (by norm_num) p_125
    (by decide +kernel) (l :=
    [(12, 379808)])
    (by decide +kernel) (by decide +kernel)

lemma p_127 : P 516096 47567891 :=
  chunk_sound (q := 1024) (s := 718) (t := 80) (v := 13) A724_dvd (by norm_num) p_126
    (by decide +kernel) (l :=
    [(12, 364254)])
    (by decide +kernel) (by decide +kernel)

lemma p_128 : P 520192 47966378 :=
  chunk_sound (q := 1024) (s := 721) (t := 80) (v := 13) A724_dvd (by norm_num) p_127
    (by decide +kernel) (l :=
    [(12, 398487)])
    (by decide +kernel) (by decide +kernel)

lemma p_129 : P 524288 48351735 :=
  chunk_sound (q := 1024) (s := 724) (t := 80) (v := 13) A724_dvd (by norm_num) p_128
    (by decide +kernel) (l :=
    [(12, 385357)])
    (by decide +kernel) (by decide +kernel)

/-- `ψ(n) ≤ 1.038820579 n` for `n ≤ 524288`. -/
theorem psi_finite : ∀ n ≤ 524288, Chebyshev.psi (n : ℕ) ≤ 1.038820579 * n := p_129.1

end PsiFinite

end Matveev
end

-- Adapted from Matveev.Cited.RosserSchoenfeld.
section
namespace Matveev

/-- **Rosser–Schoenfeld**: `ψ(n) ≤ 1.038820579 n`. -/
theorem rosser_schoenfeld_psi (n : ℕ) : Chebyshev.psi n ≤ 1.038820579 * n :=
  RS12.psi_le_of_finite (fun m hm ↦ PsiFinite.psi_finite m (hm.trans (by norm_num))) n

end Matveev
end

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all `x > 0`, Chebyshev's `ψ(x) ≤ C * x`
    (Rosser–Schoenfeld 1962 exact global peak: `C = 1.03883` at `x = 113`). -/
def ChebyshevPsiUpperAllXBound (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 < x →
    (∑ n ∈ Finset.Icc 1 (Nat.floor x), ArithmeticFunction.vonMangoldt n) ≤ C * x

end SharpBounds

namespace SharpBounds

theorem target_bound : ChebyshevPsiUpperAllXBound (1038820579/1000000000) := by
  intro x hx
  have he : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  rw [he, ← Chebyshev.psi, Chebyshev.psi_eq_psi_coe_floor]
  have hC : (1.038820579 : ℝ) = 1038820579/1000000000 := by norm_num
  rw [← hC]
  exact (Matveev.rosser_schoenfeld_psi ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num))

end SharpBounds

#print axioms SharpBounds.target_bound

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
