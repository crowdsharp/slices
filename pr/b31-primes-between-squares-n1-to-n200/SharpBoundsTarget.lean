import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Factorial

namespace SharpBounds

/-- Verified Legendre prefix `[1, C]` where every `(n², (n+1)²)` contains a prime. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Trial division by all integers from 2 through the supplied bound. -/
private def smallFactorial : ℕ := 347728979313260536328304591754560471199225065564351457034247483155161041206635254347320985033950225364432243311021394545295001702070069013264153113260937941358711864044716186861040899557497361427588282356254968425012480396855239725120562512065555822121708786443620799246550959187232026838081415178588172535280020786313470076859739980965720873849904291373826841584712798618430387338042329771801724767691095019545758986942732515033551529595009876999279553931070378592917099002397061907147143424113252117585950817850896618433994140232823316432187410356341262386332496954319973130407342567282027398579382543048456876800862349928140411905431276197435674603281842530744177527365885721629512253872386613118821540847897493107398381956081763695236422795880296204301770808809477147632428639299038833046264585834888158847387737841843413664892833586209196366979775748895821826924040057845140287522238675082137570315954526727437094904914796782641000740777897919134093393530422760955140211387173650047358347353379234387609261306673773281412893026941927424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem smallFactorial_value : (512 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 512 < n < 513².
private def primeTest (n : ℕ) : Bool :=
  if 512 < n ∧ n < 263169 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 512 < n ∧ n < 263169
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 513 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def works (n p : ℕ) : Bool :=
  decide (n ^ 2 < p ∧ p < (n + 1) ^ 2) && primeTest p

private theorem works_sound {n p : ℕ} (h : works n p = true) :
    Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  obtain ⟨bounds, prime⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(prime_correct p).mp prime, of_decide_eq_true bounds⟩

private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => works n p && check (n + 1) ps

private def Covered (a b : ℕ) : Prop :=
  ∀ n, a ≤ n → n < b → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

private theorem checked (a : ℕ) (ps : List ℕ) (h : check a ps = true) :
    Covered a (a + ps.length) := by
  induction ps generalizing a with
  | nil =>
    intro n hlo hhi
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons p ps ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
    intro n hlo hhi
    by_cases eq : n = a
    · subst n
      exact ⟨p, works_sound first⟩
    · simp only [List.length_cons] at hhi
      exact ih (a + 1) rest n (by omega) (by omega)

private theorem join {a b c : ℕ} (left : Covered a b) (right : Covered b c) :
    Covered a c := by
  intro n hlo hhi
  by_cases h : n < b
  · exact left n hlo h
  · exact right n (Nat.le_of_not_gt h) hhi

section Certificates

set_option maxRecDepth 4096

private theorem block1 : Covered 1 17 :=
  checked 1 [2, 5, 11, 17, 29, 37, 53, 67, 83, 101, 127, 149, 173, 197, 227, 257] (by decide +kernel)

private theorem block17 : Covered 17 33 :=
  checked 17 [293, 331, 367, 401, 443, 487, 541, 577, 631, 677, 733, 787, 853, 907, 967, 1031] (by decide +kernel)

private theorem block33 : Covered 33 49 :=
  checked 33 [1091, 1163, 1229, 1297, 1373, 1447, 1523, 1601, 1693, 1777, 1861, 1949, 2027, 2129, 2213, 2309] (by rfl)

private theorem block49 : Covered 49 65 :=
  checked 49 [2411, 2503, 2609, 2707, 2819, 2917, 3037, 3137, 3251, 3371, 3491, 3607, 3727, 3847, 3989, 4099] (by rfl)

private theorem block65 : Covered 65 81 :=
  checked 65 [4229, 4357, 4493, 4637, 4783, 4903, 5051, 5189, 5333, 5477, 5639, 5779, 5939, 6089, 6247, 6421] (by rfl)

private theorem block81 : Covered 81 97 :=
  checked 81 [6563, 6733, 6899, 7057, 7229, 7411, 7573, 7753, 7927, 8101, 8287, 8467, 8663, 8837, 9029, 9221] (by rfl)

private theorem block97 : Covered 97 113 :=
  checked 97 [9413, 9613, 9803, 10007, 10211, 10427, 10613, 10831, 11027, 11239, 11467, 11677, 11887, 12101, 12323, 12547] (by rfl)

private theorem block113 : Covered 113 129 :=
  checked 113 [12781, 13001, 13229, 13457, 13691, 13931, 14173, 14401, 14653, 14887, 15131, 15377, 15629, 15877, 16139, 16411] (by rfl)

private theorem block129 : Covered 129 145 :=
  checked 129 [16649, 16901, 17167, 17431, 17707, 17957, 18229, 18503, 18773, 19051, 19333, 19603, 19889, 20173, 20477, 20743] (by rfl)

private theorem block145 : Covered 145 161 :=
  checked 145 [21031, 21317, 21611, 21911, 22229, 22501, 22807, 23117, 23417, 23719, 24029, 24337, 24659, 24967, 25301, 25601] (by rfl)

private theorem block161 : Covered 161 177 :=
  checked 161 [25931, 26249, 26573, 26903, 27239, 27581, 27893, 28229, 28571, 28901, 29243, 29587, 29947, 30293, 30631, 30977] (by rfl)

private theorem block177 : Covered 177 193 :=
  checked 177 [31333, 31687, 32051, 32401, 32771, 33149, 33493, 33857, 34231, 34603, 34981, 35353, 35729, 36107, 36493, 36871] (by rfl)

private theorem block193 : Covered 193 209 :=
  checked 193 [37253, 37643, 38039, 38431, 38821, 39209, 39607, 40009, 40423, 40813, 41213, 41617, 42043, 42437, 42853, 43271] (by rfl)

private theorem block209 : Covered 209 225 :=
  checked 209 [43691, 44101, 44531, 44953, 45377, 45817, 46229, 46663, 47093, 47527, 47963, 48407, 48847, 49297, 49739, 50177] (by rfl)

private theorem block225 : Covered 225 241 :=
  checked 225 [50627, 51109, 51539, 51991, 52453, 52901, 53377, 53831, 54293, 54767, 55229, 55697, 56171, 56659, 57131, 57601] (by rfl)

private theorem block241 : Covered 241 257 :=
  checked 241 [58099, 58567, 59051, 59539, 60029, 60521, 61027, 61507, 62003, 62501, 63029, 63521, 64013, 64553, 65027, 65537] (by rfl)

private theorem block257 : Covered 257 273 :=
  checked 257 [66067, 66569, 67103, 67601, 68141, 68659, 69191, 69697, 70229, 70769, 71293, 71837, 72367, 72901, 73453, 73999] (by rfl)

private theorem block273 : Covered 273 289 :=
  checked 273 [74531, 75079, 75629, 76207, 76733, 77291, 77849, 78401, 78977, 79531, 80107, 80657, 81233, 81799, 82373, 82963] (by rfl)

private theorem block289 : Covered 289 305 :=
  checked 289 [83537, 84121, 84691, 85297, 85853, 86441, 87037, 87623, 88211, 88807, 89413, 90001, 90617, 91229, 91811, 92419] (by rfl)

private theorem block305 : Covered 305 321 :=
  checked 305 [93047, 93637, 94253, 94873, 95483, 96137, 96731, 97367, 97973, 98597, 99233, 99859, 100493, 101141, 101771, 102407] (by rfl)

private theorem block321 : Covered 321 337 :=
  checked 321 [103043, 103687, 104347, 104987, 105649, 106277, 106937, 107599, 108247, 108907, 109567, 110233, 110899, 111577, 112237, 112901] (by rfl)

private theorem block337 : Covered 337 353 :=
  checked 337 [113591, 114259, 114941, 115601, 116293, 116969, 117659, 118343, 119027, 119723, 120413, 121123, 121843, 122501, 123203, 123911] (by rfl)

private theorem block353 : Covered 353 369 :=
  checked 353 [124633, 125329, 126031, 126739, 127453, 128173, 128903, 129607, 130337, 131059, 131771, 132499, 133241, 133963, 134699, 135427] (by rfl)

private theorem block369 : Covered 369 385 :=
  checked 369 [136163, 136943, 137653, 138389, 139133, 139883, 140627, 141397, 142151, 142897, 143651, 144407, 145177, 145931, 146701, 147457] (by rfl)

private theorem block385 : Covered 385 401 :=
  checked 385 [148229, 148997, 149771, 150551, 151337, 152111, 152897, 153689, 154459, 155251, 156041, 156817, 157627, 158407, 159209, 160001] (by rfl)

private theorem block401 : Covered 401 417 :=
  checked 401 [160807, 161611, 162413, 163223, 164039, 164837, 165653, 166471, 167309, 168109, 168937, 169751, 170579, 171401, 172243, 173059] (by rfl)

private theorem block417 : Covered 417 433 :=
  checked 417 [173891, 174737, 175573, 176401, 177257, 178091, 178931, 179779, 180629, 181499, 182333, 183191, 184043, 184901, 185767, 186629] (by rfl)

private theorem block433 : Covered 433 449 :=
  checked 433 [187507, 188359, 189229, 190097, 190979, 191861, 192737, 193601, 194483, 195389, 196271, 197137, 198031, 198929, 199811, 200713] (by rfl)

private theorem block449 : Covered 449 465 :=
  checked 449 [201611, 202519, 203417, 204311, 205211, 206123, 207029, 207941, 208877, 209767, 210709, 211619, 212557, 213449, 214373, 215297] (by rfl)

private theorem block465 : Covered 465 481 :=
  checked 465 [216233, 217157, 218107, 219031, 219971, 220901, 221849, 222787, 223747, 224677, 225629, 226601, 227531, 228509, 229459, 230431] (by rfl)

private theorem block481 : Covered 481 497 :=
  checked 481 [231367, 232333, 233293, 234259, 235231, 236207, 237173, 238151, 239137, 240101, 241093, 242069, 243073, 244043, 245029, 246017] (by rfl)

private theorem block497 : Covered 497 513 :=
  checked 497 [247031, 248021, 249017, 250007, 251003, 252013, 253013, 254021, 255043, 256049, 257053, 258067, 259099, 260111, 261127, 262147] (by rfl)

private theorem all_intervals : Covered 1 513 :=
  (join (join (join (join (join block1 block17) (join block33 block49)) (join (join block65 block81) (join block97 block113))) (join (join (join block129 block145) (join block161 block177)) (join (join block193 block209) (join block225 block241)))) (join (join (join (join block257 block273) (join block289 block305)) (join (join block321 block337) (join block353 block369))) (join (join (join block385 block401) (join block417 block433)) (join (join block449 block465) (join block481 block497)))))

end Certificates

theorem target_bound : target_pred (512 / 1) := by
  rw [div_one]
  constructor
  · exact_mod_cast (show 1 ≤ (512 : ℕ) by decide)
  · intro n hlo hhi
    have hn : n ≤ 512 := by exact_mod_cast hhi
    exact all_intervals n hlo (Nat.lt_succ_of_le hn)

end SharpBounds

#print axioms SharpBounds.target_bound
