import Mathlib

open scoped BigOperators
open ArithmeticFunction

namespace ReciprocalSigma

def recip : ArithmeticFunction ℚ := ⟨fun n => 1 / (ArithmeticFunction.sigma 1 n : ℚ), by simp⟩

theorem recip_mult : recip.IsMultiplicative := by
  constructor
  · simp [recip]
  · intro m n h
    change 1 / (ArithmeticFunction.sigma 1 (m * n) : ℚ) =
      1 / (ArithmeticFunction.sigma 1 m : ℚ) * (1 / (ArithmeticFunction.sigma 1 n : ℚ))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]
    rw [one_div_mul_one_div]

def sigmaSum (n : ℕ) : ℚ :=
  n.divisors.sum (fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ))

theorem sigmaSum_is_mult :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * recip).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul recip_mult

theorem zeta_recip_apply (n : ℕ) :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * recip) n =
      sigmaSum n :=
  ArithmeticFunction.coe_zeta_mul_apply

theorem sigmaSum_mul {m n : ℕ} (h : m.Coprime n) :
    sigmaSum (m * n) = sigmaSum m * sigmaSum n := by
  simpa only [zeta_recip_apply] using sigmaSum_is_mult.map_mul_of_coprime h

def geom (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), p ^ i

def localTotal (p k : ℕ) : ℚ := ∑ i ∈ Finset.range (k + 1), 1 / (geom p i : ℚ)

theorem sigmaSum_prime_pow {p k : ℕ} (hp : p.Prime) :
    sigmaSum (p ^ k) = localTotal p k := by
  unfold sigmaSum localTotal
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [geom, ArithmeticFunction.sigma_one_apply_prime_pow hp]

theorem geom_pos (p k : ℕ) : 0 < geom p k := by
  unfold geom
  have h : p ^ (0 : ℕ) ≤ ∑ i ∈ Finset.range (k + 1), p ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))
  simp only [pow_zero] at h
  omega

theorem localTotal_nonneg (p k : ℕ) : 0 ≤ localTotal p k := by
  unfold localTotal
  positivity

theorem localTotal_prime_order {p q k : ℕ} (hpq : p ≤ q) :
    localTotal q k ≤ localTotal p k := by
  apply Finset.sum_le_sum
  intro i hi
  have hle : geom p i ≤ geom q i := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.pow_le_pow_left hpq _
  exact one_div_le_one_div_of_le (by exact_mod_cast geom_pos p i) (by exact_mod_cast hle)

theorem sigmaSum_factored {n : ℕ} (hn : n ≠ 0) :
    sigmaSum n = ∏ p ∈ n.primeFactors, localTotal p (n.factorization p) := by
  rw [← zeta_recip_apply, sigmaSum_is_mult.multiplicative_factorization _ hn]
  apply Finset.prod_congr rfl
  intro p hp
  change (_ : ArithmeticFunction ℚ) _ = _
  rw [zeta_recip_apply, sigmaSum_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end ReciprocalSigma

namespace ReciprocalSigma

theorem sigmaSum_nonneg (n : ℕ) : 0 ≤ sigmaSum n := by
  unfold sigmaSum
  positivity

end ReciprocalSigma

namespace ReciprocalSigma

def term (p e : ℕ) : ℚ := 1 / (geom p e : ℚ)

theorem term_pos (p e : ℕ) : 0 < term p e := by
  exact one_div_pos.mpr (by exact_mod_cast geom_pos p e)

theorem geom_mono (p : ℕ) : Monotone (geom p) := by
  apply monotone_nat_of_le_succ
  intro e
  simp [geom, Finset.sum_range_succ]

theorem term_anti (p : ℕ) : Antitone (term p) := by
  intro e f hef
  exact one_div_le_one_div_of_le
    (by exact_mod_cast geom_pos p e)
    (by exact_mod_cast geom_mono p hef)

theorem localTotal_succ (p e : ℕ) :
    localTotal p (e + 1) = localTotal p e + term p (e + 1) := by
  simp [localTotal, term, Finset.sum_range_succ]

theorem localTotal_mono (p : ℕ) : Monotone (localTotal p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [localTotal_succ]
  linarith [term_pos p (e + 1)]

theorem localTotal_pos (p e : ℕ) : 0 < localTotal p e := by
  refine lt_of_lt_of_le ?_ (localTotal_mono p (Nat.zero_le e))
  simp [localTotal, geom]

theorem localTotal_ratio (p e : ℕ) :
    localTotal p (e + 1) / localTotal p e = 1 + term p (e + 1) / localTotal p e := by
  conv_lhs => rw [localTotal_succ, add_div, div_self (localTotal_pos p e).ne']

theorem localTotal_ratio_anti (p : ℕ) :
    Antitone (fun e => localTotal p (e + 1) / localTotal p e) := by
  apply antitone_nat_of_succ_le
  intro e
  rw [localTotal_ratio p (e + 1), localTotal_ratio p e]
  apply add_le_add le_rfl
  exact (div_le_div_of_nonneg_right
    (term_anti p (Nat.le_succ (e + 1))) (localTotal_pos p (e + 1)).le).trans
    (div_le_div_of_nonneg_left (term_pos p (e + 1)).le
      (localTotal_pos p e) (localTotal_mono p (Nat.le_succ e)))

def gain (d p e : ℕ) : ℚ := (localTotal p (e + 1) / localTotal p e) ^ d / p

theorem gain_pos (d p e : ℕ) (hp : 0 < p) : 0 < gain d p e := by
  unfold gain
  exact div_pos (pow_pos (div_pos (localTotal_pos p _) (localTotal_pos p _)) _)
    (by exact_mod_cast hp)

theorem gain_anti (d p : ℕ) (hp : 0 < p) : Antitone (gain d p) := by
  intro e f hef
  unfold gain
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg (localTotal_pos p _).le (localTotal_pos p _).le)
      (localTotal_ratio_anti p hef) _)
    (by exact_mod_cast hp.le)

theorem localTotal_zero (p : ℕ) : localTotal p 0 = 1 := by
  simp [localTotal, geom]

theorem gain_first (d p : ℕ) : gain d p 0 = (1 + 1 / ((p : ℚ) + 1)) ^ d / p := by
  rw [gain, localTotal_ratio, localTotal_zero, div_one]
  have h : geom p 1 = p + 1 := by
    norm_num [geom, Finset.sum_range_succ, Nat.add_comm]
  simp [term, h]

theorem gain_first_anti (d : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    gain d q 0 ≤ gain d p 0 := by
  rw [gain_first, gain_first]
  have hpq' : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hpq
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have h : 1 + 1 / ((q : ℚ) + 1) ≤ 1 + 1 / ((p : ℚ) + 1) := by
    gcongr
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (hp'.le.trans hpq')).trans
    (div_le_div_of_nonneg_left (by positivity) hp' hpq')

def score (d p e : ℕ) : ℚ := localTotal p e ^ d / (p : ℚ) ^ e

theorem score_pos (d p e : ℕ) (hp : 0 < p) : 0 < score d p e := by
  unfold score
  exact div_pos (pow_pos (localTotal_pos p e) _) (pow_pos (by exact_mod_cast hp) _)

theorem score_succ (d p e : ℕ) (hp : 0 < p) :
    score d p (e + 1) = score d p e * gain d p e := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  unfold score gain
  rw [div_pow, pow_succ (p : ℚ) e]
  field_simp [hp'.ne', (localTotal_pos p e).ne']

theorem score_le_of_gain_le (d p E : ℕ) (hp : 0 < p) (hg : gain d p E ≤ 1)
    {a b : ℕ} (hEa : E ≤ a) (hab : a ≤ b) : score d p b ≤ score d p a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hgb := (gain_anti d p hp (hEa.trans hab)).trans hg
    rw [score_succ d p b hp]
    exact (mul_le_of_le_one_right (score_pos d p b hp).le hgb).trans ih

theorem score_le_of_one_le_gain (d p E : ℕ) (hp : 0 < p)
    (hg : ∀ e < E, 1 ≤ gain d p e) {a b : ℕ} (hab : a ≤ b) (hE : b ≤ E) :
    score d p a ≤ score d p b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [score_succ d p b hp]
    exact (ih (b.le_succ.trans hE)).trans
      (le_mul_of_one_le_right (score_pos d p b hp).le (hg b (by omega)))

theorem score_le_best (d p E e : ℕ) (hp : 0 < p)
    (hbelow : ∀ i < E, 1 ≤ gain d p i) (habove : gain d p E ≤ 1) :
    score d p e ≤ score d p E := by
  rcases le_total e E with he | he
  · exact score_le_of_one_le_gain d p E hp hbelow he le_rfl
  · exact score_le_of_gain_le d p E hp habove le_rfl he

end ReciprocalSigma

open scoped BigOperators

namespace ReciprocalSigma

theorem support_measure {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hn

theorem score_zero (d p : ℕ) : score d p 0 = 1 := by
  simp [score, localTotal_zero]

theorem score_product (d : ℕ) {n : ℕ} (hn : n ≠ 0) (s : Finset ℕ)
    (hs : n.primeFactors ⊆ s) :
    ∏ p ∈ s, score d p (n.factorization p) = sigmaSum n ^ d / n := by
  rw [← Finset.prod_subset hs (f := fun p => score d p (n.factorization p))]
  · simp only [score, Finset.prod_div_distrib, Finset.prod_pow]
    rw [← sigmaSum_factored hn]
    congr 1
    exact_mod_cast support_measure hn
  · intro p hp hnot
    have he : n.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot
    rw [he, score_zero]

theorem ratio_product (d : ℕ) {N n : ℕ} (hN : N ≠ 0) (hn : n ≠ 0) (s : Finset ℕ)
    (hsN : N.primeFactors ⊆ s) (hsn : n.primeFactors ⊆ s) :
    ∏ p ∈ s, score d p (N.factorization p) / score d p (n.factorization p) =
      (sigmaSum N / sigmaSum n) ^ d * ((n : ℚ) / N) := by
  rw [Finset.prod_div_distrib, score_product d hN s hsN, score_product d hn s hsn]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem local_loss_lt {s : Finset ℕ} {f : ℕ → ℚ} {p : ℕ} (hp : p ∈ s)
    (hf : ∀ q ∈ s, 1 ≤ f q) {b : ℚ} (hb : (∏ q ∈ s, f q) < b) :
    f p < b := by
  have hp' := hf p hp
  have hh : 1 ≤ ∏ q ∈ s.erase p, f q :=
    Finset.one_le_prod₀ (fun q hq => hf q (Finset.mem_of_mem_erase hq))
  rw [← Finset.mul_prod_erase s f hp] at hb
  exact (le_mul_of_one_le_right (zero_le_one.trans hp') hh).trans_lt hb

theorem mass_product {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    ∏ p ∈ s, p ^ n.factorization p = n := by
  rw [← Finset.prod_subset hs (f := fun p => p ^ n.factorization p), support_measure hn]
  intro p hp hnot
  have he : n.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot
  rw [he, pow_zero]

theorem total_product {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ} (hs : n.primeFactors ⊆ s) :
    ∏ p ∈ s, localTotal p (n.factorization p) = sigmaSum n := by
  rw [← Finset.prod_subset hs (f := fun p => localTotal p (n.factorization p)),
    ← sigmaSum_factored hn]
  intro p hp hnot
  have he : n.factorization p = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot
  rw [he, localTotal_zero]

theorem factorization_power_product {s : Finset ℕ} {E : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime) {p : ℕ} (hp : p ∈ s) :
    (∏ q ∈ s, q ^ E q).factorization p = E p := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  rw [Finset.sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self (hs p hp)
  · intro q hq hne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have hdvd := (hs p hp).dvd_of_dvd_pow h
    exact hne ((Nat.prime_dvd_prime_iff_eq (hs p hp) (hs q hq)).mp hdvd).symm

theorem primeFactors_power_product {s : Finset ℕ} {E : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime) : (∏ q ∈ s, q ^ E q).primeFactors ⊆ s := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hpd
  have h := hpp.dvd_of_dvd_pow hpq
  exact (Nat.prime_dvd_prime_iff_eq hpp (hs q hq)).mp h ▸ hq

theorem factorization_eq_zero_outside {n : ℕ} {s : Finset ℕ}
    (hs : n.primeFactors ⊆ s) {p : ℕ} (hp : p ∉ s) : n.factorization p = 0 := by
  have hnot : p ∉ n.primeFactors := fun h => hp (hs h)
  simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hnot

def vectors (choices : ℕ → List ℕ) : List ℕ → List (ℕ × ℚ)
  | [] => [(1, 1)]
  | p :: ps => (choices p).flatMap fun e =>
      (vectors choices ps).map fun (n, g) => (p ^ e * n, localTotal p e * g)

theorem vectors_cover (choices : ℕ → List ℕ) (ps : List ℕ) (E : ℕ → ℕ)
    (h : ∀ p ∈ ps, E p ∈ choices p) :
    ((ps.map fun p => p ^ E p).prod, (ps.map fun p => localTotal p (E p)).prod)
      ∈ vectors choices ps := by
  induction ps with
  | nil => simp [vectors]
  | cons p ps ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨E p, h p (by simp), List.mem_map.mpr ?_⟩
    exact ⟨_, ih (fun q hq => h q (by simp [hq])), rfl⟩

def primorial (n : ℕ) : ℕ := ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p

def seventhCandidate : ℕ :=
  primorial 349 * primorial 23 * primorial 7 * primorial 5 * primorial 3 ^ 2 * primorial 2 ^ 3

def seventhPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
   97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

def seventhExponent (p : ℕ) : ℕ :=
  (if p ≤ 349 then 1 else 0) + (if p ≤ 23 then 1 else 0) +
  (if p ≤ 7 then 1 else 0) + (if p ≤ 5 then 1 else 0) +
  (if p ≤ 3 then 2 else 0) + (if p ≤ 2 then 3 else 0)

def seventhChoices (p : ℕ) : List ℕ :=
  if p = 2 then [9, 10] else if p = 347 ∨ p = 349 ∨ p = 353 ∨ p = 359 then [0, 1]
  else [seventhExponent p]

theorem seventhCandidate_pos : 0 < seventhCandidate := by decide +kernel

theorem seventhPrimes_nodup : seventhPrimes.Nodup := by decide +kernel

theorem seventhPrimes_prime (p : ℕ) (hp : p ∈ seventhPrimes.toFinset) : p.Prime := by
  have hall : ∀ p ∈ seventhPrimes.toFinset, p.Prime := by decide +kernel
  exact hall p hp

theorem prime_small_seven {p : ℕ} (hp : p.Prime) (hb : p < 367) :
    p ∈ seventhPrimes.toFinset := by
  have h : ∀ i : Fin 367, i.val.Prime → i.val ∈ seventhPrimes.toFinset := by decide +kernel
  exact h ⟨p, hb⟩ hp

theorem seventhCandidate_product :
    seventhCandidate = ∏ p ∈ seventhPrimes.toFinset, p ^ seventhExponent p := by
  rw [List.prod_toFinset _ seventhPrimes_nodup]
  decide +kernel

theorem seventhCandidate_support : seventhCandidate.primeFactors ⊆ seventhPrimes.toFinset := by
  rw [seventhCandidate_product]
  exact primeFactors_power_product seventhPrimes_prime

theorem seventhCandidate_factorization {p : ℕ} (hp : p ∈ seventhPrimes.toFinset) :
    seventhCandidate.factorization p = seventhExponent p := by
  rw [seventhCandidate_product]
  exact factorization_power_product seventhPrimes_prime hp

def seventhLocalEvidence (p : ℕ) : Prop :=
  let E := seventhExponent p
  (E = 0 ∨ 1 ≤ gain 2065 p (E - 1)) ∧ gain 2065 p E ≤ 1 ∧
    (5 / 4 : ℚ) * score 2065 p (E + 2) ≤ score 2065 p E ∧
    ∀ e : Fin (E + 2), score 2065 p E < (5 / 4 : ℚ) * score 2065 p e.val →
      e.val ∈ seventhChoices p

theorem seventhLocalEvidence_checked {p : ℕ} (hp : p ∈ seventhPrimes.toFinset) :
    seventhLocalEvidence p := by
  simp only [List.mem_toFinset, seventhPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold seventhLocalEvidence
  all_goals decide +kernel

theorem seventh_large_prime_gain : (5 / 4 : ℚ) * gain 2065 367 0 ≤ 1 := by
  rw [gain_first]
  decide +kernel

theorem seventhCandidate_value :
    sigmaSum seventhCandidate = ∏ p ∈ seventhPrimes.toFinset, localTotal p (seventhExponent p) := by
  rw [← total_product seventhCandidate_pos.ne' seventhCandidate_support]
  exact Finset.prod_congr rfl (fun p hp => by rw [seventhCandidate_factorization hp])

theorem seventhCandidate_bounds :
    (7 : ℚ) ≤ sigmaSum seventhCandidate ∧ sigmaSum seventhCandidate ≤ 700064 / 100000 := by
  rw [seventhCandidate_value, List.prod_toFinset _ seventhPrimes_nodup]
  decide +kernel

theorem seventhCandidate_mem :
    0 < seventhCandidate ∧ Int.floor (sigmaSum seventhCandidate) = 7 := by
  refine ⟨seventhCandidate_pos, Int.floor_eq_iff.mpr ?_⟩
  obtain ⟨hl, hu⟩ := seventhCandidate_bounds
  constructor
  · simpa using hl
  · norm_num
    exact hu.trans_lt (by norm_num)

theorem seventh_global_margin : (sigmaSum seventhCandidate / 7) ^ (2065 : ℕ) < (5 / 4 : ℚ) := by
  have h : (((700064 / 100000 : ℚ) / 7) ^ (2065 : ℕ)) < 5 / 4 := by decide +kernel
  have hmono := pow_le_pow_left₀ (div_nonneg (sigmaSum_nonneg seventhCandidate) (by norm_num))
    (div_le_div_of_nonneg_right seventhCandidate_bounds.2 (by norm_num : (0 : ℚ) ≤ 7)) 2065
  exact hmono.trans_lt h

theorem seventh_vector_check :
    (vectors seventhChoices seventhPrimes).all
      (fun v => decide (v.1 < seventhCandidate → v.2 < 7)) = true := by
  decide +kernel


theorem seventh_large_prime_score {p e : ℕ} (hp : 367 ≤ p) (he : 0 < e) :
    score 2065 p e ≤ 1 / (5 / 4 : ℚ) := by
  have hp0 : 0 < p := by omega
  have hh : gain 2065 p 0 ≤ 1 / (5 / 4 : ℚ) := by
    apply (gain_first_anti 2065 (by decide : 0 < 367) hp).trans
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 5 / 4)).mpr
    rw [mul_comm]
    exact seventh_large_prime_gain
  have hle : gain 2065 p 0 ≤ 1 := hh.trans (by norm_num)
  apply (score_le_of_gain_le 2065 p 0 hp0 hle (a := 1) (by omega) he).trans
  simpa [score_zero] using (score_succ 2065 p 0 hp0).le.trans (by simpa [score_zero] using hh)

theorem seventh_local_bound {p : ℕ} (hp : p.Prime) (e : ℕ) :
    score 2065 p e ≤ score 2065 p (seventhCandidate.factorization p) := by
  by_cases hmem : p ∈ seventhPrimes.toFinset
  · rw [seventhCandidate_factorization hmem]
    obtain ⟨hlo, hhi, _, _⟩ := seventhLocalEvidence_checked hmem
    apply score_le_best 2065 p _ e hp.pos _ hhi
    intro i hi
    rcases hlo with h | h
    · omega
    · exact h.trans (gain_anti 2065 p hp.pos (show i ≤ seventhExponent p - 1 by omega))
  · rw [factorization_eq_zero_outside seventhCandidate_support hmem, score_zero]
    by_cases he : e = 0
    · simp [he, score_zero]
    · have h37 : 367 ≤ p := by
        by_contra! h
        exact hmem (prime_small_seven hp h)
      exact (seventh_large_prime_score h37 (Nat.pos_of_ne_zero he)).trans (by norm_num)

theorem seventh_compact_below {n : ℕ} (hn : 0 < n) (hb : n < seventhCandidate) :
    sigmaSum n < 7 := by
  by_contra! hval
  let s := seventhCandidate.primeFactors ∪ n.primeFactors
  let loss (p : ℕ) := score 2065 p (seventhCandidate.factorization p) /
    score 2065 p (n.factorization p)
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primeFactors hp
    · exact Nat.prime_of_mem_primeFactors hp
  have hlo (p : ℕ) (hp : p ∈ s) : 1 ≤ loss p :=
    (one_le_div (score_pos 2065 p _ (hprime p hp).pos)).2
      (seventh_local_bound (hprime p hp) _)
  have hglobal : (∏ p ∈ s, loss p) < (5 / 4 : ℚ) := by
    unfold loss
    rw [ratio_product 2065 seventhCandidate_mem.1.ne' hn.ne' s
      Finset.subset_union_left Finset.subset_union_right]
    have hratio : (n : ℚ) / seventhCandidate ≤ 1 :=
      (div_le_one (by exact_mod_cast seventhCandidate_mem.1)).mpr (by exact_mod_cast hb.le)
    have hg := sigmaSum_nonneg seventhCandidate
    apply lt_of_le_of_lt ?_ seventh_global_margin
    exact (mul_le_of_le_one_right (by positivity) hratio).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left hg (by norm_num) hval) _)
  have hlocal (p : ℕ) (hp : p ∈ s) :
      score 2065 p (seventhCandidate.factorization p) <
        (5 / 4 : ℚ) * score 2065 p (n.factorization p) :=
    (div_lt_iff₀ (score_pos 2065 p _ (hprime p hp).pos)).mp
      (local_loss_lt hp hlo hglobal)
  have hnSub : n.primeFactors ⊆ seventhPrimes.toFinset := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra hnot
    have h37 : 367 ≤ p := by
      by_contra! h
      exact hnot (prime_small_seven hpp h)
    have he : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hh := hlocal p (Finset.mem_union_right _ hp)
    rw [factorization_eq_zero_outside seventhCandidate_support hnot, score_zero] at hh
    have hle := mul_le_mul_of_nonneg_left (seventh_large_prime_score h37 he)
      (by norm_num : (0 : ℚ) ≤ 5 / 4)
    norm_num at hle
    exact (not_lt_of_ge hle) hh
  have hchoices (p : ℕ) (hp : p ∈ seventhPrimes) : n.factorization p ∈ seventhChoices p := by
    have hp' := List.mem_toFinset.mpr hp
    have hpp := seventhPrimes_prime p hp'
    have hh : score 2065 p (seventhExponent p) <
        (5 / 4 : ℚ) * score 2065 p (n.factorization p) := by
      by_cases hs : p ∈ s
      · simpa only [seventhCandidate_factorization hp'] using hlocal p hs
      · have hN : seventhCandidate.factorization p = 0 :=
          factorization_eq_zero_outside Finset.subset_union_left hs
        have hn' : n.factorization p = 0 :=
          factorization_eq_zero_outside Finset.subset_union_right hs
        rw [← seventhCandidate_factorization hp', hN, hn', score_zero]
        norm_num
    obtain ⟨_, hhi, hcut, hcheck⟩ := seventhLocalEvidence_checked hp'
    have hel : n.factorization p < seventhExponent p + 2 := by
      by_contra! hh'
      have hmono := score_le_of_gain_le 2065 p (seventhExponent p) hpp.pos hhi
        (a := seventhExponent p + 2) (by omega) hh'
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hcut)) hh
    exact hcheck ⟨n.factorization p, hel⟩ hh
  have hvector := vectors_cover seventhChoices seventhPrimes n.factorization hchoices
  rw [← List.prod_toFinset _ seventhPrimes_nodup, ← List.prod_toFinset _ seventhPrimes_nodup,
    mass_product hn.ne' hnSub, total_product hn.ne' hnSub] at hvector
  have hf := List.all_eq_true.mp seventh_vector_check _ hvector
  exact (not_lt_of_ge hval) ((decide_eq_true_eq.mp hf) hb)

theorem seventh_is_least :
    IsLeast {k : ℕ | 0 < k ∧ Int.floor (sigmaSum k) = (7 : ℤ)} seventhCandidate := by
  refine ⟨seventhCandidate_mem, ?_⟩
  intro n h
  obtain ⟨hn, hfloor⟩ := h
  by_contra! hb
  have hge := (Int.floor_eq_iff.mp hfloor).1
  norm_num at hge
  exact (seventh_compact_below hn hb).not_ge hge

end ReciprocalSigma
