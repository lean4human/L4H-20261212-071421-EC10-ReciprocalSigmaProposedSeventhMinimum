import Mathlib

def wishpool_target_prop : Prop :=
  let g (k : ℕ) : ℚ :=
    Finset.sum k.divisors (fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ))
  let primorial (n : ℕ) : ℕ :=
    Finset.prod ((Finset.range (n + 1)).filter Nat.Prime) id
  let candidate : ℕ := primorial 349 * primorial 23 * primorial 7 * primorial 5 *
    primorial 3 ^ 2 * primorial 2 ^ 3
  IsLeast {k : ℕ | 0 < k ∧ Int.floor (g k) = (7 : ℤ)} candidate
