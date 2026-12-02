import OMAReductions.R_oeis_a348511_R1_H1_R1

namespace PrimeShiftWitness

theorem no_small_prime {p : ℕ} (hp : p.Prime) (hsmall : p ≤ 97) :
    ¬p ∣ 1321813004693 := by
  have h541 : Nat.Prime 541 := by norm_num
  have h599 : Nat.Prime 599 := by norm_num
  have h877 : Nat.Prime 877 := by norm_num
  have h4651 : Nat.Prime 4651 := by norm_num
  have hc : 1321813004693 = 541 * 599 * 877 * 4651 := by decide
  rw [hc]
  simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp h541,
    Nat.prime_dvd_prime_iff_eq hp h599, Nat.prime_dvd_prime_iff_eq hp h877,
    Nat.prime_dvd_prime_iff_eq hp h4651]
  omega

theorem not_prime : ¬Nat.Prime 1321813004693 := by
  intro hp
  have h : 541 ∣ 1321813004693 := by decide
  rcases (Nat.dvd_prime hp).1 h with h | h <;> omega

theorem not_proper_power (b e : ℕ) (he : 2 ≤ e) : b ^ e ≠ 1321813004693 := by
  intro h
  have hprime : Nat.Prime 541 := by norm_num
  have hdiv : 541 ∣ b^e := by rw [h]; decide
  have hbad := pow_dvd_pow_of_dvd_of_le (hprime.dvd_of_dvd_pow hdiv) he
  rw [h] at hbad
  exact (by decide : ¬541 ^ 2 ∣ 1321813004693) hbad

end PrimeShiftWitness

open OMA.S_oeis_a348511

namespace PrimeShiftWitness

private theorem next_cert {p q : ℕ} (hlo : p < q) (hq : q.Prime)
    (empty_gap : ∀ t : ℕ, p < t → t < q → ¬t.Prime) : nextPrime p = q := by
  obtain ⟨lower, primality⟩ := nextPrime_spec_bounds p
  have upper := nextPrime_le_of_prime hlo hq
  by_contra hne
  exact empty_gap _ lower (lt_of_le_of_ne upper hne) primality

theorem shift_value : primeShift 1321813004693 = 1348788780299 := by
  have n541 : nextPrime 541 = 547 := next_cert (by decide) (by norm_num) (by
    intro t h1 h2; interval_cases t <;> norm_num)
  have n599 : nextPrime 599 = 601 := next_cert (by decide) (by norm_num) (by
    intro t h1 h2; interval_cases t <;> norm_num)
  have n877 : nextPrime 877 = 881 := next_cert (by decide) (by norm_num) (by
    intro t h1 h2; interval_cases t <;> norm_num)
  have n4651 : nextPrime 4651 = 4657 := next_cert (by decide) (by norm_num) (by
    intro t h1 h2; interval_cases t <;> norm_num)
  change primeShift (541 * 599 * 877 * 4651) = 1348788780299
  rw [primeShift_mul_of_ne_zero (a := 541*599*877) (b := 4651) (by decide) (by decide),
      primeShift_mul_of_ne_zero (a := 541*599) (b := 877) (by decide) (by decide),
      primeShift_mul_of_ne_zero (a := 541) (b := 599) (by decide) (by decide),
      primeShift_prime (by norm_num : Nat.Prime 541),
      primeShift_prime (by norm_num : Nat.Prime 599),
      primeShift_prime (by norm_num : Nat.Prime 877),
      primeShift_prime (by norm_num : Nat.Prime 4651),
      n541,n599,n877,n4651]
  <;> norm_num

end PrimeShiftWitness

/-- The arithmetic witness was published by @chambersmason for the parent
    problem (PR 139426, merged in 172076). Its cofactor refutes the residual
    hypothesis H3 of David Breslauer's reduction (PR 116412). -/
theorem OMA.disproof : ¬ OMA.R_oeis_a348511_R1_H1_R1.H3 := by
  intro hypothesis
  have contradiction := hypothesis 13487887803 (by decide)
    (fun _ h1 h2 ↦ PrimeShiftWitness.no_small_prime h1 h2)
    PrimeShiftWitness.not_prime PrimeShiftWitness.not_proper_power
  exact contradiction PrimeShiftWitness.shift_value
