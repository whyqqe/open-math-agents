import OMAReductions.R_oeis_a319178_R1

open OMA.S_oeis_a319178

private def trialPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

private theorem trial_complete : ∀ i : Fin 78, i.val.Prime → i.val ∈ trialPrimes := by
  decide +kernel

private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 6000) &&
    trialPrimes.all (fun d => decide (d = n ∨ n % d ≠ 0))

private theorem primeTest_sound {n : ℕ} (h : primeTest n = true) : n.Prime := by
  have hc : (2 ≤ n ∧ n ≤ 6000) ∧
      trialPrimes.all (fun d => decide (d = n ∨ n % d ≠ 0)) = true := by
    simpa [primeTest] using h
  by_contra hnp
  have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  have hroot : n.sqrt < 78 := Nat.sqrt_lt.mpr (by omega)
  have hb : n.minFac < 78 := lt_of_le_of_lt (Nat.le_sqrt'.mpr hs) hroot
  have hmem := trial_complete ⟨n.minFac, hb⟩ (Nat.minFac_prime (by omega))
  have hq := List.all_eq_true.mp hc.2 n.minFac hmem
  have hdisj : n.minFac = n ∨ n % n.minFac ≠ 0 := by simpa using hq
  have hlt := (Nat.not_prime_iff_minFac_lt hc.1.1).mp hnp
  exact hdisj.elim (Nat.ne_of_lt hlt) (fun hn => hn (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)))

-- A certificate records the smaller prime for each consecutive n.
private def valid (n p : ℕ) : Bool :=
  decide (5 ≤ p ∧ p ≤ n) && primeTest p && primeTest (2*n-p) &&
    (primeTest (p-6) || primeTest (2*n-p-6))

private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => valid n p && check (n+1) ps

private def Covers (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → ∃ p, valid n p = true

private theorem from_list (lo : ℕ) (ps : List ℕ) (h : check lo ps = true) :
    Covers lo (lo + ps.length) := by
  induction ps generalizing lo with
  | nil =>
    intro n h₁ h₂
    simp at h₂
    omega
  | cons p ps ih =>
    have hp : valid lo p = true ∧ check (lo+1) ps = true := by
      simpa only [check, Bool.and_eq_true] using h
    intro n h₁ h₂
    by_cases hn : n = lo
    · subst n
      exact ⟨p, hp.1⟩
    · simp only [List.length_cons] at h₂
      exact ih (lo+1) hp.2 n (by omega) (by omega)

private theorem join {a b c : ℕ} (h₁ : Covers a b) (h₂ : Covers b c) : Covers a c := by
  intro n hn hlt
  by_cases h : n < b
  · exact h₁ n hn h
  · exact h₂ n (by omega) hlt

private theorem cover8 : Covers 8 40 :=
  from_list 8 [5, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17,
    5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 31, 11, 5, 7, 17, 5] (by decide +kernel)

private theorem cover40 : Covers 40 72 :=
  from_list 40 [7, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7,
    5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 11, 13, 5] (by decide +kernel)

private theorem cover72 : Covers 72 104 :=
  from_list 72 [7, 19, 11, 11, 13, 17, 17, 19, 11, 5, 7, 17, 5, 7, 23, 11,
    13, 5, 7, 19, 5, 7, 31, 11, 11, 13, 17, 17, 19, 5, 5, 7] (by decide +kernel)

private theorem cover104 : Covers 104 136 :=
  from_list 104 [11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 53, 5, 7, 5,
    7, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 5, 7, 37, 5, 7] (by decide +kernel)

private theorem cover136 : Covers 136 168 :=
  from_list 136 [43, 5, 7, 37, 11, 5, 7, 17, 5, 7, 11, 11, 13, 17, 17, 19,
    11, 13, 31, 17, 19, 31, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17] (by decide +kernel)

private theorem cover168 : Covers 168 200 :=
  from_list 168 [19, 61, 23, 5, 7, 29, 11, 13, 59, 17, 19, 5, 7, 13, 5, 7,
    19, 11, 13, 37, 17, 5, 7, 23, 5, 7, 29, 11, 13, 5, 7, 19] (by decide +kernel)

private theorem cover200 : Covers 200 232 :=
  from_list 200 [11, 13, 31, 17, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 11,
    11, 13, 17, 17, 19, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13] (by decide +kernel)

private theorem cover232 : Covers 232 264 :=
  from_list 232 [43, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 67, 11, 13, 31,
    17, 11, 13, 11, 13, 19, 17, 11, 13, 5, 7, 19, 11, 13, 37, 17] (by decide +kernel)

private theorem cover264 : Covers 264 296 :=
  from_list 264 [19, 43, 11, 11, 13, 17, 17, 19, 23, 23, 109, 29, 5, 7, 47, 11,
    13, 53, 17, 19, 5, 7, 73, 5, 7, 31, 11, 5, 7, 17, 11, 13] (by decide +kernel)

private theorem cover296 : Covers 296 328 :=
  from_list 296 [23, 17, 19, 5, 7, 79, 5, 7, 31, 11, 5, 7, 17, 5, 7, 23,
    5, 7, 11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 5, 7] (by decide +kernel)

private theorem cover328 : Covers 328 360 :=
  from_list 328 [13, 5, 7, 19, 5, 7, 37, 11, 11, 13, 17, 17, 19, 23, 11, 13,
    5, 7, 19, 11, 13, 37, 17, 11, 13, 23, 17, 19, 11, 13, 43, 17] (by decide +kernel)

private theorem cover360 : Covers 360 392 :=
  from_list 360 [11, 13, 23, 17, 19, 11, 13, 43, 17, 5, 7, 23, 5, 7, 29, 11,
    13, 11, 13, 19, 17, 5, 7, 23, 11, 13, 11, 13, 19, 17, 11, 13] (by decide +kernel)

private theorem cover392 : Covers 392 424 :=
  from_list 392 [11, 13, 19, 17, 19, 37, 23, 11, 13, 29, 17, 19, 11, 13, 43, 17,
    19, 61, 11, 11, 13, 17, 17, 19, 5, 5, 7, 11, 11, 13, 17, 17] (by decide +kernel)

private theorem cover424 : Covers 424 456 :=
  from_list 424 [19, 11, 13, 43, 17, 19, 31, 23, 5, 7, 5, 7, 13, 11, 13, 19,
    17, 19, 73, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 79, 23] (by decide +kernel)

private theorem cover456 : Covers 456 488 :=
  from_list 456 [29, 31, 29, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 11, 13,
    37, 17, 11, 13, 5, 7, 19, 5, 7, 43, 11, 13, 109, 17, 19, 37] (by decide +kernel)

private theorem cover488 : Covers 488 520 :=
  from_list 488 [23, 11, 13, 5, 7, 19, 5, 7, 73, 11, 13, 79, 17, 5, 7, 23,
    11, 13, 29, 17, 19, 41, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17] (by decide +kernel)

private theorem cover520 : Covers 520 552 :=
  from_list 520 [19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 11, 11, 13, 17, 17, 19,
    11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 43, 47, 5, 7, 5] (by decide +kernel)

private theorem cover552 : Covers 552 584 :=
  from_list 552 [7, 13, 5, 7, 19, 5, 7, 67, 11, 13, 31, 17, 5, 7, 23, 5,
    7, 29, 11, 13, 41, 17, 19, 41, 23, 31, 47, 29, 31, 11, 11, 13] (by decide +kernel)

private theorem cover584 : Covers 584 616 :=
  from_list 584 [17, 17, 19, 11, 13, 109, 17, 11, 13, 23, 17, 19, 5, 7, 43, 5,
    7, 73, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 11, 13, 5, 7] (by decide +kernel)

private theorem cover616 : Covers 616 648 :=
  from_list 616 [19, 5, 7, 37, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 11, 13,
    41, 17, 19, 11, 13, 37, 17, 19, 43, 23, 47, 37, 5, 7, 13, 5] (by decide +kernel)

private theorem cover648 : Covers 648 680 :=
  from_list 648 [7, 19, 11, 5, 7, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19,
    31, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 73, 47, 29, 31] (by decide +kernel)

private theorem cover680 : Covers 680 712 :=
  from_list 680 [53, 43, 37, 47, 41, 43, 5, 7, 73, 5, 7, 79, 11, 13, 61, 17,
    11, 13, 23, 17, 19, 29, 23, 79, 41, 11, 13, 41, 17, 19, 11, 13] (by decide +kernel)

private theorem cover712 : Covers 712 744 :=
  from_list 712 [43, 17, 19, 103, 23, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 73,
    17, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 11, 13, 47] (by decide +kernel)

private theorem cover744 : Covers 744 776 :=
  from_list 744 [17, 19, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 43, 17, 19,
    31, 11, 13, 37, 17, 19, 43, 11, 13, 67, 17, 11, 13, 23, 17, 19] (by decide +kernel)

private theorem cover776 : Covers 776 808 :=
  from_list 776 [29, 5, 7, 47, 11, 13, 5, 7, 19, 11, 13, 43, 17, 11, 13, 11,
    13, 19, 17, 11, 13, 11, 13, 19, 17, 19, 37, 23, 11, 13, 5, 7] (by decide +kernel)

private theorem cover808 : Covers 808 840 :=
  from_list 808 [19, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19,
    11, 13, 43, 17, 19, 31, 23, 43, 37, 29, 5, 7, 53, 5, 7, 11] (by decide +kernel)

private theorem cover840 : Covers 840 872 :=
  from_list 840 [11, 13, 17, 17, 19, 23, 23, 31, 29, 29, 31, 83, 5, 7, 11, 11,
    13, 17, 17, 19, 11, 13, 61, 17, 19, 31, 11, 11, 13, 17, 17, 19] (by decide +kernel)

private theorem cover872 : Covers 872 904 :=
  from_list 872 [11, 13, 79, 17, 5, 7, 23, 5, 7, 29, 5, 7, 47, 11, 13, 53,
    17, 19, 47, 23, 31, 53, 5, 7, 59, 5, 7, 11, 11, 13, 17, 17] (by decide +kernel)

private theorem cover904 : Covers 904 936 :=
  from_list 904 [19, 23, 11, 13, 29, 17, 19, 11, 13, 37, 17, 19, 43, 11, 13, 37,
    17, 11, 13, 23, 17, 19, 29, 23, 67, 11, 13, 73, 17, 19, 37, 23] (by decide +kernel)

private theorem cover936 : Covers 936 968 :=
  from_list 936 [5, 7, 29, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13,
    31, 17, 19, 31, 5, 7, 37, 5, 7, 43, 11, 13, 61, 17, 19, 61] (by decide +kernel)

private theorem cover968 : Covers 968 1000 :=
  from_list 968 [23, 31, 61, 11, 11, 13, 17, 17, 19, 23, 23, 79, 11, 11, 13, 17,
    17, 19, 23, 23, 43, 29, 29, 103, 5, 7, 37, 11, 13, 43, 17, 5] (by decide +kernel)

private theorem cover1000 : Covers 1000 1032 :=
  from_list 1000 [7, 23, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 11, 13,
    29, 17, 19, 11, 11, 13, 17, 17, 19, 11, 13, 37, 17, 19, 43, 23] (by decide +kernel)

private theorem cover1032 : Covers 1032 1064 :=
  from_list 1032 [11, 13, 29, 17, 19, 5, 7, 61, 11, 13, 67, 17, 19, 37, 5, 5,
    7, 11, 11, 13, 17, 17, 19, 11, 13, 97, 17, 19, 31, 11, 11, 13] (by decide +kernel)

private theorem cover1064 : Covers 1064 1096 :=
  from_list 1064 [17, 17, 19, 23, 23, 109, 11, 5, 7, 17, 5, 7, 11, 11, 13, 17,
    17, 19, 11, 13, 31, 17, 11, 13, 23, 17, 19, 29, 23, 43, 47, 11] (by decide +kernel)

private theorem cover1096 : Covers 1096 1128 :=
  from_list 1096 [13, 53, 17, 19, 47, 23, 43, 53, 29, 67, 59, 11, 13, 5, 7, 19,
    11, 13, 67, 17, 11, 13, 23, 17, 19, 29, 23, 43, 5, 7, 13, 11] (by decide +kernel)

private theorem cover1128 : Covers 1128 1160 :=
  from_list 1128 [13, 19, 17, 11, 13, 23, 17, 19, 29, 23, 37, 5, 7, 13, 11, 13,
    19, 17, 5, 7, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 19, 31] (by decide +kernel)

private theorem cover1160 : Covers 1160 1192 :=
  from_list 1160 [11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 73, 5, 7, 37, 11,
    5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 79, 17, 19, 31, 23, 5] (by decide +kernel)

private theorem cover1192 : Covers 1192 1224 :=
  from_list 1192 [7, 29, 5, 7, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 31,
    17, 19, 31, 5, 7, 37, 5, 7, 43, 11, 13, 61, 17, 19, 61, 23] (by decide +kernel)

private theorem cover1224 : Covers 1224 1256 :=
  from_list 1224 [11, 13, 5, 7, 19, 11, 13, 73, 17, 19, 79, 11, 13, 37, 17, 5,
    7, 23, 11, 13, 11, 13, 19, 17, 19, 109, 23, 29, 31, 29, 61, 37] (by decide +kernel)

private theorem cover1256 : Covers 1256 1288 :=
  from_list 1256 [53, 11, 13, 59, 17, 19, 47, 23, 139, 53, 11, 13, 59, 17, 19, 11,
    13, 43, 17, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17] (by decide +kernel)

private theorem cover1288 : Covers 1288 1320 :=
  from_list 1288 [19, 29, 23, 43, 53, 29, 31, 11, 13, 37, 17, 19, 43, 11, 11, 13,
    17, 17, 19, 23, 23, 61, 11, 13, 67, 17, 11, 13, 11, 13, 19, 17] (by decide +kernel)

private theorem cover1320 : Covers 1320 1352 :=
  from_list 1320 [19, 103, 11, 13, 109, 17, 19, 37, 23, 11, 13, 29, 17, 19, 5, 7,
    13, 11, 13, 19, 17, 5, 7, 23, 5, 7, 29, 5, 7, 5, 7, 13] (by decide +kernel)

private theorem cover1352 : Covers 1352 1384 :=
  from_list 1352 [5, 7, 19, 11, 13, 31, 17, 5, 7, 11, 5, 7, 17, 11, 13, 23,
    17, 19, 11, 11, 13, 17, 17, 19, 11, 13, 37, 17, 11, 13, 11, 13] (by decide +kernel)

private theorem cover1384 : Covers 1384 1416 :=
  from_list 1384 [19, 17, 19, 43, 23, 11, 13, 29, 17, 19, 11, 13, 43, 17, 19, 67,
    11, 5, 7, 17, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 11] (by decide +kernel)

private theorem cover1416 : Covers 1416 1448 :=
  from_list 1416 [13, 31, 17, 19, 37, 23, 11, 13, 5, 7, 19, 11, 13, 61, 17, 5,
    7, 23, 11, 13, 11, 13, 19, 17, 19, 79, 23, 29, 31, 11, 13, 37] (by decide +kernel)

private theorem cover1448 : Covers 1448 1480 :=
  from_list 1448 [17, 11, 13, 23, 17, 19, 5, 7, 79, 5, 7, 61, 11, 13, 37, 17,
    11, 13, 23, 17, 19, 11, 13, 109, 17, 19, 151, 11, 13, 37, 17, 19] (by decide +kernel)

private theorem cover1480 : Covers 1480 1512 :=
  from_list 1480 [43, 23, 11, 13, 5, 7, 19, 5, 7, 181, 11, 11, 13, 17, 17, 19,
    23, 23, 43, 29, 29, 199, 41, 37, 37, 11, 11, 13, 17, 17, 19, 11] (by decide +kernel)

private theorem cover1512 : Covers 1512 1544 :=
  from_list 1512 [13, 73, 17, 11, 13, 11, 13, 19, 17, 19, 43, 23, 11, 13, 11, 13,
    19, 17, 11, 13, 23, 17, 19, 29, 5, 7, 53, 11, 13, 59, 17, 19] (by decide +kernel)

private theorem cover1544 : Covers 1544 1576 :=
  from_list 1544 [47, 11, 13, 5, 7, 19, 11, 13, 37, 17, 19, 43, 23, 47, 37, 29,
    11, 13, 113, 17, 19, 11, 11, 13, 17, 17, 19, 23, 23, 37, 11, 13] (by decide +kernel)

private theorem cover1576 : Covers 1576 1608 :=
  from_list 1576 [43, 17, 19, 37, 23, 43, 43, 29, 47, 103, 53, 5, 7, 11, 11, 13,
    17, 17, 19, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 19, 43, 5] (by decide +kernel)

private theorem cover1608 : Covers 1608 1640 :=
  from_list 1608 [7, 31, 11, 13, 37, 17, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17,
    19, 29, 23, 37, 47, 29, 43, 5, 5, 7, 11, 11, 13, 17, 17, 19] (by decide +kernel)

private theorem cover1640 : Covers 1640 1672 :=
  from_list 1640 [23, 11, 13, 29, 17, 19, 83, 23, 37, 41, 29, 43, 47, 47, 37, 11,
    5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 5, 7, 19, 11, 11] (by decide +kernel)

private theorem cover1672 : Covers 1672 1704 :=
  from_list 1672 [13, 17, 17, 19, 23, 11, 13, 11, 13, 19, 17, 19, 37, 11, 11, 13,
    17, 17, 19, 11, 11, 13, 17, 17, 19, 23, 23, 37, 11, 11, 13, 17] (by decide +kernel)

private theorem cover1704 : Covers 1704 1736 :=
  from_list 1704 [17, 19, 23, 23, 43, 5, 7, 79, 11, 13, 37, 17, 19, 43, 23, 47,
    67, 29, 11, 13, 59, 17, 19, 41, 23, 67, 11, 13, 73, 17, 5, 7] (by decide +kernel)

private theorem cover1736 : Covers 1736 1768 :=
  from_list 1736 [5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 29, 29, 31, 11,
    13, 37, 17, 11, 13, 23, 17, 19, 29, 5, 7, 59, 11, 13, 173, 17] (by decide +kernel)

private theorem cover1768 : Covers 1768 1800 :=
  from_list 1768 [19, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19,
    11, 11, 13, 17, 17, 19, 23, 11, 13, 29, 17, 19, 11, 11, 13, 17] (by decide +kernel)

private theorem cover1800 : Covers 1800 1832 :=
  from_list 1800 [17, 19, 11, 13, 37, 17, 19, 43, 23, 5, 7, 29, 11, 13, 5, 7,
    19, 11, 13, 67, 17, 5, 7, 23, 5, 7, 29, 11, 13, 191, 17, 19] (by decide +kernel)

private theorem cover1832 : Covers 1832 1864 :=
  from_list 1832 [41, 23, 31, 11, 13, 31, 17, 19, 37, 5, 7, 13, 11, 13, 19, 17,
    19, 61, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17] (by decide +kernel)

private theorem cover1864 : Covers 1864 1896 :=
  from_list 1864 [19, 11, 13, 37, 17, 5, 7, 23, 5, 7, 29, 11, 13, 53, 17, 19,
    59, 23, 31, 47, 29, 31, 5, 7, 37, 11, 11, 13, 17, 17, 19, 11] (by decide +kernel)

private theorem cover1896 : Covers 1896 1928 :=
  from_list 1896 [13, 61, 17, 19, 61, 23, 11, 13, 5, 7, 19, 11, 13, 79, 17, 19,
    127, 23, 59, 37, 11, 11, 13, 17, 17, 19, 11, 13, 79, 17, 19, 157] (by decide +kernel)

private theorem cover1928 : Covers 1928 1960 :=
  from_list 1928 [23, 5, 7, 11, 11, 13, 17, 17, 19, 11, 13, 109, 17, 19, 31, 23,
    11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19, 29, 23, 37, 53, 11] (by decide +kernel)

private theorem cover1960 : Covers 1960 1992 :=
  from_list 1960 [13, 5, 7, 19, 5, 7, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19,
    23, 11, 13, 11, 13, 19, 17, 19, 37, 23, 29, 43, 29, 11, 13, 53] (by decide +kernel)

private theorem cover1992 : Covers 1992 2024 :=
  from_list 1992 [17, 19, 59, 23, 73, 47, 29, 67, 11, 13, 37, 17, 19, 43, 5, 7,
    13, 5, 7, 19, 5, 7, 109, 11, 5, 7, 17, 11, 13, 23, 17, 19] (by decide +kernel)

private theorem cover2024 : Covers 2024 2056 :=
  from_list 2024 [29, 23, 109, 41, 29, 31, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29,
    23, 79, 5, 7, 31, 11, 13, 37, 17, 19, 43, 11, 5, 7, 17, 11] (by decide +kernel)

private theorem cover2056 : Covers 2056 2088 :=
  from_list 2056 [13, 23, 17, 19, 29, 11, 13, 47, 17, 19, 53, 23, 37, 5, 7, 13,
    5, 7, 19, 11, 13, 43, 17, 19, 61, 23, 5, 7, 11, 11, 13, 17] (by decide +kernel)

private theorem cover2088 : Covers 2088 2120 :=
  from_list 2088 [17, 19, 23, 23, 73, 29, 11, 13, 53, 17, 19, 59, 23, 43, 47, 29,
    79, 53, 11, 13, 59, 17, 19, 5, 7, 67, 11, 11, 13, 17, 17, 19] (by decide +kernel)

private theorem cover2120 : Covers 2120 2152 :=
  from_list 2120 [11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 5, 7, 37, 11,
    11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 5, 7, 37, 11, 13] (by decide +kernel)

private theorem cover2152 : Covers 2152 2184 :=
  from_list 2152 [43, 17, 11, 13, 23, 17, 19, 29, 23, 79, 53, 29, 67, 41, 43, 37,
    47, 11, 13, 53, 17, 19, 11, 11, 13, 17, 17, 19, 11, 13, 37, 17] (by decide +kernel)

private theorem cover2184 : Covers 2184 2216 :=
  from_list 2184 [5, 7, 23, 11, 13, 29, 17, 19, 11, 13, 157, 17, 19, 31, 23, 59,
    37, 5, 7, 43, 11, 13, 73, 17, 19, 79, 11, 13, 61, 17, 19, 67] (by decide +kernel)

private theorem cover2216 : Covers 2216 2248 :=
  from_list 2216 [11, 11, 13, 17, 17, 19, 23, 23, 109, 29, 5, 7, 47, 11, 13, 5,
    7, 19, 5, 7, 109, 11, 13, 31, 17, 19, 37, 23, 31, 43, 11, 11] (by decide +kernel)

private theorem cover2248 : Covers 2248 2280 :=
  from_list 2248 [13, 17, 17, 19, 11, 13, 61, 17, 19, 67, 23, 5, 7, 29, 5, 7,
    5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 29, 31, 37, 11] (by decide +kernel)

private theorem cover2280 : Covers 2280 2312 :=
  from_list 2280 [11, 13, 17, 17, 19, 23, 5, 7, 29, 11, 13, 59, 17, 19, 107, 23,
    43, 11, 13, 31, 17, 5, 7, 23, 5, 7, 29, 11, 13, 137, 17, 19] (by decide +kernel)

private theorem cover2312 : Covers 2312 2344 :=
  from_list 2312 [101, 23, 31, 47, 11, 13, 53, 17, 19, 59, 23, 43, 5, 7, 13, 5,
    7, 19, 11, 5, 7, 17, 5, 7, 23, 11, 13, 29, 17, 19, 5, 7] (by decide +kernel)

private theorem cover2344 : Covers 2344 2376 :=
  from_list 2344 [31, 11, 13, 31, 17, 19, 37, 11, 13, 43, 17, 19, 73, 11, 13, 61,
    17, 19, 61, 23, 37, 67, 11, 5, 7, 17, 11, 13, 11, 13, 19, 17] (by decide +kernel)

private theorem cover2376 : Covers 2376 2408 :=
  from_list 2376 [19, 97, 23, 29, 31, 11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 23,
    127, 53, 29, 61, 59, 5, 7, 5, 7, 13, 5, 7, 19, 11, 11, 13] (by decide +kernel)

private theorem cover2408 : Covers 2408 2440 :=
  from_list 2408 [17, 17, 19, 23, 11, 13, 11, 13, 19, 17, 19, 37, 23, 11, 13, 29,
    17, 19, 53, 23, 43, 59, 29, 73, 47, 53, 37, 53, 11, 13, 59, 17] (by decide +kernel)

private theorem cover2440 : Covers 2440 2472 :=
  from_list 2440 [19, 5, 7, 73, 11, 13, 79, 17, 19, 37, 11, 13, 43, 17, 19, 79,
    23, 5, 7, 29, 11, 13, 47, 17, 19, 11, 13, 73, 17, 19, 31, 5] (by decide +kernel)

private theorem cover2472 : Covers 2472 2504 :=
  from_list 2472 [7, 13, 5, 7, 19, 11, 13, 157, 17, 5, 7, 23, 11, 13, 29, 17,
    19, 5, 7, 13, 11, 13, 19, 17, 19, 37, 23, 5, 7, 29, 5, 7] (by decide +kernel)

private theorem cover2504 : Covers 2504 2536 :=
  from_list 2504 [71, 11, 13, 5, 7, 19, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17,
    17, 19, 23, 23, 37, 11, 13, 43, 17, 19, 37, 11, 13, 43, 17, 11] (by decide +kernel)

private theorem cover2536 : Covers 2536 2568 :=
  from_list 2536 [13, 23, 17, 19, 29, 23, 73, 47, 11, 13, 5, 7, 19, 11, 13, 43,
    17, 19, 109, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 47] (by decide +kernel)

private theorem cover2568 : Covers 2568 2600 :=
  from_list 2568 [17, 19, 53, 23, 31, 47, 29, 31, 53, 41, 37, 5, 7, 43, 11, 13,
    61, 17, 19, 61, 23, 11, 13, 11, 13, 19, 17, 11, 13, 23, 17, 19] (by decide +kernel)

private theorem cover2600 : Covers 2600 2632 :=
  from_list 2600 [11, 13, 37, 17, 11, 13, 23, 17, 19, 29, 11, 13, 53, 17, 19, 59,
    23, 37, 47, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 79, 23, 29] (by decide +kernel)

private theorem cover2632 : Covers 2632 2664 :=
  from_list 2632 [31, 29, 31, 37, 11, 13, 43, 17, 19, 73, 5, 7, 79, 11, 11, 13,
    17, 17, 19, 23, 23, 73, 5, 7, 79, 5, 7, 37, 11, 13, 43, 17] (by decide +kernel)

private theorem cover2664 : Covers 2664 2696 :=
  from_list 2664 [19, 97, 23, 11, 13, 29, 17, 19, 11, 13, 67, 17, 19, 73, 23, 11,
    13, 11, 13, 19, 17, 19, 139, 23, 29, 199, 29, 59, 37, 53, 37, 43] (by decide +kernel)

private theorem cover2696 : Covers 2696 2728 :=
  from_list 2696 [5, 7, 73, 5, 7, 79, 5, 7, 199, 11, 13, 67, 17, 5, 7, 23,
    5, 7, 11, 11, 13, 17, 17, 19, 23, 5, 7, 29, 5, 7, 11, 5] (by decide +kernel)

private theorem cover2728 : Covers 2728 2760 :=
  from_list 2728 [7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 59, 29, 31, 5, 7, 37,
    5, 7, 13, 11, 13, 19, 17, 19, 61, 23, 29, 61, 5, 7, 13, 11] (by decide +kernel)

private theorem cover2760 : Covers 2760 2792 :=
  from_list 2760 [13, 19, 17, 19, 79, 11, 5, 7, 17, 11, 13, 11, 13, 19, 17, 19,
    73, 23, 29, 31, 29, 43, 37, 47, 5, 7, 53, 5, 7, 47, 11, 13] (by decide +kernel)

private theorem cover2792 : Covers 2792 2824 :=
  from_list 2792 [11, 13, 19, 17, 11, 13, 23, 17, 19, 11, 13, 37, 17, 19, 43, 23,
    43, 37, 29, 53, 43, 53, 37, 61, 59, 11, 13, 47, 17, 19, 53, 23] (by decide +kernel)

private theorem cover2824 : Covers 2824 2856 :=
  from_list 2824 [67, 11, 5, 7, 17, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19,
    11, 13, 31, 17, 19, 31, 23, 5, 7, 29, 11, 13, 11, 13, 19, 17] (by decide +kernel)

private theorem cover2856 : Covers 2856 2888 :=
  from_list 2856 [11, 13, 23, 17, 19, 5, 7, 37, 11, 13, 43, 17, 19, 37, 23, 53,
    43, 29, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31] (by decide +kernel)

private theorem cover2888 : Covers 2888 2920 :=
  from_list 2888 [59, 29, 31, 89, 41, 37, 47, 11, 13, 11, 13, 19, 17, 11, 13, 23,
    17, 19, 5, 7, 37, 5, 7, 43, 11, 13, 37, 17, 5, 7, 23, 11] (by decide +kernel)

private theorem cover2920 : Covers 2920 2952 :=
  from_list 2920 [13, 29, 17, 19, 41, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13,
    5, 7, 19, 11, 11, 13, 17, 17, 19, 11, 11, 13, 17, 17, 19, 23] (by decide +kernel)

private theorem cover2952 : Covers 2952 2984 :=
  from_list 2952 [23, 37, 5, 7, 43, 11, 13, 37, 17, 19, 43, 23, 47, 73, 29, 11,
    13, 11, 13, 19, 17, 19, 67, 11, 13, 73, 17, 19, 37, 23, 11, 13] (by decide +kernel)

private theorem cover2984 : Covers 2984 3001 :=
  from_list 2984 [29, 17, 19, 47, 23, 109, 53, 29, 103, 47, 107, 37, 5, 7, 43, 11,
    13] (by decide +kernel)

private theorem all_covered : Covers 8 3001 :=
  (join (join (join (join (join (join cover8 cover40) (join cover72 (join cover104 cover136))) (join (join cover168 (join cover200 cover232)) (join cover264 (join cover296 cover328)))) (join (join (join cover360 (join cover392 cover424)) (join cover456 (join cover488 cover520))) (join (join cover552 (join cover584 cover616)) (join cover648 (join cover680 cover712))))) (join (join (join (join cover744 (join cover776 cover808)) (join cover840 (join cover872 cover904))) (join (join cover936 (join cover968 cover1000)) (join cover1032 (join cover1064 cover1096)))) (join (join (join cover1128 (join cover1160 cover1192)) (join cover1224 (join cover1256 cover1288))) (join (join cover1320 (join cover1352 cover1384)) (join cover1416 (join cover1448 cover1480)))))) (join (join (join (join (join cover1512 cover1544) (join cover1576 (join cover1608 cover1640))) (join (join cover1672 (join cover1704 cover1736)) (join cover1768 (join cover1800 cover1832)))) (join (join (join cover1864 (join cover1896 cover1928)) (join cover1960 (join cover1992 cover2024))) (join (join cover2056 (join cover2088 cover2120)) (join cover2152 (join cover2184 cover2216))))) (join (join (join (join cover2248 (join cover2280 cover2312)) (join cover2344 (join cover2376 cover2408))) (join (join cover2440 (join cover2472 cover2504)) (join cover2536 (join cover2568 cover2600)))) (join (join (join cover2632 (join cover2664 cover2696)) (join cover2728 (join cover2760 cover2792))) (join (join cover2824 (join cover2856 cover2888)) (join cover2920 (join cover2952 cover2984)))))))

theorem OMA.solution : OMA.R_oeis_a319178_R1.H1 := by
  intro n hn hmax
  obtain ⟨p, hp⟩ := all_covered n hn (by omega)
  have hv : (((5 ≤ p ∧ p ≤ n) ∧ primeTest p = true) ∧ primeTest (2*n-p) = true) ∧
      (primeTest (p-6) = true ∨ primeTest (2*n-p-6) = true) := by
    simpa [valid] using hp
  obtain ⟨⟨⟨⟨hp5, hpn⟩, hpPrime⟩, hqPrime⟩, hshift⟩ := hv
  classical
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpn⟩, ?_⟩⟩
  exact ⟨primeTest_sound hpPrime, by omega, primeTest_sound hqPrime, by omega,
    hshift.imp primeTest_sound primeTest_sound⟩
