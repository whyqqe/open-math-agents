import OMAReductions.R_arxiv_2507_01332_R1_H2_R1

/-!
# A flag comparison for the lower half of inverse Z
Hanyong Wang

For j = i+1, the interval of small independent flats extends up to rank k-1.
The normalized contribution of a saturated flag of sizes n_k,...,n_r
at index j is proportional to (k-j) binom(k,j) / ∏ (n_h-j).
H1 asks for a finite decomposition with the resulting two local bounds.
H2 keeps the indices outside the numerical reach of this comparison.
The proof uses a secant estimate before summation, followed by a square.
See also Gao, Ruan and Xie, https://arxiv.org/abs/2507.01332.
-/

namespace OMA.R_arxiv_2507_01332_R1_H2_R1_H2_R1
open OMA.S_arxiv_2507_01332
open Finset Polynomial

/-- Flag contributions, in the range with no low-rank dependent flat. -/
def H1 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 5 ≤ rankNat M →
    ∀ i : ℕ, 2*(i+1) ≤ rankNat M →
    ∀ k : ℕ, 2*(i+2) ≤ k → k ≤ rankNat M →
      (∀ F ∈ flats M, (M.eRk (F : Set (Fin n))).toNat < k →
          F.card = (M.eRk (F : Set (Fin n))).toNat) →
    let Y := inverseZ Q M
    let D := ((i+1 : ℕ) : ℚ) * (↑(rankNat M - (i+1)) : ℚ) /
      (((i+2 : ℕ) : ℚ) * (↑(rankNat M - i) : ℚ))
    let L := (↑(k - (i+2)) : ℚ)
    let U := (↑(rankNat M - (i+2)) : ℚ)
    ∃ (N : ℕ) (a b c : Fin N → ℚ) (z : ℚ), 0 < z ∧
      (∑ t, a t) = (Y.coeff i : ℚ) ∧
      (∑ t, b t) = (Y.coeff (i+1) : ℚ) ∧
      (∑ t, c t) = (Y.coeff (i+2) : ℚ) ∧
      ∀ t, 0 < c t ∧ a t * c t ≤ D * b t ^ 2 ∧
        L * z * b t ≤ c t ∧ c t ≤ U * z * b t

/-- Indices outside all the admissible numerical intervals. -/
def H2 : Prop :=
  ∀ (n : ℕ) (Q : FiniteMatroid n → Polynomial ℤ), IsInverseKLFamily Q →
    ∀ M : FiniteMatroid n, M.Loopless → 5 ≤ rankNat M →
    ∀ i : ℕ, 2*(i+1) ≤ rankNat M →
    (¬ ∃ k : ℕ, 2*(i+2) ≤ k ∧ k ≤ rankNat M ∧
      (∀ F ∈ flats M, (M.eRk (F : Set (Fin n))).toNat < k →
          F.card = (M.eRk (F : Set (Fin n))).toNat) ∧
    let D := ((i+1 : ℕ) : ℚ) * (↑(rankNat M - (i+1)) : ℚ) /
      (((i+2 : ℕ) : ℚ) * (↑(rankNat M - i) : ℚ))
    let L := (↑(k - (i+2)) : ℚ)
    let U := (↑(rankNat M - (i+2)) : ℚ)
    D * (L + U)^2 ≤ 4 * L * U) →
    (inverseZ Q M).coeff i * (inverseZ Q M).coeff (i+2) ≤ ((inverseZ Q M).coeff (i+1))^2

theorem secant {a b c D l u : ℚ} (hd : 0 < D) (hl : 0 < l) (hu : 0 < u)
    (hc : 0 < c) (hac : a*c ≤ D*b^2) (hlo : l*b ≤ c) (hhi : c ≤ u*b) :
    l*u*a + D*c ≤ D*(l+u)*b := by
  apply le_of_mul_le_mul_right _ hc
  have h₁ := mul_le_mul_of_nonneg_left hac (mul_pos hl hu).le
  have h₂ := mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
  linarith only [h₁, h₂]

theorem flag_sum {N : ℕ} (a b c : Fin N → ℚ) {D l u : ℚ}
    (hd : 0 < D) (hl : 0 < l) (hu : 0 < u) (hnum : D*(l+u)^2 ≤ 4*l*u)
    (loc : ∀ t, 0 < c t ∧ a t * c t ≤ D * b t ^ 2 ∧
      l * b t ≤ c t ∧ c t ≤ u * b t) :
    (∑ t, a t) * (∑ t, c t) ≤ (∑ t, b t)^2 := by
  have sc : 0 ≤ ∑ t, c t := sum_nonneg (fun t _ => (loc t).1.le)
  have s : l*u*(∑ t, a t) + D*(∑ t, c t) ≤ D*(l+u)*(∑ t, b t) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum fun t _ => secant hd hl hu (loc t).1 (loc t).2.1
      (loc t).2.2.1 (loc t).2.2.2
  have h₁ := mul_le_mul_of_nonneg_right s sc
  have h₂ := mul_le_mul_of_nonneg_right hnum (sq_nonneg (∑ t, b t))
  have h₃ := mul_nonneg hd.le (sq_nonneg ((l+u)*(∑ t, b t) - 2*(∑ t, c t)))
  apply le_of_mul_le_mul_left _ (mul_pos hl hu)
  linarith only [h₁, h₂, h₃]

theorem main : H1 → H2 → OMA.R_arxiv_2507_01332_R1_H2_R1.H2 := by
  intro hf hr n Q hQ M hm rk i hi
  by_contra bad
  apply bad
  apply hr n Q hQ M hm rk i hi
  rintro ⟨k, hk, kr, flats_ok, num⟩
  obtain ⟨N, a, b, c, z, hz, ha, hb, hc, loc⟩ := hf n Q hQ M hm rk i hi k hk kr flats_ok
  let D := ((i+1 : ℕ) : ℚ) * (↑(rankNat M - (i+1)) : ℚ) /
    (((i+2 : ℕ) : ℚ) * (↑(rankNat M - i) : ℚ))
  let L := (↑(k - (i+2)) : ℚ)
  let U := (↑(rankNat M - (i+2)) : ℚ)
  change D * (L+U)^2 ≤ 4*L*U at num
  have hd : 0 < D := by
    have p : 0 < rankNat M - (i+1) := by omega
    have q : 0 < rankNat M - i := by omega
    unfold D
    positivity
  have hl : 0 < L := by unfold L; exact_mod_cast (show 0 < k - (i+2) by omega)
  have hu : 0 < U := by unfold U; exact_mod_cast (show 0 < rankNat M - (i+2) by omega)
  have hn : D * (L*z + U*z)^2 ≤ 4*(L*z)*(U*z) := by
    linarith only [mul_le_mul_of_nonneg_right num (sq_nonneg z)]
  have h := flag_sum a b c hd (mul_pos hl hz) (mul_pos hu hz) hn loc
  rw [ha, hb, hc] at h
  apply bad
  exact_mod_cast h

end OMA.R_arxiv_2507_01332_R1_H2_R1_H2_R1
