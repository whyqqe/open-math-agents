import OMAStatements.S_arxiv_2611_24563
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient newtonCoefficient)

namespace OMA.R_arxiv_2611_24563_R2

/-- Identification of the unshifted Newton row with the adjacent sum of the
three-row recurrence for the inverse-source Schur coefficients. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ → ℕ → ℕ → ℕ,
    (∀ a j r, f 0 a j r = if a + j + r = 0 then 1 else 0) →
    (∀ n a j r, f (n + 1) a j r =
      if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
        (n + a + r) *
          (a * (if a = 0 then 0 else f n (a - 1) j r) + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1))) +
        (if j = 0 then 0 else f n (a + 1) (j - 1) r) +
        (if j = 0 ∨ r = 0 then 0 else f n (a + 1) (j - 1) (r - 1))) →
    ∀ n j N, 1 ≤ j → 2 * j ≤ n + 1 →
      newtonCoefficient (n + 1) j N =
        ((if n ≤ N then f (n + 1) 0 j (N - n) else 0) : ℤ) +
        ((if n + 1 ≤ N then f (n + 1) 0 j (N - (n + 1)) else 0) : ℤ)

/-- The first mixed minor for the two Pascal-smoothed inputs. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ → ℕ → ℕ → ℕ,
    (∀ a j r, f 0 a j r = if a + j + r = 0 then 1 else 0) →
    (∀ n a j r, f (n + 1) a j r =
      if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
        (n + a + r) *
          (a * (if a = 0 then 0 else f n (a - 1) j r) + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1))) +
        (if j = 0 then 0 else f n (a + 1) (j - 1) r) +
        (if j = 0 ∨ r = 0 then 0 else f n (a + 1) (j - 1) (r - 1))) →
    ∀ n j, 1 ≤ j → 2 * j ≤ n + 1 →
    let P := fun r : ℕ => f n 0 j r + (if r = 0 then 0 else f n 0 j (r - 1)) +
      f n 0 (j - 1) r + (if r = 0 then 0 else f n 0 (j - 1) (r - 1))
    let G := fun r : ℕ => f n 1 (j - 1) r + (if r = 0 then 0 else f n 1 (j - 1) (r - 1))
    ∀ r, r ≤ n → P r * G (r + 1) ≤ P (r + 1) * G r

/-- The second mixed minor for the two Pascal-smoothed inputs. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ → ℕ → ℕ → ℕ,
    (∀ a j r, f 0 a j r = if a + j + r = 0 then 1 else 0) →
    (∀ n a j r, f (n + 1) a j r =
      if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
        (n + a + r) *
          (a * (if a = 0 then 0 else f n (a - 1) j r) + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1))) +
        (if j = 0 then 0 else f n (a + 1) (j - 1) r) +
        (if j = 0 ∨ r = 0 then 0 else f n (a + 1) (j - 1) (r - 1))) →
    ∀ n j, 1 ≤ j → 2 * j ≤ n + 1 →
    let P := fun r : ℕ => f n 0 j r + (if r = 0 then 0 else f n 0 j (r - 1)) +
      f n 0 (j - 1) r + (if r = 0 then 0 else f n 0 (j - 1) (r - 1))
    let G := fun r : ℕ => f n 1 (j - 1) r + (if r = 0 then 0 else f n 1 (j - 1) (r - 1))
    ∀ r, r < n → G r * P (r + 2) ≤ P (r + 1) * G (r + 1)

/-! The following index-zero lemmas come from the merged first OMA reduction. -/

lemma poly_prod_coeff_zero {α : Type*} (s : Finset α) (a b : α → ℤ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff 0 =
      ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, Polynomial.mul_coeff_zero, ih]
    simp

lemma schurCoefficient_zero (k d : ℕ) :
    schurCoefficient k 0 d =
      ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        ∏ i ∈ I, (i.val : ℤ) := by
  unfold schurCoefficient chernAtOne
  simp only [↓reduceIte, sub_zero, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun I _ => ?_
  exact poly_prod_coeff_zero I (fun i => (i.val : ℤ)) (fun i => ((d - i.val : ℕ) : ℤ))

lemma univ_fin_map_val (n : ℕ) :
    (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n := by
  ext m
  simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    Finset.mem_range]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hm => ⟨⟨m, hm⟩, rfl⟩⟩

lemma schurCoefficient_zero_eq_range (k d : ℕ) :
    schurCoefficient k 0 d =
      ∑ S ∈ (Finset.range (d + 1)).powersetCard k, ∏ x ∈ S, (x : ℤ) := by
  rw [schurCoefficient_zero, ← univ_fin_map_val (d + 1), Finset.powersetCard_map]
  simp [Finset.prod_map]

lemma schurCoefficient_zero_zero (d : ℕ) :
    schurCoefficient 0 0 d = 1 := by
  simp [schurCoefficient_zero_eq_range]

lemma schurCoefficient_succ_zero_zero (k : ℕ) :
    schurCoefficient (k + 1) 0 0 = 0 := by
  rw [schurCoefficient_zero_eq_range]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mem_powersetCard] at hS
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have hx0 : x = 0 := by
    have := hS.1 hx
    simp at this
    exact this
  exact Finset.prod_eq_zero hx (by simp [hx0])

lemma sum_powersetCard_insert {T : Finset ℕ} {a : ℕ} (ha : a ∉ T) (k : ℕ) (f : ℕ → ℤ) :
    (∑ S ∈ (insert a T).powersetCard (k + 1), ∏ x ∈ S, f x) =
      (∑ S ∈ T.powersetCard (k + 1), ∏ x ∈ S, f x) +
        f a * ∑ U ∈ T.powersetCard k, ∏ x ∈ U, f x := by
  rw [← Finset.sum_filter_add_sum_filter_not ((insert a T).powersetCard (k + 1)) (fun S => a ∉ S)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, haS⟩
      refine ⟨fun x hx => ?_, hcard⟩
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxT
      · exact False.elim (haS hx)
      · exact hxT
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨Finset.Subset.trans hsub (Finset.subset_insert _ _), hcard⟩,
        fun haS => ha (hsub haS)⟩
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun U _ => insert a U) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have haU : a ∉ U := fun h => ha (hU.1 h)
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset_insert a hU.1, by rw [Finset.card_insert_of_notMem haU, hU.2]⟩,
        by simp⟩
    · intro U1 hU1 U2 hU2 heq
      rw [Finset.mem_powersetCard] at hU1 hU2
      have h1 : a ∉ U1 := fun h => ha (hU1.1 h)
      have h2 : a ∉ U2 := fun h => ha (hU2.1 h)
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard, not_not] at hS
      refine ⟨S.erase a, ?_, Finset.insert_erase hS.2⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.mp (hS.1.1 (Finset.mem_of_mem_erase hx)) with rfl | hxT
        · exact False.elim ((Finset.ne_of_mem_erase hx) rfl)
        · exact hxT
      · have hcard := Finset.card_erase_of_mem hS.2
        omega
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have haU : a ∉ U := fun h => ha (hU.1 h)
      rw [Finset.prod_insert haU]

lemma schurCoefficient_succ_zero_succ (k d : ℕ) :
    schurCoefficient (k + 1) 0 (d + 1) =
      schurCoefficient (k + 1) 0 d + ((d + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
  rw [schurCoefficient_zero_eq_range (k + 1) (d + 1),
    schurCoefficient_zero_eq_range (k + 1) d,
    schurCoefficient_zero_eq_range k d,
    Finset.range_add_one]
  exact sum_powersetCard_insert (by simp) k (fun x => (x : ℤ))

lemma alt_choose_diff (f : ℕ → ℤ) (N : ℕ) :
    (∑ d ∈ Finset.range (N + 2), (-1 : ℤ) ^ (N + 1 - d) * ((N + 1).choose d : ℤ) * f d) =
      ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (f (d + 1) - f d) := by
  have hsub :
      (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * (f (d + 1) - f d)) =
        (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N - d) * (N.choose d : ℤ) * f (d + 1)) +
          ∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N + 1 - d) * (N.choose d : ℤ) * f d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hle : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hpow : (-1 : ℤ) ^ (N + 1 - d) = -((-1 : ℤ) ^ (N - d)) := by
      have : N + 1 - d = (N - d) + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hpow]
    ring
  rw [hsub, Finset.sum_range_succ' _ (N + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [Finset.sum_range_succ _ N]
  have h1 : (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (k + 1)) * ((N + 1).choose (k + 1) : ℤ) * f (k + 1)) =
      (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N - k) * (N.choose k : ℤ) * f (k + 1)) +
        ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (k + 1)) * (N.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [h1]
  have h2 : (∑ d ∈ Finset.range (N + 1), (-1 : ℤ) ^ (N + 1 - d) * (N.choose d : ℤ) * f d) =
      (-1 : ℤ) ^ (N + 1) * f 0 +
        ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (N + 1 - (k + 1)) * (N.choose (k + 1) : ℤ) * f (k + 1) := by
    rw [Finset.sum_range_succ' _ N]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [h2, Finset.sum_range_succ _ N]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
  have hp : (-1 : ℤ) ^ (N + 1) = -((-1 : ℤ) ^ N) := by rw [pow_succ]; ring
  rw [hp]
  ring

lemma choose_mul_sub (n d : ℕ) :
    (n + 1).choose d * (n + 1 - d) = (n + 1) * n.choose d := by
  induction n generalizing d with
  | zero =>
    rcases d with _ | _ | d <;> simp
  | succ n ih =>
    rcases d with _ | d
    · simp
    · rcases lt_or_ge n d with hlt | hge
      · have h1 : (n + 2 - (d + 1)) = 0 := by omega
        have h2 : (n + 1).choose (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
      · rw [Nat.choose_succ_succ]
        have hsub : n + 2 - (d + 1) = (n + 1 - (d + 1)) + 1 := by omega
        have hsub2 : n + 2 - (d + 1) = n + 1 - d := by omega
        calc ((n + 1).choose d + (n + 1).choose (d + 1)) * (n + 2 - (d + 1))
            = (n + 1).choose d * (n + 1 - d) +
                ((n + 1).choose (d + 1) * (n + 1 - (d + 1)) + (n + 1).choose (d + 1)) := by
              rw [add_mul, hsub2]
              congr 1
              rw [← hsub2, hsub, mul_add, mul_one]
          _ = (n + 1) * n.choose d + ((n + 1) * n.choose (d + 1) + (n + 1).choose (d + 1)) := by
              rw [ih d, ih (d + 1)]
          _ = (n + 1) * (n.choose d + n.choose (d + 1)) + (n + 1).choose (d + 1) := by ring
          _ = (n + 2) * (n + 1).choose (d + 1) := by
              rw [← Nat.choose_succ_succ]
              ring

lemma newton_zero_zero_zero : newtonCoefficient 0 0 0 = 1 := by
  simp [newtonCoefficient, schurCoefficient_zero_zero]

lemma newton_zero_zero_succ (N : ℕ) : newtonCoefficient 0 0 (N + 1) = 0 := by
  unfold newtonCoefficient
  have := alt_choose_diff (fun _ => (1 : ℤ)) N
  simp only [sub_self, mul_zero, Finset.sum_const_zero] at this
  simpa [schurCoefficient_zero_zero] using this

lemma newton_succ_zero_zero (k : ℕ) : newtonCoefficient (k + 1) 0 0 = 0 := by
  simp [newtonCoefficient, schurCoefficient_succ_zero_zero]

lemma newton_succ_zero_one (k : ℕ) :
    newtonCoefficient (k + 1) 0 1 = newtonCoefficient k 0 0 := by
  unfold newtonCoefficient
  rw [alt_choose_diff (schurCoefficient (k + 1) 0) 0]
  simp [schurCoefficient_succ_zero_succ]

lemma newton_succ_zero_succ_succ (k M : ℕ) :
    newtonCoefficient (k + 1) 0 (M + 2) =
      ((M + 2 : ℕ) : ℤ) * newtonCoefficient k 0 (M + 1) +
        ((M + 1 : ℕ) : ℤ) * newtonCoefficient k 0 M := by
  unfold newtonCoefficient
  rw [alt_choose_diff (schurCoefficient (k + 1) 0) (M + 1)]
  have hstep : ∀ d ∈ Finset.range (M + 2),
      (-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) *
          (schurCoefficient (k + 1) 0 (d + 1) - schurCoefficient (k + 1) 0 d) =
        ((M + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * schurCoefficient k 0 d) +
          ((M + 1 : ℕ) : ℤ) * (if d ≤ M then (-1 : ℤ) ^ (M - d) * (M.choose d : ℤ) * schurCoefficient k 0 d else 0) := by
    intro d hd
    have hd_le : d ≤ M + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hdiff : schurCoefficient (k + 1) 0 (d + 1) - schurCoefficient (k + 1) 0 d =
        ((d + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
      rw [schurCoefficient_succ_zero_succ]; ring
    rw [hdiff]
    have hchooseZ : ((M + 1).choose d : ℤ) * ((M + 1 - d : ℕ) : ℤ) =
        ((M + 1 : ℕ) : ℤ) * (M.choose d : ℤ) := by
      exact_mod_cast choose_mul_sub M d
    have hcast_sub : ((M + 1 - d : ℕ) : ℤ) = ((M + 1 : ℕ) : ℤ) - (d : ℤ) := by
      exact Int.ofNat_sub hd_le
    have hrel : ((M + 1).choose d : ℤ) * ((d + 1 : ℕ) : ℤ) =
        ((M + 2 : ℕ) : ℤ) * ((M + 1).choose d : ℤ) - ((M + 1 : ℕ) : ℤ) * (M.choose d : ℤ) := by
      have hsum : ((M + 1 - d : ℕ) : ℤ) + (d : ℤ) = ((M + 1 : ℕ) : ℤ) := by
        exact_mod_cast Nat.sub_add_cancel hd_le
      push_cast at hchooseZ hsum ⊢
      nlinarith
    by_cases hdM : d ≤ M
    · simp only [hdM, ↓reduceIte]
      have hpow : (-1 : ℤ) ^ (M + 1 - d) = -((-1 : ℤ) ^ (M - d)) := by
        have : M + 1 - d = (M - d) + 1 := by omega
        rw [this, pow_succ]; ring
      calc (-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * (((d + 1 : ℕ) : ℤ) * schurCoefficient k 0 d)
          = (-1 : ℤ) ^ (M + 1 - d) * (((M + 1).choose d : ℤ) * ((d + 1 : ℕ) : ℤ)) * schurCoefficient k 0 d := by ring
        _ = (-1 : ℤ) ^ (M + 1 - d) * (((M + 2 : ℕ) : ℤ) * ((M + 1).choose d : ℤ) -
              ((M + 1 : ℕ) : ℤ) * (M.choose d : ℤ)) * schurCoefficient k 0 d := by rw [hrel]
        _ = ((M + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * schurCoefficient k 0 d) +
              ((M + 1 : ℕ) : ℤ) * ((-((-1 : ℤ) ^ (M + 1 - d))) * (M.choose d : ℤ) * schurCoefficient k 0 d) := by ring
        _ = ((M + 2 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M + 1 - d) * ((M + 1).choose d : ℤ) * schurCoefficient k 0 d) +
              ((M + 1 : ℕ) : ℤ) * ((-1 : ℤ) ^ (M - d) * (M.choose d : ℤ) * schurCoefficient k 0 d) := by
              rw [hpow]; ring
    · have hd_eq : d = M + 1 := by omega
      subst hd_eq
      simp only [show ¬(M + 1 ≤ M) by omega, ↓reduceIte, mul_zero, add_zero,
        Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_range_succ _ (M + 1)]
  simp only [show ¬(M + 1 ≤ M) by omega, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdM : d ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  simp [hdM]

lemma lc_four_point {c : ℕ → ℤ}
    (hnonneg : ∀ n, 0 ≤ c n)
    (hlc : ∀ n, c n * c (n + 2) ≤ (c (n + 1)) ^ 2)
    (hnoiz : ∀ a b d, a < b → b < d → c a ≠ 0 → c d ≠ 0 → c b ≠ 0)
    (n : ℕ) :
    c n * c (n + 3) ≤ c (n + 1) * c (n + 2) := by
  by_cases h1 : c (n + 1) = 0
  · by_cases h0 : c n = 0
    · simp [h1, h0]
    · have h3 : c (n + 3) = 0 := by
        by_contra h3
        exact hnoiz n (n + 1) (n + 3) (by omega) (by omega) h0 h3 h1
      simp [h1, h3]
  · by_cases h2 : c (n + 2) = 0
    · by_cases h0 : c n = 0
      · simp [h2, h0]
      · have h3 : c (n + 3) = 0 := by
          by_contra h3
          exact hnoiz n (n + 2) (n + 3) (by omega) (by omega) h0 h3 h2
        simp [h2, h3]
    · have hp1 : 0 < c (n + 1) := lt_of_le_of_ne (hnonneg (n + 1)) (Ne.symm h1)
      have hp2 : 0 < c (n + 2) := lt_of_le_of_ne (hnonneg (n + 2)) (Ne.symm h2)
      have hpos : 0 < c (n + 1) * c (n + 2) := mul_pos hp1 hp2
      have hprod : (c (n + 1) * c (n + 2)) * (c n * c (n + 3)) ≤
          (c (n + 1) * c (n + 2)) * (c (n + 1) * c (n + 2)) := by
        calc (c (n + 1) * c (n + 2)) * (c n * c (n + 3))
            = (c n * c (n + 2)) * (c (n + 1) * c (n + 3)) := by ring
          _ ≤ (c (n + 1)) ^ 2 * (c (n + 2)) ^ 2 :=
              mul_le_mul (hlc n) (hlc (n + 1))
                (mul_nonneg (hnonneg (n + 1)) (hnonneg (n + 3))) (sq_nonneg _)
          _ = (c (n + 1) * c (n + 2)) * (c (n + 1) * c (n + 2)) := by ring
      exact le_of_mul_le_mul_left hprod hpos

lemma newton_j_zero_props (k : ℕ) :
    let B := newtonCoefficient k 0
    (∀ N : ℕ, 0 ≤ B N) ∧
    (∀ N : ℕ, 0 < B N ↔ (if k = 0 then N = 0 else k ≤ N ∧ N ≤ 2 * k)) ∧
    (∀ N : ℕ, B N * B (N + 2) ≤ (B (N + 1)) ^ 2) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro N
      rcases N with _ | N
      · simp [newton_zero_zero_zero]
      · simp [newton_zero_zero_succ]
    · intro N
      rcases N with _ | N
      · simp [newton_zero_zero_zero]
      · simp [newton_zero_zero_succ]
    · intro N
      rcases N with _ | N
      · simp [newton_zero_zero_zero, newton_zero_zero_succ]
      · simp [newton_zero_zero_succ]
  | succ k ih =>
    rcases ih with ⟨hnonneg, hsupp, hlc⟩
    have hnoiz : ∀ a b d, a < b → b < d →
        newtonCoefficient k 0 a ≠ 0 → newtonCoefficient k 0 d ≠ 0 →
          newtonCoefficient k 0 b ≠ 0 := by
      intro a b d hab hbd ha hd hb
      have hpa : 0 < newtonCoefficient k 0 a := lt_of_le_of_ne (hnonneg a) (Ne.symm ha)
      have hpd : 0 < newtonCoefficient k 0 d := lt_of_le_of_ne (hnonneg d) (Ne.symm hd)
      have hpb : ¬ (0 < newtonCoefficient k 0 b) := by simp [hb]
      rw [hsupp] at hpa hpd hpb
      by_cases hk : k = 0
      · simp [hk] at hpa hpd; omega
      · simp [hk] at hpa hpd hpb; omega
    have hnonneg' : ∀ N : ℕ, 0 ≤ newtonCoefficient (k + 1) 0 N := by
      intro N
      rcases N with _ | _ | M
      · simp [newton_succ_zero_zero]
      · rw [newton_succ_zero_one]; exact hnonneg 0
      · rw [newton_succ_zero_succ_succ]
        exact add_nonneg (mul_nonneg (by positivity) (hnonneg (M + 1)))
          (mul_nonneg (by positivity) (hnonneg M))
    have hsupp' : ∀ N : ℕ, 0 < newtonCoefficient (k + 1) 0 N ↔
        (if k + 1 = 0 then N = 0 else k + 1 ≤ N ∧ N ≤ 2 * (k + 1)) := by
      intro N
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rcases N with _ | _ | M
      · simp [newton_succ_zero_zero]
      · rw [newton_succ_zero_one, hsupp 0]
        by_cases hk : k = 0
        · subst hk; simp
        · simp [hk]
      · rw [newton_succ_zero_succ_succ]
        have hc1 : (0 : ℤ) < ((M + 2 : ℕ) : ℤ) := by positivity
        have hc2 : (0 : ℤ) < ((M + 1 : ℕ) : ℤ) := by positivity
        have hpos_iff : 0 < ((M + 2 : ℕ) : ℤ) * newtonCoefficient k 0 (M + 1) +
            ((M + 1 : ℕ) : ℤ) * newtonCoefficient k 0 M ↔
            0 < newtonCoefficient k 0 (M + 1) ∨ 0 < newtonCoefficient k 0 M := by
          constructor
          · intro h
            by_contra hnot
            rcases not_or.mp hnot with ⟨hn1, hn2⟩
            have hz1 : newtonCoefficient k 0 (M + 1) = 0 := le_antisymm (le_of_not_gt hn1) (hnonneg _)
            have hz2 : newtonCoefficient k 0 M = 0 := le_antisymm (le_of_not_gt hn2) (hnonneg _)
            simp [hz1, hz2] at h
          · rintro (h1 | h2)
            · exact add_pos_of_pos_of_nonneg (mul_pos hc1 h1) (mul_nonneg (le_of_lt hc2) (hnonneg M))
            · exact add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hc1) (hnonneg (M + 1))) (mul_pos hc2 h2)
        rw [hpos_iff, hsupp (M + 1), hsupp M]
        by_cases hk : k = 0
        · subst hk; simp only [↓reduceIte]; omega
        · simp only [hk, ↓reduceIte]; omega
    refine ⟨hnonneg', hsupp', ?_⟩
    intro N
    rcases N with _ | _ | n
    · simp [newton_succ_zero_zero, sq_nonneg]
    · -- N = 1: B_1 * B_3 <= B_2^2
      rw [newton_succ_zero_one, newton_succ_zero_succ_succ k 0, newton_succ_zero_succ_succ k 1]
      push_cast
      have hc0 := hnonneg 0
      have hc1 := hnonneg 1
      have hc2 := hnonneg 2
      have hlc0 := hlc 0
      nlinarith [mul_nonneg hc0 hc1, sq_nonneg (newtonCoefficient k 0 0),
        sq_nonneg (newtonCoefficient k 0 1)]
    · -- N = n + 2: B_{n+2} * B_{n+4} <= B_{n+3}^2
      rw [newton_succ_zero_succ_succ k n, newton_succ_zero_succ_succ k (n + 1),
        newton_succ_zero_succ_succ k (n + 2)]
      set c0 := newtonCoefficient k 0 n
      set c1 := newtonCoefficient k 0 (n + 1)
      set c2 := newtonCoefficient k 0 (n + 2)
      set c3 := newtonCoefficient k 0 (n + 3)
      have h1 : 0 ≤ c1 ^ 2 - c0 * c2 := sub_nonneg.mpr (hlc n)
      have h2 : 0 ≤ c2 ^ 2 - c1 * c3 := sub_nonneg.mpr (hlc (n + 1))
      have h3 : 0 ≤ c1 * c2 - c0 * c3 :=
        sub_nonneg.mpr (lc_four_point hnonneg hlc hnoiz n)
      have hc1 : 0 ≤ c1 := hnonneg (n + 1)
      have hc2 : 0 ≤ c2 := hnonneg (n + 2)
      have hid : (((n + 3 : ℕ) : ℤ) * c2 + ((n + 2 : ℕ) : ℤ) * c1) ^ 2 -
          (((n + 2 : ℕ) : ℤ) * c1 + ((n + 1 : ℕ) : ℤ) * c0) *
            (((n + 4 : ℕ) : ℤ) * c3 + ((n + 3 : ℕ) : ℤ) * c2) =
          ((n + 2 : ℕ) : ℤ) * ((n + 4 : ℕ) : ℤ) * (c2 ^ 2 - c1 * c3) + c2 ^ 2 +
            ((n + 1 : ℕ) : ℤ) * ((n + 4 : ℕ) : ℤ) * (c1 * c2 - c0 * c3) + 2 * (c1 * c2) +
            ((n + 1 : ℕ) : ℤ) * ((n + 3 : ℕ) : ℤ) * (c1 ^ 2 - c0 * c2) + c1 ^ 2 := by
        push_cast; ring
      have hdiff : 0 ≤ (((n + 3 : ℕ) : ℤ) * c2 + ((n + 2 : ℕ) : ℤ) * c1) ^ 2 -
          (((n + 2 : ℕ) : ℤ) * c1 + ((n + 1 : ℕ) : ℤ) * c0) *
            (((n + 4 : ℕ) : ℤ) * c3 + ((n + 3 : ℕ) : ℤ) * c2) := by
        rw [hid]
        positivity
      linarith

lemma main_j_zero (k : ℕ) :
    let B := newtonCoefficient k 0
    (∀ N : ℕ, 0 ≤ B N) ∧
    (∀ N : ℕ, B N * B (N + 2) ≤ (B (N + 1)) ^ 2) ∧
    (∀ a b c : ℕ, a < b → b < c → B a ≠ 0 → B c ≠ 0 → B b ≠ 0) := by
  obtain ⟨hnonneg, hsupp, hlc⟩ := newton_j_zero_props k
  refine ⟨hnonneg, hlc, ?_⟩
  intro a b c hab hbc ha hc hb
  have hpa : 0 < newtonCoefficient k 0 a := lt_of_le_of_ne (hnonneg a) (Ne.symm ha)
  have hpc : 0 < newtonCoefficient k 0 c := lt_of_le_of_ne (hnonneg c) (Ne.symm hc)
  have hpb : ¬ (0 < newtonCoefficient k 0 b) := by simp [hb]
  rw [hsupp] at hpa hpc hpb
  by_cases hk : k = 0
  · simp [hk] at hpa hpc; omega
  · simp [hk] at hpa hpc hpb; omega



/-- The local mixed-minor inequality, with the curvature term retained. -/
private theorem weightedTriple (t a b c x y z : ℕ)
    (hb : 0 < b) (hy : 0 < y)
    (hprev : a * y ≤ b * x) (hnext : b * z ≤ c * y)
    (houter : x * c ≤ b * y) :
    (t * a + x) * ((t + 2) * c + z) + b ^ 2 ≤ ((t + 1) * b + y) ^ 2 := by
  have hleft : y * (t * a + x) ≤ x * (t * b + y) := by
    nlinarith only [Nat.mul_le_mul_left t hprev]
  have hright : b * ((t + 2) * c + z) ≤ c * ((t + 2) * b + y) := by
    nlinarith only [hnext]
  have hm : b * y * ((t * a + x) * ((t + 2) * c + z)) ≤
      b * y * ((t * b + y) * ((t + 2) * b + y)) := by
    calc
      _ = (y * (t * a + x)) * (b * ((t + 2) * c + z)) := by ring
      _ ≤ (x * (t * b + y)) * (c * ((t + 2) * b + y)) :=
        Nat.mul_le_mul hleft hright
      _ = (x * c) * ((t * b + y) * ((t + 2) * b + y)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ houter
  have h := le_of_mul_le_mul_left hm (Nat.mul_pos hb hy)
  calc
    _ ≤ (t * b + y) * ((t + 2) * b + y) + b ^ 2 := Nat.add_le_add_right h _
    _ = _ := by ring

/-- Two adjacent three-term inequalities control the outer product. -/
private theorem outerProduct (a b c d : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hleft : a * c ≤ b ^ 2) (hright : b * d ≤ c ^ 2) : a * d ≤ b * c := by
  have h : b * c * (a * d) ≤ b * c * (b * c) := by
    calc
      _ = (a * c) * (b * d) := by ring
      _ ≤ b ^ 2 * c ^ 2 := Nat.mul_le_mul hleft hright
      _ = _ := by ring
  exact le_of_mul_le_mul_left h (Nat.mul_pos hb hc)

/-- Adjacent addition preserves both additive gaps when the outer product is controlled. -/
private theorem adjacentAdd (a b c d leftGap rightGap : ℕ)
    (hleft : a * c + leftGap ≤ b ^ 2) (hright : b * d + rightGap ≤ c ^ 2)
    (houter : a * d ≤ b * c) :
    (a + b) * (c + d) + (leftGap + rightGap) ≤ (b + c) ^ 2 := by
  nlinarith only [hleft, hright, houter]


/-- The recurrence defines a table by ordinary recursion on its first index. -/
private theorem existsTable :
    ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ,
      (∀ a j r, f 0 a j r = if a + j + r = 0 then 1 else 0) ∧
      (∀ n a j r, f (n + 1) a j r =
      if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
        (n + a + r) *
          (a * (if a = 0 then 0 else f n (a - 1) j r) + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1))) +
        (if j = 0 then 0 else f n (a + 1) (j - 1) r) +
        (if j = 0 ∨ r = 0 then 0 else f n (a + 1) (j - 1) (r - 1))) := by
  let f : ℕ → ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun a j r => if a + j + r = 0 then 1 else 0)
      (fun n previous a j r =>
        if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
          (n + a + r) *
            (a * (if a = 0 then 0 else previous (a - 1) j r) + previous a j r +
              (if r = 0 then 0 else previous a j (r - 1)) +
              (if j = 0 then 0 else previous a (j - 1) r) +
              (if j = 0 ∨ r = 0 then 0 else previous a (j - 1) (r - 1))) +
          (if j = 0 then 0 else previous (a + 1) (j - 1) r) +
          (if j = 0 ∨ r = 0 then 0 else previous (a + 1) (j - 1) (r - 1)))
  exact ⟨f, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- Each admissible entry is positive, except for the initial column of the
positive-degree row with both auxiliary and Schur index zero. -/
private theorem positiveEntry (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (base : (∀ a j r, f 0 a j r = if a + j + r = 0 then 1 else 0))
    (step : (∀ n a j r, f (n + 1) a j r =
      if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
        (n + a + r) *
          (a * (if a = 0 then 0 else f n (a - 1) j r) + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1))) +
        (if j = 0 then 0 else f n (a + 1) (j - 1) r) +
        (if j = 0 ∨ r = 0 then 0 else f n (a + 1) (j - 1) (r - 1)))) :
    ∀ n a j r, a + 2 * j ≤ n → a + r ≤ n →
      (n = 0 ∨ 0 < a ∨ 0 < j ∨ 0 < r) → 0 < f n a j r := by
  intro n
  induction n with
  | zero =>
    intro a j r hj hr _
    rw [base, if_pos (by omega)]
    decide
  | succ n ih =>
    intro a j r hj hr hadmissible
    rw [step, if_neg (by omega)]
    by_cases ha : a = 0
    · subst a
      by_cases hz : j = 0
      · subst j
        simp only [zero_mul, zero_add, add_zero, true_or]
        have hrpos : 0 < r := by omega
        have hweight : 0 < n + r := by omega
        by_cases hlast : r ≤ n
        · have hp := ih 0 0 r (by omega) (by omega) (by omega)
          exact Nat.mul_pos hweight (by omega)
        · have hp := ih 0 0 (r - 1) (by omega) (by omega) (by omega)
          simp only [if_neg (Nat.ne_of_gt hrpos)]
          exact Nat.mul_pos hweight (by omega)
      · simp only [if_neg hz, zero_mul, zero_add, add_zero,
          show (j = 0 ∨ r = 0) ↔ r = 0 by omega]
        by_cases hrt : r < n
        · have hp := ih 1 (j - 1) r (by omega) (by omega) (by omega)
          omega
        · by_cases hrn : r = n
          · have hrpos : r ≠ 0 := by omega
            have hp := ih 1 (j - 1) (r - 1) (by omega) (by omega) (by omega)
            simp only [if_neg hrpos]
            omega
          · have hrpos : r ≠ 0 := by omega
            have hp := ih 0 (j - 1) (r - 1) (by omega) (by omega) (by omega)
            simp only [if_neg hrpos]
            have hm := Nat.mul_pos (show 0 < n + r by omega)
              (show 0 < f n 0 j r + f n 0 j (r - 1) +
                f n 0 (j - 1) r + f n 0 (j - 1) (r - 1) by omega)
            omega
    · simp only [if_neg ha]
      by_cases hparent : n = 0 ∨ 0 < a - 1 ∨ 0 < j ∨ 0 < r
      · have hp := ih (a - 1) j r (by omega) (by omega) hparent
        have hp' := Nat.mul_pos (show 0 < a by omega) hp
        have hm := Nat.mul_pos (show 0 < n + a + r by omega)
          (show 0 < a * f n (a - 1) j r + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1)) by omega)
        omega
      · have hp := ih a j r (by omega) (by omega) (by omega)
        have hm := Nat.mul_pos (show 0 < n + a + r by omega)
          (show 0 < a * f n (a - 1) j r + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1)) by omega)
        omega

private theorem zeroOutside (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (base : (∀ a j r, f 0 a j r = if a + j + r = 0 then 1 else 0))
    (step : (∀ n a j r, f (n + 1) a j r =
      if n + 1 < a + 2 * j ∨ n + 1 < a + r then 0 else
        (n + a + r) *
          (a * (if a = 0 then 0 else f n (a - 1) j r) + f n a j r +
            (if r = 0 then 0 else f n a j (r - 1)) +
            (if j = 0 then 0 else f n a (j - 1) r) +
            (if j = 0 ∨ r = 0 then 0 else f n a (j - 1) (r - 1))) +
        (if j = 0 then 0 else f n (a + 1) (j - 1) r) +
        (if j = 0 ∨ r = 0 then 0 else f n (a + 1) (j - 1) (r - 1)))) :
    ∀ n a j r, n < a + 2 * j ∨ n < a + r → f n a j r = 0 := by
  intro n a j r h
  cases n with
  | zero => rw [base, if_neg (by omega)]
  | succ n => rw [step, if_pos h]

/-- The mixed-minor route is an alternative to the derivative-index route. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_24563.main := by
  intro h1 h2 h3 k j hjk
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact main_j_zero k
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  obtain ⟨f, hbase, hstep⟩ := existsTable
  have hnewton := h1 f hbase hstep
  let P := fun r : ℕ => f n 0 j r + (if r = 0 then 0 else f n 0 j (r - 1)) +
    f n 0 (j - 1) r + (if r = 0 then 0 else f n 0 (j - 1) (r - 1))
  let G := fun r : ℕ => f n 1 (j - 1) r + (if r = 0 then 0 else f n 1 (j - 1) (r - 1))
  let V := f (n + 1) 0 j
  let X := fun s : ℕ => if s = 0 then 0 else V (s - 1)
  have hP : ∀ r, 1 ≤ r → r ≤ n → 0 < P r := by
    intro r hr hrn
    have hp := positiveEntry f hbase hstep n 0 (j - 1) r (by omega) (by omega) (by omega)
    dsimp [P]
    omega
  have hG : ∀ r, 1 ≤ r → r ≤ n → 0 < G r := by
    intro r hr hrn
    have hg := positiveEntry f hbase hstep n 1 (j - 1) (r - 1)
      (by omega) (by omega) (by omega)
    simp only [G, if_neg (show r ≠ 0 by omega)]
    omega
  have hV : ∀ r, r ≤ n + 1 → V r = (n + r) * P r + G r := by
    intro r hr
    simp only [V, P, G, hstep n 0 j r, zero_mul, add_zero, zero_add,
      if_neg (show ¬ (n + 1 < 2 * j ∨ n + 1 < r) by omega), if_neg (show j ≠ 0 by omega),
      show (j = 0 ∨ r = 0) ↔ r = 0 by omega]
    ring
  have hXzero : ∀ s, n + 2 < s → X s = 0 := by
    intro s hs
    simp only [X, V, if_neg (show s ≠ 0 by omega)]
    exact zeroOutside f hbase hstep _ _ _ _ (Or.inr (by omega))
  have hXpos : ∀ s, 1 ≤ s → s ≤ n + 2 → 0 < X s := by
    intro s hlo hhi
    simp only [X, V, if_neg (show s ≠ 0 by omega)]
    exact positiveEntry f hbase hstep _ _ _ _ (by omega) (by omega) (by omega)
  have hlc : ∀ s, X s * X (s + 2) ≤ (X (s + 1)) ^ 2 := by
    intro s
    by_cases hz : s = 0
    · subst s
      simp [X]
    by_cases hs : s ≤ n
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      have ha : P r * G (r + 1) ≤ P (r + 1) * G r :=
        h2 f hbase hstep n j hj hjk r (by omega)
      have hb : P (r + 1) * G (r + 2) ≤ P (r + 2) * G (r + 1) :=
        h2 f hbase hstep n j hj hjk (r + 1) hs
      have hc : G r * P (r + 2) ≤ P (r + 1) * G (r + 1) :=
        h3 f hbase hstep n j hj hjk r (by omega)
      have ht := weightedTriple (n + r) (P r) (P (r + 1)) (P (r + 2))
        (G r) (G (r + 1)) (G (r + 2)) (hP _ (by omega) hs) (hG _ (by omega) hs) ha hb hc
      have ht' := le_trans (Nat.le_add_right _ _) ht
      simpa [X, hV r (by omega), hV (r + 1) (by omega), hV (r + 2) (by omega), Nat.add_assoc] using ht'
    · simp [hXzero (s + 2) (by omega)]
  have hsum : ∀ s, (X s + X (s + 1)) * (X (s + 2) + X (s + 3)) ≤
      (X (s + 1) + X (s + 2)) ^ 2 := by
    intro s
    have hout : X s * X (s + 3) ≤ X (s + 1) * X (s + 2) := by
      by_cases hs : n ≤ s
      · simp [hXzero (s + 3) (by omega)]
      · exact outerProduct _ _ _ _ (hXpos _ (by omega) (by omega))
          (hXpos _ (by omega) (by omega)) (hlc s) (hlc (s + 1))
    simpa using adjacentAdd _ _ _ _ 0 0 (by simpa using hlc s) (by simpa using hlc (s + 1)) hout
  have hB : ∀ N, newtonCoefficient (n + 1) j N =
      if n ≤ N then ((X (N - n) + X (N - n + 1) : ℕ) : ℤ) else 0 := by
    intro N
    rw [hnewton n j N hj hjk]
    by_cases hlo : n ≤ N
    · rw [if_pos hlo, if_pos hlo]
      have hleft : X (N - n + 1) = V (N - n) := by simp [X]
      rw [hleft, Nat.cast_add]
      by_cases hhi : n + 1 ≤ N
      · simp only [if_pos hhi, X, if_neg (show N - n ≠ 0 by omega)]
        rw [show N - n - 1 = N - (n + 1) by omega, add_comm]
      · simp [show ¬ n < N by omega, X, V, show N - n = 0 by omega]
    · simp [hlo, show ¬ n + 1 ≤ N by omega]
  have hsupp : ∀ N, newtonCoefficient (n + 1) j N ≠ 0 ↔ n ≤ N ∧ N ≤ 2 * (n + 1) := by
    intro N
    rw [hB]
    by_cases hlo : n ≤ N
    · rw [if_pos hlo]
      by_cases hhi : N ≤ 2 * (n + 1)
      · have hp : 0 < X (N - n) + X (N - n + 1) := by
          by_cases htop : N = 2 * (n + 1)
          · have h := hXpos (N - n) (by omega) (by omega)
            omega
          · have h := hXpos (N - n + 1) (by omega) (by omega)
            omega
        have hpZ : (0 : ℤ) < ((X (N - n) + X (N - n + 1) : ℕ) : ℤ) := by
          exact_mod_cast hp
        simp only [hlo, hhi, and_self]
        exact iff_true_intro (ne_of_gt hpZ)
      · simp [hhi, hXzero (N - n) (by omega), hXzero (N - n + 1) (by omega)]
    · simp [hlo]
  refine ⟨?_, ?_, ?_⟩
  · intro N
    rw [hB]
    split <;> positivity
  · intro N
    by_cases h : n ≤ N
    · rw [hB N, hB (N + 1), hB (N + 2), if_pos h, if_pos (by omega), if_pos (by omega)]
      simp only [show N + 1 - n = N - n + 1 by omega, show N + 2 - n = N - n + 2 by omega, Nat.add_assoc]
      exact_mod_cast hsum (N - n)
    · rw [hB N, if_neg h, zero_mul]
      positivity
  · intro a b c hab hbc ha hc
    rw [hsupp] at ha hc ⊢
    omega

end OMA.R_arxiv_2611_24563_R2
