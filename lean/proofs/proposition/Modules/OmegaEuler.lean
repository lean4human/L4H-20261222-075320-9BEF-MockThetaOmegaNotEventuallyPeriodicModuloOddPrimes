import OmegaCenters
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

namespace OmegaOdd

open PowerSeries Finset

private theorem left_exp (i : ℕ) : 2 * pentagonal (-(i : ℤ)) = 3*i^2 + i := by
  have h : (2 : ℤ) * pentagonal (-(i : ℤ)) = 3*(i : ℤ)^2 + i := by
    rw [two_mul_natCast_pentagonal_neg]
    ring
  exact_mod_cast h

private theorem right_exp (i : ℕ) : 2 * pentagonal (i : ℤ) = 3*i^2 - i := by
  have h : (2 : ℤ) * pentagonal (i : ℤ) + i = 3*(i : ℤ)^2 := by
    rw [two_mul_natCast_pentagonal]
    ring
  have eq : 2 * pentagonal (i : ℤ) + i = 3*i^2 := by exact_mod_cast h
  omega

/-- The doubled pentagonal exponents through the center are indexed by [-k,k]. -/
private theorem cutoff (j : ℤ) (k : ℕ) :
    2 * pentagonal j ≤ center k ↔ j ∈ Icc (-(k : ℤ)) (k : ℤ) := by
  have cast : 2 * pentagonal j ≤ center k ↔
      (2 : ℤ) * pentagonal j ≤ 3*(k : ℤ)^2 + 3*k + 1 := by
    unfold center
    norm_cast
  rw [cast, two_mul_natCast_pentagonal, mem_Icc]
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg _
  constructor
  · intro h
    constructor
    · by_contra! lt
      have h₁ : 0 ≤ -(k : ℤ) - 1 - j := by omega
      have h₂ : 0 ≤ -3*j + 3*((k : ℤ)+1) + 1 := by omega
      nlinarith only [mul_nonneg h₁ h₂, hk, h]
    · by_contra! lt
      have h₁ : 0 ≤ j - ((k : ℤ)+1) := by omega
      have h₂ : 0 ≤ 3*(j + ((k : ℤ)+1)) - 1 := by omega
      nlinarith only [mul_nonneg h₁ h₂, hk, h]
  · rintro ⟨lo, hi⟩
    have h : 0 ≤ (k : ℤ) + j := by omega
    nlinarith only [mul_nonneg h (sub_nonneg.mpr hi), hk, lo]

/-- Pair the two signs of each index, keeping the degree-zero coefficient once. -/
private theorem pair_terms (a : ℕ → ℤ) (n k : ℕ) :
    (∑ j ∈ Icc (-(k : ℤ)) (k : ℤ), (-1 : ℤ)^j.natAbs * a (n - 2 * pentagonal j)) =
      ∑ i ∈ range (k+1), (-1 : ℤ)^i * (a (n - (3*i^2+i)) +
        if i = 0 then 0 else a (n - (3*i^2-i))) := by
  induction k with
  | zero => simp [pentagonal_def]
  | succ k ih =>
    have interval : Icc (-(k.succ : ℤ)) (k.succ : ℤ) =
        insert (k.succ : ℤ) (insert (-(k.succ : ℤ)) (Icc (-(k : ℤ)) (k : ℤ))) := by
      ext j
      simp only [mem_Icc, mem_insert]
      omega
    have h₁ : (k.succ : ℤ) ∉ insert (-(k.succ : ℤ)) (Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [mem_insert, mem_Icc]
      omega
    have h₂ : -(k.succ : ℤ) ∉ Icc (-(k : ℤ)) (k : ℤ) := by
      rw [mem_Icc]
      omega
    rw [interval, sum_insert h₁, sum_insert h₂, ih, sum_range_succ _ k.succ,
      left_exp, right_exp]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, ite_eq_right (Nat.succ_ne_zero k)]
    ring

theorem euler_row (w : PowerSeries ℤ) (k : ℕ) :
    coeff (center k) (expand 2 (by decide) (pentagonalSeries ℤ) * w) =
      row (fun m => coeff m w) k := by
  let f (m : ℕ) := coeff m (expand 2 (by decide) (pentagonalSeries ℤ)) *
    coeff (center k - m) w
  let t := Icc (-(k : ℤ)) (k : ℤ)
  let e (j : ℤ) := 2 * pentagonal j
  have sub : t.image e ⊆ range (center k).succ := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
    exact mem_range.mpr (Nat.lt_succ_of_le ((cutoff j k).mpr hj))
  have vanish (m : ℕ) (hm : m ∈ range (center k).succ) (outside : m ∉ t.image e) :
      f m = 0 := by
    unfold f
    apply mul_eq_zero_of_left
    by_cases h : 2 ∣ m
    · obtain ⟨d, rfl⟩ := h
      rw [coeff_expand_mul]
      apply coeff_pentagonalSeries_eq_zero
      rintro ⟨j, rfl⟩
      exact outside (mem_image.mpr ⟨j, (cutoff j k).mp
        (Nat.le_of_lt_succ (mem_range.mp hm)), rfl⟩)
    exact coeff_expand_of_not_dvd 2 (by decide) _ h
  have inj : Function.Injective e := by
    intro i j h
    unfold e at h
    exact pentagonal_injective (by omega)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ m ∈ range (center k).succ, f m) = _
  rw [← sum_subset sub vanish, sum_image inj.injOn]
  refine Eq.trans ?_ (pair_terms (fun m => coeff m w) (center k) k)
  apply sum_congr rfl
  intro j _
  unfold f e
  rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]

end OmegaOdd
