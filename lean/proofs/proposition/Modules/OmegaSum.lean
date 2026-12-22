import OmegaDivisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic

namespace OmegaOdd

open Finset

def centerSum (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j *
    (if k = j then 1 else if 2 * j + 1 ∣ 3 * k ^ 2 + 3 * k + 1 -
      (3 * j ^ 2 + 3 * j + 1) then 2 else 0)

private theorem center_dvd (j k : ℕ) (hlt : j < k) :
    2 * j + 1 ∣ 3 * k ^ 2 + 3 * k + 1 - (3 * j ^ 2 + 3 * j + 1) ↔
      2 * j + 1 ∣ 3 * (2 * k + 1) ^ 2 := by
  have hs : j ^ 2 ≤ k ^ 2 := by
    rw [pow_two, pow_two]
    exact Nat.mul_le_mul hlt.le hlt.le
  have hident :
      3 * (2 * k + 1) ^ 2 =
        4 * (3 * k ^ 2 + 3 * k + 1 - (3 * j ^ 2 + 3 * j + 1)) +
        3 * (2 * j + 1) ^ 2 := by
    have hk : 3 * (2 * k + 1) ^ 2 + 1 = 4 * (3 * k ^ 2 + 3 * k + 1) := by ring
    have hj : 3 * (2 * j + 1) ^ 2 + 1 = 4 * (3 * j ^ 2 + 3 * j + 1) := by ring
    omega
  have hd : 2 * j + 1 ∣ 3 * (2 * j + 1) ^ 2 :=
    ⟨3 * (2 * j + 1), by ring⟩
  have ho : Odd (2 * j + 1) := ⟨j, rfl⟩
  have hc : Nat.Coprime (2 * j + 1) 4 := Nat.Coprime.pow_right 2 ho.coprime_two_right
  rw [hident, ← Nat.dvd_add_iff_left hd, hc.dvd_mul_left]

private theorem chi_index (j : ℕ) : chi (2 * j + 1) = (-1 : ℤ) ^ j := by
  unfold chi
  rw [show (2 * j + 1) / 2 = j by omega]

theorem center_middle (k : ℕ) : centerSum k = middle (2 * k + 1) := by
  let D := (Nat.divisors (3 * (2 * k + 1) ^ 2)).filter (fun d => d < 2 * k + 1)
  let J := (range k).filter (fun j => 2 * j + 1 ∣ 3 * (2 * k + 1) ^ 2)
  have ho : Odd (3 * (2 * k + 1) ^ 2) :=
    (show Odd (3 : ℕ) from ⟨1, rfl⟩).mul (show Odd (2 * k + 1) from ⟨k, rfl⟩).pow
  have hn : 3 * (2 * k + 1) ^ 2 ≠ 0 := by
    have := Nat.odd_iff.mp ho
    omega
  have hsum : (∑ j ∈ J, (-1 : ℤ) ^ j) = ∑ d ∈ D, chi d := by
    refine sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj, hd⟩ := mem_filter.mp hj
      have := mem_range.mp hj
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, by omega⟩
    · intro a _ b _ hab
      omega
    · intro d hd
      obtain ⟨hd, hlt⟩ := mem_filter.mp hd
      have dvd := (Nat.mem_divisors.mp hd).1
      have hodd : Odd d := (Nat.Coprime.of_dvd_left dvd ho.coprime_two_right).odd_of_right
      obtain ⟨j, rfl⟩ := hodd
      exact ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), dvd⟩, rfl⟩
    · intro j _
      exact (chi_index j).symm
  rw [centerSum, sum_range_succ, ite_eq_left rfl, mul_one, add_comm, middle, chi_index]
  congr 1
  change _ = 2 * ∑ d ∈ D, chi d
  rw [← hsum]
  unfold J
  rw [sum_filter, mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have hlt := mem_range.mp hj
  rw [ite_eq_right hlt.ne']
  by_cases hd : 2 * j + 1 ∣ 3 * (2 * k + 1) ^ 2
  · rw [ite_eq_left ((center_dvd j k hlt).mpr hd), ite_eq_left hd, mul_comm]
  · rw [ite_eq_right (mt (center_dvd j k hlt).mp hd), ite_eq_right hd, mul_zero, mul_zero]

end OmegaOdd
