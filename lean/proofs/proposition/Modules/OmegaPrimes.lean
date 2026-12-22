import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OmegaOdd

open Finset

/-- A set whose elements at least double has a geometric bound on its reciprocal sum. -/
private theorem sparse_sum (S : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (low : ∀ r ∈ S, k ≤ r)
    (gap : ∀ r ∈ S, ∀ s ∈ S, r < s → 2 * r ≤ s) :
    (∑ p ∈ S, (1 : ℝ) / p) ≤ 2 / (k : ℝ) := by
  induction S using Finset.induction_on_min generalizing k with
  | empty =>
    rw [sum_empty]
    positivity
  | insert a S ha ih =>
    have ka := low a (mem_insert_self _ _)
    have pa := hk.trans_le ka
    have tail : (∑ p ∈ S, (1 : ℝ) / p) ≤ 2 / ((2 * a : ℕ) : ℝ) := by
      apply ih (2 * a) (by omega)
      · intro p hp
        exact gap a (mem_insert_self _ _) p (mem_insert_of_mem hp) (ha p hp)
      · intro p hp q hq
        exact gap p (mem_insert_of_mem hp) q (mem_insert_of_mem hq)
    rw [sum_insert (fun h => lt_irrefl a (ha a h))]
    calc
      _ ≤ 1 / (a : ℝ) + 2 / ((2 * a : ℕ) : ℝ) := add_le_add le_rfl tail
      _ = 2 / (a : ℝ) := by push_cast; ring
      _ ≤ 2 / (k : ℝ) := div_le_div_of_nonneg_left (by norm_num)
        (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr ka)

/-- The finite prime reciprocal estimate used to prove divergence already forces
two primes in one residue class with ratio strictly less than two. -/
theorem close_primes_double (M B : ℕ) (hM : 0 < M) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ B < r ∧ r < s ∧ s < 2 * r ∧ r % M = s % M := by
  by_contra noPair
  let k := B + 4 * M + 1
  have hk : 0 < k := by unfold k; omega
  have hB : B < k := by unfold k; omega
  have hm : 4 * M < k := by unfold k; omega
  let S := (4 ^ (k.primesBelow.card + 1)).succ.primesBelow \ k.primesBelow
  have lower : (1 : ℝ) / 2 ≤ ∑ p ∈ S, (1 : ℝ) / p := one_half_le_sum_primes_ge_one_div k
  have info (p : ℕ) (hp : p ∈ S) : p.Prime ∧ k ≤ p := by
    obtain ⟨inSet, outside⟩ := mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primesBelow inSet
    exact ⟨prime, le_of_not_gt fun h => outside (Nat.mem_primesBelow.mpr ⟨h, prime⟩)⟩
  have maps : ∀ p ∈ S, p % M ∈ range M := fun p _ => mem_range.mpr (Nat.mod_lt p hM)
  have upper : (∑ p ∈ S, (1 : ℝ) / p) ≤ (M : ℝ) * (2 / (k : ℝ)) := by
    rw [← sum_fiberwise_of_maps_to (g := fun p => p % M) maps]
    calc
      _ ≤ ∑ _j ∈ range M, (2 : ℝ) / k := by
        refine sum_le_sum fun j _ => sparse_sum _ k hk ?_ ?_
        · intro p hp
          exact (info p (mem_filter.mp hp).1).2
        intro r hr s hs rs
        obtain ⟨rS, rj⟩ := mem_filter.mp hr
        obtain ⟨sS, sj⟩ := mem_filter.mp hs
        exact le_of_not_gt fun h => noPair ⟨r, s, (info r rS).1, (info s sS).1,
          hB.trans_le (info r rS).2, rs, h, rj.trans sj.symm⟩
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have small : (M : ℝ) * (2 / (k : ℝ)) < 1 / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)]
    have h : 4 * (M : ℝ) < k := by exact_mod_cast hm
    linarith only [h]
  exact (lt_irrefl _ (lower.trans_lt (upper.trans_lt small)))

theorem close_primes (M B : ℕ) (hM : 0 < M) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ B < r ∧ r < s ∧ s < 3 * r ∧ r % M = s % M := by
  obtain ⟨r, s, hr, hs, br, rs, bound, eq⟩ := close_primes_double M B hM
  exact ⟨r, s, hr, hs, br, rs, by omega, eq⟩

end OmegaOdd
