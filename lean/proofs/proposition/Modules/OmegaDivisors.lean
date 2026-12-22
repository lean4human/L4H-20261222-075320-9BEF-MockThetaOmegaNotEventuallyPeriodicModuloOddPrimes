import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring

namespace OmegaOdd

open Finset

def chi (d : ℕ) : ℤ := (-1 : ℤ) ^ (d / 2)

def middle (b : ℕ) : ℤ :=
  chi b + 2 * ∑ d ∈ (Nat.divisors (3 * b ^ 2)).filter (fun d => d < b), chi d

private theorem chi_triple {p : ℕ} (hp : p.Prime) (lo : 3 < p) :
    chi (3 * p) = -chi p := by
  have ho := hp.odd_of_ne_two (by omega)
  unfold chi
  rw [show 3 * p / 2 = p + p / 2 by omega, pow_add, ho.neg_one_pow, neg_one_mul]

private theorem chi_product {r s : ℕ} (hr : r.Prime) (lo : 3 < r)
    (same : r % 4 = s % 4) : chi (r * s) = 1 := by
  have hodd := hr.eq_two_or_odd
  have hmod : r * s % 4 = 1 := by
    rw [Nat.mul_mod, ← same]
    rcases (show r % 4 = 1 ∨ r % 4 = 3 by omega) with h | h <;> rw [h]
  have he : Even (r * s / 2) := ⟨r * s / 4, by omega⟩
  exact he.neg_one_pow

private theorem prime_square_divisors {p x : ℕ} (hp : p.Prime) (hx : x ∣ p ^ 2) :
    x = 1 ∨ x = p ∨ x = p * p := by
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with h | h | h <;> simp [h, pow_two]

/-- Below the cutoff, the prime at least as large as the other can appear
only by itself, possibly accompanied by the factor three. -/
private theorem lower_divisors (r s d : ℕ) (hr : r.Prime) (hs : s.Prime)
    (lo : 3 < r) (le : r ≤ s) (near : s < 3 * r) :
    d ∈ (Nat.divisors (3 * (r * s) ^ 2)).filter (fun d => d < r * s) ↔
      d = 1 ∨ d = 3 ∨ d = r ∨ d = 3 * r ∨ d = s ∨ d = 3 * s ∨
        (d = r * r ∧ r < s) := by
  have hrr : 3 * r < r * r := (Nat.mul_lt_mul_right hr.pos).mpr lo
  have hrs : 3 * s < r * s := (Nat.mul_lt_mul_right hs.pos).mpr lo
  have htop : r * s < 3 * (r * r) := by
    rw [show 3 * (r * r) = r * (3 * r) by ring]
    exact (Nat.mul_lt_mul_left hr.pos).mpr near
  rw [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hlt⟩
    rw [mul_pow] at hd
    obtain ⟨a, x, ha, hx, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ha' := Nat.prime_three.eq_one_or_self_of_dvd a ha
    have hxlt : x < r * s :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left x (show 0 < a by omega)) hlt
    have small : x = 1 ∨ x = r ∨ x = s ∨ x = r * r := by
      obtain ⟨b, c, hb, hc, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
      have hb' := prime_square_divisors hr hb
      rcases prime_square_divisors hs hc with rfl | rfl | rfl
      · rw [mul_one]
        omega
      · have hbsmall := Nat.lt_of_mul_lt_mul_right hxlt
        rw [show b = 1 by omega, one_mul]
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hbig := (Nat.mul_le_mul_right s le).trans
          (Nat.le_mul_of_pos_left (s * s) (show 0 < b by omega))
        exact False.elim (hbig.not_gt hxlt)
    have hsame : r = s → r * r = r * s := fun h => congrArg (fun t => r * t) h
    rcases ha' with rfl | rfl
    · rw [one_mul]
      omega
    · omega
  · have nz : 3 * (r * s) ^ 2 ≠ 0 := by
      exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ (Nat.mul_ne_zero hr.ne_zero hs.ne_zero))
    rintro (rfl | rfl | hd | rfl | hd | rfl | ⟨rfl, hlt⟩)
    · exact ⟨⟨one_dvd _, nz⟩, by omega⟩
    · exact ⟨⟨dvd_mul_right _ _, nz⟩, by omega⟩
    · rw [hd]
      exact ⟨⟨⟨3 * r * s ^ 2, by ring⟩, nz⟩, by omega⟩
    · exact ⟨⟨⟨r * s ^ 2, by ring⟩, nz⟩, by omega⟩
    · rw [hd]
      exact ⟨⟨⟨3 * s * r ^ 2, by ring⟩, nz⟩, by omega⟩
    · exact ⟨⟨⟨s * r ^ 2, by ring⟩, nz⟩, hrs⟩
    · exact ⟨⟨⟨3 * s ^ 2, by ring⟩, nz⟩, (Nat.mul_lt_mul_left hr.pos).mpr hlt⟩

theorem square_eval (r : ℕ) (hr : r.Prime) (lo : 3 < r) : middle (r * r) = 1 := by
  have hd : (Nat.divisors (3 * (r * r) ^ 2)).filter (fun d => d < r * r) =
      {1, 3, r, 3 * r} := by
    ext d
    rw [lower_divisors r r d hr hr lo le_rfl (by omega)]
    simp only [mem_insert, mem_singleton]
    omega
  unfold middle
  rw [hd, sum_insert, sum_insert, sum_insert, sum_singleton]
  · rw [chi_product hr lo rfl, chi_triple hr lo, show chi 1 = 1 by decide,
        show chi 3 = -1 by decide]
    ring
  all_goals simp only [mem_insert, mem_singleton]
  all_goals omega

theorem product_eval (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (lo : 3 < r)
    (less : r < s) (near : s < 3 * r) (same : r % 4 = s % 4) :
    middle (r * s) = 3 := by
  have hd : (Nat.divisors (3 * (r * s) ^ 2)).filter (fun d => d < r * s) =
      {1, 3, r, 3 * r, s, 3 * s, r * r} := by
    ext d
    rw [lower_divisors r s d hr hs lo less.le near]
    simp only [mem_insert, mem_singleton]
    omega
  have hrr : 3 * r < r * r := (Nat.mul_lt_mul_right hr.pos).mpr lo
  have hne : 3 * s ≠ r * r := by
    intro h
    have hdiv : s ∣ r * r := h ▸ (dvd_mul_left s 3)
    have hsr : s ∣ r := or_self_iff.mp (hs.dvd_mul.mp hdiv)
    exact (Nat.le_of_dvd hr.pos hsr).not_gt less
  unfold middle
  rw [hd, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton]
  · rw [chi_product hr lo same, chi_product hr lo rfl, chi_triple hr lo,
        chi_triple hs (by omega), show chi 1 = 1 by decide, show chi 3 = -1 by decide]
    ring
  all_goals simp only [mem_insert, mem_singleton]
  all_goals omega

end OmegaOdd
