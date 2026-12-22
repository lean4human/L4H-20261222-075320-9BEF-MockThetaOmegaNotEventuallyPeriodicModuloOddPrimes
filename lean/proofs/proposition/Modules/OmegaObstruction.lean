import OmegaCenters
import OmegaPrimes
import OmegaDivisors

namespace OmegaOdd

/-- The prime-square and two-prime centers lie in the same progression
of rows, yet their prescribed values differ by two. -/
theorem obstruction_of_two_lt (a : ℕ → ℤ) (h : ∀ k : ℕ, row a k = middle (2*k+1))
    (p T N : ℕ) (hgt : 2 < p) (pos : 0 < T)
    (period : ∀ n : ℕ, N ≤ n → a (n+T) ≡ a n [ZMOD (p : ℤ)]) : False := by
  have hp : 0 < p := by omega
  have hM : 0 < 4*T*p := Nat.mul_pos (Nat.mul_pos (by decide) pos) hp
  obtain ⟨r,s,hr,hs,big,rs,near,eq⟩ := close_primes (4*T*p) (2*N+4) hM
  have lo : 3 < r := by omega
  have ro := hr.odd_of_ne_two (by omega)
  have so := hs.odd_of_ne_two (by omega)
  obtain ⟨k,ek⟩ := ro.mul ro
  obtain ⟨l,el⟩ := ro.mul so
  have hk : N ≤ k := by
    have le := Nat.le_mul_of_pos_right r hr.pos
    omega
  have hl : k ≤ l := by
    have le := Nat.mul_le_mul_left r rs.le
    omega
  have residue : r ≡ s [MOD 4*T*p] := eq
  have mod4 : r % 4 = s % 4 := residue.of_dvd (show 4 ∣ 4*T*p from ⟨T*p, by ring⟩)
  have same : k ≡ l [MOD 2*T*p] := by
    obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' rs.le).mp residue
    have step : r*s = r*r + 2*(2*T*p*(r*d)) := by
      rw [show s = r + 4*T*p*d by omega]
      ring
    exact (Nat.modEq_iff_dvd' hl).mpr ⟨r*d, by omega⟩
  have congr := row_eq a p T N k l pos period hk hl same hp
  rw [h k, h l, ← ek, ← el, square_eval r hr lo,
    product_eval r s hr hs lo rs near mod4] at congr
  have hd := Int.modEq_iff_dvd.mp congr
  rw [show (3 : ℤ) - 1 = 2 by decide] at hd
  have h2 : p ∣ 2 := by exact_mod_cast hd
  exact hgt.not_ge (Nat.le_of_dvd (show 0 < 2 by decide) h2)

theorem obstruction (a : ℕ → ℤ) (h : ∀ k : ℕ, row a k = middle (2*k+1))
    (p T N : ℕ) (hp : p.Prime) (odd : p ≠ 2) (pos : 0 < T)
    (period : ∀ n : ℕ, N ≤ n → a (n+T) ≡ a n [ZMOD (p : ℤ)]) : False :=
  obstruction_of_two_lt a h p T N (lt_of_le_of_ne hp.two_le (Ne.symm odd)) pos period

end OmegaOdd
