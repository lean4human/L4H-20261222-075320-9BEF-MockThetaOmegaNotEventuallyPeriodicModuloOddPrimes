import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace OmegaOdd

open Finset

def center (k : ℕ) := 3*k^2+3*k+1

def row (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), (-1 : ℤ)^i * (a (center k - (3*i^2+i)) +
    if i = 0 then 0 else a (center k - (3*i^2-i)))

private def summand (a : ℕ → ℤ) (k i : ℕ) : ℤ :=
  (-1 : ℤ)^i * (a (center k - (3*i^2+i)) +
    if i = 0 then 0 else a (center k - (3*i^2-i)))

private theorem sum_congr_range (p : ℤ) (f g : ℕ → ℤ) (m : ℕ)
    (step : ∀ i, i < m → f i ≡ g i [ZMOD p]) :
    (∑ i ∈ range m, f i) ≡ (∑ i ∈ range m, g i) [ZMOD p] := by
  induction m with
  | zero => rw [sum_range_zero, sum_range_zero]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih fun i hi => step i (Nat.lt_succ_of_lt hi)).add (step m (Nat.lt_succ_self m))

private theorem diff_congr {T x y u v : ℕ} (h : x ≡ y [MOD T]) (g : u ≡ v [MOD T])
    (ux : u ≤ x) (vy : v ≤ y) : x-u ≡ y-v [MOD T] := by
  exact Nat.ModEq.sub ux vy h g

private theorem period_congr {a : ℕ → ℤ} {p : ℤ} {T N x y : ℕ}
    (period : ∀ n : ℕ, N ≤ n → a (n+T) ≡ a n [ZMOD p])
    (hx : N ≤ x) (hy : N ≤ y) (same : x ≡ y [MOD T]) :
    a x ≡ a y [ZMOD p] := by
  have inc (u v : ℕ) (hu : N ≤ u) (le : u ≤ v) (eq : u ≡ v [MOD T]) :
      a v ≡ a u [ZMOD p] := by
    obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' le).mp eq
    rw [show v = u + T*d by omega]
    clear hd
    induction d with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ d ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (period _ (by omega)).trans ih
  rcases le_total x y with le | le
  · exact (inc x y hx le same).symm
  · exact inc y x hy le same.symm

/-- Every argument in the row lies at or above the start of the periodic tail. -/
private theorem gap {N k i : ℕ} (hk : N ≤ k) (hi : i ≤ k) :
    N + (3*i^2+i) ≤ center k := by
  unfold center
  rw [pow_two, pow_two]
  have le := Nat.mul_le_mul hi hi
  omega

private theorem summand_congr {a : ℕ → ℤ} {p : ℤ} {T N k l i j : ℕ}
    (period : ∀ n : ℕ, N ≤ n → a (n+T) ≡ a n [ZMOD p])
    (hk : N ≤ k) (hl : N ≤ l) (hi : i ≤ k) (hj : j ≤ l)
    (rows : k ≡ l [MOD T]) (cols : i ≡ j [MOD T])
    (sgn : (-1 : ℤ)^i = (-1 : ℤ)^j) (zero : i = 0 ↔ j = 0) :
    summand a k i ≡ summand a l j [ZMOD p] := by
  have e : center k ≡ center l [MOD T] :=
    (((rows.pow 2).mul_left 3).add (rows.mul_left 3)).add_right 1
  have f := (cols.pow 2).mul_left 3
  have u := gap hk hi
  have v := gap hl hj
  unfold summand
  rw [sgn]
  apply Int.ModEq.mul_left
  apply Int.ModEq.add
  · exact period_congr period (by omega) (by omega)
      (diff_congr e (f.add cols) (by omega) (by omega))
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left (zero.mp h)]
  rw [ite_eq_right h, ite_eq_right (mt zero.mpr h)]
  have sq (n : ℕ) : n ≤ 3*n^2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst n; decide
    have le := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    rw [Nat.mul_one] at le
    rw [pow_two]
    omega
  have ii := sq i
  have jj := sq j
  exact period_congr period (by omega) (by omega)
    (diff_congr e (diff_congr f cols ii jj) (by omega) (by omega))

private theorem repeated_sum (f : ℕ → ℤ) (D m : ℕ) (p : ℤ)
    (step : ∀ t i, i < D → D*t+i < D*m → f (D*t+i) ≡ f i [ZMOD p]) :
    (∑ i ∈ range (D*m), f i) ≡ (m : ℤ) * (∑ i ∈ range D, f i) [ZMOD p] := by
  induction m with
  | zero =>
    rw [Nat.mul_zero, sum_range_zero, Int.natCast_zero, zero_mul]
  | succ m ih =>
    rw [Nat.mul_succ] at step ⊢
    rw [sum_range_add, Int.natCast_succ, add_mul, one_mul]
    exact (ih fun t i hi h => step t i hi (by omega)).add
      (sum_congr_range p (fun i => f (D*m+i)) f D fun i hi => step m i hi (by omega))

/-- Row centers in one residue class have congruent coefficients under an
eventual period. The extra terms form a multiple of p blocks of length 2T. -/
theorem row_eq (a : ℕ → ℤ) (p T N k l : ℕ) (pos : 0 < T)
    (period : ∀ n : ℕ, N ≤ n → a (n+T) ≡ a n [ZMOD (p : ℤ)])
    (hk : N ≤ k) (hl : k ≤ l) (same : k ≡ l [MOD 2*T*p]) (hp : 0 < p) :
    row a k ≡ row a l [ZMOD (p : ℤ)] := by
  have modT : k ≡ l [MOD T] := same.of_dvd ⟨2*p, by ring⟩
  have hN := hk.trans hl
  have front : (∑ i ∈ range (k+1), summand a k i) ≡
      (∑ i ∈ range (k+1), summand a l i) [ZMOD (p : ℤ)] := by
    refine sum_congr_range _ _ _ _ ?_
    intro i hi
    exact summand_congr period hk hN (by omega) (by omega) modT
      (Nat.ModEq.refl _) rfl Iff.rfl
  let b := (l-k)/(2*T*p)
  have whole : l-k = 2*T*(p*b) := by
    obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' hl).mp same
    have nonzero := Nat.mul_pos (Nat.mul_pos (show 0 < 2 by decide) pos) hp
    unfold b
    rw [hd, Nat.mul_div_cancel_left _ nonzero, Nat.mul_assoc (2*T)]
  let f (i : ℕ) := summand a l (k+1+i)
  have tail : (∑ i ∈ range (2*T*(p*b)), f i) ≡ 0 [ZMOD (p : ℤ)] := by
    refine (repeated_sum f (2*T) (p*b) p ?_).trans ?_
    · intro t i hi bound
      have c : k+1+(2*T*t+i) ≡ k+1+i [MOD T] := by
        have h : 2*T*t ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr ⟨2*t, by ring⟩
        simpa only [zero_add] using (h.add_right i).add_left (k+1)
      have sign : (-1 : ℤ)^(k+1+(2*T*t+i)) = (-1 : ℤ)^(k+1+i) := by
        rw [show k+1+(2*T*t+i) = 2*(T*t)+(k+1+i) by ring, pow_add, pow_mul,
          show (-1 : ℤ)^2 = 1 by decide, one_pow, one_mul]
      unfold f
      exact summand_congr period hN hN (by omega) (by omega)
        (Nat.ModEq.refl _) c sign (by omega)
    · rw [Int.modEq_zero_iff_dvd, Int.natCast_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  change (∑ i ∈ range (k+1), summand a k i) ≡
    (∑ i ∈ range (l+1), summand a l i) [ZMOD (p : ℤ)]
  rw [show l+1 = k+1+2*T*(p*b) by omega, sum_range_add (summand a l) (k+1)]
  simpa only [add_zero] using front.add tail.symm

end OmegaOdd
