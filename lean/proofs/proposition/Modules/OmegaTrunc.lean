import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

namespace OmegaOdd
open Finset PowerSeries
noncomputable section

abbrev PS := PowerSeries ℤ

def cutIdeal (K : ℕ) : Ideal PS := Ideal.span {X^(K+1)}

def cut (K : ℕ) := Ideal.Quotient.mk (cutIdeal K)

theorem cut_iff (K : ℕ) (a b : PS) :
    cut K a = cut K b ↔ ∀ i, i ≤ K → coeff i a = coeff i b := by
  calc
    _ ↔ a-b ∈ cutIdeal K := Ideal.Quotient.eq
    _ ↔ (X : PS)^(K+1) ∣ a-b := Ideal.mem_span_singleton
    _ ↔ ∀ i, i < K+1 → coeff i (a-b) = 0 := PowerSeries.X_pow_dvd_iff
    _ ↔ _ := by simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

theorem cut_nil (K : ℕ) : (cut K (X : PS))^(K+1) = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

def recip (i : ℕ) : PS := invOfUnit (1-X^(i+1)) 1

theorem recip_step (i : ℕ) : (1-X^(i+1))*recip i = 1 := by
  apply mul_invOfUnit
  simp

theorem recip_odd (n : ℕ) :
    invOfUnit (∏ i ∈ range n, (1 - (X : PS)^(1+2*i))) (1 : ℤˣ) =
      ∏ i ∈ range n, recip (2*i) := by
  let a := ∏ i ∈ range n, (1 - (X : PS)^(1+2*i))
  have h : constantCoeff a = (↑(1 : ℤˣ) : ℤ) := by
    unfold a
    rw [map_prod]
    simp
  have h' : a * (∏ i ∈ range n, recip (2*i)) = 1 := by
    unfold a
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    rw [Nat.add_comm 1]
    exact recip_step _
  change invOfUnit a 1 = _
  calc
    _ = invOfUnit a 1 * (a * (∏ i ∈ range n, recip (2*i))) := by rw [h',mul_one]
    _ = _ := by rw [← mul_assoc, invOfUnit_mul a 1 h,one_mul]

def wterm (i : ℕ) : PS := X^(2*i*(i+1)+1)*(∏ j ∈ range (i+1), recip (2*j))^2

def ws : PS := PowerSeries.mk fun N => ∑ i ∈ range (N+1), coeff N (wterm i)

theorem cut_ws (K : ℕ) : cut K ws = cut K (∑ i ∈ range (K+1),wterm i) := by
  apply (cut_iff _ _ _).mpr
  intro m hm
  rw [ws,coeff_mk,map_sum]
  refine sum_subset (range_mono (Nat.succ_le_succ hm)) ?_
  intro i _ h
  have hi := mt mem_range.mpr h
  have lt : m < 2*i*(i+1)+1 := by
    have t := Nat.le_mul_of_pos_right (2*i) (show 0 < i+1 by omega)
    omega
  rw [wterm, coeff_X_pow_mul',ite_eq_right (not_le.mpr lt)]

theorem recip_coeff (i d : ℕ) : coeff d (recip i) = if i+1 ∣ d then 1 else 0 := by
  induction d using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n (R := ℤ)) (recip_step i)
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul',coeff_one] at e
    by_cases hn : i+1 ≤ n
    · rw [ite_eq_left hn,ite_eq_right (show n ≠ 0 by omega)] at e
      rw [sub_eq_zero.mp e, ih (n-(i+1)) (by omega)]
      have ha : i+1 ∣ n-(i+1) ↔ i+1 ∣ n := by
        constructor
        · intro h
          simpa only [Nat.sub_add_cancel hn] using dvd_add h (dvd_refl (i+1))
        intro h
        exact Nat.dvd_sub h (dvd_refl _)
      simp only [ha]
    · rw [ite_eq_right hn,sub_zero] at e
      rw [e]
      have ha : i+1 ∣ n ↔ n=0 := by
        constructor
        · intro h
          by_contra ne
          exact hn (Nat.le_of_dvd (by omega) h)
        rintro rfl
        exact dvd_zero _
      simp only [ha]

end
end OmegaOdd
