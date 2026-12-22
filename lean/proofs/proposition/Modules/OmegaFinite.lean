import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/- Finite partial fractions for the diagonal specialization of the universal
mock theta series. The limiting identity is Watson's Appell--Lerch formula. -/
namespace OmegaOdd
open Finset

variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

def ev (k : ℕ) : R := ∏ i ∈ range k, u (2*i+1)

def ker (j : ℕ) : R := (1+x^(2*j+1))*u (2*j)

def part (n j : ℕ) : R :=
  (-1:R)^j * x^(j*(j+1)) * ker x u j * ev u (n-j) * ev u (n+j+1)

private def residual (n j : ℕ) : R :=
  (-1:R)^j * x^(j*(j+1)+2*(n-j)) * (1-x^(4*j+2)) * ev u (n-j) * ev u (n+j+1)

private def boundary (n j : ℕ) : R :=
  (-1:R)^j * x^(j*(j+1)+2*(n-j)) * (1-x^(2*j)) * ev u (n-j) * ev u (n+j)

variable (hu : ∀ i, (1-x^(i+1))*u i = 1)
include hu

theorem ev_step (k : ℕ) : (1-x^(2*(k+1)))*ev u (k+1) = ev u k := by
  unfold ev
  rw [prod_range_succ, mul_left_comm, show 2*(k+1) = 2*k+1+1 by omega, hu, mul_one]

theorem ker_step (j : ℕ) : (1-x^(2*j+1))*ker x u j = 1+x^(2*j+1) := by
  unfold ker
  rw [mul_left_comm, hu, mul_one]

private theorem step (n j : ℕ) (hj : j ≤ n) :
    (1-x^(2*(n+1)+1))^2 * part x u (n+1) j =
      part x u n j + residual x u (n+1) j := by
  have e : (1-x^(2*(n+1)+1))^2 =
      (1-x^(2*(n+1-j)))*(1-x^(2*(n+1+j+1))) +
        x^(2*(n+1-j))*(1-x^(2*j+1))^2 := by
    let a := x^(2*(n+1-j))
    let b := x^(2*j+1)
    have e1 : x^(2*(n+1)+1) = a*b := by
      unfold a b
      rw [← pow_add]
      congr 1
      omega
    have e2 : x^(2*(n+1+j+1)) = a*b^2 := by
      unfold a b
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [e1,e2]
    change (1-a*b)^2 = (1-a)*(1-a*b^2)+a*(1-b)^2
    ring
  have hker : (1-x^(2*j+1))^2 * ker x u j = 1-x^(4*j+2) := by
    rw [sq, mul_assoc, ker_step x u hu, show 4*j+2=(2*j+1)*2 by omega,pow_mul]
    ring
  unfold part residual
  rw [e,add_mul]
  congr 1
  · rw [show n+1-j = n-j+1 by omega, show n+1+j = n+j+1 by omega]
    rw [← ev_step x u hu (n-j), ← ev_step x u hu (n+j+1)]
    ring
  · rw [← hker, pow_add x (j*(j+1)) (2*(n+1-j))]
    ring

private theorem diagonal (n : ℕ) :
    (1-x^(2*n+1))^2 * part x u n n = residual x u n n := by
  have hker : (1-x^(2*n+1))^2 * ker x u n = 1-x^(4*n+2) := by
    rw [sq, mul_assoc, ker_step x u hu, show 4*n+2=(2*n+1)*2 by omega,pow_mul]
    ring
  unfold part residual
  rw [← hker, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  ring

private theorem telescope (n j : ℕ) (hj : j < n) :
    (1-x^(2*n))*residual x u n j =
      boundary x u n j - boundary x u n (j+1) := by
  have h1 := ev_step x u hu (n+j)
  have h2 : (1-x^(2*(n-j)))*ev u (n-j) = ev u (n-(j+1)) := by
    simpa only [show n-(j+1)+1 = n-j by omega] using ev_step x u hu (n-(j+1))
  have he : (1-x^(2*n))*(1-x^(4*j+2)) =
      (1-x^(2*j))*(1-x^(2*(n+j+1))) +
      x^(2*j)*(1-x^(2*(j+1)))*(1-x^(2*(n-j))) := by
    let a := x^(2*(n-j))
    let b := x^(2*j)
    let c := x^2
    have e : x^(2*n) = a*b := by unfold a b; rw [← pow_add]; congr 1; omega
    have f : x^(4*j+2) = b^2*c := by unfold b c; rw [← pow_mul,← pow_add]; congr 1; omega
    have g : x^(2*(n+j+1)) = a*b^2*c := by
      unfold a b c
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      omega
    have h : x^(2*(j+1)) = b*c := by unfold b c; rw [← pow_add]; congr 1
    rw [e,f,g,h]
    change (1-a*b)*(1-b^2*c) = (1-b)*(1-a*b^2*c)+b*(1-b*c)*(1-a)
    ring
  have heq : (j+1)*(j+1+1)+2*(n-(j+1)) = (j*(j+1)+2*(n-j))+2*j := by
    rw [show (j+1)*(j+1+1) = j*(j+1)+2*j+2 by ring]
    omega
  unfold boundary residual
  rw [heq, pow_add x (j*(j+1)+2*(n-j)) (2*j),pow_succ (-1:R) j,
    show n+(j+1) = n+j+1 by omega, ← h1, ← h2]
  linear_combination ((-1:R)^j*x^(j*(j+1)+2*(n-j))*ev u (n-j)*ev u (n+j+1)) * he

private theorem cancel_res (n : ℕ) :
    ∑ j ∈ range (n+1+1), residual x u (n+1) j = 0 := by
  have e : (1-x^(2*(n+1)))*residual x u (n+1) (n+1) =
      boundary x u (n+1) (n+1) := by
    unfold residual boundary
    rw [← ev_step x u hu (n+1+(n+1)),show 2*(n+1+(n+1)+1)=4*(n+1)+2 by omega]
    ring
  have zero : (1-x^(2*(n+1))) * (∑ j ∈ range (n+1+1), residual x u (n+1) j) = 0 := by
    rw [sum_range_succ, mul_add, e, mul_sum]
    have t : ∑ j ∈ range (n+1), (1-x^(2*(n+1))) * residual x u (n+1) j =
        ∑ j ∈ range (n+1), (boundary x u (n+1) j - boundary x u (n+1) (j+1)) :=
      sum_congr rfl fun j hj => telescope x u hu _ j (mem_range.mp hj)
    rw [t,sum_range_sub',sub_add_cancel]
    simp [boundary]
  have inv : (1-x^(2*(n+1)))*u (2*n+1) = 1 := by
    rw [show 2*(n+1)=2*n+1+1 by omega,hu]
  rw [← one_mul (∑ j ∈ range (n+1+1), residual x u (n+1) j), ← inv,mul_comm _ (u _),
    mul_assoc, zero,mul_zero]

theorem fractions (n : ℕ) :
    ∑ j ∈ range (n+1), part x u n j = (∏ i ∈ range (n+1), u (2*i))^2 := by
  induction n with
  | zero =>
    have h₀ := hu 0
    have h₁ := hu 1
    have k : (1+x) * u 1 = u 0 := by
      calc
        _ = (1+x) * u 1 * ((1-x^(0+1))*u 0) := by rw [h₀,mul_one]
        _ = ((1-x^(1+1))*u 1) * u 0 := by ring
        _ = _ := by rw [h₁,one_mul]
    simp [part,ker,ev]
    linear_combination u 0 * k
  | succ n ih =>
    have h : (1-x^(2*(n+1)+1))^2 * (∑ j ∈ range (n+1+1), part x u (n+1) j) =
        ∑ j ∈ range (n+1), part x u n j := by
      rw [sum_range_succ, mul_add, diagonal x u hu, mul_sum]
      have t : ∑ j ∈ range (n+1), (1-x^(2*(n+1)+1))^2 * part x u (n+1) j =
          ∑ j ∈ range (n+1), (part x u n j + residual x u (n+1) j) :=
        sum_congr rfl fun j hj => step x u hu _ j (Nat.le_of_lt_succ (mem_range.mp hj))
      have z := cancel_res x u hu n
      rw [sum_range_succ] at z
      rw [t,sum_add_distrib,add_assoc,z,add_zero]
    rw [prod_range_succ,mul_pow,← ih,← h,mul_right_comm,← mul_pow,hu,one_pow,one_mul]

end OmegaOdd
