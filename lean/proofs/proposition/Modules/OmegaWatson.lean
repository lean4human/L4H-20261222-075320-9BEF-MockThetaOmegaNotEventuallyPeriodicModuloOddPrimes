import OmegaDurfee

namespace OmegaOdd
open Finset
variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

def wat (j : ℕ) : R :=
  (-1:R)^j * x^(3*j^2+3*j+1) * ker x u j

private theorem collect (f : ℕ → ℕ → R) (K : ℕ) :
    (∑ n ∈ range (K+1), ∑ j ∈ range (n+1), f j (n-j)) =
      ∑ j ∈ range (K+1), ∑ k ∈ range (K-j+1), f j k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => f j (K+1-j)),
      sum_range_succ (fun j => ∑ k ∈ range (K+1-j+1), f j k)]
    rw [← add_assoc, ← sum_add_distrib, Nat.sub_self]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have jl := mem_range.mp hj
      rw [show K+1-j = K-j+1 by omega,sum_range_succ (f j) (K-j+1)]
    simp

private theorem regroup (n j : ℕ) (le : j ≤ n) :
    x^(2*n*(n+1)+1) * part x u n j = wat x u j * rect x u (2*j+1) (n-j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold part wat rect
  rw [show j+k-j = k by omega,show k+(2*j+1)=j+k+j+1 by omega]
  have ex : x^(2*(j+k)*(j+k+1)+1)*x^(j*(j+1)) =
      x^(3*j^2+3*j+1)*x^(2*k*(j+k+j+1)) := by
    rw [← pow_add,← pow_add]
    congr 1
    ring
  linear_combination ((-1:R)^j*ker x u j*ev u k*ev u (j+k+j+1)) * ex

theorem watson (hu : ∀ i, (1-x^(i+1))*u i = 1) (K : ℕ) (hx : x^(K+1) = 0) :
    (∑ n ∈ range (K+1), x^(2*n*(n+1)+1) * (∏ i ∈ range (n+1), u (2*i))^2) =
      (∑ j ∈ range (K+1), wat x u j) * ev u K := by
  let f := fun j k => wat x u j * rect x u (2*j+1) k
  have split (n : ℕ) : x^(2*n*(n+1)+1) * (∏ i ∈ range (n+1), u (2*i))^2 =
      ∑ j ∈ range (n+1), f j (n-j) := by
    rw [← fractions x u hu, mul_sum]
    exact sum_congr rfl fun j hj => regroup x u n j (Nat.le_of_lt_succ (mem_range.mp hj))
  simp_rw [split]
  rw [collect f, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← durfee x u hu hx (2*j+1), mul_sum]
  refine sum_subset (range_mono (show K-j+1 ≤ K+1 by omega)) ?_
  intro k _ h
  have small := mt mem_range.mpr h
  have hi : K < (3*j^2+3*j+1)+2*k*(k+(2*j+1)) := by
    have t := Nat.le_mul_of_pos_right (2*k) (show 0 < k+(2*j+1) by omega)
    omega
  unfold f wat rect
  have e : x^(3*j^2+3*j+1)*x^(2*k*(k+(2*j+1))) = 0 := by
    rw [← pow_add,nil_ge x hx hi]
  linear_combination ((-1:R)^j*ker x u j*ev u k*ev u (k+(2*j+1))) * e

end OmegaOdd
