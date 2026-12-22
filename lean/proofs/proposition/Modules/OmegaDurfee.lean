import OmegaFinite

/- A finite Durfee rectangle identity in a ring with nilpotent variable. -/
namespace OmegaOdd
open Finset
variable {R : Type*} [CommRing R] (x : R) (u : ℕ → R)

def rect (a k : ℕ) : R :=
  x^(2*k*(k+a)) * ev u k * ev u (k+a)

private def edge (a k : ℕ) : R :=
  x^(2*k*(k+a)) * (1-x^(2*k)) * ev u k * ev u (k+a)

theorem nil_ge {K : ℕ} (hx : x^(K+1) = 0) {m : ℕ} (h : K < m) : x^m = 0 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show K+1 ≤ m from h)
  rw [hi,pow_add,hx,zero_mul]

variable (hu : ∀ i, (1-x^(i+1))*u i = 1)
include hu

private theorem diff (a k : ℕ) :
    rect x u a k - rect x u (a+1) k = edge x u a k - edge x u a (k+1) := by
  have reduce : edge x u a (k+1) =
      x^(2*k*(k+a))*x^(2*k)*x^(2*(k+a+1))*ev u k*ev u (k+a+1) := by
    unfold edge
    rw [mul_assoc (x^_ : R) (1-_) (ev u _), ev_step x u hu,
      show k+1+a = k+a+1 by omega, ← pow_add, ← pow_add]
    rw [show 2*(k+1)*(k+a+1) = 2*k*(k+a)+2*k+2*(k+a+1) by ring]
  rw [reduce]
  unfold rect edge
  rw [show k+(a+1)=k+a+1 by omega, show 2*k*(k+a+1)=2*k*(k+a)+2*k by ring,
    pow_add x (2*k*(k+a)) (2*k), ← ev_step x u hu (k+a)]
  ring

private theorem stable {K : ℕ} (hx : x^(K+1)=0) (a : ℕ) :
    ∑ k ∈ range (K+1), rect x u a k = ∑ k ∈ range (K+1), rect x u (a+1) k := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp_rw [diff x u hu a]
  rw [sum_range_sub']
  have hi : K < 2*(K+1)*(K+1+a) := by
    have h := Nat.le_mul_of_pos_right (2*(K+1)) (show 0 < K+1+a by omega)
    omega
  simp [edge,nil_ge x hx hi]

theorem durfee {K : ℕ} (hx : x^(K+1)=0) (a : ℕ) :
    ∑ k ∈ range (K+1), rect x u a k = ev u K := by
  have same (b : ℕ) : ∑ k ∈ range (K+1), rect x u b k =
      ∑ k ∈ range (K+1), rect x u 0 k := by
    induction b with
    | zero => rfl
    | succ b ih => rw [← stable x u hu hx b, ih]
  rw [same a,← same K]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [rect,ev]
  intro j _ hj
  have hi : K < 2*j*(j+K) := by
    have h := Nat.le_mul_of_pos_left (j+K) (show 0 < 2*j by omega)
    omega
  simp [rect,nil_ge x hx hi]

end OmegaOdd
