import OmegaSeries
import OmegaSum
import OmegaEuler
import OmegaObstruction

namespace OmegaOdd
open PowerSeries Finset

private theorem inc {a b : ℕ} (lt : a < b) : center a < center b := by
  have h : a^2 ≤ b^2 := by
    rw [sq,sq]
    exact Nat.mul_le_mul lt.le lt.le
  unfold center
  omega

theorem comparison (k : ℕ) : row (fun m => coeff m ws) k = middle (2*k+1) := by
  rw [← euler_row ws k, ← center_middle]
  change coeff (center k) (eulerEven * ws) = centerSum k
  rw [watson_coeff]
  have le : k ≤ center k := by unfold center; omega
  have shrink : (∑ j ∈ range (k+1), coeff (center k) (wat (X : PS) recip j)) =
      ∑ j ∈ range (center k+1), coeff (center k) (wat (X : PS) recip j) := by
    apply sum_subset (range_mono (Nat.succ_le_succ le))
    intro j _ hj
    have jl := mt mem_range.mpr hj
    have h : center k < 3*j^2+3*j+1 := inc (show k<j by omega)
    rw [wat_coeff,ite_eq_right (not_le.mpr h),mul_zero]
  rw [← shrink,centerSum]
  refine sum_congr rfl ?_
  intro j hj
  have jl := mem_range.mp hj
  have h : 3*j^2+3*j+1 ≤ center k := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ jl) with l | e
    · exact (inc l).le
    subst j
    exact le_rfl
  rw [wat_coeff,ite_eq_left h,ker_coeff]
  have iff0 : center k - (3*j^2+3*j+1) = 0 ↔ k = j := by
    constructor
    · intro hz
      by_contra he
      have hi : 3*j^2+3*j+1 < center k := inc (show j < k by omega)
      omega
    rintro rfl
    exact Nat.sub_self _
  unfold center at iff0 ⊢
  simp only [iff0]

theorem never (p T N : ℕ) (hp : p.Prime) (odd : p ≠ 2) (pos : 0 < T)
    (period : ∀ n : ℕ, N ≤ n → coeff (n+T) ws ≡ coeff n ws [ZMOD (p : ℤ)]) : False :=
  obstruction (fun m => coeff m ws) comparison p T N hp odd pos period

end OmegaOdd
