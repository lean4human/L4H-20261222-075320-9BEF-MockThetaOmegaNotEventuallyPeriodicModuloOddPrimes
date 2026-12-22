import OmegaWatson
import OmegaProduct

/- Watson's formula with both sides tested to arbitrary finite order. -/
namespace OmegaOdd
open PowerSeries Finset

private theorem ev_cancel (K : ℕ) : evenProd K * ev recip K = 1 := by
  unfold evenProd ev
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => recip_step (2*i+1)

private theorem mapped (K : ℕ) :
    cut K ws = cut K (∑ j ∈ range (K+1), wat (X : PS) recip j) * cut K (ev recip K) := by
  have hu (i : ℕ) : (1-(cut K (X : PS))^(i+1))*cut K (recip i) = 1 := by
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg (cut K) (recip_step i)
  have h := watson (cut K (X : PS)) (fun i => cut K (recip i)) hu K (cut_nil K)
  rw [cut_ws]
  simp only [wterm,wat,ker,ev,map_sum,map_mul,map_pow,map_prod,map_neg,map_one,map_add]
  exact h

theorem watson_coeff (K : ℕ) :
    coeff K (eulerEven * ws) =
      ∑ j ∈ range (K+1), coeff K (wat (X : PS) recip j) := by
  have eq : cut K (eulerEven * ws) = cut K (∑ j ∈ range (K+1), wat (X : PS) recip j) := by
    rw [map_mul,cut_prod,mapped,mul_left_comm,← map_mul,ev_cancel,map_one,mul_one]
  rw [← map_sum]
  exact (cut_iff K _ _).mp eq K le_rfl

theorem ker_coeff (j d : ℕ) :
    coeff d (ker (X : PS) recip j) =
      if d = 0 then 1 else if 2*j+1 ∣ d then 2 else 0 := by
  have eq : ker (X : PS) recip j = recip (2*j)+recip (2*j)-1 := by
    unfold ker
    linear_combination -(recip_step (2*j))
  rw [eq,map_sub,map_add,recip_coeff,coeff_one]
  by_cases hd : d = 0
  · subst d
    simp
  rw [ite_eq_right hd,sub_zero]
  split <;> decide

theorem wat_coeff (j K : ℕ) :
    coeff K (wat (X : PS) recip j) =
      (-1 : ℤ)^j * (if 3*j^2+3*j+1 ≤ K then
        coeff (K-(3*j^2+3*j+1)) (ker (X : PS) recip j) else 0) := by
  have sign : (-1 : PS)^j = PowerSeries.C ((-1 : ℤ)^j) := by
    rw [map_pow,map_neg,map_one]
  rw [wat,sign,mul_assoc,coeff_C_mul,coeff_X_pow_mul']

end OmegaOdd
