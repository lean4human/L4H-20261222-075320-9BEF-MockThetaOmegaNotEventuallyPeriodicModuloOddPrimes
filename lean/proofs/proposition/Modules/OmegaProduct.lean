import OmegaTrunc
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Order.Filter.AtTopBot.Finset

namespace OmegaOdd
open PowerSeries Finset Filter
noncomputable section

def evenProd (m : ℕ) : PS := ∏ j ∈ range m, (1-X^(2*j+1+1))

def eulerEven : PS := expand 2 (by decide) (pentagonalSeries ℤ)

theorem cut_prod (K : ℕ) : cut K eulerEven = cut K (evenProd K) := by
  have eventually : ∀ᶠ m : ℕ in atTop, ∀ i ∈ range (K+1),
      coeff i (∏ j ∈ range m, (1 - (X : PS) ^ (j+1))) = coeff i (pentagonalSeries ℤ) := by
    apply (eventually_all_finset _).mpr
    intro i _
    exact tendsto_finset_range.eventually (coeff_prod_one_sub_X_pow_eventually_eq ℤ i)
  obtain ⟨m,hm,h⟩ := ((eventually_ge_atTop K).and eventually).exists
  have pe : evenProd m = expand 2 (by decide)
      (∏ j ∈ range m, (1 - (X : PS) ^ (j+1))) := by
    rw [evenProd,map_prod]
    apply prod_congr rfl
    intro j _
    rw [map_sub,map_one,map_pow,expand_X,← pow_mul,show 2*(j+1)=2*j+1+1 by omega]
  have eq : cut K eulerEven = cut K (evenProd m) := by
    apply (cut_iff _ _ _).mpr
    intro i hi
    rw [pe, eulerEven, coeff_expand, coeff_expand]
    rw [h (i/2) (mem_range.mpr (by omega))]
  rw [eq, evenProd, evenProd, map_prod, map_prod]
  symm
  refine prod_subset (range_mono hm) ?_
  intro j _ hsmall
  have big := mt mem_range.mpr hsmall
  have vanish : cut K ((X : PS) ^ (2*j+1+1)) = 0 := by
    rw [← map_zero (cut K)]
    apply (cut_iff _ _ _).mpr
    intro i hi
    rw [coeff_X_pow,ite_eq_right (by omega),map_zero]
  rw [map_sub,map_one,vanish,sub_zero]

end
end OmegaOdd
