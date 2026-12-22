import Target
import OmegaFinish

/- Andrews and El Bachraoui, arXiv:2612.08279v1, Conjecture 1.
Watson's Appell--Lerch formula is proved by finite partial fractions.
The signed divisor evaluation uses the approach of Gaurang Kumar,
doi:10.5281/zenodo.25150413. We compare two different central rows,
using close congruent primes instead of primes in short intervals. -/

open PowerSeries OmegaOdd Finset

private theorem original_term (i : ℕ) : wterm i = X * omegaTerm i := by
  unfold wterm omegaTerm invOne minusPoch
  rw [recip_odd, pow_succ', mul_assoc]

private theorem original_series : X * mockOmega = ws := by
  ext n
  cases n with
  | zero =>
    rw [ws,coeff_mk,sum_range_one,original_term]
    simp
  | succ n =>
    rw [coeff_succ_X_mul,mockOmega,coeff_mk,ws,coeff_mk,sum_range_succ _ (n+1)]
    have z : coeff (n+1) (wterm (n+1)) = 0 := by
      have lt : n+1 < 2*(n+1)*(n+1+1)+1 := by
        have h := Nat.le_mul_of_pos_right (2*(n+1)) (show 0 < n+1+1 by omega)
        omega
      rw [wterm,coeff_X_pow_mul',ite_eq_right (not_le.mpr lt)]
    rw [z,add_zero]
    apply sum_congr rfl
    intro i _
    rw [original_term,coeff_succ_X_mul]

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp odd h
  obtain ⟨T,N,pos,period⟩ := h
  apply never p T N hp odd pos
  intro n hn
  rw [← original_series]
  exact period n hn
