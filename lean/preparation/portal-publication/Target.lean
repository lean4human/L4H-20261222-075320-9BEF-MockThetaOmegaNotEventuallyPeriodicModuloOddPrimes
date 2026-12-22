import Mathlib

open PowerSeries

/-- The product of the factors `1 + q ^ (a + 2 * j)` over `j < n`, the q-Pochhammer symbol
`(-q ^ a; q ^ 2)_n` as an integer power series. -/
noncomputable def plusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 + X ^ (a + 2 * j))

/-- The product of the factors `1 - q ^ (a + 2 * j)` over `j < n`, the q-Pochhammer symbol
`(q ^ a; q ^ 2)_n` as an integer power series. -/
noncomputable def minusPoch (a n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - X ^ (a + 2 * j))

/-- The inverse of an integer power series whose coefficient of degree zero is one. -/
noncomputable def invOne (f : PowerSeries ℤ) : PowerSeries ℤ :=
  invOfUnit f 1

/-- A sequence of integers is eventually periodic modulo `m` with a period `T ≥ 1`: some `N₀`
satisfies `a (n + T) ≡ a n [ZMOD m]` for every `n ≥ N₀`. -/
def EventuallyPeriodicMod (a : ℕ → ℤ) (m : ℤ) : Prop :=
  ∃ T N₀ : ℕ, 1 ≤ T ∧ ∀ n : ℕ, N₀ ≤ n → a (n + T) ≡ a n [ZMOD m]

/-- The summand `q ^ (2n(n+1)) / ((q; q ^ 2)_(n+1)) ^ 2` of Ramanujan's third-order mock theta
function omega. -/
noncomputable def omegaTerm (n : ℕ) : PowerSeries ℤ :=
  X ^ (2 * n * (n + 1)) * invOne (minusPoch 1 (n + 1)) ^ 2

/-- Ramanujan's mock theta function omega, the sum of `omegaTerm n` over all `n ≥ 0`, given
coefficientwise: a summand with `n > N` has no term of degree at most `N`. -/
noncomputable def mockOmega : PowerSeries ℤ :=
  PowerSeries.mk fun N => ∑ n ∈ Finset.range (N + 1), coeff N (omegaTerm n)

/-- The coefficient of `q ^ m` in `q * omega(q)`. -/
noncomputable def qOmegaCoeff (m : ℕ) : ℤ :=
  coeff m (X * mockOmega)

/-- Conjecture 1 of the selected edition: for every odd prime `p`, the coefficients of
`q * omega(q)` are not eventually periodic modulo `p`. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ EventuallyPeriodicMod qOmegaCoeff p
