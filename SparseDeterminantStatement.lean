module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Solution-side copy of the three constants used by the Challenge statements.
The definitions are identical to those in `Challenge.lean`; Comparator checks
that they agree.
-/

@[expose] public section

namespace SparseDeterminant

/-- The constant `γ_r = (v/t - log (R/t)) / v²` with `t = r - 1`, `R = r²` and
`v = R - t = r² - r + 1`. It is the leading coefficient of the quadratic that
agrees with `log` to first order at `t` and to zeroth order at `R`. For `r > 1`
the logarithm of the quotient is written as a difference of logarithms. -/
noncomputable def gamma (r : ℝ) : ℝ :=
  ((r ^ 2 - (r - 1)) / (r - 1) - (Real.log (r ^ 2) - Real.log (r - 1))) / (r ^ 2 - (r - 1)) ^ 2

/-- The constant `α_r = 1/r - 1/(2(r-1)) + (r - 1/2) γ_r`: the exponential price
of one additional one in the all-count bound. -/
noncomputable def slope (r : ℝ) : ℝ :=
  1 / r - 1 / (2 * (r - 1)) + (r - 1 / 2) * gamma r

/-- The exponential rate `ℓ_r = (log r + ((v-1)/2) log (r-1)) / v` with
`v = r² - r + 1`; that is, `ℓ_r = (log D_r) / v` for `D_r = r (r-1)^((v-1)/2)`. -/
noncomputable def rate (r : ℝ) : ℝ :=
  (Real.log r + (r ^ 2 - r) / 2 * Real.log (r - 1)) / (r ^ 2 - r + 1)

end SparseDeterminant
