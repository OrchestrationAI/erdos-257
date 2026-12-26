module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public section

/- Growing prime-factor bounds with a small radix. C. M. Hong, doi:10.5281/zenodo.25645461. -/
open Real Filter
open scoped Classical
namespace Hong257

theorem restricted_support {A : Set ℕ} {b : ℕ} {c : ℝ} (hi : A.Infinite) (h0 : 0 ∉ A) (hb : 2 ≤ b)
    (hc : 0 < c) (hlt : c < √(2 / log 2))
    (h : ∀ᶠ d : ℕ in atTop, d ∈ A → (d.primeFactors.card:ℝ) ≤ c*√(log (log (log d)))) :
    Irrational (∑' d : ℕ, if d ∈ A then 1 / ((b:ℝ)^d-1) else 0) :=
  by sorry

end Hong257
