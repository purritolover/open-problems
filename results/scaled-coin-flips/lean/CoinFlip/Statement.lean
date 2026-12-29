import Mathlib

open MeasureTheory ProbabilityTheory Polynomial

/-- `X 0, …, X (n-1)` are independent coin flips on `(Ω, P)`: each `X i` is `0` or `1`,
and equals `1` with probability `p i`. -/
structure IsCoins {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (p : Fin n → ℝ) (X : Fin n → Ω → ℕ) : Prop where
  measurable : ∀ i, Measurable (X i)
  indep : iIndepFun X P
  zero_or_one : ∀ i ω, X i ω = 0 ∨ X i ω = 1
  prob : ∀ i, P.real {ω | X i ω = 1} = p i

/-- Question 3 of Ghosh, Liggett and Pemantle (arXiv 1607.03036), for every ratio `a ∈ [0,1]`.
There is one constant `C` such that for every sum of independent coin flips, with any number of
coins and any biases, there are a second family of independent coin flips and a joint realisation
of both families in which the second sum is always within `C` of `a` times the first. -/
def CoinFlipStatement : Prop :=
  ∃ C : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    ∃ (m : ℕ) (q : Fin m → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : Fin n → Ω → ℕ) (Y : Fin m → Ω → ℕ),
      IsCoins P p X ∧ IsCoins P q Y ∧
      ∀ ω, |((∑ i, Y i ω : ℕ) : ℝ) - a * ((∑ i, X i ω : ℕ) : ℝ)| ≤ C

/-- `f` is the generating polynomial of a random variable with values in `{0,1,2,…}`, and it is
real stable: it has no zero in the open upper half plane. -/
structure IsStableGen (f : ℝ[X]) : Prop where
  nonneg : ∀ k, 0 ≤ f.coeff k
  total : f.eval 1 = 1
  stable : ∀ z : ℂ, 0 < z.im → aeval z f ≠ 0

/-- Question 3 of Ghosh, Liggett and Pemantle in its original wording ("`O(1)` stable
multiplication by `a`"): every `X` with a real stable generating polynomial can be coupled to a `Y`
with a real stable generating polynomial so that `|Y - a X| ≤ C`, where `C` depends on nothing. -/
def StableMultiplicationStatement : Prop :=
  ∃ C : ℝ, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ f : ℝ[X], IsStableGen f →
    ∃ g : ℝ[X], IsStableGen g ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X Y : Ω → ℕ), Measurable X ∧ Measurable Y ∧
        (∀ k, P.real {ω | X ω = k} = f.coeff k) ∧ (∀ k, P.real {ω | Y ω = k} = g.coeff k) ∧
        ∀ ω, |(Y ω : ℝ) - a * (X ω : ℝ)| ≤ C
