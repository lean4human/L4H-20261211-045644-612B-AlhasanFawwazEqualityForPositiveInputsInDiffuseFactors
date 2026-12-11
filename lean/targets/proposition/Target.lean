import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    let Operator := H →L[ℂ] H
    ∀ (M : Set Operator) (trace : Operator → ℂ),
      let adjoint (x : Operator) : Operator := ContinuousLinearMap.adjoint x
      let positive (x : Operator) : Prop := ∃ y ∈ M, x = adjoint y * y
      let projection (p : Operator) : Prop := p ∈ M ∧ adjoint p = p ∧ p * p = p
      let upperBound (S : Set Operator) (x : Operator) : Prop :=
        x ∈ M ∧ ∀ a ∈ S, positive (x - a)
      (1 : Operator) ∈ M →
      (∀ x ∈ M, adjoint x ∈ M) →
      (∀ (z : ℂ) (x : Operator), x ∈ M → z • x ∈ M) →
      (∀ x ∈ M, ∀ y ∈ M, x + y ∈ M ∧ x * y ∈ M) →
      (∀ x : Operator,
        (∀ (n : ℕ) (u v : Fin n → H) (ε : ℝ), 0 < ε →
          ∃ y ∈ M, ∀ j : Fin n,
            ‖@Inner.inner ℂ H _ ((y - x) (u j)) (v j)‖ < ε) →
        x ∈ M) →
      (∀ x ∈ M, (∀ y ∈ M, x * y = y * x) → ∃ z : ℂ, x = z • (1 : Operator)) →
      (∀ p : Operator, projection p → p ≠ 0 →
        ∃ q : Operator, projection q ∧ q ≠ 0 ∧ q ≠ p ∧ p * q = q) →
      trace 1 = 1 →
      (∀ (z : ℂ) (x : Operator), x ∈ M → trace (z • x) = z * trace x) →
      (∀ x ∈ M, ∀ y ∈ M,
        trace (x + y) = trace x + trace y ∧ trace (x * y) = trace (y * x)) →
      (∀ x : Operator, positive x →
        (trace x).im = 0 ∧ 0 ≤ (trace x).re ∧ (x ≠ 0 → 0 < (trace x).re)) →
      (∀ (S : Set Operator) (x : Operator), S.Nonempty →
        (∀ a ∈ S, positive a) →
        (∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, positive (c - a) ∧ positive (c - b)) →
        upperBound S x →
        (∀ y : Operator, upperBound S y → positive (y - x)) →
        IsLUB (Set.image (fun a : Operator => (trace a).re) S) (trace x).re) →
      ∀ (density inverse : Operator), positive density → inverse ∈ M →
        density * inverse = 1 → inverse * density = 1 →
        let kappa : ℝ := ‖density‖ * ‖inverse‖
        let quotientValues : Set ℝ :=
          {r | ∃ A B modulus : Operator,
            let X := A + Complex.I • B
            positive A ∧ positive B ∧ positive modulus ∧ X ≠ 0 ∧
              modulus * modulus = adjoint X * X ∧
              0 < (trace (density * modulus)).re ∧
              r = (trace (density * A)).re / (trace (density * modulus)).re}
        IsLUB quotientValues ((kappa + 1) / (2 * Real.sqrt kappa))
