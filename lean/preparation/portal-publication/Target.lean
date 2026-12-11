import Mathlib

def wishpool_target_prop : Prop :=
  let theta : PowerSeries ℤ :=
    PowerSeries.mk fun n =>
      letI : Decidable (IsSquare n) := Classical.propDecidable (IsSquare n)
      if n = 0 then 1 else if IsSquare n then 2 else 0
  let definesSeries : PowerSeries ℤ → Prop := fun A =>
    PowerSeries.constantCoeff A = 1 ∧
      A.subst (PowerSeries.X * PowerSeries.invOfUnit A 1) = theta
  (∃! A : PowerSeries ℤ, definesSeries A) ∧
    ∀ A : PowerSeries ℤ, definesSeries A →
      IsLUB {r : ℝ | 0 ≤ r ∧
        Summable (fun n : ℕ => |((PowerSeries.coeff n A : ℤ) : ℝ)| * r ^ n)} 0
