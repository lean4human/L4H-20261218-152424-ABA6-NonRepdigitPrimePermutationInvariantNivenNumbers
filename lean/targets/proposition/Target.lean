import Mathlib

/-- Decimal digits are stored least significant first, as in `Nat.ofDigits`.
The original digits represent a positive integer in standard decimal form.
Removing leading zeros from a permutation preserves its value and digit sum. -/
structure DecimalPINN where
  digits : List Nat
  nonempty : digits ≠ []
  leading_ne_zero : digits.getLast nonempty ≠ 0
  digit_lt_ten : ∀ x ∈ digits, x < 10
  permutation_divisibility :
    ∀ e : List Nat, e.Perm digits → digits.sum ∣ Nat.ofDigits 10 e

/-- Wu and Lou, Question 6, first sentence: existence of a non-repdigit prime PINN. -/
def wishpool_target_prop : Prop :=
  ∃ d : DecimalPINN,
    Nat.Prime (Nat.ofDigits 10 d.digits) ∧
      (∃ a ∈ d.digits, ∃ b ∈ d.digits, a ≠ b)
