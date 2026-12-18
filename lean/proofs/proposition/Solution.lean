import Target

private theorem pinn_sum_le_value (digits : List Nat) :
    digits.sum ≤ Nat.ofDigits 10 digits := by
  induction digits with
  | nil =>
    simp [Nat.ofDigits]
  | cons digit rest ih =>
    rw [List.sum_cons, Nat.ofDigits_cons]
    omega

private theorem pinn_sum_pos_of_last_ne_zero (digit : Nat) (rest : List Nat)
    (leading_ne_zero : (digit :: rest).getLast (by simp) ≠ 0) :
    0 < (digit :: rest).sum := by
  induction rest generalizing digit with
  | nil =>
    change digit ≠ 0 at leading_ne_zero
    simpa [List.sum_cons] using Nat.pos_of_ne_zero leading_ne_zero
  | cons next rest ih =>
    have tail_leading_ne_zero : (next :: rest).getLast (by simp) ≠ 0 := by
      exact leading_ne_zero
    have tail_sum_pos : 0 < (next :: rest).sum := ih next tail_leading_ne_zero
    rw [List.sum_cons]
    omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  rintro ⟨⟨digits, nonempty, leading_ne_zero, _digit_lt_ten, divides_permutations⟩,
    prime, distinct⟩
  cases digits with
  | nil =>
    exact nonempty rfl
  | cons units rest =>
    cases rest with
    | nil =>
      obtain ⟨a, ha, b, hb, different⟩ := distinct
      have a_eq_units : a = units := by simpa using ha
      have b_eq_units : b = units := by simpa using hb
      exact different (a_eq_units.trans b_eq_units.symm)
    | cons tens rest =>
      have tail_leading_ne_zero : (tens :: rest).getLast (by simp) ≠ 0 := by
        exact leading_ne_zero
      have tail_sum_pos : 0 < (tens :: rest).sum :=
        pinn_sum_pos_of_last_ne_zero tens rest tail_leading_ne_zero
      have tail_sum_le : (tens :: rest).sum ≤ Nat.ofDigits 10 (tens :: rest) :=
        pinn_sum_le_value (tens :: rest)
      have tail_value_pos : 0 < Nat.ofDigits 10 (tens :: rest) :=
        lt_of_lt_of_le tail_sum_pos tail_sum_le

      have sum_lt_value :
          (units :: tens :: rest).sum < Nat.ofDigits 10 (units :: tens :: rest) := by
        rw [List.sum_cons, Nat.ofDigits_cons]
        omega
      have sum_dvd_value :
          (units :: tens :: rest).sum ∣ Nat.ofDigits 10 (units :: tens :: rest) :=
        divides_permutations _ (List.Perm.refl _)
      have sum_eq_one : (units :: tens :: rest).sum = 1 := by
        rcases (Nat.dvd_prime prime).mp sum_dvd_value with one | equal
        · exact one
        · exact (ne_of_lt sum_lt_value equal).elim
      have units_eq_zero : units = 0 := by
        rw [List.sum_cons] at sum_eq_one
        omega

      have value_eq :
          Nat.ofDigits 10 (units :: tens :: rest) = 10 * Nat.ofDigits 10 (tens :: rest) := by
        rw [Nat.ofDigits_cons, units_eq_zero, Nat.zero_add]
      have ten_dvd_value : 10 ∣ Nat.ofDigits 10 (units :: tens :: rest) :=
        ⟨Nat.ofDigits 10 (tens :: rest), value_eq⟩
      have two_dvd_value : 2 ∣ Nat.ofDigits 10 (units :: tens :: rest) :=
        (show (2 : Nat) ∣ 10 by decide).trans ten_dvd_value
      have value_ge_ten : 10 ≤ Nat.ofDigits 10 (units :: tens :: rest) := by
        calc
          10 = 10 * 1 := by decide
          _ ≤ 10 * Nat.ofDigits 10 (tens :: rest) :=
            Nat.mul_le_mul_left 10 (Nat.succ_le_of_lt tail_value_pos)
          _ = Nat.ofDigits 10 (units :: tens :: rest) := value_eq.symm
      rcases (Nat.dvd_prime prime).mp two_dvd_value with one | equal
      · exact (show (2 : Nat) ≠ 1 by decide) one
      · rw [← equal] at value_ge_ten
        exact (show ¬ (10 : Nat) ≤ 2 by decide) value_ge_ten
