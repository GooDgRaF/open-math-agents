import OMAStatements.S_oeis_a343009

-- OEIS A343009, Thomas Ordowski. Proof recorded by Jianing Song (2022).
-- This shortens @justusklocke-cloud's Lean argument. The last geometric
-- summand alone exceeds both factors in the difference of squares.

open Finset OMA.S_oeis_a343009

theorem OMA.solution : type_of% @OMA.S_oeis_a343009.main := by
  intro n hn
  have h₂ : 2 ≤ n ^ 2 := by nlinarith
  have hsum : a n = ∑ i ∈ range n, (n ^ 2) ^ i := by
    rw [a, if_neg (by omega), Nat.geomSum_eq h₂, pow_mul]
  have hd : a n ∣ n ^ (2 * n) - 1 := by
    rw [hsum, pow_mul, Nat.geomSum_eq h₂]
    exact Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one _ _)
  have hx : 1 < n ^ n := Nat.one_lt_pow (by omega) (by omega)
  have hb : n ^ n + 1 < a n := by
    rw [hsum]
    calc
      _ < n ^ (n + 1) := by rw [pow_succ]; nlinarith
      _ ≤ n ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (n ^ 2) ^ (n - 1) := pow_mul _ _ _
      _ ≤ _ := single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  refine ⟨hd.trans (Nat.pow_sub_one_dvd_pow_sub_one n ?_), ?_, by omega⟩
  · have h := geom_sum_succ (x := n ^ 2) (n := n - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    rw [hsum, h, Nat.add_sub_cancel, pow_two, mul_assoc, mul_comm 2]
    apply mul_dvd_mul_left
    rw [← even_iff_two_dvd]
    rcases Nat.even_or_odd n with he | ho
    · exact he.mul_right _
    apply Even.mul_left
    rw [Nat.even_iff, sum_nat_mod]
    have hp : ∀ i : ℕ, (n * n) ^ i % 2 = 1 := fun _ => Nat.odd_iff.mp (ho.mul ho).pow
    simp only [hp, sum_const, card_range, smul_eq_mul, mul_one]
    have := Nat.odd_iff.mp ho
    omega
  · intro hp
    have h : a n ∣ (n ^ n + 1) * (n ^ n - 1) := by
      rw [← Nat.sq_sub_sq, one_pow, ← pow_mul, mul_comm n 2]
      exact hd
    rcases hp.dvd_mul.mp h with h | h <;> have := Nat.le_of_dvd (by omega) h <;> omega
