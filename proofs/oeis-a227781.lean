import OMAStatements.S_oeis_a227781

-- OEIS A227781 (Charles R Greathouse IV).
-- This shortens @AlfredMelson's proof in PR #25900. The same pair of
-- integers gives two squares modulo n and three squares modulo 2*n.

open OMA.S_oeis_a227781

private lemma pair (n : ℕ) (hn : 0 < n) (h : ¬ 4 ∣ n) :
    ∃ x y : ℤ, (n : ℤ) ∣ x ^ 2 + y ^ 2 + 1 := by
  -- Dirichlet gives a prime equal to 1 modulo 4 and to -1 modulo n.
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k * n - 1) % 4 = 1 := by
    by_cases he : n % 2 = 0
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
  let r : ℤ := k * n - 1
  have hr : r % 4 = 1 := hk
  have h₄ : IsCoprime r 4 := ⟨1, -(r / 4), by omega⟩
  have hn' : IsCoprime r (n : ℤ) := ⟨-1, k, by dsimp [r]; ring⟩
  obtain ⟨p, _, hp, he⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (q := 4 * n)
    (a := r) (by positivity) (by exact_mod_cast h₄.mul_right hn')
  push_cast at he
  have hp₄ : (p : ℤ) % 4 = r % 4 := he.of_dvd (dvd_mul_right _ _)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp he.symm
  refine ⟨x, y, 4 * v + k, ?_⟩
  rw [show (x : ℤ) ^ 2 + y ^ 2 = p by exact_mod_cast hxy]
  dsimp [r] at hv
  linear_combination hv

private lemma lower {n k : ℕ} (hn : 4 ∣ n) (hr : Represents n k) :
    3 ≤ k ∧ (8 ∣ n → 4 ≤ k) := by
  have sq (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
    rw [pow_two, Int.mul_emod]
    have h₀ : 0 ≤ x % 8 := by omega
    have h₈ : x % 8 < 8 := by omega
    interval_cases x % 8 <;> decide
  obtain ⟨xs, rfl, h⟩ := hr
  have d := dvd_trans (show (4 : ℤ) ∣ n by exact_mod_cast hn) h
  match xs with
  | [] => simp at d
  | [x] =>
    simp at d
    have := sq x
    omega
  | [x, y] =>
    simp at d
    have hx := sq x
    have hy := sq y
    omega
  | [x, y, z] =>
    refine ⟨le_rfl, fun h₈ => ?_⟩
    have e := dvd_trans (show (8 : ℤ) ∣ n by exact_mod_cast h₈) h
    simp at e
    have hx := sq x
    have hy := sq y
    have hz := sq z
    omega
  | _ :: _ :: _ :: _ :: _ => simp

theorem OMA.solution : type_of% @OMA.S_oeis_a227781.main := by
  intro n hn
  by_cases h : 4 ∣ n
  · by_cases h₈ : 8 ∣ n
    · have least : IsLeast {k | Represents n k} 4 := by
        obtain ⟨a, b, c, d, hs⟩ := Nat.sum_four_squares (n - 1)
        refine ⟨⟨[a, b, c, d], rfl, ?_⟩, fun k hk => (lower h hk).2 h₈⟩
        simp [← add_assoc]
        exact_mod_cast (show n ∣ a^2+b^2+c^2+d^2+1 by rw [hs, Nat.sub_add_cancel hn])
      exact ⟨iff_of_true least h₈,
        iff_of_false (fun l => by have := least.unique l; omega) (by omega)⟩
    · have least : IsLeast {k | Represents n k} 3 := by
        obtain ⟨x, y, v, hv⟩ := pair (n / 2) (by omega) (by omega)
        refine ⟨⟨[x+y, x-y, 1], rfl, v, ?_⟩, fun k hk => (lower h hk).1⟩
        simp
        rw [show (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) by omega]
        linear_combination 2 * hv
      exact ⟨iff_of_false (fun l => by have := least.unique l; omega) h₈,
        iff_of_true least (by omega)⟩
  · obtain ⟨x, y, hxy⟩ := pair n hn h
    have two : Represents n 2 := ⟨[x, y], rfl, by simpa using hxy⟩
    constructor <;> apply iff_of_false _ (by omega) <;> intro l <;>
      have := l.2 two <;> omega
