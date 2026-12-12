import OMAStatements.S_mo_435361

-- With u = x₁ - p₁, v = x₂ - p₂ the difference of the two moments is
-- cos 2θ · ∫(v² - u²) - 2 sin 2θ · ∫ u v, which takes opposite values at θ = 0 and θ = π/2,
-- so it vanishes somewhere in between (intermediate value theorem).

open Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_435361.main := by
  intro C _ hb p _
  have hint : ∀ g : ℝ × ℝ → ℝ, Continuous g → IntegrableOn g C := by
    intro g hg
    exact (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  set D : ℝ := ∫ x in C, ((x.2 - p.2) ^ 2 - (x.1 - p.1) ^ 2) with hD
  set E : ℝ := ∫ x in C, ((x.1 - p.1) * (x.2 - p.2)) with hE
  have key : ∀ θ : ℝ,
      (∫ x in C, ((x.2 - p.2) * cos θ - (x.1 - p.1) * sin θ) ^ 2) -
        (∫ x in C, ((x.2 - p.2) * cos (θ + π / 2) - (x.1 - p.1) * sin (θ + π / 2)) ^ 2) =
        cos (2 * θ) * D - 2 * sin (2 * θ) * E := by
    intro θ
    rw [← integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop)), hD, hE,
      ← integral_const_mul, ← integral_const_mul, ← integral_sub (hint _ (by fun_prop))
        (hint _ (by fun_prop))]
    congr 1
    ext x
    rw [cos_add_pi_div_two, sin_add_pi_div_two, cos_two_mul, sin_two_mul]
    have := sin_sq_add_cos_sq θ
    nlinarith [this]
  have hcont : Continuous fun θ : ℝ => cos (2 * θ) * D - 2 * sin (2 * θ) * E := by fun_prop
  have between := intermediate_value_uIcc (a := (0 : ℝ)) (b := π/2) hcont.continuousOn
  obtain ⟨θ, -, hθ⟩ := between (show (0 : ℝ) ∈ _ from by
    simp only [Set.mem_uIcc, mul_zero, cos_zero, one_mul, sin_zero, zero_mul, sub_zero,
      show 2 * (π / 2) = π by ring, cos_pi, sin_pi, neg_mul]
    rcases le_total 0 D with hd|hd
    · exact Or.inr ⟨by linarith, hd⟩
    · exact Or.inl ⟨hd, by linarith⟩)
  exact ⟨θ, sub_eq_zero.mp ((key θ).trans hθ)⟩
