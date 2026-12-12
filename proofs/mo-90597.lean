import OMAStatements.S_mo_90597

open OMA.S_mo_90597

theorem OMA.solution : type_of% @OMA.S_mo_90597.main := by
  have hF (x) : objective x = 2 + 6 * x ^ 4 := by unfold objective divergence; ring
  have hstrict := Even.strictConvexOn_pow (by decide : Even 4) (by decide)
  refine ⟨hstrict, ⟨convex_univ, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy a b ha hb hab
    have h := hstrict.2 hx hy hxy ha hb hab
    simp only [hF, smul_eq_mul] at h ⊢
    nlinarith only [h, hab]
  · intro x hx
    simp only [hF, zero_pow (by decide : 4 ≠ 0), mul_zero, add_lt_add_iff_left]
    positivity
  · norm_num [divergence]
  · norm_num [divergence]
  · have hDeriv : deriv objective = fun x => 24 * x ^ 3 := funext fun x => by
      convert (((hasDerivAt_pow 4 x).const_mul 6).const_add 2).deriv using 1
      · congr 1
        funext z
        exact hF z
      · ring
    rw [hDeriv]
    simp
  · intro r m hr hm hstrong
    -- The midpoint of ±e violates convexity after subtracting the quadratic term.
    obtain ⟨e, he, h⟩ := exists_between (lt_min hr (Real.sqrt_pos.2 (show 0 < m / 12 by positivity)))
    obtain ⟨her, hem⟩ := lt_min_iff.mp h
    have hx : e ∈ Set.Ioo (-r) r := ⟨by linarith, her⟩
    have hy : -e ∈ Set.Ioo (-r) r := ⟨neg_lt_neg her, by linarith⟩
    have mid := (strongConvexOn_iff_convex.mp hstrong).2 hx hy
      (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, hF, Real.norm_eq_abs, sq_abs] at mid
    have hsq := (Real.lt_sqrt he.le).mp hem
    nlinarith only [mid, mul_lt_mul_of_pos_right hsq (sq_pos_of_pos he)]
