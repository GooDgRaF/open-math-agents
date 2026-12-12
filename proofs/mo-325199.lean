import OMAStatements.S_mo_325199

open Set

theorem OMA.solution : type_of% @OMA.S_mo_325199.main := by
  intro n f hf _ _
  constructor
  · intro hflat c z hz
    change f z = c at hz
    refine mem_extremePoints_iff_left.mpr ⟨hz.le, ?_⟩
    intro x hx y hy hxy
    change f x ≤ c at hx
    change f y ≤ c at hy
    by_contra hne
    -- Every w between x and z attains the same level, since z lies between w and y.
    have level (w) (hw : w ∈ segment ℝ x z) : f w = c := by
      have le := (hf.le_on_segment (mem_univ x) (mem_univ z) hw).trans (max_le hx hz.le)
      by_cases e : w = z
      · exact e ▸ hz
      have hzy : y ≠ z := by
        rintro rfl
        exact hne (right_mem_openSegment_iff.mp hxy)
      have seg := (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ x y hxy)).trans_left_right
        (mem_segment_iff_wbtw.mp hw)
      obtain ⟨a,b,ha,hb,hab,r⟩ := mem_openSegment_of_ne_left_right e hzy seg.mem_segment
      have t := hf.2 (mem_univ w) (mem_univ y) ha.le hb.le hab
      rw [r, hz, smul_eq_mul, smul_eq_mul] at t
      apply le.antisymm
      by_contra! hlt
      linarith only [t, mul_le_mul_of_nonneg_left hy hb.le, congrArg (· * c) hab,
        mul_lt_mul_of_pos_left hlt ha]
    exact hflat x z hne fun w hw => (level w hw).trans (level x (left_mem_segment ..)).symm
  · intro hext x y hxy hconst
    have h := midpoint_mem_openSegment (𝕜 := ℝ) x y
    have hz := hext (f x) (hconst _ (openSegment_subset_segment ℝ x y h))
    have e := (mem_extremePoints.mp hz).2 x (show f x ≤ f x from le_rfl) y (hconst y (right_mem_segment ..)).le h
    exact hxy (e.1.trans e.2.symm)
