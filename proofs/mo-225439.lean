import OMAStatements.S_mo_225439

/-!
Statement by @AkiRA-COM-FP (#13722). The triangle is from @Genbox (#30573).
Earlier shortenings by @596050 (#42617), @umarsxlim (#60392), and @AhmAbd (#243990).
-/

open Set Matrix OMA.S_mo_225439

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225439.main) := by
  classical
  intro claim
  let p : Fin 3 → ℝ := ![2/3, 1/3, 0]
  let a : Fin 3 → ℝ := ![1, 0, 0]
  let b : Fin 3 → ℝ := ![0, 0, 1]
  let S : Finset (Fin 3 → ℝ) := {p, a, b}
  let H := convexHull ℝ (S : Set (Fin 3 → ℝ))
  have hs : H ⊆ stdSimplex ℝ (Fin 3) := by
    refine convexHull_min ?_ (convex_stdSimplex ℝ _)
    norm_num [S, insert_subset_iff, stdSimplex, Fin.forall_fin_succ, Fin.sum_univ_three,
      cons_val_two, p, a, b]
  have hp : p ∈ H.extremePoints ℝ := by
    by_contra h
    -- Without p, every extreme point lies on x 1 = 0, so the whole triangle does.
    have he : H.extremePoints ℝ ⊆ {x | x 1 = 0} := by
      intro x hx
      have hxs : x ∈ S := extremePoints_convexHull_subset hx
      simp [S] at hxs
      rcases hxs with rfl | rfl | rfl
      · contradiction
      · rfl
      · rfl
    have hz : H ⊆ {x | x 1 = 0} := by
      unfold H
      rw [← closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
        (convex_convexHull ℝ _)]
      refine closure_minimal (convexHull_min he ?_) (isClosed_eq (continuous_apply 1) continuous_const)
      exact convex_hyperplane (LinearMap.proj (1 : Fin 3)).isLinear 0
    have : p 1 = 0 := hz (subset_convexHull ℝ _ (by simp [S]))
    norm_num [p] at this
  rcases claim 3 S hs p hp with h | h
  · specialize h a (subset_convexHull ℝ _ (by simp [S]))
    norm_num [p, a, dotProduct, Fin.sum_univ_three, cons_val_two] at h
  · specialize h b (subset_convexHull ℝ _ (by simp [S]))
    norm_num [p, b, dotProduct, Fin.sum_univ_three, cons_val_two] at h
