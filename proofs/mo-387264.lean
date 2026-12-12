import OMAStatements.S_mo_387264

/-!
Fedor Petrov's argument at https://mathoverflow.net/questions/387264 uses
Erdős–Ko–Rado on each layer. A star attains every layer bound at once.
Statement by @caa1982 (#56875), direct proof by @SulkBash (#58657).
See also the reduction by @Ciphore (#105309) and its proofs by @Briggs599 (#247411, #247414).
-/

open OMA.S_mo_387264 Finset

theorem OMA.solution : type_of% @OMA.S_mo_387264.main := by
  intro n k hnk
  by_cases hk : k = 0
  · subst k
    refine ⟨⟨{∅}, by simp [feasible], by simp [bound]⟩, ?_⟩
    rintro _ ⟨G, hG, rfl⟩
    have h : G ⊆ {∅} := by
      intro A hA
      simpa using hG.1 A hA
    simpa [bound] using card_le_card h

  let z : Fin n := ⟨0, by omega⟩
  let F := univ.filter fun A : Finset (Fin n) => z ∈ A ∧ A.card ≤ k
  have hm {A} : A ∈ F ↔ z ∈ A ∧ A.card ≤ k := by simp [F]
  have hf : F.card = bound n k := by
    rw [bound, if_neg hk, card_eq_sum_card_fiberwise (f := card) (t := Icc 1 k)]
    · refine sum_congr rfl fun r hr => ?_
      obtain ⟨hr₁, hrk⟩ := mem_Icc.mp hr
      have hc := card_filter_powersetCard_subset {z} univ r (subset_univ _) (by simpa using hr₁)
      simp only [card_singleton, card_univ, Fintype.card_fin] at hc
      rw [← hc]
      congr 1
      ext A
      simp [hm]
      grind
    · intro A hA
      exact mem_Icc.mpr ⟨card_pos.mpr ⟨z, (hm.mp hA).1⟩, (hm.mp hA).2⟩

  rw [← hf]
  refine ⟨⟨F, ⟨fun _ h => (hm.mp h).2, ?_⟩, rfl⟩, ?_⟩
  · exact fun _ ha _ hb _ hd => disjoint_left.mp hd (hm.mp ha).1 (hm.mp hb).1
  rintro _ ⟨G, ⟨hs, hp⟩, rfl⟩
  by_cases he : ∅ ∈ G
  · have h : G ⊆ {∅} := by
      intro A hA
      rw [mem_singleton]
      by_contra hn
      exact hp hA he hn (disjoint_empty_right A)
    apply (card_le_card h).trans
    rw [card_singleton]
    exact card_pos.mpr ⟨{z}, by simp [F, Nat.one_le_iff_ne_zero, hk]⟩

  -- With the empty set excluded, self-intersection also holds.
  have hi : (G : Set (Finset (Fin n))).Intersecting := by
    intro A hA B hB
    by_cases hab : A = B
    · subst B
      exact fun hd => he (((disjoint_self_iff_empty A).mp hd) ▸ hA)
    exact hp hA hB hab
  rw [hf, bound, if_neg hk, card_eq_sum_card_fiberwise (f := card) (t := Icc 1 k)]
  · refine sum_le_sum fun r hr => erdos_ko_rado ?_ sized_slice ?_
    · exact hi.mono (fun _ h => (mem_filter.mp h).1)
    · have := (mem_Icc.mp hr).2
      omega
  · intro A hA
    exact mem_Icc.mpr ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (hi.ne_bot hA)), hs _ hA⟩
