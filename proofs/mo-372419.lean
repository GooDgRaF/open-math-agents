import OMAStatements.S_mo_372419

/-!
Statement by @artnoage (#46836), first proof by @Solfanbtc (#51091).
We adapt Henno Brandsma's example (https://math.stackexchange.com/questions/3003649)
by taking both open half-planes together with the rational points on their common boundary.
-/

open Set Topology TopologicalSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372419.main) := by
  intro claim
  let U : Set (ℝ × ℝ) := Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)
  let X := U ∪ range (fun q : ℚ => ((q : ℝ), (0 : ℝ)))
  have ho : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  have hd : Dense U := (dense_compl_singleton 0).preimage isOpenMap_snd

  -- Lift the dense open sets to the plane, then intersect off the axis.
  have hb : BaireSpace X := by
    constructor
    intro f hof hdf
    have hX : Dense X := hd.mono subset_union_left
    choose g hg dg eg using fun n => exists_open_dense_of_open_dense_subtype hX (hof n) (hdf n)
    have hi := hd.inter_of_isOpen_left (dense_iInter_of_isOpen_nat hg dg) ho
    have hs : U ∩ ⋂ n, g n ⊆ ((↑) : X → ℝ × ℝ) '' ⋂ n, f n := by
      rintro p ⟨hp, h⟩
      refine ⟨⟨p, Or.inl hp⟩, mem_iInter.mpr (fun n => ?_), rfl⟩
      rw [← eg n]
      exact mem_iInter.mp h n
    exact Subtype.dense_iff.mpr fun p _ => (hi.mono hs) p

  -- The rational axis is a closed copy of the rationals.
  have : IsCompletelyMetrizableSpace X := ⟨claim X inferInstance hb⟩
  let i : ℚ → X := fun q => ⟨((q : ℝ), 0), Or.inr ⟨q, rfl⟩⟩
  have hi : IsClosedEmbedding i := by
    refine ⟨((isEmbedding_prodMkLeft (0 : ℝ)).comp Rat.isEmbedding_coe_real).codRestrict X
      (fun q => Or.inr ⟨q, rfl⟩), ?_⟩
    have hr : range i = {p : X | p.val.2 = 0} := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        rfl
      · intro hp
        rcases p.2 with h | ⟨q, hq⟩
        · exact False.elim (h hp)
        · exact ⟨q, Subtype.ext hq⟩
    rw [hr]
    exact isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have := hi.IsCompletelyMetrizableSpace
  obtain ⟨q, hq⟩ := (dense_iInter_of_isOpen (fun q : ℚ => isOpen_compl_singleton (x := q))
    (fun q => dense_compl_singleton q)).nonempty
  exact mem_iInter.mp hq q rfl
