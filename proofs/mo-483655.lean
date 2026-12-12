import OMAStatements.S_mo_483655

-- Problem: Disjoint touching bodies of constant width
-- Credit: @GooDgRaF
-- Finite seeds: @davidNbreslauer. Point test and support argument: @sturdy4days.
-- uses note #837131
-- uses note #2384540

open OMA.S_mo_483655
open scoped RealInnerProductSpace

namespace Packing483655
variable {d n : ℕ}

def Small (K : Set (Space d)) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1

lemma unitVector (hd : 0 < d) : ∃ u : Space d, ‖u‖ = 1 := by
  exact ⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), by simp⟩

lemma maximalSmall (S : Set (Space d)) (hs : Small S) :
    ∃ K : Set (Space d), S ⊆ K ∧ Small K ∧
      ∀ x, (∀ y ∈ K, dist x y ≤ 1) → x ∈ K := by
  have chain : ∀ c ⊆ {A : Set (Space d) | Small A}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ ub ∈ {A : Set (Space d) | Small A}, ∀ A ∈ c, A ⊆ ub := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ?_, fun A ha => Set.subset_sUnion_of_mem ha⟩
    change Small _
    rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩
    rcases hchain.total hA hB with h | h
    · exact (show Small B from hc hB) x (h hx) y hy
    · exact (show Small A from hc hA) x hx y (h hy)
  obtain ⟨K, hSK, hK⟩ := zorn_subset_nonempty _ chain S hs
  have hk : Small K := hK.1
  refine ⟨K, hSK, hk, ?_⟩
  intro x hx
  have hi : Small (insert x K) := by
    intro a ha₀ b hb₀
    rcases Set.mem_insert_iff.mp ha₀ with rfl | ha <;>
      rcases Set.mem_insert_iff.mp hb₀ with rfl | hb
    · simp
    · exact hx _ hb
    · rw [dist_comm]
      exact hx _ ha
    · exact hk _ ha _ hb
  exact hK.mem_of_prop_insert hi

lemma normSq {x y : Space d} (h : dist x y ≤ 1) : ‖x-y‖^2 ≤ 1 := by
  rw [dist_eq_norm] at h
  nlinarith [norm_nonneg (x-y)]

lemma nearMid {x u z : Space d} (hu : ‖u‖ = 1)
    (h : dist z x ≤ 1) (h' : dist z (x-u) ≤ 1) :
    dist z (x - (1/2 : ℝ) • u) ≤ 7/8 := by
  have hh := normSq h'
  rw [show z - (x - u) = z - x + u by abel, norm_add_sq_real, hu] at hh
  rw [dist_eq_norm, show z - (x - (1/2 : ℝ) • u) = z - x + (1/2 : ℝ) • u by abel]
  have hsq := norm_add_sq_real (z-x) ((1/2 : ℝ) • u)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), hu] at hsq
  nlinarith [normSq h]

-- A support point can be moved a little toward y and along the normal u.
-- The step size keeps it in all unit balls centered on the set.
lemma antipode {K : Set (Space d)} (hk : Small K)
    (sat : ∀ x, (∀ y ∈ K, dist x y ≤ 1) → x ∈ K)
    (hc : IsCompact K) (hne : K.Nonempty) (u : Space d) (hu : ‖u‖ = 1) :
    ∃ x ∈ K, x - u ∈ K := by
  obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne
    (show ContinuousOn (fun z => ⟪u, z⟫) K from
      (continuous_const.inner continuous_id).continuousOn)
  have H : ∀ z ∈ K, ⟪u, z⟫ ≤ ⟪u, x⟫ := fun _ hz => hmax hz
  refine ⟨x, hx, sat _ ?_⟩
  intro y hy
  by_contra! h
  rw [dist_eq_norm, show x - u - y = x - y - u by abel] at h
  have hs : 1 < ‖x-y-u‖^2 := by nlinarith
  rw [norm_sub_sq_real, hu, real_inner_comm u (x-y)] at hs
  obtain ⟨a, ha, ha'⟩ := exists_between (show ⟪u, x-y⟫ < ‖x-y‖^2 / 2 by linarith)
  have ha0 : 0 < a := by rw [inner_sub_right] at ha; linarith [H y hy]
  let v := y - x + a • u
  let t := (‖x-y‖^2 - 2*a) / (1 + ‖v‖^2)
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + ‖v‖^2)).2
    nlinarith [normSq (hk x hx y hy), sq_nonneg ‖v‖]
  have htv : t * ‖v‖^2 ≤ ‖x-y‖^2 - 2*a := by
    have he : t * (1 + ‖v‖^2) = ‖x-y‖^2 - 2*a :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  have hmem : x + t • v ∈ K := by
    apply sat
    intro z hz
    have hz1 := normSq (hk x hx z hz)
    have hz2 := normSq (hk y hy z hz)
    rw [show y-z = (x-z) - (x-y) by abel, norm_sub_sq_real] at hz2
    have hzu := real_inner_le_norm (x-z) u
    rw [hu, mul_one] at hzu
    have hzz : ⟪x-z, u⟫ ≤ 1 := hzu.trans (by simpa [dist_eq_norm] using hk x hx z hz)
    have hv : 2 * ⟪x-z,v⟫ + t * ‖v‖^2 ≤ 1 - ‖x-z‖^2 := by
      dsimp only [v] at htv ⊢
      rw [show y-x = -(x-y) by abel] at htv ⊢
      rw [inner_add_right, real_inner_smul_right, inner_neg_right]
      linarith only [hz2, htv, mul_le_mul_of_nonneg_left hzz ha0.le]
    rw [dist_eq_norm, show x + t • v - z = (x-z) + t • v by abel]
    have hi := norm_add_sq_real (x-z) (t • v)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le] at hi
    have hb : ‖(x-z) + t • v‖^2 ≤ 1 := by
      rw [hi]
      linarith [mul_le_mul_of_nonneg_left hv ht.le,
        mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hz1)]
    nlinarith
  have hpos : 0 < ⟪u,v⟫ := by
    dsimp [v]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      show y-x = -(x-y) by abel, inner_neg_right]
    linarith
  have hb := H _ hmem
  rw [inner_add_right, real_inner_smul_right] at hb
  linarith [mul_pos ht hpos]

lemma completeSeed (hd : 0 < d) {S : Set (Space d)} (hs : Small S) :
    ∃ K, S ⊆ K ∧ WidthOne K := by
  obtain ⟨K, hSK, hk, sat⟩ := maximalSmall S hs
  have hne : K.Nonempty := by
    by_contra h
    exact h ⟨0, sat _ (fun z hz => (h ⟨z,hz⟩).elim)⟩
  have he : K = ⋂ z ∈ K, Metric.closedBall z 1 := by
    ext x
    simp only [Set.mem_iInter, Metric.mem_closedBall]
    exact ⟨hk x, sat x⟩
  have hcl : IsClosed K := by
    rw [he]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => Metric.isClosed_closedBall
  have cv : Convex ℝ K := by
    rw [he]
    exact convex_iInter fun _ => convex_iInter fun _ => convex_closedBall _ _
  obtain ⟨z,hz⟩ := hne
  have hc : IsCompact K :=
    (isCompact_closedBall z 1).of_isClosed_subset hcl (fun x hx => hk x hx z hz)
  have hw := antipode hk sat hc ⟨z,hz⟩
  refine ⟨K, hSK, hc, cv, ?_, hk, hw⟩
  obtain ⟨u, hu⟩ := unitVector hd
  obtain ⟨x,hx,hx'⟩ := hw u hu
  let c := x - (1/2 : ℝ) • u
  refine ⟨c, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1/8, by norm_num, ?_⟩)⟩
  intro w hw'
  have hcw : dist w c < 1/8 := hw'
  apply sat
  intro p hp
  have hpc : dist p c ≤ 7/8 := nearMid hu (hk p hp x hx) (hk p hp _ hx')
  rw [dist_comm p c] at hpc
  linarith [dist_triangle w c p]

lemma farPoints {A B : Set (Space d)} (ha : WidthOne A) (hb : WidthOne B)
    (hab : Disjoint A B) :
    ∃ x ∈ A, ∃ y ∈ B, 2 < dist x y := by
  obtain ⟨f,s,t,hs,hst,ht⟩ :=
    geometric_hahn_banach_compact_closed ha.2.1 ha.1 hb.2.1 hb.1.isClosed hab
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm f
  have eval : ∀ w, ⟪v,w⟫ = f w := fun _ => InnerProductSpace.toDual_symm_apply
  have sep : ∀ x ∈ A, ∀ y ∈ B, ⟪v,x⟫ < ⟪v,y⟫ := by
    intro x hx y hy
    rw [eval,eval]
    exact (hs x hx).trans (hst.trans (ht y hy))
  have hv : v ≠ 0 := by
    obtain ⟨x,hx⟩ := ha.2.2.1
    obtain ⟨y,hy⟩ := hb.2.2.1
    intro h
    have e := sep x (interior_subset hx) y (interior_subset hy)
    simp [h] at e
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
  obtain ⟨x,hx,hx'⟩ := ha.2.2.2.2 u hu
  obtain ⟨y,hy,hy'⟩ := hb.2.2.2.2 u hu
  refine ⟨x-u, hx', y, hy, ?_⟩
  have e : ⟪u,x⟫ < ⟪u,y-u⟫ := by
    dsimp only [u]
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_lt_mul_of_pos_left (sep x hx _ hy') (inv_pos.mpr (norm_pos_iff.mpr hv))
  have g := real_inner_le_norm u (y-(x-u))
  rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, hu] at g
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at e
  rw [dist_comm, dist_eq_norm]
  linarith

lemma arrayOfBodies (h : Possible d n) : PointTest d n := by
  classical
  obtain ⟨F,K,hF,hK,hmeet,hsep⟩ := h
  choose q hq using hmeet
  have aux : ∀ i j, ∃ x ∈ K i, ∃ y ∈ K j, i ≠ j → 2 < dist x y := by
    intro i j
    by_cases hij : i = j
    · exact ⟨q i, (hq i).1, q j, (hq j).1, fun h => (h hij).elim⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := farPoints (hK i) (hK j) (hsep hij)
    exact ⟨x,hx,y,hy,fun _ => hxy⟩
  choose a ha b hb hfar using aux
  let p := fun i j : Fin n => if i = j then q i else if i < j then a i j else b j i
  have hp : ∀ i j, p i j ∈ K i := by
    intro i j
    dsimp only [p]
    split
    · exact (hq i).1
    split
    · exact ha i j
    · exact hb j i
  refine ⟨p, ?_, fun i j k => (hK i).2.2.2.1 _ (hp i j) _ (hp i k), ?_⟩
  · intro i j
    simpa [p] using hF.2.2.2.1 _ (hq i).2 _ (hq j).2
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt|hgt
    · simpa [p,hij,hij.symm,hlt,not_lt.mpr hlt.le] using hfar i j hij
    · rw [dist_comm]
      simpa [p,hij,hij.symm,hgt,not_lt.mpr hgt.le] using hfar j i hij.symm

lemma bodiesOfArray (hd : 0 < d) (h : PointTest d n) : Possible d n := by
  obtain ⟨p,hdiag,hrow,hgap⟩ := h
  obtain ⟨F,hF,hFw⟩ := completeSeed hd (S := Set.range fun i => p i i) (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact hdiag i j)
  have aux : ∀ i, ∃ K, Set.range (p i) ⊆ K ∧ WidthOne K := by
    intro i
    apply completeSeed hd
    rintro _ ⟨j,rfl⟩ _ ⟨k,rfl⟩
    exact hrow i j k
  choose K hK hw using aux
  refine ⟨F,K,hFw,hw,fun i => ⟨p i i,hK i ⟨i,rfl⟩,hF ⟨i,rfl⟩⟩,?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  have h₁ := (hw i).2.2.2.1 (p i j) (hK i ⟨j,rfl⟩) z hi
  have h₂ := (hw j).2.2.2.1 z hj (p j i) (hK j ⟨i,rfl⟩)
  linarith [dist_triangle (p i j) z (p j i), hgap i j hij]

lemma boundedCount (hd : 0 < d) : BddAbove {n | Possible d n} := by
  classical
  obtain ⟨u,hu⟩ := unitVector hd
  obtain ⟨T,_,hfin,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Space d) 3) (by norm_num : (0:ℝ) < 1/8)
  let := hfin.fintype
  refine ⟨Fintype.card T, ?_⟩
  intro n hn
  have hp : Possible d n := hn
  obtain ⟨F,K,hF,hK,hmeet,hsep⟩ := hp
  obtain ⟨x₀,hx₀⟩ := hF.2.2.1
  have hxF : x₀ ∈ F := interior_subset hx₀
  choose x hx hx' using fun i => (hK i).2.2.2.2 u hu
  let c := fun i => x i - (1/2 : ℝ) • u
  have hrad : ∀ i z, z ∈ K i → dist z (c i) ≤ 7/8 := by
    intro i z hz
    exact nearMid hu ((hK i).2.2.2.1 z hz _ (hx i)) ((hK i).2.2.2.1 z hz _ (hx' i))
  have hchoice : ∀ i, ∃ t : T, dist (c i - x₀) t.val < 1/8 := by
    intro i
    obtain ⟨q,hq,hq'⟩ := hmeet i
    have hi : c i - x₀ ∈ Metric.closedBall (0 : Space d) 3 := by
      rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
      have hq₁ := hrad i q hq
      rw [dist_comm] at hq₁
      linarith [dist_triangle (c i) q x₀, hF.2.2.2.1 q hq' x₀ hxF]
    obtain ⟨t,ht,ht'⟩ := Set.mem_iUnion₂.mp (hcover hi)
    exact ⟨⟨t,ht⟩,ht'⟩
  choose f hf using hchoice
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hij
    obtain ⟨a,ha,b,hb,hfar⟩ := farPoints (hK i) (hK j) (hsep hij)
    have hj := hf j
    rw [← heq, dist_comm] at hj
    have hcc := dist_triangle (c i - x₀) (f i).val (c j - x₀)
    rw [dist_sub_right] at hcc
    have hb' := hrad j b hb
    rw [dist_comm] at hb'
    linarith [hf i, hrad i a ha, dist_triangle a (c i) b,
      dist_triangle (c i) (c j) b]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

lemma restrictBodies {m : ℕ} (h : Possible d m) (hn : n ≤ m) : Possible d n := by
  obtain ⟨F,K,hF,hK,hmeet,hsep⟩ := h
  let e := Fin.castLEEmb hn
  exact ⟨F,K ∘ e,hF,fun i => hK (e i),fun i => hmeet (e i),
    fun _ _ hne => hsep (e.injective.ne hne)⟩

end Packing483655

open Packing483655

theorem OMA.solution : type_of% @OMA.S_mo_483655.main := by
  intro d hd
  let s := {n | Possible d n}
  have hne : s.Nonempty := by
    refine ⟨0, bodiesOfArray hd ?_⟩
    exact ⟨fun _ _ => 0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hb : BddAbove s := boundedCount hd
  have hm : IsGreatest s (sSup s) := ⟨Nat.sSup_mem hne hb, fun _ hn => le_csSup hb hn⟩
  refine ⟨sSup s, hm, fun n => ⟨fun h => arrayOfBodies (restrictBodies hm.1 h), ?_⟩⟩
  exact fun h => hm.2 (bodiesOfArray hd h)
