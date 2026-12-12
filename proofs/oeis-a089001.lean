import OMAStatements.S_oeis_a089001

-- OEIS A089001, conjecture and forward identity by Robert Israel.
-- The first Lean proof was by @KoaOkano. We retain the triangular
-- conversion and forward implication from @laurilehtinen's version.
-- For the converse, divide just (1,k) by a shortest lattice vector.

namespace TriangularDivisors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a089001.lean#L116-L136 (via LTS Wiki)
private theorem triangular_pair {k : ℕ} {s t h : ℤ} (hk : 0<k)
    (sum : s+t=k) (fact : s*t=h*(2*h+1)) (nz : h≠0) :
    ∃ n d : ℕ, 0<n ∧ 0<d ∧ d∣n*(n+1)/2 ∧ k=d+(n*(n+1)/2)/d := by
  have pos : 0<s*t := by
    rw [fact]
    rcases lt_or_gt_of_ne nz with neg|pos
    · exact mul_pos_of_neg_of_neg neg (by omega)
    · exact mul_pos pos (by omega)
  obtain ⟨hs,ht⟩ := (mul_pos_iff.mp pos).resolve_right (by rintro ⟨_,_⟩; omega)
  lift s to ℕ using hs.le with d
  lift t to ℕ using ht.le with e
  obtain ⟨n,hn,tri⟩ : ∃ n : ℕ, 0<n ∧ (n:ℤ)*(n+1)=2*h*(2*h+1) := by
    cases h with
    | ofNat i => exact ⟨2*i,by cases i <;> simp_all,by push_cast; rfl⟩
    | negSucc i => exact ⟨2*i+1,by omega,by push_cast; simp only [Int.negSucc_eq]; ring⟩
  have eq : n*(n+1)=2*(d*e) := by
    exact_mod_cast (show (n:ℤ)*(n+1)=2*(d*e) by rw [tri,fact]; ring)
  have half : n*(n+1)/2=d*e := by rw [eq]; omega
  refine ⟨n,d,hn,by omega,half ▸ dvd_mul_right _ _,?_⟩
  rw [half,Nat.mul_div_cancel_left _ (by omega)]
  omega

private lemma nearest (x D : ℤ) (hd : 0 < D) :
    ∃ u : ℤ, 4 * (x - D*u)^2 ≤ D^2 := by
  have hp : 0 < D.toNat := by omega
  have := Int.le_bmod (x := x) hp
  have := Int.bmod_le (x := x) hp
  have h := Int.bmod_eq_self_sub_mul_bdiv x D.toNat
  rw [Int.toNat_of_nonneg hd.le] at h
  refine ⟨x.bdiv D.toNat, ?_⟩
  rw [← h]
  have lo : 0 ≤ D + 2*x.bmod D.toNat := by omega
  have hi : 0 ≤ D - 2*x.bmod D.toNat := by omega
  nlinarith only [mul_nonneg lo hi]

-- The pairs with p dividing ak-b form an ideal for multiplication in
-- the basis 1, sqrt(-2). A minimal nonzero pair must divide (1,k).
private lemma factor (k p : ℤ) (hp : 1 < p) (hpk : p < 2*k) (hN : p ∣ 2*k^2+1) :
    ∃ a b u v : ℤ, a*u-2*(b*v)=1 ∧ a*v+b*u=k ∧ b*v≠0 := by
  let P (D : ℤ) := 0 < D ∧ ∃ a b : ℤ, D = a^2+2*b^2 ∧ p ∣ a*k-b
  have h₀ : P (1+2*(k-p)^2) := by
    refine ⟨by positivity, 1, k-p, by ring, ?_⟩
    simp
  obtain ⟨D, ⟨hd,a,b,eq,hab⟩, least⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨0, fun _ h => h.1.le⟩ ⟨_, h₀⟩
  have small : D < 2*k^2+1 := by
    nlinarith only [least _ h₀, mul_pos (show 0 < p by omega) (sub_pos.mpr hpk)]
  have hba : p ∣ a + 2*b*k := by
    rw [show a + 2*b*k = a*(2*k^2+1) - 2*k*(a*k-b) by ring]
    exact dvd_sub (hN.mul_left a) (hab.mul_left (2*k))
  obtain ⟨u, hu⟩ := nearest (a+2*b*k) D hd
  obtain ⟨v, hv⟩ := nearest (a*k-b) D hd
  let A := 1 - (a*u - 2*(b*v))
  let B := k - (a*v + b*u)
  have closed : p ∣ A*k-B := by
    rw [show A*k-B = v*(a+2*b*k) - u*(a*k-b) by dsimp [A,B]; ring]
    exact dvd_sub (hba.mul_left v) (hab.mul_left u)
  have rem : A^2+2*B^2 ≤ 0 := by
    by_contra! pos
    have lb := least _ ⟨pos,A,B,rfl,closed⟩
    have id : D*(A^2+2*B^2) = (a+2*b*k-D*u)^2+2*(a*k-b-D*v)^2 := by
      rw [eq]
      dsimp [A,B]
      ring
    nlinarith only [id, hu, hv, sq_pos_of_pos hd, mul_le_mul_of_nonneg_left lb hd.le]
  obtain ⟨ra,rb⟩ : A = 0 ∧ B = 0 := by
    constructor <;> rw [← sq_eq_zero_iff] <;> nlinarith only [rem, sq_nonneg A, sq_nonneg B]
  have re : a*u-2*(b*v)=1 := (sub_eq_zero.mp ra).symm
  have im : a*v+b*u=k := (sub_eq_zero.mp rb).symm
  refine ⟨a,b,u,v,re,im,?_⟩
  intro hz
  rw [hz] at re
  have one : a*u=1 := by omega
  rcases mul_eq_zero.mp hz with hb | rfl
  · have h : p ∣ 1 := by rw [← one]; simpa [hb] using hba.mul_right u
    exact (not_le_of_gt hp) (Int.le_of_dvd (by decide) h)
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' one with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp at im <;> rw [← im] at small <;> nlinarith only [eq, small]

private theorem composite_case (k : ℕ) (hk : 0<k) (bad : ¬(2*k^2+1).Prime) :
    ∃ n d : ℕ, 0<n ∧ 0<d ∧ d∣n*(n+1)/2 ∧ k=d+(n*(n+1)/2)/d := by
  let N := 2*k^2+1
  have hp := (Nat.minFac_prime (show N ≠ 1 by dsimp [N]; nlinarith)).one_lt
  have hl : N.minFac < 2*k := by
    have h : N.minFac^2 ≤ 2*k^2+1 := Nat.minFac_sq_le_self (by positivity) bad
    nlinarith
  obtain ⟨a,b,u,v,re,im,nz⟩ := factor k N.minFac (by omega) (by omega)
    (by exact_mod_cast Nat.minFac_dvd N)
  apply triangular_pair hk im (h:=b*v) _ nz
  linear_combination b*v*re

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a089001.lean#L155-L173 (via LTS Wiki)
private theorem excludes_prime {k n d : ℕ} (hp : (2*k^2+1).Prime) (hn : 0 < n) (hd : 0 < d)
    (hdiv : d ∣ n*(n+1)/2) (hk : k = d+(n*(n+1)/2)/d) : False := by
  let u := (n*(n+1)/2)/d
  have hu : (n*(n+1)/2) = d*u := (Nat.mul_div_cancel' hdiv).symm
  have tri : n*(n+1) = 2*(d*u) := by rw [← hu, Nat.mul_div_cancel' (n.two_dvd_mul_add_one)]
  change k = d+u at hk
  let A := 2*d^2+n^2
  let B := 2*d^2+(n+1)^2
  have identity : A*B = (2*k^2+1)*(2*d^2) := by
    dsimp [A,B]
    rw [hk]
    zify at tri ⊢
    linear_combination (4*(d:ℤ)^2 + n*(n+1) + 2*d*u) * tri
  have dAB : 2*k^2+1 ∣ A*B := ⟨_, identity⟩
  have lA : A < 2*k^2+1 := by dsimp [A]; rw [hk]; nlinarith
  have lB : B < 2*k^2+1 := by dsimp [B]; rw [hk]; nlinarith [Nat.pow_pos hn (n := 2)]
  rcases hp.dvd_mul.mp dAB with h | h
  · exact (Nat.not_dvd_of_pos_of_lt (by dsimp [A]; positivity) lA) h
  · exact (Nat.not_dvd_of_pos_of_lt (by dsimp [B]; positivity) lB) h

end TriangularDivisors

open TriangularDivisors

theorem OMA.solution : type_of% @OMA.S_oeis_a089001.main := by
  intro k hk
  constructor
  · rintro hp ⟨n,d,hn,hd,hdiv,hk'⟩
    exact excludes_prime hp hn hd hdiv hk'
  · intro h
    by_contra hc
    exact h (composite_case k hk hc)
