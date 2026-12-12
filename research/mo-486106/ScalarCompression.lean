import Mathlib

/-!
# Simultaneous scalar compression to two rows

Source question: https://mathoverflow.net/questions/486106
This standalone strengthening uses binary slices with at most three ones.
The theorem checks the reduction from finite systems of arithmetic gates.
The bit complexity argument is separate.
-/

open Matrix
noncomputable section
namespace ScalarCompression

inductive Gate (ι : Type) where
  | zero (i : ι)
  | one (i : ι)
  | plus (i j k : ι) (different : i ≠ j)
  | times (i j k : ι)

variable {ι : Type}

def Gate.holds (z : ι → ℂ) : Gate ι → Prop
  | .zero i => z i = 0
  | .one i => z i = 1
  | .plus i j k _ => z i + z j = z k
  | .times i j k => z i * z j = z k

abbrev Idx (ι : Type) := Option (Option ι)
abbrev O : Idx ι := none
abbrev S : Idx ι := some none
abbrev V (i : ι) : Idx ι := some (some i)
abbrev Square (ι : Type) := Matrix (Idx ι) (Idx ι) ℂ
abbrev Factor (ι : Type) := Matrix (Fin 2) (Idx ι) ℂ
abbrev Small := Matrix (Fin 2) (Fin 2) ℂ

variable [DecidableEq ι]

def E (i j : Idx ι) : Square ι := Matrix.single i j 1

def gateMatrix : Gate ι → Square ι
  | .zero i => E (V i) O
  | .one i => E O O + E O (V i)
  | .plus i j k _ => E (V i) O + E (V j) O + E O (V k)
  | .times i j k => E (V i) (V j) + E (V k) O

def anchor : Square ι := E O O + E S S
def copyGate (i : ι) : Square ι := E (V i) O + E O (V i)

def slices (G : Set (Gate ι)) : Set (Square ι) :=
  {A | A = anchor ∨ (∃ i, A = copyGate i) ∨ ∃ g ∈ G, A = gateMatrix g}

def scalar (M : Small) := ∃ c : ℂ, M = c • (1 : Small)

variable [Fintype ι]

def feasible (G : Set (Gate ι)) : Prop :=
  ∃ X Y : Factor ι, (∀ A ∈ slices G, scalar (X * A * Yᵀ)) ∧
    ∃ A ∈ slices G, X * A * Yᵀ = 1

lemma unit_entry (X Y : Factor ι) (i j : Idx ι) (a b : Fin 2) :
    (X * E i j * Yᵀ) a b = X a i * Y b j := by
  simp [E, Matrix.mul_apply, Matrix.single, ite_and]

lemma scalar_single (X Y : Factor ι) (i j : Idx ι)
    (h : scalar (X * E i j * Yᵀ)) : X * E i j * Yᵀ = 0 := by
  obtain ⟨c,hc⟩ := h
  have e (a b) := congrArg (fun M : Small => M a b) hc
  have h00 := e 0 0
  have h11 := e 1 1
  have h01 := e 0 1
  simp [unit_entry] at h00 h11 h01
  have hsq : c * c = 0 := by
    calc
      _ = X 0 i * Y 0 j * (X 1 i * Y 1 j) := by rw [h00, h11]
      _ = X 0 i * Y 1 j * (X 1 i * Y 0 j) := by ring
      _ = 0 := by rw [mul_eq_zero.mpr h01,zero_mul]
  rw [hc, mul_self_eq_zero.mp hsq, zero_smul]

lemma no_unit (X Y : Factor ι) (i j : Idx ι) : X * E i j * Yᵀ ≠ 1 := by
  intro h
  have e := scalar_single X Y i j ⟨1, by simpa using h⟩
  exact one_ne_zero (h.symm.trans e)

/-- A gate may supply the identity. Either way the two base columns are nonzero. -/
lemma anchor_ne (G : Set (Gate ι)) (X Y : Factor ι)
    (all : ∀ A ∈ slices G, scalar (X * A * Yᵀ))
    (pivot : ∃ A ∈ slices G, X * A * Yᵀ = 1) :
    (∃ a, X a O ≠ 0) ∧ (∃ b, Y b O ≠ 0) := by
  by_contra bad
  have base : (∀ a, X a O = 0) ∨ (∀ b, Y b O = 0) := by
    by_cases hx : ∃ a, X a O ≠ 0
    · exact .inr (fun b => Classical.byContradiction fun hb => bad ⟨hx,b,hb⟩)
    · exact .inl (fun a => Classical.byContradiction fun ha => hx ⟨a,ha⟩)
  have oo : X * E (O : Idx ι) O * Yᵀ = 0 := by
    ext a b
    rcases base with l|r
    · simp [unit_entry,l]
    · simp [unit_entry,r]
  have cp (i : ι) : X * E (V i) O * Yᵀ = 0 ∧ X * E O (V i) * Yᵀ = 0 := by
    have h := all (copyGate i) (.inr (.inl ⟨i,rfl⟩))
    rw [copyGate, Matrix.mul_add, Matrix.add_mul] at h
    rcases base with l|r
    · have e : X * E O (V i) * Yᵀ = 0 := by ext a b; simp [unit_entry,l]
      rw [e,add_zero] at h
      exact ⟨scalar_single _ _ _ _ h,e⟩
    · have e : X * E (V i) O * Yᵀ = 0 := by ext a b; simp [unit_entry,r]
      rw [e,zero_add] at h
      exact ⟨e,scalar_single _ _ _ _ h⟩
  obtain ⟨A,ha,h⟩ := pivot
  have l (i) := (cp i).1
  have r (i) := (cp i).2
  rcases ha with hA|⟨i,hA⟩|⟨g,_,hA⟩
  · rw [hA,anchor,Matrix.mul_add,Matrix.add_mul,oo,zero_add] at h
    exact no_unit _ _ _ _ h
  · simp [hA,copyGate,Matrix.mul_add,Matrix.add_mul,l,r] at h
  · cases g <;> simp [hA,gateMatrix,Matrix.mul_add,Matrix.add_mul,l,r,oo] at h
    exact no_unit _ _ _ _ h

/-- A scalar matrix vanishes on each of these three tests. -/
def test (X Y : Factor ι) (u v : Idx ι → ℂ) :=
  ∀ A : Square ι, scalar (X * A * Yᵀ) → (u ᵥ* A) ⬝ᵥ v = 0

lemma eval_entry (u v : Idx ι → ℂ) (i j : Idx ι) :
    (u ᵥ* E i j) ⬝ᵥ v = u i * v j := by
  simp [E, Matrix.vecMul, dotProduct, Matrix.single, ite_and]

omit [DecidableEq ι] in
lemma tests (X Y : Factor ι) (hx : ∃ a, X a O ≠ 0) (hy : ∃ b, Y b O ≠ 0) :
    ∃ u v : Idx ι → ℂ, u O ≠ 0 ∧ v O ≠ 0 ∧ test X Y u v := by
  have val (A : Square ι) (i j : Fin 2) :
      (X i ᵥ* A) ⬝ᵥ (Y j) = (X * A * Yᵀ) i j := rfl
  by_cases p : X 0 O ≠ 0 ∧ Y 1 O ≠ 0
  · refine ⟨X 0,Y 1,p.1,p.2,?_⟩
    rintro A ⟨c,h⟩
    rw [val,h]
    simp
  by_cases q : X 1 O ≠ 0 ∧ Y 0 O ≠ 0
  · refine ⟨X 1,Y 0,q.1,q.2,?_⟩
    rintro A ⟨c,h⟩
    rw [val,h]
    simp
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  refine ⟨X 0 + X 1,Y 0 - Y 1,?_,?_,?_⟩
  · simp only [Pi.add_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  · simp only [Pi.sub_apply]
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro A ⟨c,h⟩
    simp only [Matrix.add_vecMul,add_dotProduct,dotProduct_sub,val,h]
    simp


theorem decode (G : Set (Gate ι)) (h : feasible G) :
    ∃ z : ι → ℂ, ∀ g ∈ G, Gate.holds z g := by
  obtain ⟨X,Y,all,piv⟩ := h
  obtain ⟨hx,hy⟩ := anchor_ne G X Y all piv
  obtain ⟨u,v,hu,hv,ev⟩ := tests X Y hx hy
  let z (i : ι) := u (V i) / u O
  have left (i : ι) : u (V i) = z i * u O := (div_mul_cancel₀ _ hu).symm
  have right (i : ι) : v (V i) = -(z i * v O) := by
    have t := ev _ (all (copyGate i) (.inr (.inl ⟨i,rfl⟩)))
    rw [copyGate,vecMul_add,add_dotProduct,eval_entry,eval_entry,left] at t
    apply mul_left_cancel₀ hu
    linear_combination t
  refine ⟨z, ?_⟩
  intro g hg
  have t := ev _ (all (gateMatrix g) (.inr (.inr ⟨g,hg,rfl⟩)))
  cases g <;> simp only [Gate.holds,gateMatrix,vecMul_add,add_dotProduct,eval_entry,left,right] at t ⊢
  all_goals apply mul_left_cancel₀ (mul_ne_zero hu hv)
  · linear_combination t
  · linear_combination -t
  · linear_combination t
  · linear_combination -t

def encode (z : ι → ℂ) : Factor ι :=
  Matrix.of fun a t => match t with
    | none => if a = 0 then 1 else 0
    | some none => if a = 1 then 1 else 0
    | some (some i) => if a = 0 then z i else 0

theorem realize (G : Set (Gate ι)) (z : ι → ℂ) (h : ∀ g ∈ G, Gate.holds z g) :
    feasible G := by
  let X := encode z
  let Y := encode (-z)
  have base : X * (anchor : Square ι) * Yᵀ = (1 : Small) := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [anchor,Matrix.mul_add,Matrix.add_mul,unit_entry,X,Y,encode,O,S]
  refine ⟨X,Y,?_,anchor,.inl rfl,base⟩
  rintro A (rfl|⟨i,rfl⟩|⟨g,hg,rfl⟩)
  · exact ⟨1, by simpa using base⟩
  · refine ⟨0, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [copyGate,Matrix.mul_add,Matrix.add_mul,unit_entry,X,Y,encode,O,V]
  · refine ⟨0, ?_⟩
    have eq := h g hg
    ext a b
    cases g <;> fin_cases a <;> fin_cases b <;>
      simp [Gate.holds,gateMatrix,Matrix.mul_add,Matrix.add_mul,unit_entry,X,Y,encode,O,V] at eq ⊢
    all_goals first | solve | linear_combination eq | linear_combination -eq

theorem compression_iff (G : Set (Gate ι)) :
    feasible G ↔ ∃ z : ι → ℂ, ∀ g ∈ G, Gate.holds z g :=
  ⟨decode G, fun ⟨z,h⟩ => realize G z h⟩

/-- Every input slice has a one and consists entirely of zeros and ones. -/
def binaryNonzero (A : Square ι) : Prop :=
  (∃ i j, A i j = 1) ∧ ∀ i j, A i j = 0 ∨ A i j = 1

omit [Fintype ι] in
theorem input_valid (G : Set (Gate ι)) (A : Square ι) (h : A ∈ slices G) :
    binaryNonzero A := by
  rcases h with rfl|⟨i,rfl⟩|⟨g,_,rfl⟩
  · refine ⟨⟨O,O,by simp [anchor,E,O,S]⟩,?_⟩
    intro i j
    simp only [anchor,E,Matrix.single,Matrix.add_apply,Matrix.of_apply,O,S]
    split_ifs <;> first | solve | simp | grind
  · refine ⟨⟨V i,O,by simp [copyGate,E,O,V]⟩,?_⟩
    intro a b
    simp only [copyGate,E,Matrix.single,Matrix.add_apply,Matrix.of_apply,O,V]
    split_ifs <;> first | solve | simp | grind
  · cases g with
    | zero i =>
      refine ⟨⟨V i,O,by simp [gateMatrix,E]⟩,?_⟩
      intro a b
      simp only [gateMatrix,E,Matrix.single,Matrix.of_apply]
      split <;> simp
    | one i =>
      refine ⟨⟨O,O,by simp [gateMatrix,E,O,V]⟩,?_⟩
      intro a b
      simp only [gateMatrix,E,Matrix.single,Matrix.add_apply,Matrix.of_apply,O,V]
      split_ifs <;> first | solve | simp | grind
    | plus i j k hij =>
      refine ⟨⟨O,V k,by simp [gateMatrix,E,O,V]⟩,?_⟩
      intro a b
      simp only [gateMatrix,E,Matrix.single,Matrix.add_apply,Matrix.of_apply,O,V]
      split_ifs <;> first | solve | simp | grind
    | times i j k =>
      refine ⟨⟨V k,O,by simp [gateMatrix,E,O,V]⟩,?_⟩
      intro a b
      simp only [gateMatrix,E,Matrix.single,Matrix.add_apply,Matrix.of_apply,O,V]
      split_ifs <;> first | solve | simp | grind

end ScalarCompression
#print axioms ScalarCompression.compression_iff
#print axioms ScalarCompression.input_valid
