import Mathlib

/-!
# Disjoint touching bodies of constant width

Source: https://mathoverflow.net/questions/483655 (Gumby)
Credit: @GooDgRaF

The question asks for the maximum as a function of the positive dimension.
The proposed answer specifies its exact threshold by a finite test over the reals.
For fixed d, start at n = 1 and stop at the first infeasible test. Return n - 1.
The maximum clause guarantees termination. The test involves only point coordinates
and polynomial inequalities after squaring the distances.

The finite seed idea is due to @davidNbreslauer (project note 837131).
The array test is due to @sturdy4days (note 2384540).
-/

namespace OMA.S_mo_483655

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Every projection on a unit vector has length at most one by the diameter bound.
The pair x and x - u attains length one. Conversely, endpoints attaining width one
in direction u differ by u since a body of constant width one has diameter one. -/
def WidthOne {d : ℕ} (K : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
  (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) ∧
  ∀ u : Space d, ‖u‖ = 1 → ∃ x ∈ K, x - u ∈ K

/-- The neighbours are disjoint even on the boundary. Their intersections with
the distinguished body may contain interior points or consist of a single point. -/
def Possible (d n : ℕ) : Prop :=
  ∃ (F : Set (Space d)) (K : Fin n → Set (Space d)),
    WidthOne F ∧ (∀ i, WidthOne (K i)) ∧
    (∀ i, (K i ∩ F).Nonempty) ∧ Pairwise (fun i j => Disjoint (K i) (K j))

/-- The diagonal records contacts with F. Each row gives points of one neighbour.
Opposite off-diagonal entries certify strict separation. -/
def PointTest (d n : ℕ) : Prop :=
  ∃ p : Fin n → Fin n → Space d,
    (∀ i j, dist (p i i) (p j j) ≤ 1) ∧
    (∀ i j k, dist (p i j) (p i k) ≤ 1) ∧
    ∀ i j, i ≠ j → 2 < dist (p i j) (p j i)

theorem main : ∀ d : ℕ, 0 < d →
    ∃ m : ℕ, IsGreatest {n : ℕ | Possible d n} m ∧
      ∀ n : ℕ, n ≤ m ↔ PointTest d n := by
  sorry

end OMA.S_mo_483655
