import Mathlib

namespace WeakNets.Condorcet

namespace P

/-- Points of the real plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
/-- Three candidates suffice in planar Euclidean elections. Voters are n points
of the plane (repetitions allowed), K is a nonempty finite set of candidates, and
a voter prefers the closer candidate. Some set W of at most three candidates is
Condorcet-winning: no candidate y is strictly closer than every member of W for
more than half of the voters. -/
def Target : Prop :=
  ∀ (n : ℕ) (v : Fin n → Plane) (K : Finset Plane), K.Nonempty →
    ∃ W : Finset Plane, W ⊆ K ∧ W.card ≤ 3 ∧ ∀ y ∈ K,
      ¬ n < 2 * (Finset.univ.filter fun i : Fin n =>
        ∀ w ∈ W, dist (v i) y < dist (v i) w).card

end P

end WeakNets.Condorcet
