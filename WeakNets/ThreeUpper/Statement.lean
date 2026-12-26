import Mathlib

namespace WeakNets.ThreeUpper

namespace P

/-- Points of the real plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
/-- Three-point centerpoint theorem at the majority threshold (ε₃ ≤ 1/2). For
every finite planar set P there is a set Q of at most three points of the plane
such that every convex set containing more than half of the points of P contains
a point of Q. -/
def Target : Prop :=
  ∀ P : Finset Plane, ∃ Q : Finset Plane, Q.card ≤ 3 ∧
    ∀ C : Set Plane, Convex ℝ C →
      P.card < 2 * (P.filter (· ∈ C)).card → ∃ q ∈ Q, q ∈ C

end P

end WeakNets.ThreeUpper
