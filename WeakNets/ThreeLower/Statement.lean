import Mathlib

namespace WeakNets.ThreeLower

namespace P

/-- Points of the real plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
/-- ε₃ ≥ 1/2. For every ratio r < 1/2 there is a nonempty finite planar set P
such that for every set Q of at most three points of the plane some convex set
avoids Q and contains more than r·|P| points of P. -/
def Target : Prop :=
  ∀ r : ℝ, r < 1 / 2 → ∃ P : Finset Plane, P.Nonempty ∧
    ∀ Q : Finset Plane, Q.card ≤ 3 →
      ∃ C : Set Plane, Convex ℝ C ∧ (∀ q ∈ Q, q ∉ C) ∧
        r * P.card < (P.filter (· ∈ C)).card

end P

end WeakNets.ThreeLower
