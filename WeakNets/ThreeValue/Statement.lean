import Mathlib

namespace WeakNets.ThreeValue

namespace P

/-- Points of the real plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
/-- The ratio ε works for three points: every finite planar set P has a set Q of
at most three points of the plane meeting every convex set that contains more
than ε·|P| points of P. -/
def Works (ε : ℝ) : Prop :=
  ∀ P : Finset Plane, ∃ Q : Finset Plane, Q.card ≤ 3 ∧
    ∀ C : Set Plane, Convex ℝ C →
      ε * P.card < (P.filter (· ∈ C)).card → ∃ q ∈ Q, q ∈ C

/-- ε₃ = 1/2, and the value is attained: 1/2 is the least ratio that works. -/
def Target : Prop := IsLeast {ε : ℝ | Works ε} (1 / 2)

end P

end WeakNets.ThreeValue
