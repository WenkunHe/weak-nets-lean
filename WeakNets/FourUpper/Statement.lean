import Mathlib

namespace WeakNets.FourUpper

namespace P

/-- Points of the real plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
/-- The ratio ε works for k points: every finite planar set P has a set Q of at
most k points of the plane (anywhere in the plane) meeting every convex set that
contains more than ε·|P| points of P. -/
def Works (k : ℕ) (ε : ℝ) : Prop :=
  ∀ P : Finset Plane, ∃ Q : Finset Plane, Q.card ≤ k ∧
    ∀ C : Set Plane, Convex ℝ C →
      ε * P.card < (P.filter (· ∈ C)).card → ∃ q ∈ Q, q ∈ C

/-- Some ratio below 10/21 works for four points (ε₄ < 10/21). -/
def Target : Prop := ∃ ε : ℝ, ε < 10 / 21 ∧ Works 4 ε

end P

end WeakNets.FourUpper
