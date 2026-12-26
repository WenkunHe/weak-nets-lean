import Mathlib

namespace WeakNets.LargeKLower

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

/-- For every k ≥ 22 no ratio below 4/(k+5) works for k points (ε_k ≥ 4/(k+5)). -/
def Target : Prop :=
  ∀ k : ℕ, 22 ≤ k → ∀ ε : ℝ, ε < 4 / ((k : ℝ) + 5) → ¬ Works k ε

end P

end WeakNets.LargeKLower
