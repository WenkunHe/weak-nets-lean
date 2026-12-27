import Mathlib

namespace WeakNets.GrowthLower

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

/-- An explicit lower bound in terms of k alone: for k ≥ 3, k points do not suffice at a ratio ε with k·ε < (ln k)² / (60 ln ln k). -/
def Target : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
    k * ε < (Real.log k) ^ 2 / (60 * Real.log (Real.log k)) → ¬ Works k ε

end P

end WeakNets.GrowthLower
