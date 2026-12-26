import Mathlib

namespace WeakNets.EveryKLower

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

/-- An explicit lower bound for every number of points: a ratio ε strictly between 0 and 1
with k·ε < log₂(1/ε) does not work for k points. -/
def Target : Prop := ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 → (k : ℝ) * ε < Real.logb 2 (1 / ε) → ¬ Works k ε

end P

end WeakNets.EveryKLower
