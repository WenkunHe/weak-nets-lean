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

/-- For every k ≥ 1, k points do not suffice at a ratio ε with k·ε < (3/(4 ln 2))·log₂(1/ε); the constant is about 1.082. -/
def Target : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    k * ε < 3 / (4 * Real.log 2) * Real.logb 2 (1 / ε) → ¬ Works k ε

end P

end WeakNets.EveryKLower
