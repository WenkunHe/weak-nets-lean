import Mathlib

namespace WeakNets.ManyUpper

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

/-- An explicit upper bound of order k^(-2/3) up to a power of the logarithm: ε_k ≤ 100·(ln k)^(5/3)·k^(-2/3) for every k ≥ 2. -/
def Target : Prop :=
  ∀ k : ℕ, 2 ≤ k → Works k (100 * Real.log k ^ (5 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ))

end P

end WeakNets.ManyUpper
