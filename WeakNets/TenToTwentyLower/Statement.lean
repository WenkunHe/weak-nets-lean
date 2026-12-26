import Mathlib

namespace WeakNets.TenToTwentyLower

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

/-- Explicit lower bounds for ten to twenty points. -/
def Target : Prop :=
  (∀ ε : ℝ, ε < 2313 / 10000 → ¬ Works 10 ε) ∧
  (∀ ε : ℝ, ε < 2179 / 10000 → ¬ Works 11 ε) ∧
  (∀ ε : ℝ, ε < 2062 / 10000 → ¬ Works 12 ε) ∧
  (∀ ε : ℝ, ε < 1959 / 10000 → ¬ Works 13 ε) ∧
  (∀ ε : ℝ, ε < 1866 / 10000 → ¬ Works 14 ε) ∧
  (∀ ε : ℝ, ε < 1784 / 10000 → ¬ Works 15 ε) ∧
  (∀ ε : ℝ, ε < 1709 / 10000 → ¬ Works 16 ε) ∧
  (∀ ε : ℝ, ε < 1641 / 10000 → ¬ Works 17 ε) ∧
  (∀ ε : ℝ, ε < 1578 / 10000 → ¬ Works 18 ε) ∧
  (∀ ε : ℝ, ε < 1521 / 10000 → ¬ Works 19 ε) ∧
  (∀ ε : ℝ, ε < 1469 / 10000 → ¬ Works 20 ε)

end P

end WeakNets.TenToTwentyLower
