import Mathlib

namespace WeakNets.TenUpLower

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

/-- Lower bounds for ten and more points: ε_k is larger than the listed value for 10 ≤ k ≤ 21, and
ε_k > 4/(k+5) for every k ≥ 22. -/
def Target : Prop :=
  (∀ ε : ℝ, ε ≤ 2420 / 10000 → ¬ Works 10 ε) ∧
  (∀ ε : ℝ, ε ≤ 2288 / 10000 → ¬ Works 11 ε) ∧
  (∀ ε : ℝ, ε ≤ 2172 / 10000 → ¬ Works 12 ε) ∧
  (∀ ε : ℝ, ε ≤ 2069 / 10000 → ¬ Works 13 ε) ∧
  (∀ ε : ℝ, ε ≤ 1977 / 10000 → ¬ Works 14 ε) ∧
  (∀ ε : ℝ, ε ≤ 1895 / 10000 → ¬ Works 15 ε) ∧
  (∀ ε : ℝ, ε ≤ 1820 / 10000 → ¬ Works 16 ε) ∧
  (∀ ε : ℝ, ε ≤ 1752 / 10000 → ¬ Works 17 ε) ∧
  (∀ ε : ℝ, ε ≤ 1689 / 10000 → ¬ Works 18 ε) ∧
  (∀ ε : ℝ, ε ≤ 1631 / 10000 → ¬ Works 19 ε) ∧
  (∀ ε : ℝ, ε ≤ 1578 / 10000 → ¬ Works 20 ε) ∧
  (∀ ε : ℝ, ε ≤ 1528 / 10000 → ¬ Works 21 ε) ∧
  (∀ k : ℕ, 22 ≤ k → ∀ ε : ℝ, ε ≤ 4 / ((k : ℝ) + 5) → ¬ Works k ε)

end P

end WeakNets.TenUpLower
