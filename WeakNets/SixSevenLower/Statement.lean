import Mathlib

namespace WeakNets.SixSevenLower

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

/-- Lower bounds for six and seven points: ε₆ ≥ 5/14 and ε₇ ≥ 149/450. -/
def Target : Prop :=
  (∀ ε : ℝ, ε < 5 / 14 → ¬ Works 6 ε) ∧ (∀ ε : ℝ, ε < 149 / 450 → ¬ Works 7 ε)

end P

end WeakNets.SixSevenLower
