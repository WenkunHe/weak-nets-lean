import Mathlib

namespace WeakNets.FiveUpper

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

/-- Five points suffice at ratio 5/12 (ε₅ ≤ 5/12). -/
def Target : Prop := Works 5 (5 / 12)

end P

end WeakNets.FiveUpper
