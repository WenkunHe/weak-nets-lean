import Mathlib

namespace WeakNets.QuarticLower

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

/-- The bound (ln k / ln ln k)⁴ with an explicit constant: for every k ≥ 3, k points do not suffice at a ratio ε with k·ε < (ln k / ln ln k)⁴ / (896 · 128⁴). -/
def Target : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
    k * ε < 1 / (896 * 128 ^ 4) * (Real.log k / Real.log (Real.log k)) ^ 4 → ¬ Works k ε

end P

end WeakNets.QuarticLower
