import Mathlib

namespace WeakNets.FewerLogs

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

/-- An upper bound with a smaller power of the logarithm: for some C and every k ≥ 3, the ratio C (ln k · (1 + ln ln k))^(2/3) k^(-2/3) works for k points. -/
def Target : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    Works k (C * (Real.log k * (1 + Real.log (Real.log k))) ^ ((2 : ℝ) / 3) * (k : ℝ) ^ (-((2 : ℝ) / 3)))

end P

end WeakNets.FewerLogs
