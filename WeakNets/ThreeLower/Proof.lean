import Mathlib
import WeakNets.ThreeLower.Statement

namespace WeakNets.ThreeLower

/-!
# Three thin arms

For every n ≥ 7 the 3n sites on the three arms below have the following property.
Given any three probes, one can intersect three open halfplanes, one avoiding
each probe, while retaining at least 3(n-6)/2 sites. The construction uses
exponential spacing in the longitudinal coordinate and unit transverse steps.

The counting argument is independent of the coordinates. Each probe has one
of six possible types. For each unordered triple of types we exhibit a few
candidate triples of cuts and prove by integer arithmetic that they cannot
all fail. The parameters of the cuts and the length of the arms are arbitrary.
-/

open P Finset
open scoped Classical
namespace Arms
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.all false
abbrev A := Fin 3
/-- For each arm, the two entries bound the number of losses in a terminal
interval and in an additional arbitrary subset. Terminal intervals on the
same arm are nested, so their union costs only the maximum of their lengths. -/
abbrev Cost := A → ℕ × ℕ

def plus (i : A) : A := ![1,2,0] i
def minus (i : A) : A := ![2,0,1] i
def single (i : A) (x : ℕ) : Cost := fun j => if j = i then (x,0) else (0,0)
def cut (i j : A) (x n : ℕ) : Cost := fun k =>
  if k = i then (0,x) else if k = j then (n,0) else (0,0)
def both (i j : A) (x y n : ℕ) : Cost := fun k =>
  if k = i then (0,x) else if k = j then (0,y) else (n,0)
def score (n : ℕ) (c d e : Cost) (k : A) :=
  min n (max (c k).1 (max (d k).1 (e k).1) + (c k).2 + (d k).2 + (e k).2)
def lose (n : ℕ) (c d e : Cost) : Prop :=
  3*n < 2 * (score n c d e 0 + score n c d e 1 + score n c d e 2)

/-- A probe near arm i. Its first cut retains a prefix of size x+y on i
and both other arms. The other cuts each drop one of those arms and one
of two complementary pieces of the prefix. -/
def V (i : A) (n : ℕ) (F : Cost → Prop) : Prop :=
  ∃ x y : ℕ, x+y ≤ n ∧ F (single i (n-(x+y))) ∧
    F (cut i (plus i) x n) ∧ F (cut i (minus i) y n)
/-- The edge opposite i. The two prefix cuts concern the arms other than i.
The third cut retains both complementary tails. -/
def E (i : A) (n : ℕ) (F : Cost → Prop) : Prop :=
  ∃ x y : ℕ, x ≤ n ∧ y ≤ n ∧ F (single (plus i) (n-x)) ∧
    F (single (minus i) (n-y)) ∧ F (both (plus i) (minus i) x y n)
def Offers (n : ℕ) (F : Cost → Prop) := V 0 n F ∨ V 1 n F ∨ V 2 n F ∨ E 0 n F ∨ E 1 n F ∨ E 2 n F
def Fail (n : ℕ) (F G H : Cost → Prop) := ∀ c d e, F c → G d → H e → lose n c d e
variable {n : ℕ} {F G H : Cost → Prop}
theorem Fail.s12 (h : Fail n F G H) : Fail n G F H := by
  intro d c e hd hc he
  specialize h c d e hc hd he
  simp only [lose, score, max_comm, max_left_comm, max_assoc, add_comm, add_left_comm, add_assoc] at h ⊢
  exact h
theorem Fail.s23 (h : Fail n F G H) : Fail n F H G := by
  intro c e d hc he hd
  specialize h c d e hc hd he
  simp only [lose, score, max_comm, max_left_comm, max_assoc, add_comm, add_left_comm, add_assoc] at h ⊢
  exact h

/- The digits 0,1,2 denote V on these arms and 3,4,5 denote E opposite them.
The 56 lemmas cover all unordered triples. Each uses only the indicated
choices from the assumption that every triple loses more than half. -/
theorem g000 (pF : V 0 n F) (pG : V 0 n G) (pH : V 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g001 (pF : V 0 n F) (pG : V 0 n G) (pH : V 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G0 H2
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g002 (pF : V 0 n F) (pG : V 0 n G) (pH : V 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g003 (pF : V 0 n F) (pG : V 0 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G0 H1
  have u2 := h _ _ _ F0 G0 H2
  have u3 := h _ _ _ F1 G1 H0
  have u4 := h _ _ _ F2 G2 H1
  have u5 := h _ _ _ F1 G0 H0
  have u6 := h _ _ _ F0 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1 u2 u3 u4 u5 u6
  omega
theorem g004 (pF : V 0 n F) (pG : V 0 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g005 (pF : V 0 n F) (pG : V 0 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g011 (pF : V 0 n F) (pG : V 1 n G) (pH : V 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g012 (pF : V 0 n F) (pG : V 1 n G) (pH : V 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G2 H1
  have u2 := h _ _ _ F1 G0 H2
  have u3 := h _ _ _ F2 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1 u2 u3
  omega
theorem g013 (pF : V 0 n F) (pG : V 1 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g014 (pF : V 0 n F) (pG : V 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F0 G2 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g015 (pF : V 0 n F) (pG : V 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F1 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g022 (pF : V 0 n F) (pG : V 2 n G) (pH : V 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F2 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g023 (pF : V 0 n F) (pG : V 2 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F2 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g024 (pF : V 0 n F) (pG : V 2 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F2 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g025 (pF : V 0 n F) (pG : V 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g033 (pF : V 0 n F) (pG : E 0 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g034 (pF : V 0 n F) (pG : E 0 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  have u1 := h _ _ _ F2 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g035 (pF : V 0 n F) (pG : E 0 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F1 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g044 (pF : V 0 n F) (pG : E 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g045 (pF : V 0 n F) (pG : E 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g055 (pF : V 0 n F) (pG : E 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g111 (pF : V 1 n F) (pG : V 1 n G) (pH : V 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g112 (pF : V 1 n F) (pG : V 1 n G) (pH : V 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G0 H2
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g113 (pF : V 1 n F) (pG : V 1 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g114 (pF : V 1 n F) (pG : V 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G0 H1
  have u2 := h _ _ _ F0 G0 H2
  have u3 := h _ _ _ F1 G1 H0
  have u4 := h _ _ _ F2 G2 H1
  have u5 := h _ _ _ F1 G0 H0
  have u6 := h _ _ _ F0 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1 u2 u3 u4 u5 u6
  omega
theorem g115 (pF : V 1 n F) (pG : V 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g122 (pF : V 1 n F) (pG : V 2 n G) (pH : V 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g123 (pF : V 1 n F) (pG : V 2 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F1 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g124 (pF : V 1 n F) (pG : V 2 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g125 (pF : V 1 n F) (pG : V 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F0 G2 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g133 (pF : V 1 n F) (pG : E 0 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g134 (pF : V 1 n F) (pG : E 0 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  have u1 := h _ _ _ F1 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g135 (pF : V 1 n F) (pG : E 0 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g144 (pF : V 1 n F) (pG : E 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H1
  have u1 := h _ _ _ F2 G1 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g145 (pF : V 1 n F) (pG : E 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  have u1 := h _ _ _ F2 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g155 (pF : V 1 n F) (pG : E 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g222 (pF : V 2 n F) (pG : V 2 n G) (pH : V 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g223 (pF : V 2 n F) (pG : V 2 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g224 (pF : V 2 n F) (pG : V 2 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g225 (pF : V 2 n F) (pG : V 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F0 G0 H1
  have u2 := h _ _ _ F0 G0 H2
  have u3 := h _ _ _ F1 G1 H0
  have u4 := h _ _ _ F2 G2 H1
  have u5 := h _ _ _ F1 G0 H0
  have u6 := h _ _ _ F0 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1 u2 u3 u4 u5 u6
  omega
theorem g233 (pF : V 2 n F) (pG : E 0 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g234 (pF : V 2 n F) (pG : E 0 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g235 (pF : V 2 n F) (pG : E 0 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  have u1 := h _ _ _ F2 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g244 (pF : V 2 n F) (pG : E 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g245 (pF : V 2 n F) (pG : E 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  have u1 := h _ _ _ F1 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g255 (pF : V 2 n F) (pG : E 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  have u1 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0 u1
  omega
theorem g333 (pF : E 0 n F) (pG : E 0 n G) (pH : E 0 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g334 (pF : E 0 n F) (pG : E 0 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F1 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g335 (pF : E 0 n F) (pG : E 0 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g344 (pF : E 0 n F) (pG : E 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g345 (pF : E 0 n F) (pG : E 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H0
  have u1 := h _ _ _ F1 G1 H0
  have u2 := h _ _ _ F2 G1 H0
  have u3 := h _ _ _ F0 G0 H1
  have u4 := h _ _ _ F0 G1 H1
  have u5 := h _ _ _ F0 G2 H1
  have u6 := h _ _ _ F1 G0 H0
  have u7 := h _ _ _ F1 G0 H1
  have u8 := h _ _ _ F1 G0 H2
  simp [lose, score, single, cut, both, plus, minus] at u0 u1 u2 u3 u4 u5 u6 u7 u8
  omega
theorem g355 (pF : E 0 n F) (pG : E 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G1 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g444 (pF : E 1 n F) (pG : E 1 n G) (pH : E 1 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F1 G1 H1
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g445 (pF : E 1 n F) (pG : E 1 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F1 G1 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g455 (pF : E 1 n F) (pG : E 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F1 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem g555 (pF : E 2 n F) (pG : E 2 n G) (pH : E 2 n H) (h : Fail n F G H) : False := by
  obtain ⟨xF, yF, bF, dF, F0, F1, F2⟩ := pF
  obtain ⟨xG, yG, bG, dG, G0, G1, G2⟩ := pG
  obtain ⟨xH, yH, bH, dH, H0, H1, H2⟩ := pH
  have u0 := h _ _ _ F0 G0 H0
  simp [lose, score, single, cut, both, plus, minus] at u0
  omega
theorem game (f : Offers n F) (g : Offers n G) (k : Offers n H) (h : Fail n F G H) : False := by
  rcases f with a|a|a|a|a|a <;> rcases g with b|b|b|b|b|b <;> rcases k with c|c|c|c|c|c
  · exact g000 a b c h
  · exact g001 a b c h
  · exact g002 a b c h
  · exact g003 a b c h
  · exact g004 a b c h
  · exact g005 a b c h
  · exact g001 a c b h.s23
  · exact g011 a b c h
  · exact g012 a b c h
  · exact g013 a b c h
  · exact g014 a b c h
  · exact g015 a b c h
  · exact g002 a c b h.s23
  · exact g012 a c b h.s23
  · exact g022 a b c h
  · exact g023 a b c h
  · exact g024 a b c h
  · exact g025 a b c h
  · exact g003 a c b h.s23
  · exact g013 a c b h.s23
  · exact g023 a c b h.s23
  · exact g033 a b c h
  · exact g034 a b c h
  · exact g035 a b c h
  · exact g004 a c b h.s23
  · exact g014 a c b h.s23
  · exact g024 a c b h.s23
  · exact g034 a c b h.s23
  · exact g044 a b c h
  · exact g045 a b c h
  · exact g005 a c b h.s23
  · exact g015 a c b h.s23
  · exact g025 a c b h.s23
  · exact g035 a c b h.s23
  · exact g045 a c b h.s23
  · exact g055 a b c h
  · exact g001 b c a h.s12.s23
  · exact g011 b a c h.s12
  · exact g012 b a c h.s12
  · exact g013 b a c h.s12
  · exact g014 b a c h.s12
  · exact g015 b a c h.s12
  · exact g011 c a b h.s23.s12
  · exact g111 a b c h
  · exact g112 a b c h
  · exact g113 a b c h
  · exact g114 a b c h
  · exact g115 a b c h
  · exact g012 c a b h.s23.s12
  · exact g112 a c b h.s23
  · exact g122 a b c h
  · exact g123 a b c h
  · exact g124 a b c h
  · exact g125 a b c h
  · exact g013 c a b h.s23.s12
  · exact g113 a c b h.s23
  · exact g123 a c b h.s23
  · exact g133 a b c h
  · exact g134 a b c h
  · exact g135 a b c h
  · exact g014 c a b h.s23.s12
  · exact g114 a c b h.s23
  · exact g124 a c b h.s23
  · exact g134 a c b h.s23
  · exact g144 a b c h
  · exact g145 a b c h
  · exact g015 c a b h.s23.s12
  · exact g115 a c b h.s23
  · exact g125 a c b h.s23
  · exact g135 a c b h.s23
  · exact g145 a c b h.s23
  · exact g155 a b c h
  · exact g002 b c a h.s12.s23
  · exact g012 b c a h.s12.s23
  · exact g022 b a c h.s12
  · exact g023 b a c h.s12
  · exact g024 b a c h.s12
  · exact g025 b a c h.s12
  · exact g012 c b a h.s12.s23.s12
  · exact g112 b c a h.s12.s23
  · exact g122 b a c h.s12
  · exact g123 b a c h.s12
  · exact g124 b a c h.s12
  · exact g125 b a c h.s12
  · exact g022 c a b h.s23.s12
  · exact g122 c a b h.s23.s12
  · exact g222 a b c h
  · exact g223 a b c h
  · exact g224 a b c h
  · exact g225 a b c h
  · exact g023 c a b h.s23.s12
  · exact g123 c a b h.s23.s12
  · exact g223 a c b h.s23
  · exact g233 a b c h
  · exact g234 a b c h
  · exact g235 a b c h
  · exact g024 c a b h.s23.s12
  · exact g124 c a b h.s23.s12
  · exact g224 a c b h.s23
  · exact g234 a c b h.s23
  · exact g244 a b c h
  · exact g245 a b c h
  · exact g025 c a b h.s23.s12
  · exact g125 c a b h.s23.s12
  · exact g225 a c b h.s23
  · exact g235 a c b h.s23
  · exact g245 a c b h.s23
  · exact g255 a b c h
  · exact g003 b c a h.s12.s23
  · exact g013 b c a h.s12.s23
  · exact g023 b c a h.s12.s23
  · exact g033 b a c h.s12
  · exact g034 b a c h.s12
  · exact g035 b a c h.s12
  · exact g013 c b a h.s12.s23.s12
  · exact g113 b c a h.s12.s23
  · exact g123 b c a h.s12.s23
  · exact g133 b a c h.s12
  · exact g134 b a c h.s12
  · exact g135 b a c h.s12
  · exact g023 c b a h.s12.s23.s12
  · exact g123 c b a h.s12.s23.s12
  · exact g223 b c a h.s12.s23
  · exact g233 b a c h.s12
  · exact g234 b a c h.s12
  · exact g235 b a c h.s12
  · exact g033 c a b h.s23.s12
  · exact g133 c a b h.s23.s12
  · exact g233 c a b h.s23.s12
  · exact g333 a b c h
  · exact g334 a b c h
  · exact g335 a b c h
  · exact g034 c a b h.s23.s12
  · exact g134 c a b h.s23.s12
  · exact g234 c a b h.s23.s12
  · exact g334 a c b h.s23
  · exact g344 a b c h
  · exact g345 a b c h
  · exact g035 c a b h.s23.s12
  · exact g135 c a b h.s23.s12
  · exact g235 c a b h.s23.s12
  · exact g335 a c b h.s23
  · exact g345 a c b h.s23
  · exact g355 a b c h
  · exact g004 b c a h.s12.s23
  · exact g014 b c a h.s12.s23
  · exact g024 b c a h.s12.s23
  · exact g034 b c a h.s12.s23
  · exact g044 b a c h.s12
  · exact g045 b a c h.s12
  · exact g014 c b a h.s12.s23.s12
  · exact g114 b c a h.s12.s23
  · exact g124 b c a h.s12.s23
  · exact g134 b c a h.s12.s23
  · exact g144 b a c h.s12
  · exact g145 b a c h.s12
  · exact g024 c b a h.s12.s23.s12
  · exact g124 c b a h.s12.s23.s12
  · exact g224 b c a h.s12.s23
  · exact g234 b c a h.s12.s23
  · exact g244 b a c h.s12
  · exact g245 b a c h.s12
  · exact g034 c b a h.s12.s23.s12
  · exact g134 c b a h.s12.s23.s12
  · exact g234 c b a h.s12.s23.s12
  · exact g334 b c a h.s12.s23
  · exact g344 b a c h.s12
  · exact g345 b a c h.s12
  · exact g044 c a b h.s23.s12
  · exact g144 c a b h.s23.s12
  · exact g244 c a b h.s23.s12
  · exact g344 c a b h.s23.s12
  · exact g444 a b c h
  · exact g445 a b c h
  · exact g045 c a b h.s23.s12
  · exact g145 c a b h.s23.s12
  · exact g245 c a b h.s23.s12
  · exact g345 c a b h.s23.s12
  · exact g445 a c b h.s23
  · exact g455 a b c h
  · exact g005 b c a h.s12.s23
  · exact g015 b c a h.s12.s23
  · exact g025 b c a h.s12.s23
  · exact g035 b c a h.s12.s23
  · exact g045 b c a h.s12.s23
  · exact g055 b a c h.s12
  · exact g015 c b a h.s12.s23.s12
  · exact g115 b c a h.s12.s23
  · exact g125 b c a h.s12.s23
  · exact g135 b c a h.s12.s23
  · exact g145 b c a h.s12.s23
  · exact g155 b a c h.s12
  · exact g025 c b a h.s12.s23.s12
  · exact g125 c b a h.s12.s23.s12
  · exact g225 b c a h.s12.s23
  · exact g235 b c a h.s12.s23
  · exact g245 b c a h.s12.s23
  · exact g255 b a c h.s12
  · exact g035 c b a h.s12.s23.s12
  · exact g135 c b a h.s12.s23.s12
  · exact g235 c b a h.s12.s23.s12
  · exact g335 b c a h.s12.s23
  · exact g345 b c a h.s12.s23
  · exact g355 b a c h.s12
  · exact g045 c b a h.s12.s23.s12
  · exact g145 c b a h.s12.s23.s12
  · exact g245 c b a h.s12.s23.s12
  · exact g345 c b a h.s12.s23.s12
  · exact g445 b c a h.s12.s23
  · exact g455 b a c h.s12
  · exact g055 c a b h.s23.s12
  · exact g155 c a b h.s23.s12
  · exact g255 c a b h.s23.s12
  · exact g355 c a b h.s23.s12
  · exact g455 c a b h.s23.s12
  · exact g555 a b c h

variable {g : Finset ℕ} {p : A → ℕ → Plane} {q : Plane}
/- Relate the numerical bounds to actual sets of levels omitted by a cut. -/
def Tail (g u : Finset ℕ) := ∀ k ∈ u, ∀ l ∈ g, k ≤ l → l ∈ u
def Bill (g : Finset ℕ) (P : ℕ → Prop) (b : ℕ × ℕ) :=
  ∃ t u : Finset ℕ, Tail g t ∧ t ⊆ g ∧ t.card ≤ b.1 ∧ u.card ≤ b.2 ∧
    ∀ k ∈ g, k ∉ t → k ∉ u → P k
def Fit (g : Finset ℕ) (p : A → ℕ → Plane) (q : Plane) (c : Cost) :=
  ∃ S : Set Plane, Convex ℝ S ∧ q ∉ S ∧ ∀ i, Bill g (fun k => p i k ∈ S) (c i)
theorem free {P : ℕ → Prop} (h : ∀ k ∈ g, P k) : Bill g P (0,0) :=
  ⟨∅,∅,by simp [Tail], by simp, by simp, by simp, fun k hk _ _ => h k hk⟩
theorem allBill {P : ℕ → Prop} : Bill g P (g.card,0) :=
  ⟨g,∅,fun _ _ _ h _ => h, Subset.rfl, le_rfl, by simp, fun _ h a => (a h).elim⟩
theorem fee {P : ℕ → Prop} (u : Finset ℕ) (h : ∀ k ∈ g, k ∉ u → P k) : Bill g P (0,u.card) :=
  ⟨∅,u,by simp [Tail],by simp,by simp, le_rfl,fun k hk _ => h k hk⟩
theorem pay {P : ℕ → Prop} {v : Finset ℕ} (hv : v ⊆ g) (ht : Tail g (g \ v))
    (h : ∀ k ∈ v, P k) : Bill g P (g.card-v.card,0) := by
  refine ⟨g \ v,∅,ht,sdiff_subset,?_,by simp,?_⟩
  · simp [card_sdiff_of_subset hv]
  · intro k hk hx _
    exact h k (by simpa [hk] using hx)
theorem tailmax {s t : Finset ℕ} (hs : Tail g s) (ht : Tail g t) (us : s ⊆ g) (ut : t ⊆ g) :
    (s ∪ t).card ≤ max s.card t.card := by
  by_cases h : s ⊆ t
  · rw [union_eq_right.mpr h]; exact le_max_right _ _
  obtain ⟨i,hi,hni⟩ := not_subset.mp h
  have : t ⊆ s := by
    intro j hj
    rcases le_total i j with h'|h'
    · exact hs i hi j (ut hj) h'
    · exact (hni (ht j hj i (us hi) h')).elim
  rw [union_eq_left.mpr this]; exact le_max_left _ _
theorem tally (c d e : Cost) (i : A) (P Q R : ℕ → Prop)
    (b : Bill g P (c i)) (b' : Bill g Q (d i)) (b'' : Bill g R (e i)) :
    g.card ≤ (g.filter (fun k => P k ∧ Q k ∧ R k)).card + score g.card c d e i := by
  obtain ⟨s,u,hs,is,bs,bu,ps⟩ := b
  obtain ⟨t,v,ht,it',bt,bv,pt⟩ := b'
  obtain ⟨w,z,hw,iw,bw,bz,pw⟩ := b''
  have ht' : Tail g (t ∪ w) := by
    intro k hk l hl h
    rcases mem_union.mp hk with h'|h'
    · exact mem_union_left _ (ht _ h' l hl h)
    · exact mem_union_right _ (hw _ h' l hl h)
  have h1 := tailmax ht hw it' iw
  have h2 := tailmax hs ht' is (union_subset it' iw)
  let K := g.filter (fun k => P k ∧ Q k ∧ R k)
  have sub : g ⊆ K ∪ (s ∪ (t ∪ w)) ∪ u ∪ v ∪ z := by
    intro k hk
    simp only [K, mem_union, mem_filter]
    specialize ps k hk
    specialize pt k hk
    specialize pw k hk
    tauto
  have h3 := card_le_card sub
  have h4 := card_union_le K (s ∪ (t ∪ w))
  have h5 := card_union_le (K ∪ (s ∪ (t ∪ w))) u
  have h6 := card_union_le (K ∪ (s ∪ (t ∪ w)) ∪ u) v
  have h7 := card_union_le (K ∪ (s ∪ (t ∪ w)) ∪ u ∪ v) z
  unfold score
  change _ ≤ K.card + _
  omega
/- In the cyclic basis e₀=(1,0), e₁=(0,1), e₂=(-1,-1), the k-th point of
arm i is R(n,k) eᵢ + k eᵢ₊₁. Levels here are indexed from zero. -/
def R (n k : ℕ) : ℝ := (1000*(n:ℝ))^(k+1)
def pt (n : ℕ) (i : A) (k : ℕ) : Plane :=
  ![(!₂[R n k, (k:ℝ)] : Plane), !₂[-(k:ℝ), R n k - k], !₂[(k:ℝ)-R n k, -R n k]] i
def X (i : A) (q : Plane) : ℝ := ![2*q 0 - q 1, 2*q 1-q 0, -q 0-q 1] i
def Y (i : A) (q : Plane) : ℝ := ![q 1,-q 0,q 0-q 1] i
theorem xyz (i : A) (k : ℕ) :
    X i (pt n i k) = 2*R n k-k ∧ Y i (pt n i k) = k ∧
    X i (pt n (plus i) k) = -R n k-k ∧ Y i (pt n (plus i) k) = R n k-k ∧
    X i (pt n (minus i) k) = -R n k+2*k ∧ Y i (pt n (minus i) k) = -R n k := by
  fin_cases i <;> simp [pt,X,Y,plus,minus]
  all_goals repeat' first | constructor | ring1
theorem coord (q : Plane) : ∃ i : A, |Y i q| ≤ X i q := by
  obtain ⟨i,_,h⟩ := exists_max_image (univ : Finset A) (fun i => X i q) univ_nonempty
  refine ⟨i, abs_le.mpr ?_⟩
  have hp := h (plus i) (mem_univ _)
  have hm := h (minus i) (mem_univ _)
  fin_cases i <;> simp [X,Y,plus,minus] at hp hm ⊢ <;> constructor <;> linarith
theorem perm (i j : A) : j=i ∨ j=plus i ∨ j=minus i := by
  revert i j; decide
theorem rmin (hn : 1 ≤ n) (k : ℕ) : 1000*(n:ℝ) ≤ R n k := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold R
  rw [pow_succ]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
theorem rinc (hn : 1 ≤ n) {k l : ℕ} (hkl : k < l) : 1000*(n:ℝ)*R n k ≤ R n l := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold R
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by omega)
theorem rmono (hn : 1 ≤ n) {k l : ℕ} (hkl : k ≤ l) : R n k ≤ R n l := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact pow_le_pow_right₀ (by linarith) (by omega : k+1 ≤ l+1)
theorem ptinj (hn : 1 ≤ n) : Set.InjOn (fun z : A × ℕ => pt n z.1 z.2)
    ((univ ×ˢ range n : Finset (A × ℕ)) : Set (A × ℕ)) := by
  rintro ⟨i,k⟩ hk ⟨j,l⟩ hl e
  change pt n i k = pt n j l at e
  have hk' : (k:ℝ) < n := by exact_mod_cast (show k < n by simpa using hk)
  have hl' : (l:ℝ) < n := by exact_mod_cast (show l < n by simpa using hl)
  have x := congrArg (X i) e
  have y := congrArg (Y i) e
  obtain ⟨a,b,_⟩ := xyz (n:=n) i k
  obtain ⟨c,d,f,_,h,_⟩ := xyz (n:=n) i l
  rcases perm i j with rfl|rfl|rfl
  · have : (k:ℝ) = l := by linarith
    exact Prod.ext rfl (by change k=l; exact_mod_cast this)
  all_goals exfalso; linarith [rmin hn k, rmin hn l, Nat.cast_nonneg (α:=ℝ) l]

def line (i : A) (u v : ℝ) (q : Plane) : Set Plane :=
  {z | u*X i z+v*Y i z > u*X i q+v*Y i q}
theorem lineOk (i : A) (u v : ℝ) (q : Plane) :
    Convex ℝ (line i u v q) ∧ q ∉ line i u v q := by
  refine ⟨convex_halfSpace_gt (f:=fun z => u*X i z+v*Y i z) ?_ _, by simp [line]⟩
  constructor
  · intro z w
    fin_cases i <;> simp [X,Y] <;> ring
  · intro c z
    fin_cases i <;> simp [X,Y] <;> ring
/-- Each probe spoils at most two levels. All three arms lose these same
levels before any of the cardinality estimates are applied. -/
def bad (n : ℕ) (a b : ℝ) : Finset ℕ :=
  ((range n).filter fun k => a ≤ 2*R n k ∧ R n k < 64*n*(1+a)) ∪
    (if |b| ≤ 2*(n:ℝ) then (range n).filter fun k => |(k:ℝ)-b| < 1/4
      else (range n).filter fun k => |b| ≤ 4*R n k ∧ R n k < 4*|b|)
theorem smallcard (s : Finset ℕ) (h : ∀ k ∈ s, ∀ l ∈ s, k < l → False) : s.card ≤ 1 := by
  apply card_le_one.mpr
  intro k hk l hl
  rcases lt_trichotomy k l with a|a|a
  · exact (h k hk l hl a).elim
  · exact a
  · exact (h l hl k hk a).elim
theorem badcard (hn : 1 ≤ n) (a b : ℝ) : (bad n a b).card ≤ 2 := by
  have hr : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold bad
  apply le_trans (card_union_le _ _)
  refine Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 1 from ?_)
  · apply smallcard
    intro k hk l hl hkl
    have ha := (mem_filter.mp hk).2.1
    have hb := (mem_filter.mp hl).2.2
    have hw := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) n)
    have hx := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ R n k by linarith [rmin hn k]) (Nat.cast_nonneg (α:=ℝ) n)
    nlinarith only [rinc hn hkl, hw, hx, hb, hr]
  · split
    · apply smallcard
      intro k hk l hl hkl
      have hc : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l from hkl)
      linarith [(abs_lt.mp (mem_filter.mp hk).2).1, (abs_lt.mp (mem_filter.mp hl).2).2]
    · apply smallcard
      intro k hk l hl hkl
      have ha := (mem_filter.mp hk).2.1
      have hb := (mem_filter.mp hl).2.2
      have hx := mul_le_mul_of_nonneg_right hr (show 0 ≤ R n k by linarith [rmin hn k])
      nlinarith only [rinc hn hkl, ha, hb, hx, rmin hn k, hr]

structure Good (n : ℕ) (g : Finset ℕ) (a b : ℝ) : Prop where
  pos : 1 ≤ n
  bound : |b| ≤ a
  sub : g ⊆ range n
  outer : ∀ k ∈ g, a ≤ 2*R n k → 64*n*(1+a) ≤ R n k
  tie : |b| ≤ 2*(n:ℝ) → ∀ k ∈ g, 1/4 ≤ |(k:ℝ)-b|
  outer' : 2*(n:ℝ) < |b| → ∀ k ∈ g, |b| ≤ 4*R n k → 4*|b| ≤ R n k

theorem good {a b : ℝ} (hn : 1 ≤ n) (h : |b| ≤ a) (hg : g ⊆ range n)
    (d : ∀ k ∈ g, k ∉ bad n a b) : Good n g a b := by
  refine ⟨hn,h,hg,?_,?_,?_⟩
  · intro k hk e
    exact le_of_not_gt fun f => d k hk (mem_union_left _ (mem_filter.mpr ⟨hg hk,e,f⟩))
  · intro e k hk
    apply le_of_not_gt
    intro f
    apply d k hk
    unfold bad
    rw [if_pos e]
    exact mem_union_right _ (mem_filter.mpr ⟨hg hk,f⟩)
  · intro e k hk w
    apply le_of_not_gt
    intro f
    apply d k hk
    unfold bad
    rw [if_neg (not_le.mpr e)]
    exact mem_union_right _ (mem_filter.mpr ⟨hg hk,w,f⟩)

/- The radial cut uses X < a. The other cuts use
±(Y-b) + tilt(a,d) (X-a) > 0. Here d is 1 for a small transverse
coordinate and |b| otherwise. -/
def tilt (a d : ℝ) : ℝ := d/(8*(1+a))
theorem slopes {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hn : d ≤ 1+a) :
    0 < tilt a d ∧ tilt a d ≤ 1/8 ∧ tilt a d*(1+a)=d/8 := by
  unfold tilt
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  field_simp

variable {i : A}
theorem basic (h : Good n g (X i q) (Y i q)) {k : ℕ} (hk : k ∈ g) :
    (1:ℝ) ≤ n ∧ (0:ℝ) ≤ k ∧ (k:ℝ) < n ∧ 1000*(n:ℝ) ≤ R n k := by
  exact ⟨by exact_mod_cast h.pos, Nat.cast_nonneg _,by exact_mod_cast mem_range.mp (h.sub hk),rmin h.pos _⟩

theorem estimate (h : Good n g (X i q) (Y i q)) {d : ℝ}
    (hd : 0 < d) (hu : d ≤ 1+X i q) {k : ℕ} (hk : k ∈ g) :
    let L := tilt (X i q) d;
    -d/8 ≤ L*(X i (pt n i k)-X i q) ∧
    (X i q ≤ 2*R n k → 8*n*d-d/8 ≤ L*(X i (pt n i k)-X i q)) ∧
    -(R n k+n)/8-d/8 ≤ L*(X i (pt n (plus i) k)-X i q) ∧
    -(R n k+n)/8-d/8 ≤ L*(X i (pt n (minus i) k)-X i q) := by
  obtain ⟨hn,kl,ku,hr⟩ := basic h hk
  obtain ⟨a,_,c,_,e,_⟩ := xyz (n:=n) i k
  obtain ⟨u,v,w⟩ := slopes ((abs_nonneg _).trans h.bound) hd hu
  dsimp only
  rw [a,c,e]
  let L := tilt (X i q) d
  have tl : 0 ≤ L := u.le
  have tr : L * X i q ≤ d/8 := by unfold L; nlinarith only [u,w]
  have t0 := mul_nonneg tl (show 0 ≤ 2*R n k-k by linarith)
  have t1 := mul_le_mul_of_nonneg_left (show -(R n k+n) ≤ -R n k-k by linarith) tl
  have t2 := mul_le_mul_of_nonneg_left (show -(R n k+n) ≤ -R n k +2*k by linarith) tl
  have t3 := mul_le_mul_of_nonneg_right v (show 0 ≤ R n k+n by linarith)
  refine ⟨?_,?_,?_,?_⟩
  · unfold L at *; linarith only [tr,t0]
  · intro hh
    have hx := mul_le_mul_of_nonneg_left (show 64*n*(1+X i q) ≤ 2*R n k-k by linarith [h.outer k hk hh]) tl
    have hy := congrArg (fun z : ℝ => 64*n*z) w
    unfold L at *
    linarith only [tr,hx,hy]
  · unfold L at *; linarith only [tr,t1,t3]
  · unfold L at *; linarith only [tr,t2,t3]

def pre (g : Finset ℕ) (n : ℕ) (a : ℝ) := g.filter fun k => 2*R n k < a
theorem preTail {a : ℝ} (hn : 1 ≤ n) : Tail g (g \ pre g n a) := by
  intro k hk l hl hkl
  simp [pre,hl] at hk ⊢
  linarith [rmono hn hkl,hk.2 hk.1]
theorem radial (h : Good n g (X i q) (Y i q)) :
    Fit g (pt n) q (single i (g.card - (pre g n (X i q)).card)) := by
  obtain ⟨h1,h2⟩ := lineOk i (-1) 0 q
  refine ⟨_,h1,h2,fun j => ?_⟩
  have ha := (abs_nonneg _).trans h.bound
  by_cases hj : j = i
  · subst j
    simp only [single,if_pos rfl]
    apply pay (filter_subset _ _) (preTail h.pos)
    intro k hk
    have hh := (mem_filter.mp hk).2
    simp only [line, Set.mem_setOf_eq, (xyz (n:=n) i k).1]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  simp only [single,if_neg hj]
  apply free
  intro k hk
  obtain ⟨hn,kl,ku,hr⟩ := basic h hk
  obtain ⟨_,_,c,_,e,_⟩ := xyz (n:=n) i k
  simp only [line,Set.mem_setOf_eq]
  rcases perm i j with hh|rfl|rfl
  · contradiction
  · linarith
  · linarith

theorem vertexCase (h : Good n g (X i q) (Y i q)) (hs : |Y i q| ≤ 2*(n:ℝ)) :
    V i g.card (Fit g (pt n) q) := by
  let t := pre g n (X i q)
  let u := t.filter fun (k : ℕ) => Y i q ≤ (k:ℝ)
  let v := t \ u
  have sub : u ⊆ t := filter_subset _ _
  have len : u.card+v.card = t.card := by
    rw [add_comm]
    exact card_sdiff_add_card_eq_card sub
  have ht : t ⊆ g := filter_subset _ _
  have hrad := radial h
  change Fit _ _ _ (single i (g.card-t.card)) at hrad
  rw [← len] at hrad
  refine ⟨u.card,v.card,len.le.trans (card_le_card ht),hrad,?_,?_⟩
  · obtain ⟨h1,h2⟩ := lineOk i (tilt (X i q) 1) (-1) q
    refine ⟨_,h1,h2,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [cut, if_pos rfl]
      apply fee u
      intro k hk hu
      obtain ⟨hn,kl,ku,hr⟩ := basic h hk
      obtain ⟨b,c,_⟩ := estimate h (d:=1) (by norm_num) (by linarith [h.bound,abs_nonneg (Y i q)]) hk
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.1]
      by_cases hh : X i q ≤ 2*R n k
      · linarith [c hh,(abs_le.mp hs).1]
      have hy : (k:ℝ) < Y i q := lt_of_not_ge fun hf =>
        hu (mem_filter.mpr ⟨mem_filter.mpr ⟨hk,lt_of_not_ge hh⟩,hf⟩)
      have hw := h.tie hs k hk
      rw [abs_of_neg (sub_neg.mpr hy)] at hw
      linarith
    simp only [cut, if_neg hj]
    split
    · exact allBill
    rename_i hp
    have hx : j = minus i := by rcases perm i j with a|a|a <;> tauto
    subst j
    apply free
    intro k hk
    obtain ⟨hn,kl,ku,hr⟩ := basic h hk
    have b := (estimate h (d:=1) (by norm_num) (by linarith [h.bound,abs_nonneg (Y i q)]) hk).2.2.2
    simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.2.2]
    linarith [(abs_le.mp hs).1]
  · obtain ⟨h1,h2⟩ := lineOk i (tilt (X i q) 1) 1 q
    refine ⟨_,h1,h2,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [cut, if_pos rfl]
      apply fee v
      intro k hk hv
      obtain ⟨hn,kl,ku,hr⟩ := basic h hk
      obtain ⟨b,c,_⟩ := estimate h (d:=1) (by norm_num) (by linarith [h.bound,abs_nonneg (Y i q)]) hk
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.1]
      by_cases hh : X i q ≤ 2*R n k
      · linarith [c hh,(abs_le.mp hs).2]
      have hy : Y i q ≤ (k:ℝ) := le_of_not_gt fun hf =>
        hv (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hk,lt_of_not_ge hh⟩,fun hu => hf.not_ge (mem_filter.mp hu).2⟩)
      have hw := h.tie hs k hk
      rw [abs_of_nonneg (sub_nonneg.mpr hy)] at hw
      linarith
    simp only [cut, if_neg hj]
    split
    · exact allBill
    rename_i hm
    have hx : j = plus i := by rcases perm i j with a|a|a <;> tauto
    subst j
    apply free
    intro k hk
    obtain ⟨hn,kl,ku,hr⟩ := basic h hk
    have b := (estimate h (d:=1) (by norm_num) (by linarith [h.bound,abs_nonneg (Y i q)]) hk).2.2.1
    simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.1]
    linarith [(abs_le.mp hs).2]

theorem offersV {i : A} : V i n F → Offers n F := by
  fin_cases i <;> simp only [Offers] <;> tauto
theorem offersE {i : A} : E i n F → Offers n F := by
  fin_cases i <;> simp only [Offers] <;> tauto
theorem edge {i j : A} (hne : i ≠ j) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    (a : F (single i (n-x))) (b : F (single j (n-y))) (c : F (both i j x y n)) : Offers n F := by
  have hw : (∃ l, plus l = i ∧ minus l = j) ∨ (∃ l, plus l = j ∧ minus l = i) := by
    revert hne
    exact (by decide : ∀ i j : A, i ≠ j → (∃ l, plus l = i ∧ minus l = j) ∨ (∃ l, plus l = j ∧ minus l = i)) i j
  rcases hw with ⟨l,hl,hm⟩|⟨l,hl,hm⟩
  · apply offersE (i:=l)
    unfold E
    rw [hl,hm]
    exact ⟨x,y,hx,hy,a,b,c⟩
  · have he : both i j x y n = both j i y x n := by
      funext k
      simp only [both]
      split_ifs <;> grind
    rw [he] at c
    apply offersE (i:=l)
    unfold E
    rw [hl,hm]
    exact ⟨y,x,hy,hx,b,a,c⟩

theorem largePos (h : Good n g (X i q) (Y i q)) (hs : 2*(n:ℝ) < |Y i q|) (hb : 0 ≤ Y i q) :
    Offers g.card (Fit g (pt n) q) := by
  let u := pre g n (X i q)
  let v := pre g n (|Y i q|/2)
  have hd : 0 < |Y i q| := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hu : |Y i q| ≤ 1+X i q := by linarith [h.bound]
  have hd' := abs_of_nonneg hb
  have ne : i ≠ plus i := by fin_cases i <;> decide
  have s1 : u ⊆ g := filter_subset _ _
  have s2 : v ⊆ g := filter_subset _ _
  apply edge ne (card_le_card s1) (card_le_card s2) (radial h)
  · obtain ⟨h1,h2⟩ := lineOk i (tilt (X i q) |Y i q|) (-1) q
    refine ⟨_,h1,h2,fun l => ?_⟩
    by_cases hl : l = plus i
    · subst l
      simp only [single, if_pos rfl]
      apply pay s2 (preTail h.pos)
      intro k hk
      obtain ⟨hn,kl,ku,hr⟩ := basic h (s2 hk)
      obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu (s2 hk)
      have hr' : 2*R n k < |Y i q|/2 := (mem_filter.mp hk).2
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.1]
      linarith
    simp only [single, if_neg hl]
    apply free
    intro k hk
    obtain ⟨hn,kl,ku,hr⟩ := basic h hk
    obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu hk
    rcases perm i l with hl0|hl1|hl2
    · subst l
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.1]
      linarith
    · contradiction
    · subst l
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.2.2]
      linarith
  · obtain ⟨h1,h2⟩ := lineOk i (tilt (X i q) |Y i q|) 1 q
    refine ⟨_,h1,h2,fun l => ?_⟩
    by_cases hl : l = i
    · subst l
      simp only [both,if_pos rfl]
      apply fee u
      intro k hk hu'
      obtain ⟨hn,kl,ku,hr⟩ := basic h hk
      obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu hk
      have ho : X i q ≤ 2*R n k := le_of_not_gt fun e => hu' (mem_filter.mpr ⟨hk,e⟩)
      have hm := mul_le_mul_of_nonneg_right hn hd.le
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.1]
      linarith [bt ho]
    simp only [both,if_neg hl]
    by_cases hh : l = plus i
    · rw [if_pos hh]
      subst l
      apply fee v
      intro k hk hv
      obtain ⟨hn,kl,ku,hr⟩ := basic h hk
      obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu hk
      have ho : |Y i q| ≤ 4*R n k := by
        have hw : |Y i q|/2 ≤ 2*R n k := le_of_not_gt fun e => hv (mem_filter.mpr ⟨hk,e⟩)
        linarith
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.1]
      linarith [h.outer' hs k hk ho]
    rw [if_neg hh]
    exact allBill

theorem largeNeg (h : Good n g (X i q) (Y i q)) (hs : 2*(n:ℝ) < |Y i q|) (hb : Y i q ≤ 0) :
    Offers g.card (Fit g (pt n) q) := by
  let u := pre g n (X i q)
  let v := pre g n (|Y i q|/2)
  have hd : 0 < |Y i q| := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hu : |Y i q| ≤ 1+X i q := by linarith [h.bound]
  have hd' := abs_of_nonpos hb
  have ne : i ≠ minus i := by fin_cases i <;> decide
  have s1 : u ⊆ g := filter_subset _ _
  have s2 : v ⊆ g := filter_subset _ _
  apply edge ne (card_le_card s1) (card_le_card s2) (radial h)
  · obtain ⟨h1,h2⟩ := lineOk i (tilt (X i q) |Y i q|) (1) q
    refine ⟨_,h1,h2,fun l => ?_⟩
    by_cases hl : l = minus i
    · subst l
      simp only [single, if_pos rfl]
      apply pay s2 (preTail h.pos)
      intro k hk
      obtain ⟨hn,kl,ku,hr⟩ := basic h (s2 hk)
      obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu (s2 hk)
      have hr' : 2*R n k < |Y i q|/2 := (mem_filter.mp hk).2
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.2.2]
      linarith
    simp only [single, if_neg hl]
    apply free
    intro k hk
    obtain ⟨hn,kl,ku,hr⟩ := basic h hk
    obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu hk
    rcases perm i l with hl0|hl1|hl2
    · subst l
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.1]
      linarith
    · subst l
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.1]
      linarith
    · contradiction
  · obtain ⟨h1,h2⟩ := lineOk i (tilt (X i q) |Y i q|) (-1) q
    refine ⟨_,h1,h2,fun l => ?_⟩
    by_cases hl : l = i
    · subst l
      simp only [both,if_pos rfl]
      apply fee u
      intro k hk hu'
      obtain ⟨hn,kl,ku,hr⟩ := basic h hk
      obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu hk
      have ho : X i q ≤ 2*R n k := le_of_not_gt fun e => hu' (mem_filter.mpr ⟨hk,e⟩)
      have hm := mul_le_mul_of_nonneg_right hn hd.le
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.1]
      linarith [bt ho]
    simp only [both,if_neg hl]
    by_cases hh : l = minus i
    · rw [if_pos hh]
      subst l
      apply fee v
      intro k hk hv
      obtain ⟨hn,kl,ku,hr⟩ := basic h hk
      obtain ⟨b,bt,b1,b2⟩ := estimate h hd hu hk
      have ho : |Y i q| ≤ 4*R n k := by
        have hw : |Y i q|/2 ≤ 2*R n k := le_of_not_gt fun e => hv (mem_filter.mpr ⟨hk,e⟩)
        linarith
      simp only [line,Set.mem_setOf_eq,(xyz (n:=n) i k).2.2.2.2.2]
      linarith [h.outer' hs k hk ho]
    rw [if_neg hh]
    exact allBill

theorem getOffers (h : Good n g (X i q) (Y i q)) : Offers g.card (Fit g (pt n) q) := by
  rcases le_or_gt |Y i q| (2*(n:ℝ)) with hs|hs
  · exact offersV (vertexCase h hs)
  rcases le_total 0 (Y i q) with hb|hb
  · exact largePos h hs hb
  · exact largeNeg h hs hb

def sites (n : ℕ) : Finset Plane :=
  (univ ×ˢ range n : Finset (A × ℕ)).image fun z => pt n z.1 z.2

theorem sites_card (hn : 1 ≤ n) : (sites n).card = 3*n := by
  unfold sites
  rw [card_image_of_injOn (ptinj hn), card_product,card_range]
  simp [A]

theorem count (hn : 1 ≤ n) (hs : g ⊆ range n) (S : Set Plane) :
    (g.filter (fun k => pt n 0 k ∈ S)).card +
    (g.filter (fun k => pt n 1 k ∈ S)).card +
    (g.filter (fun k => pt n 2 k ∈ S)).card ≤ ((sites n).filter (· ∈ S)).card := by
  let f := fun z : A × ℕ => pt n z.1 z.2
  let L := (univ ×ˢ g : Finset (A × ℕ)).filter fun z => f z ∈ S
  have sub : L ⊆ univ ×ˢ range n := by
    intro z hz
    obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨a,hs b⟩
  have cardL : (L.image f).card = L.card := by
    apply card_image_of_injOn
    exact fun _ hx _ hy => ptinj hn (sub hx) (sub hy)
  have w : L.image f ⊆ (sites n).filter (· ∈ S) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem f (sub hz),(mem_filter.mp hz).2⟩
  have hw := card_le_card w
  rw [cardL] at hw
  refine le_trans (le_of_eq ?_) hw
  unfold L f
  simp only [card_filter, sum_product, Fin.sum_univ_three]

theorem getSet (hn : 1 ≤ n) (q r s : Plane) :
    ∃ C : Set Plane, Convex ℝ C ∧ q ∉ C ∧ r ∉ C ∧ s ∉ C ∧
        3*n ≤ 2*((sites n).filter (· ∈ C)).card + 18 := by
  obtain ⟨i,hi⟩ := coord q
  obtain ⟨j,hj⟩ := coord r
  obtain ⟨k,hk⟩ := coord s
  let a := bad n (X i q) (Y i q)
  let b := bad n (X j r) (Y j r)
  let c := bad n (X k s) (Y k s)
  let g := range n \ (a ∪ b ∪ c)
  have sub : g ⊆ range n := sdiff_subset
  have size : n ≤ g.card + 6 := by
    have h1 : a.card ≤ 2 := badcard hn _ _
    have h2 : b.card ≤ 2 := badcard hn _ _
    have h3 : c.card ≤ 2 := badcard hn _ _
    have h4 := card_union_le a b
    have h5 := card_union_le (a ∪ b) c
    have h6 : range n ⊆ g ∪ (a ∪ b ∪ c) := by
      intro x hx
      simp [g,hx]
    have h7 := card_le_card h6
    rw [card_range] at h7
    have h8 := card_union_le g (a ∪ b ∪ c)
    omega
  have o1 := getOffers (good hn hi sub (fun _ ht h => (mem_sdiff.mp ht).2
    (mem_union_left _ (mem_union_left _ h))))
  have o2 := getOffers (good hn hj sub (fun _ ht h => (mem_sdiff.mp ht).2
    (mem_union_left _ (mem_union_right _ h))))
  have o3 := getOffers (good hn hk sub (fun _ ht h => (mem_sdiff.mp ht).2
    (mem_union_right _ h)))
  by_contra hnogo
  apply game o1 o2 o3
  intro d e f u v w
  obtain ⟨U,hU,nU,bU⟩ := u
  obtain ⟨W,hW,nW,bW⟩ := v
  obtain ⟨Z,hZ,nZ,bZ⟩ := w
  let C := U ∩ (W ∩ Z)
  have no (S : Set Plane) (hc : Convex ℝ S) (nq : q ∉ S) (nr : r ∉ S) (ns : s ∉ S) :
      ¬ 3*n ≤ 2*((sites n).filter (· ∈ S)).card + 18 :=
    fun hh => hnogo ⟨S,hc,nq,nr,ns,hh⟩
  specialize no C (hU.inter (hW.inter hZ)) (fun h => nU h.1) (fun h => nW h.2.1) (fun h => nZ h.2.2)
  have hb (l : A) (S : Set Plane) (he : S = C) :
      g.card ≤ (g.filter fun t => pt n l t ∈ S).card + score g.card d e f l := by
    refine le_trans (tally d e f l _ _ _ (bU l) (bW l) (bZ l)) (Nat.add_le_add_right ?_ _)
    apply card_le_card
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht1,by rw [he]; exact ht2⟩
  have t0 := hb 0 C rfl
  have t1 := hb 1 C rfl
  have t2 := hb 2 C rfl
  have hcnt := count hn sub C
  unfold lose
  omega

end
end Arms

open Arms in
theorem P.main : P.Target := by
  classical
  intro r hr
  have hpos : 0 < 1/2 - r := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (3 / (1/2-r))
  have hn' := (div_lt_iff₀ hpos).mp hn
  have hn0 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by intro h; subst n; norm_num at hn')
  refine ⟨sites n,card_pos.mp (by rw [sites_card hn0]; omega),?_⟩
  intro Q hQ
  obtain ⟨Q',hsub,hcard⟩ := Infinite.exists_superset_card_eq Q 3 hQ
  obtain ⟨x,y,z,-,-,-,rfl⟩ := card_eq_three.mp hcard
  obtain ⟨C,hC,hx,hy,hz,hcount⟩ := getSet hn0 x y z
  refine ⟨C,hC,?_,?_⟩
  · intro q hq
    have t := hsub hq
    simp only [mem_insert,mem_singleton] at t
    rcases t with rfl|rfl|rfl
    exacts [hx,hy,hz]
  · have hh : 3*(n:ℝ) ≤ 2*(((sites n).filter (· ∈ C)).card : ℝ)+18 := by exact_mod_cast hcount
    rw [sites_card hn0]
    push_cast
    linarith

end WeakNets.ThreeLower
