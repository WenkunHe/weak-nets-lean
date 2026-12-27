import Mathlib
import WeakNets.GrowthLower.Statement

namespace WeakNets.GrowthLower

/-!
# An explicit planar weak-net bound

Write J = ln k. We prove that any working ε satisfies
k ε ≥ J² / (60 ln J) when k ≥ 3.

For J ≤ 560 use the accepted coefficient theorem, included below.
For J ≥ 560 use a finite signed parabola construction with two time
coordinates. The horizontal coordinate runs from 0 to q-1, and the
second time coordinate has increment 9^(N-1-s) at speed s.
The spatial increments are independently signed powers 3^s.
The proof uses the projection and marking ideas of Keller, Sections 1–2,
https://hexagonmath.org/pdf/2612.03333v1 and the prior signed plan.
All choices of sufficiently small parameters are simultaneous for
finitely many constraints.
-/


/-!
# k * eps_k >= 3/(4 log 2) * log_2 (1/eps_k) for every k

Three ranges of k.

* k <= 10000: a one-directional stretched grid. The accepted prefix budget is combined
  with an induction showing K * R_i * log R_i <= i, where R_i is the scaled number of
  rows with at most i probes below them and K = 3 / (4 (log 2)^2).
* k >= 10000: the sites (2^x, 2^y) with (x,y) in the lattice hexagon |x|,|y|,|x-y| <= M.
  Pairs of sites split into three charts. In each chart a pair is allowed when its closed
  box has no probe, and all allowed partners of a site lie in one convex set avoiding the
  net (`transfer`).
  - log k <= 50: a union bound over probes for each box shape (`pairs_union`).
  - log k >= 50: gap splitting with a binary entropy bound (`row_process`, `low_bound`).
-/

noncomputable section
open Finset
open scoped Classical
namespace P.GridBound

/- Comparison classes on a single row. A probe only acts on rows below it. -/
def block (X : Finset ℝ) (T : Finset Plane) (y z : ℝ) : Finset ℝ :=
  X.filter fun x => ∀ p ∈ T, y < p 1 → (x < p 0 ↔ z < p 0)

lemma mem_block {X : Finset ℝ} {T : Finset Plane} {y z x : ℝ} :
    x ∈ block X T y z ↔ x ∈ X ∧ ∀ p ∈ T, y < p 1 → (x < p 0 ↔ z < p 0) :=
  mem_filter

lemma block_pos {X : Finset ℝ} (T : Finset Plane) (y : ℝ) {x : ℝ} (hx : x ∈ X) :
    0 < ((block X T y x).card : ℝ) := by
  exact_mod_cast card_pos.mpr ⟨x, mem_block.mpr ⟨hx, fun _ _ _ => Iff.rfl⟩⟩

lemma block_eq {X : Finset ℝ} {T : Finset Plane} {y x z : ℝ}
    (hx : x ∈ block X T y z) : block X T y x = block X T y z := by
  ext a
  simp only [mem_block]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp =>
    forall_congr' fun ht => iff_congr Iff.rfl ((mem_block.mp hx).2 p hp ht)

lemma insert_below (X : Finset ℝ) (T : Finset Plane) (q : Plane) (x y : ℝ)
    (hy : y < q 1) :
    block X (insert q T) y x =
      (block X T y x).filter (fun a => (a < q 0 ↔ x < q 0)) := by
  ext a
  simp only [mem_filter, mem_block, forall_mem_insert, hy, true_implies]
  tauto

lemma insert_above (X : Finset ℝ) (T : Finset Plane) (q : Plane) (x y : ℝ)
    (hy : ¬ y < q 1) :
    block X (insert q T) y x = block X T y x := by
  ext a
  simp [mem_block, hy]

/-- A previous comparison separating x and q also separates every member of
the class of x from q. -/
lemma unaffected {X : Finset ℝ} {T : Finset Plane} {q : Plane} {y x : ℝ}
    (hy : y < q 1) (hx : x ∈ X) (hn : x ∉ block X T y (q 0)) :
    block X (insert q T) y x = block X T y x := by
  rw [insert_below X T q x y hy]
  apply filter_true_of_mem
  intro a ha
  by_contra h
  apply hn
  refine mem_block.mpr ⟨hx, ?_⟩
  intro p hp ht
  have ha' := (mem_block.mp ha).2 p hp ht
  grind

/- The log tangent inequality accounts for one binary split. -/
lemma tangent (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log b - a * Real.log a ≤ b - a := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    simpa using hb.le
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne'] at h'
  linarith

lemma split_cost (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (l+r) * Real.log (l+r) ≤ l * Real.log l + r * Real.log r + (l+r) * Real.log 2 := by
  rcases (add_nonneg hl hr).eq_or_lt with he|h
  · have hl' : l = 0 := by linarith
    have hr' : r = 0 := by linarith
    simp [hl', hr']
  have ht : 0 < (l+r)/2 := by positivity
  have hl' := tangent l _ hl ht
  have hr' := tangent r _ hr ht
  rw [Real.log_div h.ne' (by norm_num : (2:ℝ) ≠ 0)] at hl' hr'
  linarith

def value (X : Finset ℝ) (T : Finset Plane) (y x : ℝ) : ℝ :=
  Real.log (block X T y x).card

def node (X : Finset ℝ) (T : Finset Plane) (q : Plane) (y : ℝ) : Finset ℝ :=
  if y < q 1 then block X T y (q 0) else ∅

/-- Upon insertion, at most one class in a row splits. -/
lemma row_step (X : Finset ℝ) (T : Finset Plane) (q : Plane) (y : ℝ) :
    (∑ x ∈ X, value X T y x) ≤
    (∑ x ∈ X, value X (insert q T) y x) + (node X T q y).card * Real.log 2 := by
  by_cases hy : y < q 1
  case neg => simp [node, hy, value, insert_above X T q _ y hy]
  rw [node, ite_eq_left hy]
  let B := block X T y (q 0)
  let L := B.filter (fun a => a < q 0)
  let R := B.filter (fun a => ¬ a < q 0)
  have hc : (L.card : ℝ) + (R.card : ℝ) = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun a => a < q 0)
  have hcost := split_cost L.card R.card (by positivity) (by positivity)
  rw [hc] at hcost
  have hb : B ⊆ X := filter_subset _ _
  have hout : (∑ x ∈ X \ B, value X T y x) =
      ∑ x ∈ X \ B, value X (insert q T) y x := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    rw [value, value, unaffected hy hx hn]
  have hold : (∑ x ∈ B, value X T y x) = B.card * Real.log B.card := by
    calc
      _ = ∑ _x ∈ B, Real.log B.card := by
        exact sum_congr rfl fun x hx => by rw [value, block_eq hx]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hleft : (∑ x ∈ L, value X (insert q T) y x) = L.card * Real.log L.card := by
    calc
      _ = ∑ _x ∈ L, Real.log L.card := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hx, hlt⟩ := mem_filter.mp hx
        rw [value, insert_below _ _ _ _ _ hy, block_eq hx]
        simp only [hlt, iff_true, L, B]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hright : (∑ x ∈ R, value X (insert q T) y x) = R.card * Real.log R.card := by
    calc
      _ = ∑ _x ∈ R, Real.log R.card := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hx, hlt⟩ := mem_filter.mp hx
        rw [value, insert_below _ _ _ _ _ hy, block_eq hx]
        simp only [hlt, iff_false, R, B]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hnew : (∑ x ∈ B, value X (insert q T) y x) =
      L.card * Real.log L.card + R.card * Real.log R.card := by
    rw [← hleft, ← hright]
    exact (sum_filter_add_sum_filter_not B (fun a => a < q 0) _).symm
  rw [← sum_sdiff hb, ← sum_sdiff hb (f := value X (insert q T) y), hout, hold, hnew, add_assoc]
  exact add_le_add_right hcost _

/-- Two ways a probe can be avoided. The comparison key is fixed across rows. -/
def avoids (Y : Finset ℝ) (F : ℝ → Finset ℝ) (p : Plane) : Prop :=
  (∀ y ∈ Y, ∀ x ∈ F y, y < p 1) ∨
  ∃ z : ℝ, ∀ y ∈ Y, y < p 1 → ∀ x ∈ F y, (x < p 0 ↔ z < p 0)

def budget (X Y : Finset ℝ) (Q : Finset Plane) (A : ℝ) : Prop :=
  ∀ F : ℝ → Finset ℝ, (∀ y ∈ Y, F y ⊆ X) → (∀ p ∈ Q, avoids Y F p) →
    ∑ y ∈ Y, ((F y).card : ℝ) ≤ A

lemma budget_node {X Y : Finset ℝ} {Q T : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    (q : Plane) (ht : ∀ p ∈ Q, p ∉ T → q 1 ≤ p 1) :
    (∑ y ∈ Y, ((node X T q y).card : ℝ)) ≤ A := by
  apply h
  · intro y _ a ha
    unfold node at ha
    split at ha
    · exact (mem_block.mp ha).1
    · simp at ha
  intro p hp
  by_cases hpt : p ∈ T
  · right
    refine ⟨q 0, ?_⟩
    intro y _ hy a ha
    unfold node at ha
    split at ha
    · exact (mem_block.mp ha).2 p hpt hy
    · simp at ha
  · left
    intro y _ a ha
    unfold node at ha
    split at ha
    · exact lt_of_lt_of_le (by assumption) (ht p hp hpt)
    · simp at ha

lemma budget_end {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    (x : ℝ) : (∑ y ∈ Y, ((block X Q y x).card : ℝ)) ≤ A := by
  apply h (fun y => block X Q y x)
  · intro y _
    exact filter_subset _ _
  intro p hp
  exact Or.inr ⟨x, fun _ _ hy _ ha => (mem_block.mp ha).2 p hp hy⟩

def energy (X Y : Finset ℝ) (T : Finset Plane) : ℝ :=
  ∑ y ∈ Y, ∑ x ∈ X, value X T y x

lemma energy_step {X Y : Finset ℝ} {Q T : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    (q : Plane) (ht : ∀ p ∈ Q, p ∉ T → q 1 ≤ p 1) :
    energy X Y T ≤ energy X Y (insert q T) + A * Real.log 2 := by
  have hs := sum_le_sum (s := Y) (fun y _ => row_step X T q y)
  rw [sum_add_distrib, ← sum_mul] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (budget_node h q ht)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le))

/-- Remove a highest probe from T. Every probe outside T stays at least as
high as those inside. This permits any order among probes of equal height. -/
lemma energy_bound {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    (T : Finset Plane) (ht : ∀ p ∈ Q, p ∉ T → ∀ t ∈ T, t 1 ≤ p 1) :
    energy X Y ∅ ≤ energy X Y T + (T.card : ℝ) * (A * Real.log 2) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h0|hT
    · simp [h0]
    obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun p => p 1) hT
    have hh : ∀ p ∈ Q, p ∉ T.erase q → q 1 ≤ p 1 := by
      intro p hp hpt
      by_cases hq' : p = q
      · subst p; exact le_rfl
      exact ht p hp (fun hmem => hpt (mem_erase.mpr ⟨hq',hmem⟩)) q hq
    have hpre := ih (T.erase q) (erase_ssubset hq) (by
      intro p hp hpt t ht'
      exact (hmax t (mem_erase.mp ht').2).trans (hh p hp hpt))
    have hstep := energy_step h q hh
    rw [insert_erase hq] at hstep
    have hc : ((T.erase q).card : ℝ) + 1 = T.card := by
      exact_mod_cast card_erase_add_one hq
    rw [← hc, add_mul, one_mul]
    linarith

/- Realizing the combinatorial selections by actual convex sets. -/
def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] lemma pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_y (x y : ℝ) : pt x y 1 = y := rfl

def cells (Y : Finset ℝ) (F : ℝ → Finset ℝ) : Finset Plane :=
  Y.biUnion fun y => (F y).image fun x => pt x y

lemma mem_cells {Y : Finset ℝ} {F : ℝ → Finset ℝ} {p : Plane} :
    p ∈ cells Y F ↔ ∃ y ∈ Y, ∃ x ∈ F y, pt x y = p := by
  simp [cells]

lemma card_cells (Y : Finset ℝ) (F : ℝ → Finset ℝ) :
    (cells Y F).card = ∑ y ∈ Y, (F y).card := by
  unfold cells
  rw [card_biUnion]
  · refine sum_congr rfl fun y _ => card_image_of_injective _ ?_
    intro a b hab
    exact congrArg (fun p : Plane => p 0) hab
  · intro y _ z _ hne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    obtain ⟨w, _, he⟩ := mem_image.mp hp'
    exact hne (congrArg (fun p : Plane => p 1) he.symm)

def cut (a b c : ℝ) : Set Plane := {p | a * p 0 + b * p 1 < c}

lemma convex_cut (a b c : ℝ) : Convex ℝ (cut a b c) := by
  apply convex_halfSpace_lt (f := fun p : Plane => a * p 0 + b * p 1)
  constructor
  · intro x y
    simp only [PiLp.add_apply]
    ring
  · intro r x
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

/-- A single open halfplane contains the selection and omits the probe. -/
lemma separate {X Y : Finset ℝ} {m : ℝ} {F : ℝ → Finset ℝ} {p : Plane}
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ m) (hY : ∀ y ∈ Y, 0 < y)
    (hx : ∀ x ∈ X, x + 1/4 ≤ p 0 ∨ p 0 + 1/4 ≤ x)
    (hy : ∀ y ∈ Y, y < p 1 ∨ (4*m+2) * p 1 ≤ y)
    (hF : ∀ y ∈ Y, F y ⊆ X) (hp : avoids Y F p) :
    ∃ C : Set Plane, Convex ℝ C ∧ p ∉ C ∧ ∀ y ∈ Y, ∀ x ∈ F y, pt x y ∈ C := by
  rcases hp with ht | ⟨z,hz⟩
  · refine ⟨_, convex_cut 0 1 (p 1), by simp [cut], ?_⟩
    intro y hmem x ha
    simpa [cut] using ht y hmem x ha
  by_cases hl : p 0 < 0
  · refine ⟨_, convex_cut (-1) 0 (-(p 0)), by simp [cut], ?_⟩
    intro y hmem x ha
    have h := (hX x (hF y hmem ha)).1
    simp [cut]
    linarith
  by_cases hr : m < p 0
  · refine ⟨_, convex_cut 1 0 (p 0), by simp [cut], ?_⟩
    intro y hmem x ha
    simpa [cut] using lt_of_le_of_lt (hX x (hF y hmem ha)).2 hr
  by_cases hv : 0 < p 1
  case neg =>
    refine ⟨_, convex_cut 0 (-1) 0, by simpa [cut] using hv, ?_⟩
    intro y hmem x _
    simpa [cut] using hY y hmem
  have side : ∃ d : ℝ, (∀ x ∈ X, d * (x - p 0) ≤ 4*m) ∧
      (∀ y ∈ Y, y < p 1 → ∀ x ∈ F y, d * (x - p 0) ≤ -1) := by
    by_cases hz' : z < p 0
    · refine ⟨4, fun x ha => by linarith [(hX x ha).2], ?_⟩
      intro y hmem hlt x ha
      have hh := (hz y hmem hlt x ha).mpr hz'
      rcases hx x (hF y hmem ha) with h | h <;> linarith
    · refine ⟨-4, fun x ha => by linarith [(hX x ha).1], ?_⟩
      intro y hmem hlt x ha
      have hh := mt (hz y hmem hlt x ha).mp hz'
      rcases hx x (hF y hmem ha) with h | h <;> linarith
  obtain ⟨d,hhi,hlo⟩ := side
  refine ⟨_, convex_cut (p 1 * d) (-1) (p 1 * d * p 0 - p 1), ?_, ?_⟩
  · simp only [cut, Set.mem_ofPred_eq]
    linarith
  intro y hmem x ha
  have hb : p 1 * (1 + d * (x - p 0)) < y := by
    rcases hy y hmem with h | h
    · apply lt_of_le_of_lt _ (hY y hmem)
      exact mul_nonpos_of_nonneg_of_nonpos hv.le (by linarith [hlo y hmem h x ha])
    · have hh := mul_le_mul_of_nonneg_left (hhi x (hF y hmem ha)) hv.le
      linarith
  simp only [cut, Set.mem_ofPred_eq, pt_x, pt_y]
  linarith

lemma net_budget {U V X Y : Finset ℝ} {m ε : ℝ} {Q : Finset Plane}
    (hXU : X ⊆ U) (hYV : Y ⊆ V)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ m) (hY : ∀ y ∈ Y, 0 < y)
    (hx : ∀ p ∈ Q, ∀ x ∈ X, x + 1/4 ≤ p 0 ∨ p 0 + 1/4 ≤ x)
    (hy : ∀ p ∈ Q, ∀ y ∈ Y, y < p 1 ∨ (4*m+2) * p 1 ≤ y)
    (hnet : ∀ C : Set Plane, Convex ℝ C →
      ε * (cells V (fun _ => U)).card < ((cells V (fun _ => U)).filter (· ∈ C)).card →
      ∃ q ∈ Q, q ∈ C) :
    budget X Y Q (ε * (cells V (fun _ => U)).card) := by
  intro F hF hav
  let S := cells Y F
  let C := convexHull ℝ (S : Set Plane)
  have hsub : S ⊆ (cells V (fun _ => U)).filter (· ∈ C) := by
    intro p hp
    refine mem_filter.mpr ⟨?_, subset_convexHull ℝ _ hp⟩
    obtain ⟨y,hy',x,hx',rfl⟩ := mem_cells.mp hp
    exact mem_cells.mpr ⟨y,hYV hy',x,hXU (hF y hy' hx'),rfl⟩
  by_contra! hlarge
  have hsz : ε * (cells V (fun _ => U)).card < (S.card : ℝ) := by
    simpa only [S, card_cells, Nat.cast_sum] using hlarge
  obtain ⟨p,hp,hpc⟩ := hnet C (convex_convexHull ℝ _)
    (lt_of_lt_of_le hsz (Nat.cast_le.mpr (card_le_card hsub)))
  obtain ⟨D,hD,hn,hall⟩ := separate hX hY (hx p hp) (hy p hp) hF (hav p hp)
  apply hn
  apply convexHull_min (s := (S : Set Plane)) _ hD hpc
  intro w hw
  obtain ⟨y,hy',x,hx',rfl⟩ := mem_cells.mp hw
  exact hall y hy' x hx'

/- Deleting at most one coordinate per probe. -/
lemma retain {n k : ℕ} {U : Finset ℝ} {Q : Finset Plane}
    (hU : U.card = n + k) (hQ : Q.card ≤ k) (g : Plane → ℝ → Prop)
    (hone : ∀ p, ∀ a ∈ U, ¬ g p a → ∀ b ∈ U, ¬ g p b → a = b) :
    ∃ X ⊆ U, X.card = n ∧ ∀ p ∈ Q, ∀ x ∈ X, g p x := by
  let bad := fun p => U.filter (fun a => ¬g p a)
  have hbad (p : Plane) : (bad p).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hone p a (mem_filter.mp ha).1 (mem_filter.mp ha).2 b
      (mem_filter.mp hb).1 (mem_filter.mp hb).2
  have hsize : (Q.biUnion bad).card ≤ k := calc
    _ ≤ ∑ p ∈ Q, (bad p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ Q, 1 := sum_le_sum fun p _ => hbad p
    _ = Q.card := by simp
    _ ≤ _ := hQ
  have hcount : n ≤ (U \ Q.biUnion bad).card := by
    have ht := card_le_card_sdiff_add_card (s := U) (t := Q.biUnion bad)
    omega
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hcount
  refine ⟨X, fun x hx => (mem_sdiff.mp (hX hx)).1, hc, ?_⟩
  intro p hp x hx
  obtain ⟨hu,hn⟩ := mem_sdiff.mp (hX hx)
  exact of_not_not fun hh => hn (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hu,hh⟩⟩)

def cols (m : ℕ) : Finset ℝ := (range m).image (fun i : ℕ => (i : ℝ))

def base (m : ℕ) : ℝ := 4 * (m : ℝ) + 2

def rows (m : ℕ) : Finset ℝ := (range m).image fun i => base m ^ i

lemma base_gt (m : ℕ) : 1 < base m := by
  unfold base
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma card_cols (m : ℕ) : (cols m).card = m := by
  rw [cols, card_image_of_injective _ (Nat.cast_injective (R := ℝ)), card_range]

lemma card_rows (m : ℕ) : (rows m).card = m := by
  rw [rows, card_image_of_injective _ (pow_right_strictMono₀ (base_gt m)).injective, card_range]

lemma col_bounds (m : ℕ) (x : ℝ) (hx : x ∈ cols m) : 0 ≤ x ∧ x ≤ m := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (mem_range.mp hi).le⟩

lemma row_pos (m : ℕ) (y : ℝ) (hy : y ∈ rows m) : 0 < y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact pow_pos (lt_trans zero_lt_one (base_gt m)) _

lemma col_unique (m : ℕ) (p : Plane) (a : ℝ) (ha : a ∈ cols m)
    (ha' : ¬ (a + 1/4 ≤ p 0 ∨ p 0 + 1/4 ≤ a)) (b : ℝ) (hb : b ∈ cols m)
    (hb' : ¬ (b + 1/4 ≤ p 0 ∨ p 0 + 1/4 ≤ b)) : a = b := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  push Not at ha' hb'
  rcases lt_trichotomy i j with h|rfl|h
  · have ht : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · rfl
  · have ht : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

lemma row_unique (m : ℕ) (p : Plane) (a : ℝ) (ha : a ∈ rows m)
    (ha' : ¬ (a < p 1 ∨ base m * p 1 ≤ a)) (b : ℝ) (hb : b ∈ rows m)
    (hb' : ¬ (b < p 1 ∨ base m * p 1 ≤ b)) : a = b := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  push Not at ha' hb'
  have step (r s : ℕ) (hrs : r < s) (hv : p 1 ≤ base m ^ r) :
      base m * p 1 ≤ base m ^ s := by
    calc
      _ ≤ base m * base m ^ r :=
        mul_le_mul_of_nonneg_left hv (le_trans zero_le_one (base_gt m).le)
      _ = base m ^ (r+1) := (pow_succ' _ _).symm
      _ ≤ _ := (pow_right_strictMono₀ (base_gt m)).monotone hrs
  rcases lt_trichotomy i j with h|rfl|h
  · exact (not_lt.mpr (step i j h ha'.1) hb'.2).elim
  · rfl
  · exact (not_lt.mpr (step j i h hb'.1) ha'.2).elim

section

/- The cap at distance j above a row permits at most j+1 blocks in it. -/
def zcap (r : ℝ) (j : ℕ) : ℝ := min r ((j : ℝ) + 1)
def floorG (r : ℝ) := 1 + Real.log r
def rawG (r x : ℝ) := Real.log x + r / x
def G (r : ℝ) (j : ℕ) := rawG r (zcap r j)
def surplus (r x : ℝ) := rawG r x - floorG r
def primG (r x : ℝ) := (x + r) * Real.log x - (floorG r + 1) * x
def gainNum (r : ℝ) := (r + 1/2) * Real.log r - 3/2 * (r - 1)

variable {r : ℝ}

lemma zcap_pos (hr : 1 < r) (j : ℕ) : 0 < zcap r j := by
  unfold zcap
  exact lt_min (by linarith) (by positivity)

lemma zcap_mono (r : ℝ) : Monotone (zcap r) := by
  intro i j hij
  exact min_le_min le_rfl (add_le_add_left (Nat.cast_le.mpr hij) _)

lemma zcap_zero (hr : 1 < r) : zcap r 0 = 1 := by
  simp [zcap, min_eq_right hr.le]

lemma rawG_self (hr : 1 < r) : rawG r r = floorG r := by
  rw [rawG, div_self (by linarith : r ≠ 0), floorG, add_comm]

lemma G_zero (hr : 1 < r) : G r 0 = r := by
  simp [G, rawG, zcap_zero hr]

lemma rawG_gap {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ r) :
    (y-x) * ((r-y) / y^2) ≤ rawG r x - rawG r y := by
  have hpos := hx.trans_le hxy
  have hl := Real.log_le_sub_one_of_pos (div_pos hpos hx)
  rw [Real.log_div hpos.ne' hx.ne'] at hl
  calc
    _ ≤ (y-x) * ((r-y) / (x*y)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hxy)
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr hy) (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_right hxy hpos.le
    _ = 1 - y/x + r/x - r/y := by field_simp; ring
    _ ≤ _ := by unfold rawG; linarith

lemma rawG_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ r) :
    rawG r y ≤ rawG r x := by
  exact sub_nonneg.mp (le_trans (mul_nonneg (sub_nonneg.mpr hxy)
    (div_nonneg (sub_nonneg.mpr hy) (sq_nonneg _))) (rawG_gap hx hxy hy))

lemma G_anti (hr : 1 < r) : Antitone (G r) := by
  intro i j hij
  exact rawG_anti (zcap_pos hr i) (zcap_mono r hij) (min_le_left _ _)

lemma G_floor (hr : 1 < r) (j : ℕ) : floorG r ≤ G r j := by
  rw [← rawG_self hr]
  exact rawG_anti (zcap_pos hr j) (min_le_left _ _) le_rfl

lemma floorG_pos (hr : 1 < r) : 0 < floorG r :=
  add_pos zero_lt_one (Real.log_pos hr)

/- A trapezoid inequality including a possible short final interval. -/
lemma surplus_deriv (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (surplus r) ((t-r)/t^2) t := by
  have hd := ((Real.hasDerivAt_log ht.ne').add
    ((hasDerivAt_const t r).div (hasDerivAt_id' t) ht.ne')).sub_const (floorG r)
  convert hd using 1
  <;> first | rfl | (field_simp; ring)

lemma primG_deriv (r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primG r) (surplus r t) t := by
  have hd := (((hasDerivAt_id' t).add_const r).fun_mul
    (Real.hasDerivAt_log ht.ne')).sub ((hasDerivAt_id' t).const_mul (floorG r + 1))
  convert hd using 1
  <;> first | rfl | (unfold surplus rawG; field_simp; ring)

lemma trapezoid {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ r) :
    primG r y - primG r x ≤ (y-x) * (surplus r x + surplus r y) / 2 := by
  let D := fun t => (t-x) * (surplus r x + surplus r t) / 2 - primG r t
  let D' := fun t => (1 * (surplus r x + surplus r t) + (t-x) *
    ((t-r)/t^2)) / 2 - surplus r t
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) : HasDerivAt D (D' t) t := by
    have ht0 := hx.trans_le ht.1
    exact ((((hasDerivAt_id' t).sub_const x).fun_mul
      ((surplus_deriv r ht0).const_add (surplus r x))).div_const 2).sub (primG_deriv r ht0)
  have hmono : MonotoneOn D (Set.Icc x y) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (f' := D') (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hm : t ∈ Set.Icc x y := interior_subset ht
    have hg := rawG_gap hx hm.1 (hm.2.trans hy)
    unfold D' surplus
    rw [show (t-r)/t^2 = -((r-t)/t^2) by ring]
    linarith
  have hm := hmono (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  unfold D at hm
  linarith

lemma step_trapezoid (hr : 1 < r) (j : ℕ) :
    primG r (zcap r (j+1)) - primG r (zcap r j) ≤
      (G r j + G r (j+1)) / 2 - floorG r := by
  have hd : zcap r (j+1) - zcap r j ≤ 1 := by
    unfold zcap
    push_cast
    rcases le_total r ((j : ℝ)+1) with h|h
    · rw [min_eq_left h]
      linarith [min_le_left r ((j:ℝ)+1+1)]
    · rw [min_eq_right h]
      linarith [min_le_right r ((j:ℝ)+1+1)]
  apply (trapezoid (zcap_pos hr j) (zcap_mono r (Nat.le_succ j)) (min_le_left _ _)).trans
  change (zcap r (j+1) - zcap r j) * (G r j - floorG r + (G r (j+1) - floorG r)) / 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg
    (sub_nonneg.mpr (G_floor hr j)) (sub_nonneg.mpr (G_floor hr (j+1))))]

lemma sum_G_gain (hr : 1 < r) {k : ℕ} (hk : r ≤ (k : ℝ)+1) :
    (k : ℝ) * floorG r + gainNum r ≤ ∑ j ∈ range k, G r j := by
  have hs := sum_le_sum (s := range k) (fun j _ => step_trapezoid hr j)
  have ht := sum_range_sub (G r) k
  rw [sum_sub_distrib, G_zero hr] at ht
  have hz : zcap r k = r := min_eq_left hk
  have hg : G r k = floorG r := by rw [G, hz, rawG_self hr]
  rw [hg] at ht
  rw [sum_range_sub (fun j => primG r (zcap r j)), hz, zcap_zero hr, sum_sub_distrib,
    ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  unfold primG floorG at hs
  rw [Real.log_one] at hs
  unfold floorG at ht
  unfold floorG gainNum
  linarith only [ht, hs]

end


def active (T : Finset Plane) (y : ℝ) : Finset Plane := T.filter (fun p => y < p 1)
def rightSet (T : Finset Plane) (y x : ℝ) :=
  (active T y).filter (fun p => x < p 0)

/-- Each rank class lies in one comparison block, even for repeated abscissas. -/
lemma rank_block {X : Finset ℝ} {T : Finset Plane} {y a x : ℝ} (ha : a ∈ X)
    (he : (rightSet T y a).card = (rightSet T y x).card) :
    a ∈ block X T y x := by
  have hh : rightSet T y a = rightSet T y x := by
    rcases le_total a x with h|h
    · symm
      apply eq_of_subset_of_card_le _ he.le
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, h.trans_lt (mem_filter.mp hp).2⟩
    · apply eq_of_subset_of_card_le _ he.ge
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, h.trans_lt (mem_filter.mp hp).2⟩
  refine mem_block.mpr ⟨ha, fun p hp hy => ?_⟩
  have hm : p ∈ active T y := mem_filter.mpr ⟨hp,hy⟩
  have hd : p ∈ rightSet T y a ↔ p ∈ rightSet T y x := by rw [hh]
  simpa [rightSet, hm] using hd

lemma row_square (X : Finset ℝ) {T : Finset Plane} {y : ℝ} {j : ℕ}
    (hj : (active T y).card ≤ j) :
    (X.card:ℝ)^2 ≤ ((j : ℝ)+1) * ∑ x ∈ X, ((block X T y x).card:ℝ) := by
  let f := fun x => (rightSet T y x).card
  let B := fun i => X.filter (fun x => f x = i)
  have hf : ∀ x ∈ X, f x ∈ range (j+1) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans hj))
  have ht : (∑ i ∈ range (j+1), ((B i).card : ℝ)) = X.card := by
    simpa [B] using sum_fiberwise_of_maps_to hf (fun _ => (1:ℝ))
  have hq : (∑ i ∈ range (j+1), ((B i).card:ℝ)^2) ≤
      ∑ x ∈ X, ((block X T y x).card:ℝ) := by
    rw [← sum_fiberwise_of_maps_to hf (fun x => ((block X T y x).card:ℝ))]
    apply sum_le_sum
    intro i _
    calc
      _ = ∑ _x ∈ B i, ((B i).card:ℝ) := by rw [sum_const, nsmul_eq_mul, sq]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        apply Nat.cast_le.mpr
        apply card_le_card
        intro a ha
        exact rank_block (mem_filter.mp ha).1
          ((mem_filter.mp ha).2.trans (mem_filter.mp hx).2.symm)
  have hc := sq_sum_le_card_mul_sum_sq (s := range (j+1)) (f := fun i => ((B i).card:ℝ))
  rw [ht, card_range, Nat.cast_add, Nat.cast_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left hq (by positivity))

lemma row_correction {r n S : ℝ} {j : ℕ} (hn : 0 < n)
    (hs : n^2 ≤ ((j:ℝ) + 1) * S) :
    n * (r / zcap r j - 1) ≤ (r - zcap r j) / n * S := by
  unfold zcap
  rcases le_total r ((j : ℝ)+1) with h|h
  · rw [min_eq_left h, sub_self, zero_div, zero_mul]
    by_cases hz : r = 0
    · simp [hz, hn.le]
    rw [div_self hz]
    simp
  · rw [min_eq_right h]
    have hh := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)
    have hj : 0 < (j:ℝ)+1 := by positivity
    field_simp
    linarith only [hh]

lemma row_kernel (X : Finset ℝ) {T : Finset Plane} {y r : ℝ} {j : ℕ}
    (hr : 1 < r) (hn : 0 < (X.card:ℝ)) (hj : (active T y).card ≤ j) :
    X.card * G r j + (∑ x ∈ X, value X T y x) ≤
    X.card * Real.log X.card + r / X.card * ∑ x ∈ X, ((block X T y x).card:ℝ) := by
  let z := zcap r j
  have hz : 0 < z := zcap_pos hr j
  have hh (x : ℝ) (hx : x ∈ X) : value X T y x ≤
      Real.log X.card - Real.log z + z / X.card * (block X T y x).card - 1 := by
    have hp := block_pos T y hx
    have ht := Real.log_le_sub_one_of_pos (mul_pos (div_pos hz hn) hp)
    rw [Real.log_mul (div_pos hz hn).ne' hp.ne', Real.log_div hz.ne' hn.ne'] at ht
    unfold value
    linarith
  have hs := sum_le_sum hh
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hs
  have hc := row_correction (r := r) hn (row_square X hj)
  rw [sub_div] at hc
  change X.card * (Real.log z + r / z) + _ ≤ _
  dsimp [z] at *
  linarith only [hs, hc]

lemma cap_kernel {X Y : Finset ℝ} {T : Finset Plane} {A r : ℝ} {i : ℕ}
    (h : budget X Y T A) (hr : 1 < r) (hn : 0 < (X.card:ℝ)) (hA : 0 ≤ A)
    (hi : T.card ≤ i) (t : ℝ → ℕ) (ht : ∀ y ∈ Y, (active T y).card ≤ i - t y) :
    (X.card:ℝ) * (∑ y ∈ Y, G r (i - t y)) ≤ A * (r + i * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := energy_bound h T (fun p hp hn => (hn hp).elim)
  have he0 : energy X Y ∅ = Y.card * (X.card * Real.log X.card) := by
    simp [energy, value, block, nsmul_eq_mul]
  rw [he0] at he
  have hsq : (∑ y ∈ Y, ∑ x ∈ X, ((block X T y x).card:ℝ)) ≤ X.card * A := by
    rw [sum_comm]
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul X
      (fun x => ∑ y ∈ Y, ((block X T y x).card:ℝ)) A (fun x _ => budget_end h x)
  have hsq' := mul_le_mul_of_nonneg_left hsq (div_pos (by linarith : 0 < r) hn).le
  rw [← mul_assoc, div_mul_cancel₀ _ hn.ne'] at hsq'
  have hs := sum_le_sum (s := Y) (fun y hy => row_kernel X hr hn (ht y hy))
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (T.card : ℝ) ≤ i)
    (mul_nonneg hA hl.le)
  unfold energy at he
  linarith only [he, hs, hsq', ht']


def level (Q : Finset Plane) (y : ℝ) := (Q.filter fun p => p 1 ≤ y).card
def below (Y : Finset ℝ) (t : ℝ → ℕ) (i : ℕ) := Y.filter (fun y => t y ≤ i)

/-- Select the i lowest probes, stopping when they run out. -/
lemma select_probes (Q : Finset Plane) (i : ℕ) :
    ∃ T ⊆ Q, T.card ≤ i ∧
      ∀ p ∈ Q, p ∉ T → T.card = i ∧ ∀ q ∈ T, q 1 ≤ p 1 := by
  induction i with
  | zero => exact ⟨∅, empty_subset _, by simp⟩
  | succ i ih =>
    obtain ⟨T,hT,hc,ho⟩ := ih
    by_cases he : Q ⊆ T
    · exact ⟨T,hT,Nat.le_succ_of_le hc,fun p hp hn => (hn (he hp)).elim⟩
    obtain ⟨q,hq,hmin⟩ := (Q \ T).exists_min_image (fun p => p 1) (sdiff_nonempty.mpr he)
    obtain ⟨hqin,hqout⟩ := mem_sdiff.mp hq
    have hcard : (insert q T).card = i+1 := by
      rw [card_insert_of_notMem hqout, (ho q hqin hqout).1]
    refine ⟨insert q T, insert_subset hqin hT, hcard.le, ?_⟩
    intro p hp hpt
    have hn : p ∉ T := fun h => hpt (mem_insert_of_mem h)
    refine ⟨hcard, ?_⟩
    intro s hs
    rcases mem_insert.mp hs with rfl|hs
    · exact hmin p (mem_sdiff.mpr ⟨hp,hn⟩)
    · exact (ho p hp hn).2 s hs

lemma sub_budget {X Y Z : Finset ℝ} {Q T : Finset Plane} {A : ℝ}
    (h : budget X Y Q A) (hz : Z ⊆ Y)
    (ho : ∀ p ∈ Q, p ∉ T → ∀ y ∈ Z, y < p 1) :
    budget X Z T A := by
  intro F hf ha
  let U := fun y => if y ∈ Z then F y else ∅
  have hu (y : ℝ) {x : ℝ} (hx : x ∈ U y) : y ∈ Z ∧ x ∈ F y := by
    by_cases hy : y ∈ Z
    · exact ⟨hy, by simpa [U,hy] using hx⟩
    · simp [U,hy] at hx
  have hs : (∑ y ∈ Z, ((F y).card:ℝ)) = ∑ y ∈ Y, ((U y).card:ℝ) := by
    rw [← sum_subset hz (f := fun y => ((U y).card:ℝ)) (by
      intro y _ hn
      simp [U,hn])]
    exact sum_congr rfl fun y hy => by simp [U,hy]
  rw [hs]
  apply h U
  · intro y _ x hx
    exact hf y (hu y hx).1 (hu y hx).2
  intro p hp
  by_cases ht : p ∈ T
  · rcases ha p ht with h1|⟨z,hz'⟩
    · exact Or.inl (fun y _ x hx => h1 y (hu y hx).1 x (hu y hx).2)
    · exact Or.inr ⟨z, fun y _ hy x hx => hz' y (hu y hx).1 hy x (hu y hx).2⟩
  · exact Or.inl fun y _ _ hx => ho p hp ht y (hu y hx).1

lemma prefix_bound {X Y : Finset ℝ} {Q : Finset Plane} {A r : ℝ}
    (h : budget X Y Q A) (hr : 1 < r) (hn : 0 < (X.card:ℝ)) (hA : 0 ≤ A) (i : ℕ) :
    (X.card:ℝ) * (∑ y ∈ below Y (level Q) i, G r (i - level Q y)) ≤
      A * (r + i * Real.log 2) := by
  obtain ⟨T,hT,hc,ho⟩ := select_probes Q i
  have hout : ∀ p ∈ Q, p ∉ T → ∀ y ∈ below Y (level Q) i, y < p 1 := by
    intro p hp ht y hy
    obtain ⟨he,hh⟩ := ho p hp ht
    by_contra! hle
    have heq : T = Q.filter (fun q => q 1 ≤ y) := by
      apply eq_of_subset_of_card_le
      · exact fun q hq => mem_filter.mpr ⟨hT hq, (hh q hq).trans hle⟩
      · rw [he]
        exact (mem_filter.mp hy).2
    exact ht (heq.symm ▸ (show p ∈ Q.filter (fun q => q 1 ≤ y) from mem_filter.mpr ⟨hp,hle⟩))
  have hb := sub_budget h (filter_subset _ _) hout
  refine cap_kernel hb hr hn hA hc (level Q) ?_
  intro y hy
  have hf : T.filter (fun p => ¬ y < p 1) = Q.filter (fun p => p 1 ≤ y) := by
    ext p
    simp only [mem_filter, not_lt]
    exact ⟨fun ⟨ht,hpy⟩ => ⟨hT ht, hpy⟩, fun ⟨hp,hpy⟩ =>
      ⟨by_contra fun hn => (not_lt.mpr hpy) (hout p hp hn y hy), hpy⟩⟩
  have ht := card_filter_add_card_filter_not (s := T) (fun p => y < p 1)
  rw [hf] at ht
  unfold active level
  omega


/- Summation by parts for the prefix mass. -/
lemma sum_levels (Y : Finset ℝ) (t : ℝ → ℕ) (g : ℕ → ℝ) (i : ℕ) :
    (∑ y ∈ below Y t i, g (i - t y)) +
      (∑ j ∈ range i, (g j - g (j+1)) * ((below Y t (i-(j+1))).card:ℝ)) =
      g 0 * (below Y t i).card := by
  have hs : (∑ j ∈ range i, (g j - g (j+1)) * ((below Y t (i-(j+1))).card:ℝ)) =
      ∑ j ∈ range i, ∑ y ∈ below Y t i, if j < i - t y then g j - g (j+1) else 0 := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hf : (below Y t i).filter (fun y => j < i - t y) = below Y t (i-(j+1)) := by
      ext y
      simp only [below, mem_filter]
      constructor
      · exact fun ⟨⟨h,_⟩,hy⟩ => ⟨h,by omega⟩
      · exact fun ⟨h,hy⟩ => ⟨⟨h,by omega⟩,by omega⟩
    rw [← sum_filter, hf, sum_const, nsmul_eq_mul, mul_comm]
  rw [hs, sum_comm (s := range i), ← sum_add_distrib]
  calc
    _ = ∑ _y ∈ below Y t i, g 0 := by
      apply sum_congr rfl
      intro y _
      have hf : (range i).filter (fun j => j < i - t y) = range (i - t y) := by
        ext j
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_filter, hf, sum_range_sub']
      ring
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]



def KK : ℝ := 3 / (4 * (Real.log 2)^2)

lemma KK_bounds : 1.56102 < KK ∧ KK < 1.56103 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 : 0.480453 < (Real.log 2)^2 := by nlinarith
  have h4 : (Real.log 2)^2 < 0.4804531 := by nlinarith
  unfold KK
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

lemma log_pow_le {x : ℝ} (hx : 0 < x) (m n : ℕ) (hn : 0 < n) (h : x^n ≤ 2^m) :
    Real.log x ≤ m / n * Real.log 2 := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hn']
  linarith

lemma le_log_pow {x : ℝ} (hx : 0 < x) (m n : ℕ) (hn : 0 < n) (h : 2^m ≤ x^n) :
    m / n * Real.log 2 ≤ Real.log x := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_le_iff₀ hn']
  linarith

lemma xlogx_tangent {x R : ℝ} (hx : 0 ≤ x) (hR : 0 < R) :
    R * Real.log R + (1 + Real.log R) * (x - R) ≤ x * Real.log x := by
  linarith [tangent x R hx hR]

lemma phi_ineq {R : ℝ} (h1 : 2.3 ≤ R) (h2 : R ≤ 1024) :
    R * (KK * Real.log 2 * Real.log R + 3/2) ≤
      floorG (3/2*R) * R + gainNum (3/2*R) / (KK * (1 + Real.log R)) := by
  have hR : 0 < R := by linarith
  obtain ⟨hK1, hK2⟩ := KK_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hKL : KK * Real.log 2 < 1.08203 := by nlinarith
  set x := Real.log R with hxd
  have hx1 : 0.8303 ≤ x := by
    have h : Real.log 2.3 ≤ x := Real.log_le_log (by norm_num) h1
    have h' := le_log_pow (x := 2.3) (by norm_num) 6 5 (by norm_num) (by norm_num)
    norm_num at h'
    norm_num at h
    linarith
  have hx2 : x ≤ 6.9315 := by
    have h : x ≤ Real.log 1024 := Real.log_le_log hR h2
    have h' : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]; norm_num
    linarith
  have hq : 0.4054 ≤ Real.log (3/2) := by
    have h' := le_log_pow (x := 3/2) (by norm_num) 31 53 (by norm_num) (by norm_num)
    norm_num at h'
    linarith
  have hlog : Real.log (3/2*R) = Real.log (3/2) + x := Real.log_mul (by norm_num) hR.ne'
  set q := Real.log (3/2) with hqd
  have hD : 0 < KK * (1 + x) := by nlinarith
  set e := R⁻¹ with hed
  have he0 : 0 < e := inv_pos.mpr hR
  have hRe : R * e = 1 := mul_inv_cancel₀ hR.ne'
  have key : (KK * Real.log 2 * x + 1/2 - q - x) * (KK * (1+x)) ≤
      (3/2 + e/2) * (q + x) - 9/4 + 3/2*e := by
    have hb : (KK * Real.log 2 * x + 1/2 - q - x) ≤ 0.0946 + 0.08203*x := by nlinarith
    have hc : (KK * Real.log 2 * x + 1/2 - q - x) * (KK * (1+x)) ≤
        (0.0946 + 0.08203*x) * (1.56103 * (1+x)) := by
      apply mul_le_mul hb _ hD.le (by nlinarith)
      exact mul_le_mul_of_nonneg_right hK2.le (by linarith)
    have hd : (3/2 + e/2) * (0.4054 + x) - 9/4 + 3/2*e ≤ (3/2 + e/2) * (q + x) - 9/4 + 3/2*e := by
      have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3/2 + e/2)
      linarith
    refine hc.trans (le_trans ?_ hd)
    rcases le_total 1.85 x with h | h
    · have := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx2)
      nlinarith [mul_pos he0 (by linarith : 0 < 0.4054 + x)]
    · have hE : 0.33 * (2.1 - x) ≤ e := by
        have h3 : e = Real.exp (-1) * (Real.exp (-0.1) * Real.exp (1.1 - x)) := by
          rw [← Real.exp_add, ← Real.exp_add, hed, ← Real.exp_log hR, ← Real.exp_neg, ← hxd]
          congr 1; ring
        have h4 := Real.exp_neg_one_gt_d9
        have h5 := Real.add_one_le_exp (-0.1:ℝ)
        have h6 := Real.add_one_le_exp (1.1 - x)
        rw [h3]
        have h7 : 0.9 * (2.1 - x) ≤ Real.exp (-0.1) * Real.exp (1.1 - x) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
        calc _ ≤ 0.367 * (0.9 * (2.1 - x)) := by nlinarith
          _ ≤ _ := mul_le_mul (by linarith) h7 (by nlinarith) (Real.exp_pos _).le
      have h8 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ 1.7027 + x/2)
      have := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx1)
      nlinarith
  have hgain : R * (KK * Real.log 2 * x + 1/2 - q - x) ≤ gainNum (3/2*R) / (KK * (1+x)) := by
    rw [le_div_iff₀ hD]
    have h9 : gainNum (3/2*R) = R * ((3/2 + e/2) * (q + x) - 9/4 + 3/2*e) := by
      unfold gainNum
      rw [hlog]
      linear_combination (-(1/2) * (q+x) - 3/2) * hRe
    rw [h9, mul_assoc]
    exact mul_le_mul_of_nonneg_left key hR.le
  unfold floorG
  rw [hlog]
  linarith

lemma abel_id (g : ℕ → ℝ) (R u : ℝ) (i : ℕ) :
    ∑ j ∈ range i, (g j - g (j+1)) * (R - ((j:ℝ)+1)*u) =
      (g 0 - g i) * R - u * (∑ j ∈ range i, g j - i * g i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring

/-- The induction: `N i` is the scaled number of rows with at most `i` probes below. -/
lemma renewal {N : ℕ → ℝ} (h0 : ∀ i, 0 ≤ N i) (hm : Monotone N)
    (hrec : ∀ r : ℝ, 1 < r → ∀ i : ℕ, r * N i ≤ r + i * Real.log 2 +
      ∑ j ∈ range i, (G r j - G r (j+1)) * N (i-(j+1))) :
    ∀ i : ℕ, i ≤ 10000 → KK * (N i * Real.log (N i)) ≤ i := by
  obtain ⟨hK1, hK2⟩ := KK_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hK0 : 0 < KK := by linarith
  have step (i : ℕ) (r u : ℝ) (hr : 1 < r)
      (hu : ∀ j < i, N (i-(j+1)) ≤ N i - ((j:ℝ)+1)*u) :
      G r i * N i + u * (∑ j ∈ range i, G r j - i * G r i) ≤ r + i * Real.log 2 := by
    have h1 := hrec r hr i
    have h2 : ∑ j ∈ range i, (G r j - G r (j+1)) * N (i-(j+1)) ≤
        ∑ j ∈ range i, (G r j - G r (j+1)) * (N i - ((j:ℝ)+1)*u) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hu j (mem_range.mp hj))
        (sub_nonneg.mpr (G_anti hr (Nat.le_succ j)))
    rw [abel_id, G_zero hr] at h2
    linarith
  have hN0 : N 0 ≤ 1 := by
    have := hrec 2 (by norm_num) 0
    simp at this
    linarith
  have hsmall (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x * Real.log x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
  have hG (r : ℝ) (j : ℕ) (h : (j:ℝ)+1 ≤ r) : G r j = Real.log ((j:ℝ)+1) + r/((j:ℝ)+1) := by
    unfold G zcap rawG; rw [min_eq_right h]
  have hN1 : N 1 ≤ 3/2 := by
    have := hrec 2 (by norm_num) 1
    rw [sum_range_one, hG 2 0 (by norm_num), hG 2 1 (by norm_num)] at this
    norm_num at this
    nlinarith [h0 0]
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
  intro hi
  have hRlog : 1 < N i → N i * Real.log (N i) ≤ i * Real.log 2 := by
    intro h1
    have := step i (N i) 0 h1 (fun j _ => by
      simp only [mul_zero, sub_zero]; exact hm (Nat.sub_le _ _))
    have hf := G_floor h1 i
    have := mul_le_mul_of_nonneg_right hf (h0 i)
    unfold floorG at this
    linarith
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · interval_cases i
    · have := mul_le_mul_of_nonneg_left (hsmall _ (h0 0) hN0) hK0.le
      simpa using this
    · rcases le_total (N 1) 1 with h | h
      · have := mul_le_mul_of_nonneg_left (hsmall _ (h0 1) h) hK0.le
        push_cast; linarith
      have hq := log_pow_le (x := 3/2) (by norm_num) 24 41 (by norm_num) (by norm_num)
      norm_num at hq
      have h5 : Real.log (N 1) ≤ Real.log (3/2) := Real.log_le_log (by linarith) hN1
      have h6 : N 1 * Real.log (N 1) ≤ 3/2 * 0.4058 :=
        mul_le_mul hN1 (by linarith) (Real.log_nonneg h) (by norm_num)
      push_cast; nlinarith
    · rcases le_total (N 2) 1 with h | h
      · have := mul_le_mul_of_nonneg_left (hsmall _ (h0 2) h) hK0.le
        push_cast; linarith
      have hr2 := hrec 3 (by norm_num) 2
      rw [sum_range_succ, sum_range_one, hG 3 0 (by norm_num), hG 3 1 (by norm_num),
        hG 3 2 (by norm_num)] at hr2
      norm_num at hr2
      have hq : 0.4054 ≤ Real.log (3/2) := by
        have h' := le_log_pow (x := 3/2) (by norm_num) 31 53 (by norm_num) (by norm_num)
        norm_num at h'
        linarith
      rw [Real.log_div (by norm_num) (by norm_num)] at hq
      have hq2 : Real.log 3 ≤ 1.0990 := by
        have h' := log_pow_le (x := 3) (by norm_num) 65 41 (by norm_num) (by norm_num)
        norm_num at h'
        linarith
      have h2 : N 2 ≤ 1.9 := by nlinarith [h0 0, h0 1]
      have h5 : Real.log (N 2) ≤ 0.6432 := by
        have h7 := Real.log_le_sub_one_of_pos (show 0 < N 2 / 2 by linarith)
        rw [Real.log_div (by linarith) (by norm_num)] at h7
        linarith
      have h6 : N 2 * Real.log (N 2) ≤ 1.9 * 0.6432 :=
        mul_le_mul h2 h5 (Real.log_nonneg h) (by norm_num)
      push_cast; nlinarith
  by_contra! hc
  have hi3 : (3:ℝ) ≤ i := by exact_mod_cast h3
  have hi4 : (i:ℝ) ≤ 10000 := by exact_mod_cast hi
  set R := N i with hRd
  have hR1 : 1 < R := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (hsmall _ (h0 i) h) hK0.le
    linarith
  have hx0 : 0 < Real.log R := Real.log_pos hR1
  have hRL := hRlog hR1
  have hR23 : 2.3 ≤ R := by
    by_contra! h
    have h' := log_pow_le (x := 2.3) (by norm_num) 47 39 (by norm_num) (by norm_num)
    norm_num at h'
    have h5 : Real.log R ≤ Real.log (23/10) := Real.log_le_log (by linarith) (by norm_num at h; linarith)
    have h6 : R * Real.log R ≤ 2.3 * 0.83535 :=
      mul_le_mul h.le (by linarith) hx0.le (by norm_num)
    nlinarith
  have hR1024 : R ≤ 1024 := by
    by_contra! h
    have h' : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024:ℝ) = 2^10 by norm_num, Real.log_pow]; norm_num
    have h5 : Real.log 1024 ≤ Real.log R := Real.log_le_log (by norm_num) h.le
    have h6 : 1024 * (10 * Real.log 2) ≤ R * Real.log R :=
      mul_le_mul h.le (by linarith) (by positivity) (by linarith)
    nlinarith
  have hai : 3/2*R ≤ (i:ℝ)+1 := by
    have h5 := Real.log_le_sub_one_of_pos (show 0 < 2/R by positivity)
    rw [Real.log_div (by norm_num) (by linarith)] at h5
    have h6 : R * Real.log 2 - R * Real.log R ≤ 2 - R := by
      have := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ R)
      have h7 : R * (2/R - 1) = 2 - R := by field_simp
      linarith
    nlinarith
  have hr : 1 < 3/2*R := by linarith
  have hD : 0 < KK * (1 + Real.log R) := by positivity
  have hst := step i (3/2*R) (1/(KK * (1 + Real.log R))) hr (by
    intro j hj
    have hlt : i - (j+1) < i := by omega
    have h5 := ih _ hlt (by omega)
    have h6 := mul_le_mul_of_nonneg_left
      (xlogx_tangent (h0 (i-(j+1))) (by linarith : 0 < R)) hK0.le
    have h7 : ((i - (j+1) : ℕ):ℝ) = i - ((j:ℝ)+1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h7] at h5
    have h8 : ((j:ℝ)+1) ≤ (R - N (i-(j+1))) * (KK * (1 + Real.log R)) := by linarith
    have h9 := (div_le_iff₀ hD).mpr h8
    rw [mul_one_div]
    linarith)
  have hgi : G (3/2*R) i = floorG (3/2*R) := by
    unfold G zcap; rw [min_eq_left hai, rawG_self hr]
  have hsum := sum_G_gain hr hai
  rw [hgi] at hst
  have h10 := mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hD).le
  have hphi := phi_ineq hR23 hR1024
  have h11 : gainNum (3/2*R) / (KK * (1 + Real.log R)) =
    1/(KK * (1 + Real.log R)) * gainNum (3/2*R) := by ring
  rw [h11] at hphi
  have h12 := mul_lt_mul_of_pos_right hc (by linarith : 0 < Real.log 2)
  linarith


def hexa (M : ℤ) : Finset (ℤ × ℤ) :=
  ((Icc (-M) M) ×ˢ (Icc (-M) M)).filter (fun p => -M ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ M)

lemma mem_hexa {M : ℤ} {p : ℤ × ℤ} : p ∈ hexa M ↔
    (-M ≤ p.1 ∧ p.1 ≤ M) ∧ (-M ≤ p.2 ∧ p.2 ≤ M) ∧ (-M ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ M) := by
  simp [hexa, and_assoc]

def emb (p : ℤ × ℤ) : Plane := pt ((2:ℝ)^p.1) ((2:ℝ)^p.2)

lemma emb_inj : Function.Injective emb := by
  intro p q h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp only [emb, pt_x, pt_y] at h0 h1
  exact Prod.ext (zpow_right_injective₀ (by norm_num) (by norm_num) h0)
    (zpow_right_injective₀ (by norm_num) (by norm_num) h1)

/-- `(p,r)` is an increasing pair whose closed box misses `V`. -/
def free (V : Finset (ℤ × ℤ)) (p r : ℤ × ℤ) : Prop :=
  p.1 < r.1 ∧ p.2 < r.2 ∧ ∀ v ∈ V, ¬ (p.1 ≤ v.1 ∧ v.1 ≤ r.1 ∧ p.2 ≤ v.2 ∧ v.2 ≤ r.2)

def pairs (V : Finset (ℤ × ℤ)) (M : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (hexa M ×ˢ hexa M).filter (fun z => free V z.1 z.2)

def f1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.1)
def f2 (p : ℤ × ℤ) : ℤ × ℤ := (p.2 - p.1, p.2)
def f3 (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

/- The halfplane used for a probe with logs (a,b), seen from center p. -/
def half (p : ℤ × ℤ) (q : Plane) : Set Plane :=
  if q 0 ≤ 0 then cut (-1) 0 0 else if q 1 ≤ 0 then cut 0 (-1) 0 else
  if (Real.logb 2 (q 1) - p.2 ≤ Real.logb 2 (q 0) - p.1 ∧ (p.1:ℝ) ≤ Real.logb 2 (q 0)) then
    cut (2 / q 0) (-(1 / q 1)) 1
  else if (p.2:ℝ) ≤ Real.logb 2 (q 1) then cut (-(1 / q 0)) (2 / q 1) 1
  else cut (-(1 / q 0)) (-(1 / q 1)) (-2)

lemma half_convex (p : ℤ × ℤ) (q : Plane) : Convex ℝ (half p q) := by
  unfold half
  split_ifs <;> exact convex_cut _ _ _

lemma half_not_mem (p : ℤ × ℤ) (q : Plane) : q ∉ half p q := by
  unfold half
  split_ifs with h1 h2 h3 h4
  · simp [cut]; linarith
  · simp [cut]; linarith
  all_goals
    have h1' : q 0 ≠ 0 := by intro h; rw [h] at h1; exact h1 le_rfl
    have h2' : q 1 ≠ 0 := by intro h; rw [h] at h2; exact h2 le_rfl
    simp only [cut, Set.mem_ofPred_eq, not_lt]
    have e1 : 1 / q 0 * q 0 = 1 := by field_simp
    have e2 : 1 / q 1 * q 1 = 1 := by field_simp
    have e3 : 2 / q 0 * q 0 = 2 := by field_simp
    have e4 : 2 / q 1 * q 1 = 2 := by field_simp
    linarith

lemma ratio {q : ℝ} (hq : 0 < q) (n : ℤ) :
    1 / q * (2:ℝ)^n = (2:ℝ) ^ ((n:ℝ) - Real.logb 2 q) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq,
    Real.rpow_intCast]
  ring

lemma two_rpow_le {e f : ℝ} (h : e + 1 ≤ f) : 2 * (2:ℝ)^e ≤ (2:ℝ)^f := by
  calc 2 * (2:ℝ)^e = (2:ℝ)^(e+1) := by rw [Real.rpow_add_one (by norm_num)]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) h

def v1 (q : Plane) : ℤ × ℤ :=
  (⌊Real.logb 2 (q 0) - Real.logb 2 (q 1)⌋, ⌊Real.logb 2 (q 0)⌋)
def v2 (q : Plane) : ℤ × ℤ :=
  (⌊Real.logb 2 (q 1) - Real.logb 2 (q 0)⌋, ⌊Real.logb 2 (q 1)⌋)
def v3 (q : Plane) : ℤ × ℤ := (⌊-Real.logb 2 (q 0)⌋, ⌊-Real.logb 2 (q 1)⌋)

def miss (p r v : ℤ × ℤ) : Prop :=
  p.1 < r.1 ∧ p.2 < r.2 ∧ ¬ (p.1 ≤ v.1 ∧ v.1 ≤ r.1 ∧ p.2 ≤ v.2 ∧ v.2 ≤ r.2)

lemma mem_half {p r : ℤ × ℤ} {q : Plane}
    (h : miss (f1 p) (f1 r) (v1 q) ∨ miss (f2 p) (f2 r) (v2 q) ∨ miss (f3 p) (f3 r) (v3 q)) :
    emb r ∈ half p q := by
  have px : 0 < (2:ℝ)^r.1 := by positivity
  have py : 0 < (2:ℝ)^r.2 := by positivity
  unfold half
  split_ifs with h1 h2 h3 h4
  · simpa [cut, emb] using px
  · simpa [cut, emb] using py
  all_goals
    have q0 : 0 < q 0 := not_le.mp h1
    have q1 : 0 < q 1 := not_le.mp h2
    have ra := ratio q0 r.1
    have rb := ratio q1 r.2
    have ra' : 2 / q 0 * (2:ℝ)^r.1 = 2 * (1 / q 0 * (2:ℝ)^r.1) := by ring
    have rb' : 2 / q 1 * (2:ℝ)^r.2 = 2 * (1 / q 1 * (2:ℝ)^r.2) := by ring
    simp only [cut, Set.mem_ofPred_eq, emb, pt_x, pt_y, neg_mul, ra', rb', ra, rb]
    unfold miss f1 f2 f3 v1 v2 v3 at h
    simp only [Int.le_floor, Int.floor_le_iff] at h
    push_cast at h
    generalize Real.logb 2 (q 0) = a at *
    generalize Real.logb 2 (q 1) = b at *
    have pa : 0 < (2:ℝ)^((r.1:ℝ)-a) := by positivity
    have pb : 0 < (2:ℝ)^((r.2:ℝ)-b) := by positivity
    have one : (2:ℝ)^(0:ℝ) = 1 := Real.rpow_zero 2
    have c1 (g1 : (r.1:ℝ) - a + 1 ≤ (r.2:ℝ) - b) := two_rpow_le g1
    have c2 (g1 : (r.2:ℝ) - b + 1 ≤ (r.1:ℝ) - a) := two_rpow_le g1
    have c3 (g1 : (r.1:ℝ) - a + 1 ≤ 0) := two_rpow_le g1
    have c4 (g1 : (r.2:ℝ) - b + 1 ≤ 0) := two_rpow_le g1
    have c5 (g1 : 0 + 1 ≤ (r.1:ℝ) - a) := two_rpow_le g1
    have c6 (g1 : 0 + 1 ≤ (r.2:ℝ) - b) := two_rpow_le g1
    rw [one] at c3 c4 c5 c6
  · obtain ⟨h31, h32⟩ := h3
    rcases h with ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩
    · by_cases g : (a - b < (r.1:ℝ) - r.2 + 1)
      · have : (r.1:ℝ) - a + 1 ≤ 0 := by
          by_contra! g2
          exact h ⟨by linarith, g, h32, by linarith⟩
        linarith [c3 this]
      · linarith [c1 (by linarith)]
    · have i3 : (p.2:ℝ) - p.1 + 1 ≤ (r.2:ℝ) - r.1 := by exact_mod_cast i1
      linarith [c1 (by linarith)]
    · have i3 : (r.1:ℝ) + 1 ≤ p.1 := by exact_mod_cast (by omega : r.1 + 1 ≤ p.1)
      linarith [c3 (by linarith)]
  · have h5 : a - p.1 < b - p.2 := by
      by_contra! g
      exact h3 ⟨g, by linarith⟩
    rcases h with ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩
    · have i3 : (p.1:ℝ) - p.2 + 1 ≤ (r.1:ℝ) - r.2 := by exact_mod_cast i1
      linarith [c2 (by linarith)]
    · by_cases g : (b - a < (r.2:ℝ) - r.1 + 1)
      · have : (r.2:ℝ) - b + 1 ≤ 0 := by
          by_contra! g2
          exact h ⟨by linarith, g, h4, by linarith⟩
        linarith [c4 this]
      · linarith [c2 (by linarith)]
    · have i3 : (r.2:ℝ) + 1 ≤ p.2 := by exact_mod_cast (by omega : r.2 + 1 ≤ p.2)
      linarith [c4 (by linarith)]
  · have h5 : a < p.1 := by
      by_contra! g
      exact h3 ⟨by linarith, g⟩
    have h6 : b < p.2 := not_le.mp h4
    rcases h with ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩
    · have i3 : (p.1:ℝ) + 1 ≤ r.1 := by exact_mod_cast i2
      linarith [c5 (by linarith)]
    · have i3 : (p.2:ℝ) + 1 ≤ r.2 := by exact_mod_cast i2
      linarith [c6 (by linarith)]
    · by_cases g : -a < -(r.1:ℝ) + 1
      · have : 0 + 1 ≤ (r.2:ℝ) - b := by
          by_contra! g2
          exact h ⟨by linarith, g, by linarith, by linarith⟩
        linarith [c6 this]
      · linarith [c5 (by linarith)]

lemma chart_card (V : Finset (ℤ × ℤ)) (M : ℤ) (f g : ℤ × ℤ → ℤ × ℤ)
    (hf : ∀ p ∈ hexa M, f p ∈ hexa M) (hg : ∀ p ∈ hexa M, g p ∈ hexa M)
    (h1 : ∀ p, g (f p) = p) (h2 : ∀ p, f (g p) = p) :
    ((hexa M ×ˢ hexa M).filter (fun z => free V (f z.1) (f z.2))).card = (pairs V M).card := by
  apply card_nbij' (fun z => (f z.1, f z.2)) (fun z => (g z.1, g z.2))
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, pairs] at hz ⊢
    exact ⟨⟨hf _ hz.1.1, hf _ hz.1.2⟩, hz.2⟩
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq, pairs] at hz ⊢
    exact ⟨⟨hg _ hz.1.1, hg _ hz.1.2⟩, by rw [h2, h2]; exact hz.2⟩
  · intro z _; simp [h1]
  · intro z _; simp [h2]

lemma transfer {k : ℕ} {ε : ℝ} (hw : Works k ε) (M : ℤ) :
    ∃ V1 V2 V3 : Finset (ℤ × ℤ), V1.card ≤ k ∧ V2.card ≤ k ∧ V3.card ≤ k ∧
      ((pairs V1 M).card : ℝ) + (pairs V2 M).card + (pairs V3 M).card ≤
        ε * ((hexa M).card : ℝ)^2 := by
  obtain ⟨Q, hQ, hnet⟩ := hw ((hexa M).image emb)
  refine ⟨Q.image v1, Q.image v2, Q.image v3, card_image_le.trans hQ, card_image_le.trans hQ,
    card_image_le.trans hQ, ?_⟩
  let S1 := (hexa M ×ˢ hexa M).filter (fun z => free (Q.image v1) (f1 z.1) (f1 z.2))
  let S2 := (hexa M ×ˢ hexa M).filter (fun z => free (Q.image v2) (f2 z.1) (f2 z.2))
  let S3 := (hexa M ×ˢ hexa M).filter (fun z => free (Q.image v3) (f3 z.1) (f3 z.2))
  have e1 : S1.card = (pairs (Q.image v1) M).card := by
    apply chart_card _ _ f1 (fun p => (p.2, p.2 - p.1))
    · intro p hp; rw [mem_hexa] at hp ⊢; simp only [f1]; omega
    · intro p hp; rw [mem_hexa] at hp ⊢; simp only []; omega
    · intro p; simp [f1]
    · intro p; simp [f1]
  have e2 : S2.card = (pairs (Q.image v2) M).card := by
    apply chart_card _ _ f2 (fun p => (p.2 - p.1, p.2))
    · intro p hp; rw [mem_hexa] at hp ⊢; simp only [f2]; omega
    · intro p hp; rw [mem_hexa] at hp ⊢; simp only []; omega
    · intro p; simp [f2]
    · intro p; simp [f2]
  have e3 : S3.card = (pairs (Q.image v3) M).card := by
    apply chart_card _ _ f3 f3
    · intro p hp; rw [mem_hexa] at hp ⊢; simp only [f3]; omega
    · intro p hp; rw [mem_hexa] at hp ⊢; simp only [f3]; omega
    · intro p; simp [f3]
    · intro p; simp [f3]
  rw [← e1, ← e2, ← e3]
  have d12 : Disjoint S1 S2 := by
    apply disjoint_left.mpr
    intro z h1 h2
    have g1 := (mem_filter.mp h1).2.1
    have g2 := (mem_filter.mp h2).2.1
    simp only [f1, f2] at g1 g2
    omega
  have d3 : Disjoint (S1 ∪ S2) S3 := by
    apply disjoint_left.mpr
    intro z h1 h3
    have g3 := (mem_filter.mp h3).2
    have g31 := g3.1
    have g32 := g3.2.1
    simp only [f3] at g31 g32
    rcases mem_union.mp h1 with h | h
    · have g1 := (mem_filter.mp h).2.2.1
      simp only [f1] at g1
      omega
    · have g1 := (mem_filter.mp h).2.2.1
      simp only [f2] at g1
      omega
  let S := (S1 ∪ S2) ∪ S3
  have hS : S.card = S1.card + S2.card + S3.card := by
    rw [card_union_of_disjoint d3, card_union_of_disjoint d12]
  have hmain (p : ℤ × ℤ) :
      ((S.filter (fun z => z.1 = p)).card : ℝ) ≤ ε * (hexa M).card := by
    let C : Set Plane := ⋂ q ∈ Q, half p q
    have hC : Convex ℝ C := convex_iInter₂ fun q _ => half_convex p q
    by_contra! hlt
    have hsub : ((S.filter (fun z => z.1 = p)).image (fun z => emb z.2)) ⊆
        ((hexa M).image emb).filter (· ∈ C) := by
      intro w hw'
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hw'
      obtain ⟨hzS, hzp⟩ := mem_filter.mp hz
      subst hzp
      have hz2 : z.2 ∈ hexa M := by
        rcases mem_union.mp hzS with h | h
        · rcases mem_union.mp h with h | h <;> exact (mem_product.mp (mem_filter.mp h).1).2
        · exact (mem_product.mp (mem_filter.mp h).1).2
      refine mem_filter.mpr ⟨mem_image_of_mem _ hz2, ?_⟩
      refine Set.mem_iInter₂.mpr fun q hq => mem_half ?_
      rcases mem_union.mp hzS with h | h
      · rcases mem_union.mp h with h | h
        · obtain ⟨a1, a2, a3⟩ := (mem_filter.mp h).2
          exact Or.inl ⟨a1, a2, a3 _ (mem_image_of_mem _ hq)⟩
        · obtain ⟨a1, a2, a3⟩ := (mem_filter.mp h).2
          exact Or.inr (Or.inl ⟨a1, a2, a3 _ (mem_image_of_mem _ hq)⟩)
      · obtain ⟨a1, a2, a3⟩ := (mem_filter.mp h).2
        exact Or.inr (Or.inr ⟨a1, a2, a3 _ (mem_image_of_mem _ hq)⟩)
    have hcard : ((S.filter (fun z => z.1 = p)).image (fun z => emb z.2)).card =
        (S.filter (fun z => z.1 = p)).card := by
      apply card_image_of_injOn
      intro z hz w hw' he
      have h1 := (mem_filter.mp hz).2
      have h2 := (mem_filter.mp hw').2
      exact Prod.ext (h1.trans h2.symm) (emb_inj he)
    have hle := card_le_card hsub
    rw [hcard] at hle
    obtain ⟨q, hq, hqC⟩ := hnet C hC (by
      rw [card_image_of_injective _ emb_inj]
      exact hlt.trans_le (by exact_mod_cast hle))
    exact half_not_mem p q (Set.mem_iInter₂.mp hqC q hq)
  have hmap : ∀ z ∈ S, z.1 ∈ hexa M := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with h | h <;> exact (mem_product.mp (mem_filter.mp h).1).1
    · exact (mem_product.mp (mem_filter.mp h).1).1
  have hfib := card_eq_sum_card_fiberwise hmap
  have hfin : (S.card : ℝ) ≤ (hexa M).card * (ε * (hexa M).card) := by
    rw [hfib]
    push_cast
    calc _ ≤ ∑ _p ∈ hexa M, ε * ((hexa M).card:ℝ) := sum_le_sum fun p _ => hmain p
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [hS] at hfin
  push_cast at hfin
  calc _ ≤ _ := hfin
    _ = _ := by ring


/- Binary entropy is at most `2 log 2 * sqrt (p(1-p))`, in homogeneous form. -/
def entM (t : ℝ) : ℝ := Real.cosh t * Real.log (2 * Real.cosh t) - t * Real.sinh t

lemma entM_deriv (t : ℝ) : HasDerivAt entM
    (Real.sinh t * Real.log (2 * Real.cosh t) - t * Real.cosh t) t := by
  have hc := Real.cosh_pos t
  have h1 := (Real.hasDerivAt_cosh t).mul
    (((Real.hasDerivAt_cosh t).const_mul 2).log (by positivity))
  have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_sinh t)
  convert h1.sub h2 using 1
  <;> first | rfl | (field_simp; ring)

lemma entM_deriv_nonpos {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t * Real.log (2 * Real.cosh t) - t * Real.cosh t ≤ 0 := by
  have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
  have h1 : 2 * Real.cosh t = Real.exp t * (1 + Real.exp (-(2*t))) := by
    rw [Real.cosh_eq, mul_add, ← Real.exp_add]
    ring_nf
  have h2 : Real.log (2 * Real.cosh t) ≤ t + Real.exp (-(2*t)) := by
    rw [h1, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(2*t)) by positivity)
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hs
  have h4 : Real.sinh t * (t + Real.exp (-(2*t))) - t * Real.cosh t =
      Real.exp (-t) * ((1 - Real.exp (-(2*t)))/2 - t) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    have e1 : Real.exp (-(2*t)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [e1]
    linear_combination (Real.exp (-t) / 2) * e2
  have h5 := Real.add_one_le_exp (-(2*t))
  have h6 : Real.exp (-t) * ((1 - Real.exp (-(2*t)))/2 - t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  linarith

lemma entM_le {t : ℝ} (ht : 0 ≤ t) : entM t ≤ Real.log 2 := by
  have h : AntitoneOn entM (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (entM_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (entM_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(entM_deriv x).deriv]
      exact entM_deriv_nonpos (le_of_lt hx)
  have := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simpa [entM] using this

lemma entropy_aux {l r : ℝ} (hr : 0 < r) (hrl : r ≤ l) :
    (l+r) * Real.log (l+r) - l * Real.log l - r * Real.log r ≤
      2 * Real.log 2 * √(l*r) := by
  have hl : 0 < l := hr.trans_le hrl
  set g := √(l*r) with hg
  have hg0 : 0 < g := Real.sqrt_pos.mpr (mul_pos hl hr)
  have hgg : g * g = l * r := Real.mul_self_sqrt (mul_pos hl hr).le
  set t := Real.log (l/g) with ht
  have het : Real.exp t = l/g := Real.exp_log (div_pos hl hg0)
  have hent : Real.exp (-t) = r/g := by
    rw [Real.exp_neg, het]; field_simp; linarith
  have h1 : l = g * Real.exp t := by rw [het]; field_simp
  have h2 : r = g * Real.exp (-t) := by rw [hent]; field_simp
  have h3 : l + r = g * (2 * Real.cosh t) := by rw [Real.cosh_eq]; linear_combination h1 + h2
  have ht0 : 0 ≤ t := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hg0, one_mul]
    rw [hg]
    exact Real.sqrt_le_iff.mpr ⟨hl.le, by nlinarith⟩
  have hc := Real.cosh_pos t
  have l1 : Real.log l = Real.log g + t := by
    conv_lhs => rw [h1]
    rw [Real.log_mul hg0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have l2 : Real.log r = Real.log g - t := by
    conv_lhs => rw [h2]
    rw [Real.log_mul hg0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have l3 : Real.log (l+r) = Real.log g + Real.log (2 * Real.cosh t) := by
    rw [h3, Real.log_mul hg0.ne' (by positivity)]
  have hm := mul_le_mul_of_nonneg_left (entM_le ht0) (by positivity : 0 ≤ 2*g)
  have key : (l+r) * Real.log (l+r) - l * Real.log l - r * Real.log r = 2 * g * entM t := by
    have h5 : l - r = g * (2 * Real.sinh t) := by rw [Real.sinh_eq]; linear_combination h1 - h2
    rw [l1, l2, l3]
    unfold entM
    linear_combination (Real.log (2 * Real.cosh t)) * h3 - t * h5
  rw [key]
  linarith

lemma entropy {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (l+r) * Real.log (l+r) - l * Real.log l - r * Real.log r ≤
      2 * Real.log 2 * √(l*r) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases le_total r l with h | h
  · exact entropy_aux hr h
  · have := entropy_aux hl h
    rw [add_comm r l, mul_comm r l] at this
    linarith

/-- One split, weight c, multiplier b. -/
lemma split_pay {l r b c : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 < c) :
    b * ((l+r) * Real.log (l+r) - l * Real.log l - r * Real.log r) ≤
      c * ((l+r)*(l+r) - l*l - r*r) + b^2 * (Real.log 2)^2 / 2 / c := by
  have h1 := mul_le_mul_of_nonneg_left (entropy hl hr) hb
  set s := √(l*r) with hs
  have hss : s * s = l * r := Real.mul_self_sqrt (mul_nonneg hl hr)
  have h2 : 0 ≤ 2 * c * (s - b * Real.log 2 / (2*c))^2 := by positivity
  have h3 : 2 * c * (s - b * Real.log 2 / (2*c))^2 =
      2*c*(s*s) - 2*b*Real.log 2*s + b^2 * (Real.log 2)^2 / 2 / c := by
    field_simp; ring
  rw [h3, hss] at h2
  linarith

/- Classes of the integers of X under comparisons with the columns of T. -/
def cls (X : Finset ℤ) (T : Finset (ℤ × ℤ)) (z : ℤ) : Finset ℤ :=
  X.filter fun x => ∀ p ∈ T, (x < p.1 ↔ z < p.1)

lemma mem_cls {X : Finset ℤ} {T : Finset (ℤ × ℤ)} {z x : ℤ} :
    x ∈ cls X T z ↔ x ∈ X ∧ ∀ p ∈ T, (x < p.1 ↔ z < p.1) := mem_filter

lemma cls_self {X : Finset ℤ} (T : Finset (ℤ × ℤ)) {x : ℤ} (hx : x ∈ X) : x ∈ cls X T x :=
  mem_cls.mpr ⟨hx, fun _ _ => Iff.rfl⟩

lemma cls_eq {X : Finset ℤ} {T : Finset (ℤ × ℤ)} {x z : ℤ} (hx : x ∈ cls X T z) :
    cls X T x = cls X T z := by
  ext a
  simp only [mem_cls]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp =>
    iff_congr Iff.rfl ((mem_cls.mp hx).2 p hp)

lemma cls_insert (X : Finset ℤ) (T : Finset (ℤ × ℤ)) (q : ℤ × ℤ) (x : ℤ) :
    cls X (insert q T) x = (cls X T x).filter (fun a => (a < q.1 ↔ x < q.1)) := by
  ext a
  simp only [mem_filter, mem_cls, forall_mem_insert]
  tauto

lemma cls_unaffected {X : Finset ℤ} {T : Finset (ℤ × ℤ)} {q : ℤ × ℤ} {x : ℤ}
    (hx : x ∈ X) (hn : x ∉ cls X T q.1) : cls X (insert q T) x = cls X T x := by
  rw [cls_insert]
  apply filter_true_of_mem
  intro a ha
  by_contra h
  apply hn
  refine mem_cls.mpr ⟨hx, fun p hp => ?_⟩
  have ha' := (mem_cls.mp ha).2 p hp
  grind

def tot (φ : ℝ → ℝ) (X : Finset ℤ) (T : Finset (ℤ × ℤ)) : ℝ :=
  ∑ x ∈ X, φ (cls X T x).card

lemma tot_split (X : Finset ℤ) (T : Finset (ℤ × ℤ)) (q : ℤ × ℤ) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ ∀ φ : ℝ → ℝ,
      tot φ X T - tot φ X (insert q T) = (l+r) * φ (l+r) - l * φ l - r * φ r := by
  let B := cls X T q.1
  let L := B.filter (fun a => a < q.1)
  let R := B.filter (fun a => ¬ a < q.1)
  have hc : (L.card : ℝ) + (R.card : ℝ) = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun a => a < q.1)
  refine ⟨L.card, R.card, by positivity, by positivity, fun φ => ?_⟩
  rw [hc]
  have hb : B ⊆ X := filter_subset _ _
  have hout : (∑ x ∈ X \ B, φ (cls X T x).card) =
      ∑ x ∈ X \ B, φ (cls X (insert q T) x).card := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    rw [cls_unaffected hx hn]
  have hold : (∑ x ∈ B, φ (cls X T x).card) = B.card * φ B.card := by
    rw [sum_congr rfl fun x hx => by rw [cls_eq hx], sum_const, nsmul_eq_mul]
  have hleft : (∑ x ∈ L, φ (cls X (insert q T) x).card) = L.card * φ L.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    rw [cls_insert, cls_eq hx]
    simp only [hlt, iff_true, L, B]
  have hright : (∑ x ∈ R, φ (cls X (insert q T) x).card) = R.card * φ R.card := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    rw [cls_insert, cls_eq hx]
    simp only [hlt, iff_false, R, B]
  have hnew : (∑ x ∈ B, φ (cls X (insert q T) x).card) =
      L.card * φ L.card + R.card * φ R.card := by
    rw [← hleft, ← hright]
    exact (sum_filter_add_sum_filter_not B (fun a => a < q.1) _).symm
  unfold tot
  rw [← sum_sdiff hb, ← sum_sdiff hb (f := fun x => φ (cls X (insert q T) x).card),
    hout, hold, hnew]
  ring

def sq1 : ℝ → ℝ := fun w => w

lemma level_pay (X : Finset ℤ) (T U : Finset (ℤ × ℤ)) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    b * (tot Real.log X T - tot Real.log X (U ∪ T)) ≤
      c * (tot sq1 X T - tot sq1 X (U ∪ T)) + U.card * (b^2 * (Real.log 2)^2 / 2 / c) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert q U hq ih =>
    obtain ⟨l, r, hl, hr, h⟩ := tot_split X (U ∪ T) q
    have h1 := h Real.log
    have h2 := h sq1
    have h3 := split_pay hl hr hb hc
    rw [insert_union, card_insert_of_notMem hq]
    push_cast
    rw [← h1] at h3
    unfold sq1 at h2
    rw [← h2] at h3
    unfold sq1 at ih ⊢
    linarith

/- Probes seen from row y after t levels. -/
def seen (V : Finset (ℤ × ℤ)) (y : ℤ) (t : ℕ) : Finset (ℤ × ℤ) :=
  V.filter fun v => y ≤ v.2 ∧ v.2 < y + t

def lev (V : Finset (ℤ × ℤ)) (y : ℤ) (t : ℕ) : Finset (ℤ × ℤ) := V.filter fun v => v.2 = y + t

lemma seen_succ (V : Finset (ℤ × ℤ)) (y : ℤ) (t : ℕ) :
    seen V y (t+1) = lev V y t ∪ seen V y t := by
  ext v
  simp only [seen, lev, mem_union, mem_filter]
  push_cast
  constructor
  · rintro ⟨h, h1, h2⟩
    by_cases he : v.2 = y + t
    · exact Or.inl ⟨h, he⟩
    · exact Or.inr ⟨h, h1, by omega⟩
  · rintro (⟨h, h1⟩ | ⟨h, h1, h2⟩)
    · exact ⟨h, by omega, by omega⟩
    · exact ⟨h, h1, by omega⟩

lemma row_process (X : Finset ℤ) (V : Finset (ℤ × ℤ)) (y : ℤ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (n : ℕ) :
    (n + a) * tot sq1 X (seen V y n) +
      b * (X.card * Real.log X.card - tot Real.log X (seen V y n)) ≤
    ∑ t ∈ range n, tot sq1 X (seen V y (t+1)) + a * (X.card:ℝ)^2 +
      b^2 * (Real.log 2)^2 / 2 * ∑ t ∈ range n, ((lev V y t).card:ℝ) / (t + a) := by
  induction n with
  | zero =>
    have h0 : seen V y 0 = ∅ := by
      apply filter_eq_empty_iff.mpr; intro v _; push_cast; omega
    rw [h0]
    have h1 (φ : ℝ → ℝ) : tot φ X ∅ = X.card * φ X.card := by
      simp [tot, cls, nsmul_eq_mul]
    rw [h1, h1]
    simp [sq1]
    linarith [sq (X.card:ℝ)]
  | succ n ih =>
    have h := level_pay X (seen V y n) (lev V y n) hb (show 0 < (n:ℝ) + a by positivity)
    rw [← seen_succ] at h
    rw [sum_range_succ, sum_range_succ]
    push_cast
    have he : ((lev V y n).card:ℝ) * (b^2 * (Real.log 2)^2 / 2 / (n + a)) =
      b^2 * (Real.log 2)^2 / 2 * (((lev V y n).card:ℝ) / (n + a)) := by ring
    rw [he] at h
    linarith

lemma tot_end (X : Finset ℤ) (T : Finset (ℤ × ℤ)) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    b * tot Real.log X T + b * X.card * (1 + Real.log (c/b)) ≤ c * tot sq1 X T := by
  have h : ∀ x ∈ X, b * Real.log (cls X T x).card + b * (1 + Real.log (c/b)) ≤
      c * sq1 (cls X T x).card := by
    intro x hx
    have hp : 0 < ((cls X T x).card:ℝ) := by
      exact_mod_cast card_pos.mpr ⟨x, cls_self T hx⟩
    have h1 := Real.log_le_sub_one_of_pos (mul_pos (div_pos hc hb) hp)
    rw [Real.log_mul (div_pos hc hb).ne' hp.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hb.le
    have h3 : b * (c/b * ((cls X T x).card:ℝ) - 1) = c * (cls X T x).card - b := by field_simp
    unfold sq1
    linarith
  have hs := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hs
  unfold tot
  rw [mul_sum X _ c]
  linarith

lemma row_total (X : Finset ℤ) (V : Finset (ℤ × ℤ)) (y : ℤ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (n : ℕ) :
    b * X.card * (Real.log X.card + 1 + Real.log ((n+a)/b)) ≤
    ∑ t ∈ range n, tot sq1 X (seen V y (t+1)) + a * (X.card:ℝ)^2 +
      b^2 * (Real.log 2)^2 / 2 * ∑ t ∈ range n, ((lev V y t).card:ℝ) / (t + a) := by
  have h1 := row_process X V y ha hb.le n
  have h2 := tot_end X (seen V y n) hb (show 0 < (n:ℝ) + a by positivity)
  linarith

/- Increasing pairs in one class. -/
def inc (X : Finset ℤ) (T : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (X ×ˢ X).filter fun z => z.1 < z.2 ∧ z.2 ∈ cls X T z.1

lemma inc_card (X : Finset ℤ) (T : Finset (ℤ × ℤ)) :
    tot sq1 X T = X.card + 2 * (inc X T).card := by
  have hx : ∀ x ∈ X, sq1 (cls X T x).card = (1:ℝ) +
      ((((X.filter fun a => x < a ∧ a ∈ cls X T x)).card : ℝ) +
        ((X.filter fun a => a < x ∧ a ∈ cls X T x)).card) := by
    intro x hx
    have h1 : cls X T x = insert x ((X.filter fun a => x < a ∧ a ∈ cls X T x) ∪
        (X.filter fun a => a < x ∧ a ∈ cls X T x)) := by
      ext a
      simp only [mem_insert, mem_union, mem_filter]
      constructor
      · intro h
        rcases lt_trichotomy a x with g | g | g
        · exact Or.inr (Or.inr ⟨(mem_cls.mp h).1, g, h⟩)
        · exact Or.inl g
        · exact Or.inr (Or.inl ⟨(mem_cls.mp h).1, g, h⟩)
      · rintro (rfl | ⟨_, _, h⟩ | ⟨_, _, h⟩)
        · exact cls_self T hx
        · exact h
        · exact h
    have h2 : Disjoint (X.filter fun a => x < a ∧ a ∈ cls X T x)
        (X.filter fun a => a < x ∧ a ∈ cls X T x) := by
      apply disjoint_left.mpr
      intro a h h'
      have := (mem_filter.mp h).2.1
      have := (mem_filter.mp h').2.1
      omega
    have h3 : x ∉ ((X.filter fun a => x < a ∧ a ∈ cls X T x) ∪
        (X.filter fun a => a < x ∧ a ∈ cls X T x)) := by
      simp
    unfold sq1
    conv_lhs => rw [h1]
    rw [card_insert_of_notMem h3, card_union_of_disjoint h2]
    push_cast
    ring
  have hsym (a x : ℤ) (ha : a ∈ X) (hx : x ∈ X) : a ∈ cls X T x ↔ x ∈ cls X T a := by
    simp only [mem_cls, ha, hx, true_and]
    exact forall_congr' fun p => forall_congr' fun _ => Iff.comm
  have e1 : ((inc X T).card : ℝ) =
      ∑ x ∈ X, (((X.filter fun a => x < a ∧ a ∈ cls X T x)).card : ℝ) := by
    unfold inc
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
    push_cast
    rfl
  have e2 : ((inc X T).card : ℝ) =
      ∑ x ∈ X, (((X.filter fun a => a < x ∧ a ∈ cls X T x)).card : ℝ) := by
    unfold inc
    rw [card_filter, sum_product_right]
    push_cast
    refine sum_congr rfl fun x hx => ?_
    rw [card_filter]
    push_cast
    refine sum_congr rfl fun a ha => ?_
    simp only [hsym a x ha hx]
  unfold tot
  rw [sum_congr rfl hx, sum_add_distrib, sum_add_distrib, ← e1, ← e2, sum_const, nsmul_eq_mul]
  ring


lemma mem_pairs {V : Finset (ℤ × ℤ)} {M : ℤ} {z : (ℤ × ℤ) × (ℤ × ℤ)} :
    z ∈ pairs V M ↔ (z.1 ∈ hexa M ∧ z.2 ∈ hexa M) ∧ z.1.1 < z.2.1 ∧ z.1.2 < z.2.2 ∧
      ∀ v ∈ V, ¬ (z.1.1 ≤ v.1 ∧ v.1 ≤ z.2.1 ∧ z.1.2 ≤ v.2 ∧ v.2 ≤ z.2.2) := by
  unfold pairs
  rw [mem_filter, mem_product]
  rfl

/-- Disjoint slices have total size at most that of the set. -/
lemma slices {α : Type*} (S : Finset α) (I : Finset ℕ)
    (P : ℕ → α → Prop) [∀ s, DecidablePred (P s)] (h : ∀ z s s', P s z → P s' z → s = s') :
    ∑ s ∈ I, (S.filter (P s)).card ≤ S.card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun s _ => filter_subset _ _)
  · intro s _ s' _ hne
    apply disjoint_left.mpr
    intro z hz hz'
    exact hne (h z s s' (mem_filter.mp hz).2 (mem_filter.mp hz').2)

lemma Icc_card_int (a b : ℤ) (h : a ≤ b + 1) : ((Icc a b).card : ℝ) = b + 1 - a := by
  rw [Int.card_Icc]
  have : (((b + 1 - a).toNat : ℤ) : ℝ) = ((b + 1 - a : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  push_cast at this
  exact_mod_cast this

/-- The number of sites. -/
lemma hexa_card (M : ℕ) : ((hexa M).card : ℝ) = 3 * (M:ℝ)^2 + 3 * M + 1 := by
  have h : (hexa M).card = ∑ y ∈ Icc (-(M:ℤ)) M, (Icc (max (-(M:ℤ)) (y - M)) (min (M:ℤ) (y + M))).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Icc (-(M:ℤ)) M)
      (fun p hp => by simpa using (mem_hexa.mp hp).2.1)]
    refine sum_congr rfl fun y hy => ?_
    apply card_nbij' Prod.fst (fun x => (x, y))
    · intro p hp
      simp only [coe_filter, Set.mem_ofPred_eq, mem_hexa] at hp
      simp only [coe_Icc, Set.mem_Icc]
      omega
    · intro x hx
      simp only [coe_Icc, Set.mem_Icc] at hx
      simp only [mem_Icc] at hy
      simp only [coe_filter, Set.mem_ofPred_eq, mem_hexa]
      exact ⟨by omega, trivial⟩
    · intro p hp
      simp only [coe_filter, Set.mem_ofPred_eq] at hp
      exact Prod.ext rfl hp.2.symm
    · intro x _; rfl
  have h2 : ∀ y ∈ Icc (-(M:ℤ)) M,
      ((Icc (max (-(M:ℤ)) (y - M)) (min (M:ℤ) (y + M))).card : ℤ) = 2 * M + 1 - |y| := by
    intro y hy
    rw [mem_Icc] at hy
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have h3 : ∀ n : ℕ, ∑ y ∈ Icc (-(n:ℤ)) n, (2 * (M:ℤ) + 1 - |y|) =
      (2 * n + 1) * (2 * M + 1) - n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : Icc (-((n+1:ℕ):ℤ)) ((n+1:ℕ):ℤ) =
          insert (-((n:ℤ)+1)) (insert ((n:ℤ)+1) (Icc (-(n:ℤ)) n)) := by
        ext y; simp only [mem_insert, mem_Icc]; push_cast; omega
      rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega), ih, abs_neg,
        abs_of_nonneg (by positivity : (0:ℤ) ≤ (n:ℤ)+1)]
      push_cast; ring
  have h4 : ((hexa M).card : ℤ) = 3 * (M:ℤ)^2 + 3 * M + 1 := by
    rw [h]
    push_cast
    rw [sum_congr rfl h2, h3]
    ring
  exact_mod_cast h4

/-- Sites whose translate by (s,t) stays inside and has an empty closed box. -/
lemma shift_count (V : Finset (ℤ × ℤ)) (M s t : ℕ) :
    ((hexa M).card : ℝ) ≤ ((hexa M).filter (fun p => ((p.1 + s, p.2 + t) : ℤ × ℤ) ∈ hexa M ∧
      ∀ v ∈ V, ¬ (p.1 ≤ v.1 ∧ v.1 ≤ p.1 + s ∧ p.2 ≤ v.2 ∧ v.2 ≤ p.2 + t))).card +
      s * (2 * M + 1) + t * (2 * M + 1) + V.card * ((s+1) * (t+1)) := by
  let Gd := (hexa M).filter (fun p => ((p.1 + s, p.2 + t) : ℤ × ℤ) ∈ hexa M ∧
      ∀ v ∈ V, ¬ (p.1 ≤ v.1 ∧ v.1 ≤ p.1 + s ∧ p.2 ≤ v.2 ∧ v.2 ≤ p.2 + t))
  let B1 := (hexa M).filter (fun p => min (M:ℤ) (M + p.2) - s < p.1)
  let B2 := (hexa M).filter (fun p => min (M:ℤ) (M + p.1) - t < p.2)
  let B3 := V.biUnion fun v => (Icc (v.1 - s) v.1) ×ˢ (Icc (v.2 - t) v.2)
  have hsub : hexa M ⊆ ((Gd ∪ B1) ∪ B2) ∪ B3 := by
    intro p hp
    by_cases h3 : p ∈ B3
    · exact mem_union_right _ h3
    by_cases h2 : p ∈ B2
    · exact mem_union_left _ (mem_union_right _ h2)
    by_cases h1 : p ∈ B1
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h1))
    refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, ?_, ?_⟩)))
    · have g1 : ¬ (min (M:ℤ) (M + p.2) - s < p.1) := fun h => h1 (mem_filter.mpr ⟨hp, h⟩)
      have g2 : ¬ (min (M:ℤ) (M + p.1) - t < p.2) := fun h => h2 (mem_filter.mpr ⟨hp, h⟩)
      rw [mem_hexa] at hp ⊢
      simp only []
      omega
    · intro v hv h
      apply h3
      refine mem_biUnion.mpr ⟨v, hv, ?_⟩
      simp only [mem_product, mem_Icc]
      omega
  have hI : (Icc (-(M:ℤ)) M).card = 2 * M + 1 := by rw [Int.card_Icc]; omega
  have c1 : B1.card ≤ s * (2 * M + 1) := by
    rw [← hI]
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
    · intro p hp
      have := mem_hexa.mp (mem_filter.mp hp).1
      simp only [mem_Icc]; omega
    · intro y _
      calc _ ≤ (Ioc (min (M:ℤ) (M + y) - s) (min (M:ℤ) (M + y))).card := by
            apply card_le_card_of_injOn Prod.fst
            · intro p hp
              simp only [coe_filter, Set.mem_ofPred_eq] at hp
              obtain ⟨h1, h2⟩ := hp
              have h3 := (mem_filter.mp h1).2
              have h4 := mem_hexa.mp (mem_filter.mp h1).1
              simp only [coe_Ioc, Set.mem_Ioc]
              omega
            · intro p hp q hq h
              simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext h (hp.2.trans hq.2.symm)
        _ = s := by rw [Int.card_Ioc]; omega
  have c2 : B2.card ≤ t * (2 * M + 1) := by
    rw [← hI]
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
    · intro p hp
      have := mem_hexa.mp (mem_filter.mp hp).1
      simp only [mem_Icc]; omega
    · intro x _
      calc _ ≤ (Ioc (min (M:ℤ) (M + x) - t) (min (M:ℤ) (M + x))).card := by
            apply card_le_card_of_injOn Prod.snd
            · intro p hp
              simp only [coe_filter, Set.mem_ofPred_eq] at hp
              obtain ⟨h1, h2⟩ := hp
              have h3 := (mem_filter.mp h1).2
              have h4 := mem_hexa.mp (mem_filter.mp h1).1
              simp only [coe_Ioc, Set.mem_Ioc]
              omega
            · intro p hp q hq h
              simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext (hp.2.trans hq.2.symm) h
        _ = t := by rw [Int.card_Ioc]; omega
  have c3 : B3.card ≤ V.card * ((s+1) * (t+1)) := by
    apply card_biUnion_le_card_mul
    intro v _
    rw [card_product, Int.card_Icc, Int.card_Icc]
    apply le_of_eq
    congr 1 <;> omega
  have htot : (hexa M).card ≤ Gd.card + s * (2 * M + 1) + t * (2 * M + 1) +
      V.card * ((s+1) * (t+1)) := by
    have h1 := card_le_card hsub
    have h2 := card_union_le ((Gd ∪ B1) ∪ B2) B3
    have h3 := card_union_le (Gd ∪ B1) B2
    have h4 := card_union_le Gd B1
    omega
  exact_mod_cast htot

lemma pick_sum {A β : ℝ} (hA : 0 ≤ A) (hβ : 0 < β) :
    ∃ n : ℕ, A^2 / (2*β) - 2*A ≤ ∑ s ∈ range n, (A - β * ((s:ℝ) + 2)) := by
  refine ⟨⌊A/β⌋₊, ?_⟩
  have hs (n : ℕ) : ∑ s ∈ range n, (A - β * ((s:ℝ) + 2)) = n * A - β * (n * (n+3) / 2) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [hs]
  have h1 := Nat.floor_le (div_nonneg hA hβ.le)
  have h2 := (Nat.lt_floor_add_one (A/β)).le
  set n : ℝ := (⌊A/β⌋₊ : ℝ)
  have hn : 0 ≤ n := by positivity
  set z := A/β with hz
  have hAz : A = β * z := by rw [hz]; field_simp
  have e : A^2/(2*β) = β * (z^2/2) := by rw [hAz]; field_simp
  rw [e, hAz]
  have : 0 ≤ β * (n * z - n*(n+3)/2 - z^2/2 + 2*z) := by
    apply mul_nonneg hβ.le
    nlinarith
  linarith

/-- The averaged union bound. -/
lemma pairs_union {V : Finset (ℤ × ℤ)} {k : ℕ} (hV : V.card ≤ k) (M : ℕ) :
    (∑ t ∈ range M, ((((hexa M).card:ℝ) - (2*M+1)*((t:ℝ)+1))^2 /
        (2 * (k * ((t:ℝ)+2) + (2*M+1))) - 2 * (((hexa M).card:ℝ) - (2*M+1)*((t:ℝ)+1))) : ℝ) ≤
      ((pairs V M).card : ℝ) := by
  have hfib : ∀ t ∈ range M, (((hexa M).card:ℝ) - (2*M+1)*((t:ℝ)+1))^2 /
        (2 * (k * ((t:ℝ)+2) + (2*M+1))) - 2 * (((hexa M).card:ℝ) - (2*M+1)*((t:ℝ)+1)) ≤
      ((pairs V M).filter (fun z => z.2.2 - z.1.2 = (t:ℤ) + 1)).card := by
    intro t ht
    have ht' : (t:ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp ht
    have hA : 0 ≤ ((hexa M).card:ℝ) - (2*M+1)*((t:ℝ)+1) := by
      rw [hexa_card]; nlinarith
    obtain ⟨n, hn⟩ := pick_sum hA (show 0 < (k * ((t:ℝ)+2) + (2*M+1)) by positivity)
    refine hn.trans ?_
    have hmaps : ∀ s ∈ range n, ((hexa M).card:ℝ) - (2*M+1)*((t:ℝ)+1) -
        (k * ((t:ℝ)+2) + (2*M+1)) * ((s:ℝ)+2) ≤
        (((pairs V M).filter (fun z => z.2.2 - z.1.2 = (t:ℤ) + 1)).filter
          (fun z => z.2.1 - z.1.1 = (s:ℤ)+1)).card := by
      intro s _
      have h1 := shift_count V M (s+1) (t+1)
      have h2 : ((hexa M).filter (fun p => ((p.1 + (s+1:ℕ), p.2 + (t+1:ℕ)) : ℤ × ℤ) ∈ hexa M ∧
          ∀ v ∈ V, ¬ (p.1 ≤ v.1 ∧ v.1 ≤ p.1 + (s+1:ℕ) ∧ p.2 ≤ v.2 ∧ v.2 ≤ p.2 + (t+1:ℕ)))).card ≤
          (((pairs V M).filter (fun z => z.2.2 - z.1.2 = (t:ℤ) + 1)).filter
          (fun z => z.2.1 - z.1.1 = (s:ℤ)+1)).card := by
        apply card_le_card_of_injOn (fun p => (p, (p.1 + ((s+1:ℕ):ℤ), p.2 + ((t+1:ℕ):ℤ))))
        · intro p hp
          simp only [coe_filter, Set.mem_ofPred_eq] at hp
          simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_pairs]
          exact ⟨⟨⟨⟨hp.1, hp.2.1⟩, by push_cast; omega, by push_cast; omega, hp.2.2⟩,
            by push_cast; ring⟩, by push_cast; ring⟩
        · intro p _ q _ h
          exact congrArg Prod.fst h
      have h3 : ((V.card:ℕ):ℝ) * ((((s+1:ℕ):ℝ)+1) * (((t+1:ℕ):ℝ)+1)) ≤
          k * ((((s+1:ℕ):ℝ)+1) * (((t+1:ℕ):ℝ)+1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by positivity)
      have h4 : ((((hexa M).filter (fun p => ((p.1 + (s+1:ℕ), p.2 + (t+1:ℕ)) : ℤ × ℤ) ∈ hexa M ∧
          ∀ v ∈ V, ¬ (p.1 ≤ v.1 ∧ v.1 ≤ p.1 + (s+1:ℕ) ∧ p.2 ≤ v.2 ∧ v.2 ≤ p.2 + (t+1:ℕ)))).card :ℕ):ℝ) ≤
          (((((pairs V M).filter (fun z => z.2.2 - z.1.2 = (t:ℤ) + 1)).filter
          (fun z => z.2.1 - z.1.1 = (s:ℤ)+1)).card :ℕ):ℝ) := by exact_mod_cast h2
      refine le_trans ?_ h4
      push_cast at h1 h3 ⊢
      nlinarith [(by positivity : (0:ℝ) ≤ M)]
    refine (sum_le_sum hmaps).trans ?_
    have h5 := slices 
      ((pairs V M).filter (fun z => z.2.2 - z.1.2 = (t:ℤ) + 1)) (range n)
      (fun (s:ℕ) z => z.2.1 - z.1.1 = (s:ℤ)+1) (by intro z s s' h h'; omega)
    exact_mod_cast h5
  refine (sum_le_sum hfib).trans ?_
  have h5 := slices (pairs V M) (range M)
      (fun (s:ℕ) z => z.2.2 - z.1.2 = (s:ℤ)+1) (by intro z s s' h h'; omega)
  exact_mod_cast h5


/- Row -m of the hexagon, without the columns of the probes. -/
def rowX (V : Finset (ℤ × ℤ)) (M m : ℕ) : Finset ℤ :=
  (Icc (-(M:ℤ)) (M - m)) \ V.image Prod.fst

lemma rowX_card_le (V : Finset (ℤ × ℤ)) {M m : ℕ} (hm : m ≤ M) :
    ((rowX V M m).card : ℝ) ≤ 2 * M + 1 - m := by
  have h : ((rowX V M m).card : ℝ) ≤ ((Icc (-(M:ℤ)) ((M:ℤ) - m)).card : ℝ) := by
    exact Nat.cast_le.mpr (card_le_card sdiff_subset)
  rw [Icc_card_int _ _ (by omega)] at h
  push_cast at h
  linarith

lemma rowX_card_ge {V : Finset (ℤ × ℤ)} {k : ℕ} (hV : V.card ≤ k) {M m : ℕ} (hm : m ≤ M) :
    (2 * M + 1 - m : ℝ) - k ≤ ((rowX V M m).card : ℝ) := by
  have h := card_le_card_sdiff_add_card (s := Icc (-(M:ℤ)) (M - m)) (t := V.image Prod.fst)
  have h1 : (V.image Prod.fst).card ≤ k := card_image_le.trans hV
  have h2 : ((Icc (-(M:ℤ)) ((M:ℤ) - m)).card : ℝ) ≤ (rowX V M m).card + k := by
    have : (Icc (-(M:ℤ)) (M - m)).card ≤ (rowX V M m).card + k := by unfold rowX; omega
    exact_mod_cast this
  rw [Icc_card_int _ _ (by omega)] at h2
  push_cast at h2
  linarith

def low (V : Finset (ℤ × ℤ)) (M : ℕ) := (pairs V M).filter fun z => z.2.2 ≤ -1
def high (V : Finset (ℤ × ℤ)) (M : ℕ) := (pairs V M).filter fun z => 1 ≤ z.1.2

def neg2 (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, -p.2)

lemma high_eq (V : Finset (ℤ × ℤ)) (M : ℕ) : (high V M).card = (low (V.image neg2) M).card := by
  apply card_nbij' (fun z => (neg2 z.2, neg2 z.1)) (fun z => (neg2 z.2, neg2 z.1))
  · intro z hz
    simp only [high, low, coe_filter, Set.mem_ofPred_eq, mem_pairs,
      mem_hexa, neg2, forall_mem_image] at hz ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hz
    refine ⟨⟨by omega, by omega, by omega, fun v hv h => h4 v hv (by omega)⟩, by omega⟩
  · intro z hz
    simp only [high, low, coe_filter, Set.mem_ofPred_eq, mem_pairs,
      mem_hexa, neg2, forall_mem_image] at hz ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hz
    refine ⟨⟨by omega, by omega, by omega, fun v hv h => h4 hv (by omega)⟩, by omega⟩
  · intro z _; simp [neg2]
  · intro z _; simp [neg2]

/-- Pairs from row -m to row -m+t. -/
lemma row_pairs (V : Finset (ℤ × ℤ)) {M m t : ℕ} (hm : m ≤ M) (h1 : 1 ≤ t) (ht : t < m) :
    (inc (rowX V M m) (seen V (-m) (t+1))).card ≤
      (((low V M).filter (fun z => z.1.2 = -(m:ℤ))).filter
        (fun z => z.2.2 - z.1.2 = (t:ℤ))).card := by
  apply card_le_card_of_injOn (fun x => ((x.1, -(m:ℤ)), (x.2, -(m:ℤ) + t)))
  · intro x hx
    simp only [inc, coe_filter, Set.mem_ofPred_eq, mem_product, rowX, mem_sdiff, mem_Icc,
      mem_image, not_exists, not_and, mem_cls] at hx
    obtain ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩, a5, a6, a7⟩ := hx
    simp only [low, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_pairs, mem_hexa]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega, ?_⟩, by omega⟩, trivial⟩, by omega⟩
    intro v hv h
    have h2 := a7 v (mem_filter.mpr ⟨hv, by push_cast; omega, by push_cast; omega⟩)
    have h3 := a2 v hv
    have h4 := a4 v hv
    omega
  · intro x _ x' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 h.2.1

/-- Charge of the probes below row 0 against all rows. -/
lemma charge (V : Finset (ℤ × ℤ)) (M : ℕ) {a : ℝ} (ha : 0 < a) :
    ∑ m ∈ range M, ∑ t ∈ range (m+1), ((lev V (-((m+1:ℕ):ℤ)) t).card : ℝ) / (t + a) ≤
      (V.filter (fun v => v.2 ≤ -1)).card * ∑ t ∈ range M, 1 / ((t:ℝ) + a) := by
  have h1 : ∀ m ∈ range M, ∑ t ∈ range (m+1), ((lev V (-((m+1:ℕ):ℤ)) t).card : ℝ) / (t + a) ≤
      ∑ t ∈ range M, ∑ v ∈ V.filter (fun v => v.2 ≤ -1),
        if v.2 = -((m+1:ℕ):ℤ) + t then 1 / ((t:ℝ)+a) else 0 := by
    intro m hm
    have hsub : range (m+1) ⊆ range M := by
      intro x hx; rw [mem_range] at *; omega
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ =>
      sum_nonneg fun v _ => by split_ifs <;> positivity))
    apply sum_le_sum
    intro t ht
    have ht' := mem_range.mp ht
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : lev V (-((m+1:ℕ):ℤ)) t ⊆ (V.filter (fun v => v.2 ≤ -1)).filter
        (fun v => v.2 = -((m+1:ℕ):ℤ) + t) := by
      intro v hv
      obtain ⟨h2, h3⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h2, ?_⟩, h3⟩
      push_cast at h3 ⊢; omega
    exact_mod_cast card_le_card this
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro t _
  rw [sum_comm, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro v _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h2 : ((range M).filter (fun m => v.2 = -((m+1:ℕ):ℤ) + t)).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm m' hm'
    have h3 := (mem_filter.mp hm).2
    have h4 := (mem_filter.mp hm').2
    push_cast at h3 h4; omega
  have h3 : (((range M).filter (fun m => v.2 = -((m+1:ℕ):ℤ) + t)).card : ℝ) ≤ 1 := by
    exact_mod_cast h2
  exact mul_le_of_le_one_left (by positivity) h3

lemma row_count (X : Finset ℤ) (V : Finset (ℤ × ℤ)) (y : ℤ) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (m : ℕ)
    (hc : ∑ t ∈ range m, ((inc X (seen V y (t+1+1))).card : ℝ) ≤ c) :
    b * X.card * (Real.log X.card + 1 + Real.log (((m:ℝ)+1+a)/b)) ≤
      2 * c + m * X.card + (X.card:ℝ)^2 + a * (X.card:ℝ)^2 + b^2 * (Real.log 2)^2 / 2 *
          ∑ t ∈ range (m+1), ((lev V y t).card : ℝ) / (t + a) := by
  have h1 := row_total X V y ha hb (m+1)
  rw [Nat.cast_add, Nat.cast_one] at h1
  have h5 : ∑ t ∈ range (m+1), tot sq1 X (seen V y (t+1)) ≤
      (m * X.card + 2 * ∑ t ∈ range m, ((inc X (seen V y (t+1+1))).card : ℝ)) +
        (X.card:ℝ)^2 := by
    rw [sum_range_succ']
    apply add_le_add
    · rw [sum_congr rfl fun t _ => inc_card X _, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, ← mul_sum]
    · have : tot sq1 X (seen V y (0+1)) ≤ ∑ _x ∈ X, (X.card:ℝ) := by
        apply sum_le_sum
        intro x _
        unfold sq1
        exact_mod_cast card_le_card (filter_subset _ _)
      rw [sum_const, nsmul_eq_mul] at this
      rw [sq]; exact this
  linarith

lemma slice_rows (S : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (M : ℕ) :
    (∑ m ∈ range M, ((S.filter (fun z => z.1.2 = -((m+1:ℕ):ℤ))).card : ℝ)) ≤ S.card := by
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  apply slices S (range M) (fun m z => z.1.2 = -((m+1:ℕ):ℤ))
  intro z s s' h h'
  simp only [Nat.cast_add, Nat.cast_one] at h h'
  omega

lemma slice_pairs (V : Finset (ℤ × ℤ)) {M m : ℕ} (hm' : m + 1 ≤ M) :
    ∑ t ∈ range m, ((inc (rowX V M (m+1)) (seen V (-((m+1:ℕ):ℤ)) (t+1+1))).card : ℝ) ≤
        (((low V M).filter (fun z => z.1.2 = -((m+1:ℕ):ℤ))).card : ℝ) := by
  generalize hS : (low V M).filter (fun z => z.1.2 = -((m+1:ℕ):ℤ)) = S
  have h3 : ∀ t ∈ range m, (inc (rowX V M (m+1)) (seen V (-((m+1:ℕ):ℤ)) (t+1+1))).card ≤
      (S.filter (fun z => z.2.2 - z.1.2 = ((t+1:ℕ):ℤ))).card := by
    intro t ht
    rw [← hS]
    exact row_pairs V hm' (by omega) (by have := mem_range.mp ht; omega)
  have h4 : ∑ t ∈ range m, (S.filter (fun z => z.2.2 - z.1.2 = ((t+1:ℕ):ℤ))).card ≤ S.card := by
    apply slices S (range m) (fun t z => z.2.2 - z.1.2 = ((t+1:ℕ):ℤ))
    intro z s s' h h'
    simp only [Nat.cast_add, Nat.cast_one] at h h'
    omega
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((sum_le_sum h3).trans h4)

/-- One half of the hexagon, before the elementary estimates. -/
lemma low_bound (V : Finset (ℤ × ℤ)) (M : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∑ m ∈ range M, (b * (rowX V M (m+1)).card * (Real.log (rowX V M (m+1)).card + 1 +
        Real.log (((m:ℝ)+1+a)/b)) - a * (2*M-m)^2 - 2 * (2*M+1)^2) ≤
      2 * ((low V M).card : ℝ) + b^2 * (Real.log 2)^2 / 2 *
        ((V.filter (fun v => v.2 ≤ -1)).card * ∑ t ∈ range M, 1 / ((t:ℝ) + a)) := by
  have hrow : ∀ m ∈ range M, b * (rowX V M (m+1)).card * (Real.log (rowX V M (m+1)).card + 1 +
        Real.log (((m:ℝ)+1+a)/b)) - a * (2*M-m)^2 - 2 * (2*M+1)^2 ≤
      2 * (((low V M).filter (fun z => z.1.2 = -((m+1:ℕ):ℤ))).card : ℝ) +
        b^2 * (Real.log 2)^2 / 2 *
          ∑ t ∈ range (m+1), ((lev V (-((m+1:ℕ):ℤ)) t).card : ℝ) / (t + a) := by
    intro m hm
    have hm' : m + 1 ≤ M := mem_range.mp hm
    have hmr : (m:ℝ) + 1 ≤ M := by exact_mod_cast hm'
    have hX1 := rowX_card_le V hm'
    rw [Nat.cast_add, Nat.cast_one] at hX1
    have h2 := slice_pairs V hm'
    have h1 := row_count (rowX V M (m+1)) V (-((m+1:ℕ):ℤ)) ha hb m h2
    have hx0 : (0:ℝ) ≤ (rowX V M (m+1)).card := Nat.cast_nonneg _
    generalize ((rowX V M (m+1)).card : ℝ) = x at *
    have h6 : x^2 ≤ (2*M-m)^2 := by
      apply pow_le_pow_left₀ hx0; linarith
    have h7 := mul_le_mul_of_nonneg_left h6 ha.le
    have hM0 : (0:ℝ) ≤ m := by positivity
    have h8 : x^2 ≤ (2*M+1)^2 := by
      apply pow_le_pow_left₀ hx0; linarith
    have h9 : (m:ℝ) * x ≤ (2*M+1)^2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hx0 (by linarith)
    linarith
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply add_le_add
  · have h5 := slice_rows (low V M) M
    linarith
  · exact mul_le_mul_of_nonneg_left (charge V M ha) (by positivity)


lemma limit_le {P Q : ℝ → ℝ} (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0)
    (h : ∀ n : ℕ, P (1/((n:ℝ)+1)) ≤ Q (1/((n:ℝ)+1))) : P 0 ≤ Q 0 := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact le_of_tendsto_of_tendsto' (hP.tendsto.comp ht) (hQ.tendsto.comp ht) h

lemma log_step {x : ℝ} (hx : 0 < x) : Real.log ((x+1)/x) ≤ 1/x := by
  have := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h : (x+1)/x - 1 = 1/x := by field_simp; ring
  linarith

lemma harm_ge {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Real.log ((n+c)/c) ≤ ∑ t ∈ range n, 1/((t:ℝ)+c) := by
  induction n with
  | zero => simp [div_self hc.ne']
  | succ n ih =>
    have hp : 0 < (n:ℝ)+c := by positivity
    have h := log_step hp
    rw [sum_range_succ]
    have e : ((n+1:ℕ):ℝ)+c = ((n:ℝ)+c)+1 := by push_cast; ring
    have e2 : (((n:ℝ)+c)+1)/c = ((n+c)/c) * (((n+c)+1)/(n+c)) := by field_simp
    rw [e, e2, Real.log_mul (by positivity) (by positivity)]
    linarith

def gU (k δ : ℝ) : ℝ := 3 + 3*δ + δ^2 + (2+δ)*(δ + (2+δ)/k)

def PU (k δ : ℝ) : ℝ := 1/(2*k) * ((gU k δ)^2 *
    Real.log ((1 + 2*δ + (2+δ)/k)/(2*δ + (2+δ)/k)) - 2 * gU k δ * (2+δ) + (2+δ)^2*(1-δ)/2)
    - 2*δ*(3+3*δ+δ^2)

lemma union_closed {V : Finset (ℤ × ℤ)} {k : ℕ} (hk : 1 ≤ k) (hV : V.card ≤ k) {M : ℕ}
    (hM : 1 ≤ M) : PU k (1/(M:ℝ)) * (M:ℝ)^4 ≤ (pairs V M).card := by
  refine le_trans ?_ (pairs_union hV M)
  rw [hexa_card]
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  generalize (k:ℝ) = κ at *
  set g : ℝ := 3 * (M:ℝ)^2 + 3 * M + 1 with hg
  set c0 : ℝ := 2 * M + 1 with hc0
  have hc00 : 0 < c0 := by positivity
  set η := c0 / κ with hη
  have hη0 : 0 < η := by positivity
  set G' := g + c0 * (1 + η) with hG'
  have hterm : ∀ t ∈ range M, 1/(2*κ) * (G'^2 * (1/((t:ℝ) + (2+η))) - 2*G'*c0 + c0^2 * t) - 2*g ≤
      (g - c0*((t:ℝ)+1))^2 / (2 * (κ * ((t:ℝ)+2) + c0)) - 2 * (g - c0*((t:ℝ)+1)) := by
    intro t _
    have hz : 0 < (t:ℝ) + (2+η) := by positivity
    have e1 : κ * ((t:ℝ)+2) + c0 = κ * ((t:ℝ) + (2+η)) := by rw [hη]; field_simp; ring
    have e2 : g - c0*((t:ℝ)+1) = G' - c0 * ((t:ℝ) + (2+η)) := by rw [hG']; ring
    have e3 : (G' - c0 * ((t:ℝ) + (2+η)))^2 / (2 * (κ * ((t:ℝ) + (2+η)))) =
        1/(2*κ) * (G'^2 * (1/((t:ℝ) + (2+η))) - 2*G'*c0 + c0^2 * ((t:ℝ) + (2+η))) := by
      field_simp; ring
    have h4 : 1/(2*κ) * (G'^2 * (1/((t:ℝ) + (2+η))) - 2*G'*c0 + c0^2 * t) ≤
        1/(2*κ) * (G'^2 * (1/((t:ℝ) + (2+η))) - 2*G'*c0 + c0^2 * ((t:ℝ) + (2+η))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : c0^2 * (t:ℝ) ≤ c0^2 * ((t:ℝ) + (2+η)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h5 : 0 ≤ c0*((t:ℝ)+1) := by positivity
    rw [e1]
    conv_rhs => rw [e2, e3]
    rw [← e2]
    linarith
  refine le_trans ?_ (sum_le_sum hterm)
  have hid : ∑ t ∈ range M, (t:ℝ) = M*(M-1)/2 := by
    have (n : ℕ) : ∑ t ∈ range n, (t:ℝ) = n*(n-1)/2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    exact this M
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum _ _ (c0^2),
    hid, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
  have hh := harm_ge (show 0 < 2 + η by positivity) M
  have h6 : 1/(2*κ) * (G'^2 * Real.log ((M+(2+η))/(2+η))) ≤
      1/(2*κ) * (G'^2 * ∑ t ∈ range M, 1/((t:ℝ)+(2+η))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
  have e5 : (1 + 2*(1/(M:ℝ)) + (2+1/(M:ℝ))/κ)/(2*(1/(M:ℝ)) + (2+1/(M:ℝ))/κ) =
      (M+(2+η))/(2+η) := by
    rw [div_eq_div_iff (by positivity) (by positivity), hη, hc0]
    field_simp
    ring
  have e6 : gU κ (1/(M:ℝ)) * (M:ℝ)^2 = G' := by
    unfold gU; rw [hG', hg, hη, hc0]; field_simp
  have e7 : (2 + 1/(M:ℝ)) * M = c0 := by rw [hc0]; field_simp
  have e8 : (1/(M:ℝ)) * M = 1 := by field_simp
  have e9 : (3 + 3*(1/(M:ℝ)) + (1/(M:ℝ))^2) * (M:ℝ)^2 = g := by rw [hg]; field_simp
  have key : PU κ (1/(M:ℝ)) * (M:ℝ)^4 = 1/(2*κ) * (G'^2 * Real.log ((M+(2+η))/(2+η)) -
      2*G'*c0*M + c0^2 * (M*(M-1)/2)) - 2*g*M := by
    unfold PU
    rw [e5, ← e6, ← e7, ← e9]
    field_simp
  rw [key]
  linarith

lemma PU_cont {k : ℝ} (hk : 0 < k) : ContinuousAt (PU k) 0 := by
  unfold PU gU
  have h1 : (2*(0:ℝ) + (2+0)/k) ≠ 0 := by positivity
  have h2 : (1 + 2*(0:ℝ) + (2+0)/k)/(2*(0:ℝ) + (2+0)/k) ≠ 0 := by positivity
  fun_prop (disch := assumption)


lemma harm_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ t ∈ range n, 1/((t:ℝ)+a) ≤ 1/a + Real.log ((n+a)/a) := by
  have h : ∀ n : ℕ, ∑ t ∈ range (n+1), 1/((t:ℝ)+a) ≤ 1/a + Real.log ((n+a)/a) := by
    intro n
    induction n with
    | zero => simp [div_self ha.ne']
    | succ n ih =>
      have hp : 0 < (n:ℝ)+a := by positivity
      have hp1 : 0 < (n:ℝ)+1+a := by positivity
      rw [sum_range_succ]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (n+a)/(n+1+a) by positivity)
      have e2 : (n+a)/a = (((n:ℝ)+1+a)/a) * ((n+a)/(n+1+a)) := by field_simp
      rw [e2, Real.log_mul (by positivity) (by positivity)] at ih
      have e3 : ((n:ℝ)+a)/(n+1+a) - 1 = - (1/(n+1+a)) := by field_simp; ring
      push_cast
      linarith
  refine le_trans ?_ (h n)
  rw [sum_range_succ]
  have : 0 ≤ 1/((n:ℝ)+a) := by positivity
  linarith

lemma log_fact_ge (n : ℕ) : n * Real.log n - n ≤ ∑ t ∈ range n, Real.log ((t:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h := log_step hn'
    rw [Real.log_div (by positivity) hn'.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hn'.le
    have h3 : (n:ℝ) * (1/n) = 1 := by field_simp
    linarith

def BB : ℝ := 1 / (Real.log 2)^2

lemma BB_bounds : 2.0813 < BB ∧ BB < 2.0815 := by
  have h : BB = 4/3 * KK := by unfold BB KK; field_simp
  have := KK_bounds
  rw [h]; constructor <;> linarith

def Lam (k : ℝ) : ℝ := 2 + Real.log (k / (2*BB))

/-- Elementary lower bound for one row term. -/
lemma row_term {x W κ w0 l : ℝ} (hx : 0 ≤ x) (hw0 : 0 < w0) (hxW : W - κ ≤ x)
    (hl : 0 ≤ Real.log w0 + 2 + l) :
    (W - κ) * (Real.log w0 + 2 + l) - w0 ≤ x * (Real.log x + 1 + l) := by
  have h1 := tangent x w0 hx hw0
  have h2 := mul_le_mul_of_nonneg_right hxW hl
  linarith

lemma half_closed {V : Finset (ℤ × ℤ)} {k : ℕ} (hk : 1 ≤ k) (hV : V.card ≤ k) {M : ℕ}
    (hM : 1 ≤ M) :
    (3*BB*M^2/k) * ((3*(M:ℝ)^2+M)/2 * Lam k - 7/2*(M:ℝ)^2 - k*M*(Lam k + 2))
      - (2*M/k) * (M*(2*M+1)*(7*M+1)/6) - 2*(2*M+1)^2*M ≤
    2 * ((low V M).card : ℝ) + (3*BB*M^2/k)^2 * (Real.log 2)^2/2 *
      ((V.filter (fun v => v.2 ≤ -1)).card * (k/(2*M) + Real.log (1 + k/2))) := by
  obtain ⟨hB1, hB2⟩ := BB_bounds
  have hB0 : 0 < BB := by linarith
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0:ℝ) < k := by linarith
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  set a : ℝ := 2*M/k with ha
  set b : ℝ := 3*BB*M^2/k with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hlow := low_bound V M ha0 hb0
  have hharm := harm_le ha0 M
  have e1 : 1/a = k/(2*M) := by rw [ha]; field_simp
  have e2 : (M+a)/a = 1 + k/2 := by rw [ha]; field_simp; ring
  rw [e1, e2] at hharm
  have h1 : b^2 * (Real.log 2)^2/2 * ((V.filter (fun v => v.2 ≤ -1)).card *
      ∑ t ∈ range M, 1/((t:ℝ)+a)) ≤ b^2 * (Real.log 2)^2/2 *
      ((V.filter (fun v => v.2 ≤ -1)).card * (k/(2*M) + Real.log (1 + k/2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm (by positivity)) (by positivity)
  refine le_trans ?_ (hlow.trans (add_le_add le_rfl h1))
  set w0 : ℝ := 3/2*M with hw0
  have hw00 : 0 < w0 := by positivity
  have hLam : Lam k = Real.log w0 + 2 + Real.log (M/b) := by
    unfold Lam
    have : (k:ℝ)/(2*BB) = w0 * (M/b) := by rw [hw0, hb]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity)]; ring
  have hterm : ∀ m ∈ range M, b * ((2*M - m) * Lam k + 2*M*(Real.log ((m:ℝ)+1) - Real.log M)
      - k*(Lam k+2) - w0) ≤ b * (rowX V M (m+1)).card * (Real.log (rowX V M (m+1)).card + 1 +
        Real.log (((m:ℝ)+1+a)/b)) := by
    intro m hm
    have hm' : m + 1 ≤ M := mem_range.mp hm
    have hmr : (m:ℝ) + 1 ≤ M := by exact_mod_cast hm'
    have hge := rowX_card_ge hV hm'
    rw [Nat.cast_add, Nat.cast_one] at hge
    have hx0 : (0:ℝ) ≤ (rowX V M (m+1)).card := Nat.cast_nonneg _
    generalize ((rowX V M (m+1)).card : ℝ) = x at *
    have hma : 0 < (m:ℝ)+1+a := by positivity
    have hm1 : 0 < (m:ℝ)+1 := by positivity
    -- positivity of the coefficient
    have hpos : 0 ≤ Real.log w0 + 2 + Real.log (((m:ℝ)+1+a)/b) := by
      have h2 : Real.log (a/b) ≤ Real.log (((m:ℝ)+1+a)/b) := by
        apply Real.log_le_log (by positivity)
        apply div_le_div_of_nonneg_right (by linarith) hb0.le
      have h3 : w0 * (a/b) = 1/BB := by rw [hw0, ha, hb]; field_simp
      have h4 : Real.log w0 + Real.log (a/b) = - Real.log BB := by
        rw [← Real.log_mul (by positivity) (by positivity), h3, one_div, Real.log_inv]
      have h5 := Real.log_le_sub_one_of_pos hB0
      linarith
    have hrt := row_term (W := 2*M - m) (κ := k) hx0 hw00 (by linarith) hpos
    have hlogs : Real.log (((m:ℝ)+1+a)/b) = Real.log (M/b) + (Real.log ((m:ℝ)+1+a) - Real.log M) := by
      rw [Real.log_div hma.ne' hb0.ne', Real.log_div hM0.ne' hb0.ne']; ring
    have hup : Real.log ((m:ℝ)+1+a) - Real.log M ≤ 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1+a)/M by positivity)
      rw [Real.log_div hma.ne' hM0.ne'] at h2
      have h3 : a/M ≤ 2 := by
        have : a/M = 2/k := by rw [ha]; field_simp
        rw [this, div_le_iff₀ hk1]; linarith
      have h4 : ((m:ℝ)+1+a)/M = ((m:ℝ)+1)/M + a/M := by ring
      have h5 : ((m:ℝ)+1)/M ≤ 1 := by rw [div_le_one hM0]; exact hmr
      linarith
    have hdn : Real.log ((m:ℝ)+1) - Real.log M ≤ Real.log ((m:ℝ)+1+a) - Real.log M := by
      have := Real.log_le_log hm1 (by linarith : (m:ℝ)+1 ≤ m+1+a)
      linarith
    have hneg : Real.log ((m:ℝ)+1) - Real.log M ≤ 0 := by
      have := Real.log_le_log hm1 hmr
      linarith
    have hm0 : (0:ℝ) ≤ m := by positivity
    have h6 : (2*M - m) * (Real.log ((m:ℝ)+1) - Real.log M) ≤
        (2*M - m) * (Real.log ((m:ℝ)+1+a) - Real.log M) :=
      mul_le_mul_of_nonneg_left hdn (by linarith)
    have h7 : 2*M*(Real.log ((m:ℝ)+1) - Real.log M) ≤
        (2*M - m) * (Real.log ((m:ℝ)+1) - Real.log M) :=
      mul_le_mul_of_nonpos_right (by linarith) hneg
    have h8 : (k:ℝ) * (Lam k + (Real.log ((m:ℝ)+1+a) - Real.log M)) ≤ k * (Lam k + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk1.le
    have h9 : Real.log w0 + 2 + Real.log (((m:ℝ)+1+a)/b) =
        Lam k + (Real.log ((m:ℝ)+1+a) - Real.log M) := by rw [hlogs, hLam]; ring
    rw [h9] at hrt
    rw [mul_assoc b x]
    apply mul_le_mul_of_nonneg_left _ hb0.le
    linarith
  have hs := sum_le_sum hterm
  have s1 (n : ℕ) (c : ℝ) : ∑ m ∈ range n, (c - (m:ℝ)) = n*c - n*(n-1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have s2 (n : ℕ) (c : ℝ) : ∑ m ∈ range n, (c - (m:ℝ))^2 =
      n*c^2 - c*n*(n-1) + n*(n-1)*(2*n-1)/6 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hlf := log_fact_ge M
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul, s1, ← mul_sum,
    sum_sub_distrib, sum_const, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, s2, sum_const, card_range, nsmul_eq_mul]
  have h10 : 2*(M:ℝ)*(-M) ≤ 2*M*(∑ t ∈ range M, Real.log ((t:ℝ)+1) - M * Real.log M) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h11 : b * ((3*(M:ℝ)^2+M)/2 * Lam k - 7/2*(M:ℝ)^2 - k*M*(Lam k + 2)) ≤
      b * ((M*(2*M) - M*(M-1)/2) * Lam k + 2*M*(∑ t ∈ range M, Real.log ((t:ℝ)+1) - M * Real.log M)
        - M*(k*(Lam k+2)) - M*w0) := by
    apply mul_le_mul_of_nonneg_left _ hb0.le
    rw [hw0]
    linarith
  have h12 := h11.trans hs
  linarith

def PF (k δ : ℝ) : ℝ := (3*BB/k) * ((3+δ)/2 * Lam k - 7/2 - k*δ*(Lam k + 2))
    - (2/k) * ((2+δ)*(7+δ)/6) - 2*(2+δ)^2*δ
    - 9*BB/(4*k) * (k*δ/2 + Real.log (1 + k/2))

lemma gap_closed {V : Finset (ℤ × ℤ)} {k : ℕ} (hk : 1 ≤ k) (hV : V.card ≤ k) {M : ℕ}
    (hM : 1 ≤ M) : PF k (1/(M:ℝ)) * (M:ℝ)^4 ≤ (pairs V M).card := by
  have hk1 : (0:ℝ) < k := by exact_mod_cast hk
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hV' : (V.image neg2).card ≤ k := card_image_le.trans hV
  have h1 := half_closed hk hV hM
  have h2 := half_closed hk hV' hM
  rw [← high_eq] at h2
  have hdis : ((low V M).card : ℝ) + (high V M).card ≤ (pairs V M).card := by
    have : Disjoint (low V M) (high V M) := by
      apply disjoint_left.mpr
      intro z hz hz'
      have g1 := (mem_filter.mp hz).2
      have g2 := (mem_filter.mp hz').2
      have g3 := (mem_pairs.mp (mem_filter.mp hz).1).2.2.1
      omega
    rw [← Nat.cast_add, ← card_union_of_disjoint this]
    exact Nat.cast_le.mpr (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
  have hcnt : ((V.filter (fun v => v.2 ≤ -1)).card : ℝ) +
      ((V.image neg2).filter (fun v => v.2 ≤ -1)).card ≤ k := by
    have g1 : ((V.image neg2).filter (fun v => v.2 ≤ -1)).card ≤
        (V.filter (fun v => ¬ v.2 ≤ -1)).card := by
      rw [filter_image]
      refine card_image_le.trans (card_le_card ?_)
      intro v hv
      obtain ⟨g2, g3⟩ := mem_filter.mp hv
      simp only [neg2] at g3
      exact mem_filter.mpr ⟨g2, by omega⟩
    have g4 := card_filter_add_card_filter_not (s := V) (fun v => v.2 ≤ -1)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBL : BB * (Real.log 2)^2 = 1 := by unfold BB; field_simp
  have hB0 : 0 < BB := by linarith [BB_bounds.1]
  have hH : 0 ≤ (k:ℝ)/(2*M) + Real.log (1 + k/2) :=
    add_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have h3 := mul_le_mul_of_nonneg_right hcnt hH
  have h4 := mul_le_mul_of_nonneg_left h3
    (by positivity : 0 ≤ (3*BB*(M:ℝ)^2/k)^2 * (Real.log 2)^2/2)
  have e1 : (3*BB*(M:ℝ)^2/k)^2 * (Real.log 2)^2/2 * (k * (k/(2*M) + Real.log (1 + k/2))) =
      2 * (9*BB/(4*k) * (k*(1/(M:ℝ))/2 + Real.log (1 + k/2)) * (M:ℝ)^4) := by
    have : (3*BB*(M:ℝ)^2/k)^2 * (Real.log 2)^2/2 = 9*BB*(M:ℝ)^4/(2*k^2) := by
      calc _ = 9*BB*(BB * (Real.log 2)^2)*(M:ℝ)^4/(2*k^2) := by ring
        _ = _ := by rw [hBL]; ring
    rw [this]
    field_simp
    ring
  rw [e1] at h4
  have e2 : PF k (1/(M:ℝ)) * (M:ℝ)^4 =
      ((3*BB*M^2/k) * ((3*(M:ℝ)^2+M)/2 * Lam k - 7/2*(M:ℝ)^2 - k*M*(Lam k + 2))
      - (2*M/k) * (M*(2*M+1)*(7*M+1)/6) - 2*(2*M+1)^2*M) -
      9*BB/(4*k) * (k*(1/(M:ℝ))/2 + Real.log (1 + k/2)) * (M:ℝ)^4 := by
    unfold PF
    rw [sub_mul]
    congr 1
    field_simp
  rw [e2]
  linarith

lemma PF_cont (k : ℝ) : ContinuousAt (PF k) 0 := by
  unfold PF
  fun_prop


lemma grid_step {k n : ℕ} {ε : ℝ} (he : 0 < ε) (hk : k ≤ 10000) (hn : 0 < (n:ℝ))
    (hw : Works k ε) :
    KK * ((n:ℝ)^2/(ε * ((n:ℝ)+k)^2) * Real.log ((n:ℝ)^2/(ε * ((n:ℝ)+k)^2))) ≤ k := by
  obtain ⟨Q,hQ,hnet⟩ := hw (cells (rows (n+k)) (fun _ => cols (n+k)))
  obtain ⟨X,hX,hc,hx⟩ := retain (card_cols (n+k)) hQ
    (fun p x => x + 1/4 ≤ p 0 ∨ p 0 + 1/4 ≤ x) (col_unique (n+k))
  obtain ⟨Y,hY,hd,hy⟩ := retain (card_rows (n+k)) hQ
    (fun p y => y < p 1 ∨ base (n+k) * p 1 ≤ y) (row_unique (n+k))
  have hb := net_budget hX hY (fun x h => col_bounds (n+k) x (hX h))
    (fun y h => row_pos (n+k) y (hY h)) hx hy hnet
  have hcard : ((cells (rows (n+k)) (fun _ => cols (n+k))).card : ℝ) =
      ((n:ℝ)+k)^2 := by
    simp [card_cells, card_cols, card_rows, pow_two]
  rw [hcard] at hb
  set A := ε * ((n:ℝ)+k)^2 with hA
  have hA0 : 0 < A := by positivity
  let N : ℕ → ℝ := fun i => n / A * (below Y (level Q) i).card
  have hm : Monotone N := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h1, h2.trans hij⟩
  have hrec : ∀ r : ℝ, 1 < r → ∀ i : ℕ, r * N i ≤ r + i * Real.log 2 +
      ∑ j ∈ range i, (G r j - G r (j+1)) * N (i-(j+1)) := by
    intro r hr i
    have h1 := prefix_bound hb hr (by rwa [hc]) hA0.le i
    rw [hc] at h1
    have h2 := sum_levels Y (level Q) (G r) i
    rw [G_zero hr] at h2
    have h3 : (n:ℝ)/A * ∑ y ∈ below Y (level Q) i, G r (i - level Q y) ≤ r + i * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA0]; linarith
    have h4 := congrArg (fun v => (n:ℝ)/A * v) h2
    simp only [mul_add, mul_sum (s := range i)] at h4
    have h5 : ∑ j ∈ range i, (G r j - G r (j+1)) * N (i-(j+1)) =
        ∑ j ∈ range i, (n:ℝ)/A * ((G r j - G r (j+1)) * (below Y (level Q) (i-(j+1))).card) :=
      sum_congr rfl fun j _ => by simp only [N]; ring
    rw [h5]
    simp only [N]
    linarith
  have hmain := renewal (N := N) (fun i => by positivity) hm hrec k hk
  have htop : below Y (level Q) k = Y :=
    filter_true_of_mem (fun _ _ => (card_filter_le Q _).trans hQ)
  have hN : N k = (n:ℝ)^2/A := by simp only [N]; rw [htop, hd]; ring
  rwa [hN] at hmain

lemma small_case {k : ℕ} {ε : ℝ} (he : 0 < ε) (hk : k ≤ 10000) (hw : Works k ε) :
    KK * Real.log (1/ε) ≤ k * ε := by
  let P : ℝ → ℝ := fun δ => KK * (1/(ε * (1 + k*δ)^2) * Real.log (1/(ε * (1 + k*δ)^2)))
  have hP : ContinuousAt P 0 := by
    have h1 : ε * (1 + k*(0:ℝ))^2 ≠ 0 := by simp [he.ne']
    have h2 : 1/(ε * (1 + k*(0:ℝ))^2) ≠ 0 := one_div_ne_zero h1
    simp only [P]
    fun_prop (disch := assumption)
  have h := limit_le (P := P) (Q := fun _ => (k:ℝ)) hP continuousAt_const (by
    intro n
    have h1 := grid_step (n := n+1) he hk (by positivity) hw
    have e : (((n+1:ℕ):ℝ))^2/(ε * (((n+1:ℕ):ℝ)+k)^2) = 1/(ε * (1 + k*(1/((n:ℝ)+1)))^2) := by
      push_cast
      field_simp
    rw [e] at h1
    exact h1)
  simp only [P, mul_zero, add_zero, one_pow, mul_one] at h
  have h2 := mul_le_mul_of_nonneg_right h he.le
  calc _ = KK * (1/ε * Real.log (1/ε)) * ε := by field_simp
    _ ≤ _ := h2


lemma big_union {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hw : Works k ε) : 3 * PU k 0 ≤ ε * 9 := by
  have hk1 : (0:ℝ) < k := by exact_mod_cast hk
  have h := limit_le (P := fun δ => 3 * PU k δ) (Q := fun δ => ε * (3 + 3*δ + δ^2)^2)
    (continuousAt_const.mul (PU_cont hk1)) (by fun_prop) (by
      intro n
      obtain ⟨V1, V2, V3, h1, h2, h3, h4⟩ := transfer hw ((n+1 : ℕ) : ℤ)
      have g1 := union_closed hk h1 (Nat.le_add_left 1 n)
      have g2 := union_closed hk h2 (Nat.le_add_left 1 n)
      have g3 := union_closed hk h3 (Nat.le_add_left 1 n)
      rw [hexa_card] at h4
      push_cast at h4 g1 g2 g3
      have hn : 0 < (n:ℝ) + 1 := by positivity
      have e : ε * (3*((n:ℝ)+1)^2 + 3*((n:ℝ)+1) + 1)^2 =
          (ε * (3 + 3*(1/((n:ℝ)+1)) + (1/((n:ℝ)+1))^2)^2) * ((n:ℝ)+1)^4 := by field_simp
      rw [e] at h4
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n:ℝ)+1)^4)
      linarith)
  norm_num at h
  linarith

lemma big_gap {k : ℕ} {ε : ℝ} (hk : 1 ≤ k) (hw : Works k ε) : 3 * PF k 0 ≤ ε * 9 := by
  have h := limit_le (P := fun δ => 3 * PF k δ) (Q := fun δ => ε * (3 + 3*δ + δ^2)^2)
    (continuousAt_const.mul (PF_cont k)) (by fun_prop) (by
      intro n
      obtain ⟨V1, V2, V3, h1, h2, h3, h4⟩ := transfer hw ((n+1 : ℕ) : ℤ)
      have g1 := gap_closed hk h1 (Nat.le_add_left 1 n)
      have g2 := gap_closed hk h2 (Nat.le_add_left 1 n)
      have g3 := gap_closed hk h3 (Nat.le_add_left 1 n)
      rw [hexa_card] at h4
      push_cast at h4 g1 g2 g3
      have hn : 0 < (n:ℝ) + 1 := by positivity
      have e : ε * (3*((n:ℝ)+1)^2 + 3*((n:ℝ)+1) + 1)^2 =
          (ε * (3 + 3*(1/((n:ℝ)+1)) + (1/((n:ℝ)+1))^2)^2) * ((n:ℝ)+1)^4 := by field_simp
      rw [e] at h4
      apply le_of_mul_le_mul_right _ (by positivity : 0 < ((n:ℝ)+1)^4)
      linarith)
  norm_num at h
  linarith

lemma finish {κ ε Y : ℝ} (hκ : 0 < κ) (he : 0 < ε) (hY : 0 < Y) (h : Y ≤ κ * ε)
    (hK : KK * (Real.log κ - Real.log Y) ≤ Y) : KK * Real.log (1/ε) ≤ κ * ε := by
  have h1 := Real.log_le_log hY h
  rw [Real.log_mul hκ.ne' he.ne'] at h1
  rw [one_div, Real.log_inv]
  have h2 := mul_le_mul_of_nonneg_left (by linarith : -Real.log ε ≤ Real.log κ - Real.log Y)
    (by linarith [KK_bounds.1] : 0 ≤ KK)
  linarith

lemma union_value {κ ε : ℝ} (hκ : 10000 ≤ κ) (h : 3 * PU κ 0 ≤ ε * 9) :
    3/2 * Real.log κ - 2.707 ≤ κ * ε := by
  have hκ0 : 0 < κ := by linarith
  have hl2 := Real.log_two_lt_d9
  unfold PU gU at h
  have e1 : (1 + 2*(0:ℝ) + (2+0)/κ)/(2*0 + (2+0)/κ) = (κ+2)/2 := by field_simp; ring
  rw [e1] at h
  have h1 : Real.log κ - Real.log 2 ≤ Real.log ((κ+2)/2) := by
    rw [← Real.log_div hκ0.ne' (by norm_num)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h0 : 0 ≤ Real.log ((κ+2)/2) := Real.log_nonneg (by linarith)
  set l := Real.log ((κ+2)/2)
  have hu : 0 < 1/κ := by positivity
  have hu2 : 1/κ ≤ 0.0001 := by rw [div_le_iff₀ hκ0]; linarith
  have h2 : 9 * l ≤ (3 + 4*(1/κ))^2 * l := mul_le_mul_of_nonneg_right (by nlinarith) h0
  have h3 := mul_le_mul_of_nonneg_left h hκ0.le
  have e2 : κ * (3 * (1/(2*κ) * ((3 + 3*0 + 0^2 + (2+0)*(0 + (2+0)/κ))^2 * l -
      2 * (3 + 3*0 + 0^2 + (2+0)*(0 + (2+0)/κ)) * (2+0) + (2+0)^2*(1-0)/2) -
      2*0*(3+3*0+0^2))) = 3/2 * ((3 + 4*(1/κ))^2 * l - 4*(3 + 4*(1/κ)) + 2) := by
    field_simp; ring
  rw [e2] at h3
  linarith

lemma gap_value {κ ε : ℝ} (hκ : 10000 ≤ κ) (h : 3 * PF κ 0 ≤ ε * 9) :
    KK * Real.log κ - 6 ≤ κ * ε := by
  have hκ0 : 0 < κ := by linarith
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  obtain ⟨hB1, hB2⟩ := BB_bounds
  have hB0 : 0 < BB := by linarith
  have hKB : KK = 3/4 * BB := by unfold BB KK; field_simp
  unfold PF Lam at h
  rw [Real.log_div hκ0.ne' (by positivity)] at h
  have h1 : Real.log (1 + κ/2) ≤ Real.log κ - Real.log 2 + 0.0002 := by
    have e : 1 + κ/2 = κ/2 * (1 + 2/κ) := by field_simp; ring
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_div hκ0.ne' (by norm_num)]
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 2/κ by positivity)
    have h3 : 2/κ ≤ 0.0002 := by rw [div_le_iff₀ hκ0]; linarith
    linarith
  have h2 : Real.log (2*BB) ≤ 1.4271 := by
    have h3 := Real.log_le_sub_one_of_pos (show 0 < BB/2 by positivity)
    rw [Real.log_div hB0.ne' (by norm_num)] at h3
    rw [Real.log_mul (by norm_num) hB0.ne']
    linarith
  set J := Real.log κ
  set q := Real.log (2*BB)
  set l := Real.log (1 + κ/2)
  have h3 := mul_le_mul_of_nonneg_left h hκ0.le
  have e2 : κ * (3 * ((3*BB/κ) * ((3+0)/2 * (2 + (J - q)) - 7/2 - κ*0*((2 + (J - q)) + 2))
    - (2/κ) * ((2+0)*(7+0)/6) - 2*(2+0)^2*0 - 9*BB/(4*κ) * (κ*0/2 + l))) =
      9 * (BB * (3/2*(J - q) - 1/2)) - 14 - 27/4*(BB*l) := by
    field_simp; ring
  rw [e2] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 hB0.le
  have h5 := mul_le_mul_of_nonneg_left h2 hB0.le
  have h6 : 2.0813 * 0.6931471803 ≤ BB * Real.log 2 :=
    mul_le_mul hB1.le hl1.le (by norm_num) hB0.le
  rw [hKB]
  linarith

lemma large_case {k : ℕ} {ε : ℝ} (he : 0 < ε) (hk : 10000 ≤ k) (hw : Works k ε) :
    KK * Real.log (1/ε) ≤ k * ε := by
  have hk1 : 1 ≤ k := by omega
  have hκ : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hκ0 : (0:ℝ) < k := by linarith
  have hl1 := Real.log_two_gt_d9
  obtain ⟨hK1, hK2⟩ := KK_bounds
  have hJ : 9.2 ≤ Real.log k := by
    have h1 := le_log_pow (x := 10000) (by norm_num) 93 7 (by norm_num) (by norm_num)
    have h2 := Real.log_le_log (by norm_num) hκ
    norm_num at h1
    linarith
  have piece {Y J y : ℝ} (m n : ℕ) (hn : 0 < n) (hy : 0 < y) (hyY : y ≤ Y) (hp : 2^m ≤ y^n)
      (hv : KK * (J - m / n * Real.log 2) ≤ Y) : KK * (J - Real.log Y) ≤ Y := by
    have h1 := (le_log_pow hy m n hn hp).trans (Real.log_le_log hy hyY)
    have h2 := mul_le_mul_of_nonneg_left (by linarith : J - Real.log Y ≤ J - m / n * Real.log 2)
      (by linarith : 0 ≤ KK)
    linarith
  rcases le_total (Real.log k) 50 with h50 | h50
  · have hv := union_value hκ (big_union hk1 hw)
    refine finish hκ0 he (by linarith) hv ?_
    set J := Real.log (k:ℝ)
    rcases le_total J 14 with h14 | h14
    · apply piece (y := 11.09) 33 10 (by norm_num) (by norm_num) (by linarith) (by norm_num)
      push_cast; nlinarith
    rcases le_total J 28 with h28 | h28
    · apply piece (y := 18.29) 41 10 (by norm_num) (by norm_num) (by linarith) (by norm_num)
      push_cast; nlinarith
    rcases le_total J 40 with h40 | h40
    · apply piece (y := 39.29) 49 10 (by norm_num) (by norm_num) (by linarith) (by norm_num)
      push_cast; nlinarith
    · apply piece (y := 57.29) 54 10 (by norm_num) (by norm_num) (by linarith) (by norm_num)
      push_cast; nlinarith
  · have hv := gap_value hκ (big_gap hk1 hw)
    have h72 : 72.05 ≤ KK * Real.log k - 6 := by nlinarith
    refine finish hκ0 he (by linarith) hv ?_
    apply piece (y := 72.05) 56 10 (by norm_num) (by norm_num) h72 (by norm_num)
    push_cast; nlinarith

end P.GridBound
end

/-! ## The small case and the size of the construction -/

noncomputable section
open Finset Real
open scoped Classical
namespace P.Speeds
open P.GridBound

lemma logs : 1.095 ≤ log 3 ∧ log 3 ≤ 1.1 ∧ 5 ≤ log 160 ∧ log 240 ≤ 6 ∧
    6.3 ≤ log 560 ∧ log 560 ≤ 6.35 ∧ log 740 ≤ 20/3 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have h := le_log_pow (x:=3) (by norm_num) 19 12 (by norm_num) (by norm_num)
    norm_num at h; linarith
  · have h := log_pow_le (x:=3) (by norm_num) 46 29 (by norm_num) (by norm_num)
    norm_num at h; linarith
  · have h := le_log_pow (x:=160) (by norm_num) 29 4 (by norm_num) (by norm_num)
    norm_num at h; linarith
  · have h := log_pow_le (x:=240) (by norm_num) 8 1 (by norm_num) (by norm_num)
    norm_num at h; linarith
  · have h := le_log_pow (x:=560) (by norm_num) 73 8 (by norm_num) (by norm_num)
    norm_num at h; linarith
  · have h := log_pow_le (x:=560) (by norm_num) 64 7 (by norm_num) (by norm_num)
    norm_num at h; linarith
  · have h := log_pow_le (x:=740) (by norm_num) 48 5 (by norm_num) (by norm_num)
    norm_num at h; linarith

lemma log_rel {s t u : ℝ} (hu : 0 < u) (hus : u ≤ s) (hst : s ≤ t) :
    log t - log s ≤ (t-s)/u := by
  have hs := hu.trans_le hus
  have h := hs.trans_le hst
  rw [← log_div h.ne' hs.ne']
  refine (log_le_sub_one_of_pos (div_pos h hs)).trans ?_
  rw [div_sub_one hs.ne']
  exact div_le_div_of_nonneg_left (by linarith) hu hus

lemma small_log {J t : ℝ} (h0 : 1.095 ≤ J) (h1 : J ≤ 560)
    (ht : 0 < t) (ht' : t < J^2/(60*log J)) : t < KK*(J-log t) := by
  obtain ⟨ha,_,hb,hc,hd,_⟩ := logs
  have hJ : 0 < J := by linarith
  have hl := log_pos (show 1 < J by linarith)
  have H := (lt_div_iff₀ (by positivity : 0 < 60*log J)).mp ht'
  have K := KK_bounds.1
  rcases le_total J 160 with h | h
  · have hl' : J/36 ≤ log J := by
      rcases le_total J 3 with h3|h3
      · have hh := log_rel (u:=1) (s:=1) (t:=1) (by norm_num) le_rfl le_rfl
        have e := log_le_sub_one_of_pos (show 0 < 1/J by positivity)
        rw [one_div, log_inv] at e
        have e' : J⁻¹ ≤ (1.095:ℝ)⁻¹ := by gcongr
        linarith
      rcases le_total J 36 with h36|h36
      · linarith [log_le_log (by norm_num) h3]
      · linarith [log_rel (by norm_num : (0:ℝ)<36) h36 h]
    have ht1 : t < 0.6 * J := by
      apply lt_of_mul_lt_mul_right _ hJ.le
      nlinarith [mul_le_mul_of_nonneg_left hl' ht.le]
    have he := log_le_sub_one_of_pos ht
    nlinarith [mul_le_mul_of_nonneg_right K.le (show 0 ≤ J-log t by linarith)]
  · have hl' : J/90 ≤ log J := by
      linarith [log_rel (by norm_num : (0:ℝ)<160) h h1]
    have ht1 : t < 1.5 * J := by
      apply lt_of_mul_lt_mul_right _ hJ.le
      nlinarith [mul_le_mul_of_nonneg_left hl' ht.le]
    have e := log_le_log ht ht1.le
    have e' := log_rel (by norm_num : (0:ℝ)<240) le_rfl (show (240:ℝ) ≤ 1.5*J by linarith)
    have hl2 : log t ≤ 0.0375*J := by linarith
    nlinarith [mul_le_mul_of_nonneg_right K.le (show 0 ≤ J-log t by linarith)]

lemma small_finish {k : ℕ} {ε : ℝ} (hk : 3 ≤ k) (he : 0 < ε) (hw : Works k ε)
    (hj : log k ≤ 560) : ¬ (k:ℝ)*ε < log k ^2 / (60*log (log k)) := by
  intro hlt
  have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ)<k := by linarith
  have hj0 := logs.1.trans (log_le_log (by norm_num) hk3)
  have h := small_log hj0 hj (by positivity) hlt
  rw [log_mul hk'.ne' he.ne', sub_add_cancel_left, ← log_inv, ← one_div] at h
  apply not_le.mpr h
  rcases le_total k 10000 with h'|h'
  · exact small_case he h' hw
  · exact large_case he h' hw

lemma grow_basic {J : ℝ} (h : 560 ≤ J) : 6.3 ≤ log J ∧ 88 ≤ J/log J := by
  obtain ⟨h1,h2,_⟩ := logs.2.2.2.2
  have h3 := h1.trans (log_le_log (by norm_num) h)
  have h4 := log_rel (by norm_num : (0:ℝ)<560) le_rfl h
  refine ⟨h3,(le_div_iff₀ (by linarith : 0< log J)).mpr ?_⟩
  linarith

lemma grow_basic' {u J x : ℝ} (h : 20/3 ≤ u) (he : exp u = J) (hx : x*u=J) :
    110 ≤ x ∧ 16*u ≤ x := by
  have h0 : 0 < u := by linarith
  have h1 := logs.2.2.2.2.2.2
  have h2 : 740 ≤ exp (20/3) := (log_le_iff_le_exp (by norm_num)).mp h1
  have h3 := Real.add_one_le_exp ((u-20/3)/2)
  have h4 : (u/(20/3))^2 ≤ exp ((u-20/3)/2)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h5 := mul_le_mul h2 h4 (sq_nonneg _) (exp_pos _).le
  rw [sq (exp _), ←Real.exp_add, ←Real.exp_add, show (20:ℝ)/3+((u-20/3)/2+(u-20/3)/2) = u by ring, he] at h5
  have h6 : 16.65*u ≤ x := by
    apply le_of_mul_le_mul_right _ h0
    linarith
  constructor <;> linarith

lemma size_bound {J u x N m : ℝ} (h : 560 ≤ J) (hu : u = log J) (hx : x = J/u)
    (hN : N < 3*u/2 + 1) (hN' : u ≤ 20/3 → N ≤ 10)
    (hN0 : 10 ≤ N) (hm : m < x/4+1) (hm0 : 22 ≤ m) :
    log 16 + (m+2) * (log (4*(8*N*m*(m-1))) + (N-1)*log 3) ≤ J := by
  have hu0 : 6.3 ≤ u := hu.symm ▸ (grow_basic h).1
  have hx0 : 88 ≤ x := by rw [hx,hu]; exact (grow_basic h).2
  have hp : 0 < u := by linarith
  have hJ : 0 < J := by linarith
  have hxu : x*u=J := by rw [hx,div_mul_cancel₀ _ hp.ne']
  have hm' : m ≤ (23/22)*(x/4) := by linarith
  have hN1 : N ≤ 5*u/3 := by linarith
  have hq : 8*N*m*(m-1) ≤ J^2/7 := by
    calc 8*N*m*(m-1) ≤ 8*(5*u/3)*((23/22)*(x/4))*(x/4) := by
            have hm2 : m-1 ≤ x/4 := by linarith
            have hm3 : 0 ≤ m-1 := by linarith
            have hN3 : 0 ≤ N := by linarith
            have hm4 : 0 ≤ m := by linarith
            gcongr
      _ = (115/132)*x^2*u := by ring
      _ ≤ u/7*x^2*u := by gcongr ?_ * x^2 * u; linarith
      _ = J^2/7 := by rw [←hxu]; ring
  have hh : log (4*(8*N*m*(m-1))) ≤ 2*u-1/2 := by
    have hq0 : 0 < 4*(8*N*m*(m-1)) := by
      have h1 : 0 < m-1 := by linarith
      have h2 : 0 < m := by linarith
      have h3 : 0 < N := by linarith
      positivity
    have he := log_le_log hq0 (show 4*(8*N*m*(m-1)) ≤ J^2/(7/4) by linarith)
    have hl := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ) ≤ (7/4)^2 by norm_num)
    rw [log_div (by positivity) (by norm_num), log_pow] at he
    rw [log_pow] at hl
    push_cast at he hl
    linarith [logs.1]
  have h16 : log 16 ≤ 3 := by
    rw [show (16:ℝ)=2^4 by norm_num, log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hG : log (4*(8*N*m*(m-1))) + (N-1)*log 3 ≤ 2*u-1/2 + (N-1)*1.1 := by
    nlinarith [logs.2.1]
  have hm2 : 0 ≤ m+2 := by linarith
  rcases le_total u (20/3) with h1|h1
  · have hh' := hN' h1
    calc
      _ ≤ 3 + (x/4+3)*(3.5*u) := by
        rw [mul_comm (m+2), mul_comm (x/4+3)]
        refine add_le_add h16 (mul_le_mul ?_ ?_ hm2 ?_) <;> linarith
      _ ≤ J := by nlinarith
  · have hx' := grow_basic' h1 (show exp u=J by rw [hu, exp_log hJ]) hxu
    calc
      _ ≤ 3 + (x/4+3)*(3.65*u-1/2) := by
        have hp' : 0 ≤ 3.65*u-1/2 := by linarith
        rw [mul_comm (m+2), mul_comm (x/4+3)]
        refine add_le_add h16 (mul_le_mul ?_ ?_ hm2 ?_) <;> linarith
      _ ≤ J := by nlinarith [hx'.1,hx'.2]
end P.Speeds
end

/-! ## Marking a signed parabola by closed half-plane cuts -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] lemma pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_y (x y : ℝ) : pt x y 1 = y := rfl

lemma hull_le {S : Set Plane} {z : Plane} (hz : z ∈ convexHull ℝ S) (a b c : ℝ)
    (h : ∀ p ∈ S, a * p 0 + b * p 1 ≤ c) : a * z 0 + b * z 1 ≤ c := by
  have hc : Convex ℝ {p : Plane | a * p 0 + b * p 1 ≤ c} := by
    apply convex_halfSpace_le (f := fun p : Plane => a * p 0 + b * p 1)
    constructor
    · intro x y; simp only [PiLp.add_apply]; ring
    · intro r x; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  exact convexHull_min (s := S) (fun p hp => h p hp) hc hz

lemma hull_lt {S : Set Plane} {z : Plane} (hz : z ∈ convexHull ℝ S) (a b c : ℝ)
    (h : ∀ p ∈ S, a * p 0 + b * p 1 < c) : a * z 0 + b * z 1 < c := by
  have hc : Convex ℝ {p : Plane | a * p 0 + b * p 1 < c} := by
    apply convex_halfSpace_lt (f := fun p : Plane => a * p 0 + b * p 1)
    constructor
    · intro x y; simp only [PiLp.add_apply]; ring
    · intro r x; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  exact convexHull_min (s := S) (fun p hp => h p hp) hc hz

def cost (r : ℝ) : ℝ := min (Real.sqrt r) ((1-r)/2)

lemma cost_max (r : ℝ) : cost r ≤ 5/12 := by
  by_cases h : r ≤ 1/6
  · exact min_le_of_left_le (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  · exact min_le_of_right_le (by linarith)

lemma card_span (S : Finset ℕ) (l b : ℝ) (hlb : l ≤ b)
    (hs : ∀ i ∈ S, l ≤ i ∧ (i:ℝ) ≤ b) : (#S:ℝ) ≤ b-l+1 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp only [h, card_empty, Nat.cast_zero]; linarith
  have h1 : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
  have h2 := card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 := min'_le S _ (max'_mem S h)
  have h4 : #S + S.min' h ≤ S.max' h + 1 := by omega
  have h5 : (#S:ℝ) + S.min' h ≤ S.max' h + 1 := by exact_mod_cast h4
  linarith [(hs _ (min'_mem S h)).1, (hs _ (max'_mem S h)).2]

def Hit (f : ℕ → Plane) (z : Plane) (T : Finset ℕ) :=
  z ∈ convexHull ℝ (↑(T.image f) : Set Plane)

lemma par_key {f : ℕ → Plane} {z : Plane} {A B w x V : ℝ} (hw : w ≠ 0)
    (hf : ∀ t : ℕ, f t = pt t (A+B*t+w*(t:ℝ)^2))
    (hx : z 0 = x) (hy : z 1 = A+B*x+w*(x^2+V)) {T : Finset ℕ} (hz : Hit f z T)
    (a b : ℝ) : ∃ t ∈ T, a*(t:ℝ)+b*(t:ℝ)^2 ≤ a*x+b*(x^2+V) := by
  by_contra! h
  let L := fun X Y : ℝ => (-a+b/w*B)*X+(-b/w)*Y
  have eq : ∀ X R, L X (A+B*X+w*R) = -(a*X+b*R)-b/w*A := by
    intro X R; unfold L; field_simp; ring
  have e := hull_lt hz (-a+b/w*B) (-b/w) (-(a*x+b*(x^2+V))-b/w*A) (by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_coe.mp hp)
    rw [hf, pt_x, pt_y]
    change L _ _ < _
    rw [eq]; linarith [h t ht])
  rw [hx,hy] at e
  change L _ _ < _ at e
  rw [eq] at e
  exact lt_irrefl _ e

def Covers (q : ℕ) (f : ℕ → Plane) (z : Plane) (M : Finset ℕ) :=
  ∀ T ⊆ range q, Hit f z T → ∃ t ∈ T, t ∈ M

lemma marked {q : ℕ} {f : ℕ → Plane} {z : Plane} {x V : ℝ} (hq : (0:ℝ)<q)
    (hk : ∀ T ⊆ range q, Hit f z T → ∀ a b : ℝ, ∃ t ∈ T, a*(t:ℝ)+b*(t:ℝ)^2 ≤ a*x+b*(x^2+V))
    (hh : Hit f z (range q)) :
    0 ≤ x ∧ x ≤ q ∧ 0 ≤ V ∧ V ≤ x*(q-x) ∧
    ∃ M, Covers q f z M ∧ (#M:ℝ) ≤ 1 + (if V < 1/4 then 0 else q * cost (4*V/q^2)) := by
  have h0 : 0 ≤ x := by
    obtain ⟨t,_,ht⟩ := hk _ (Subset.refl _) hh 1 0
    linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hu : ∀ t ∈ range q, (t:ℝ)+1 ≤ q := by
    intro t ht; exact_mod_cast Nat.succ_le_of_lt (mem_range.mp ht)
  have h1 : x ≤ q := by
    obtain ⟨t,h,ht⟩ := hk _ (Subset.refl _) hh (-1) 0
    linarith [hu t h]
  have hnear : ∀ T ⊆ range q, Hit f z T → ∃ t ∈ T, ((t:ℝ)-x)^2 ≤ V := by
    intro T ht hh'
    obtain ⟨t,h,he⟩ := hk _ ht hh' (-2*x) 1
    exact ⟨t,h,by linarith⟩
  have h2 : 0 ≤ V := by
    obtain ⟨t,_,h⟩ := hnear _ (Subset.refl _) hh
    exact (sq_nonneg _).trans h
  have h3 : V ≤ x*(q-x) := by
    obtain ⟨t,h,ht⟩ := hk _ (Subset.refl _) hh q (-1)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (show 0 ≤ (q:ℝ)-t by linarith [hu t h])]
  refine ⟨h0,h1,h2,h3,?_⟩
  let Tn := (range q).filter fun t : ℕ => ((t:ℝ)-x)^2 ≤ V
  have hn : Covers q f z Tn := by
    intro T ht hh'
    obtain ⟨t,h,he⟩ := hnear _ ht hh'
    exact ⟨t,h,mem_filter.mpr ⟨ht h,he⟩⟩
  split_ifs with hV
  · refine ⟨Tn, hn, ?_⟩
    have e : #Tn ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      have p := (mem_filter.mp hi).2
      have r := (mem_filter.mp hj).2
      have e1 : (i:ℝ) < j+1 := by nlinarith [sq_nonneg ((i:ℝ)+j-2*x)]
      have e2 : (j:ℝ) < i+1 := by nlinarith [sq_nonneg ((i:ℝ)+j-2*x)]
      have : i < j+1 := by exact_mod_cast e1
      have : j < i+1 := by exact_mod_cast e2
      omega
    rw [add_zero]; exact_mod_cast e
  set r : ℝ := 4*V/q^2
  have heq : r*(q:ℝ)^2 = 4*V := by unfold r; field_simp
  have hr : 0 ≤ r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)^2 by positivity)
    nlinarith [sq_nonneg ((q:ℝ)-2*x)]
  unfold cost
  rcases le_total (Real.sqrt r) ((1-r)/2) with hp|hp
  · rw [min_eq_left hp]
    refine ⟨Tn,hn,?_⟩
    let d := q*Real.sqrt r/2
    have hd : 0 ≤ d := by unfold d; positivity
    have hd' : d^2 = V := by
      unfold d
      rw [div_pow,mul_pow,Real.sq_sqrt hr]; linarith
    have hh' := card_span Tn (x-d) (x+d) (by linarith) (by
      intro i hi
      have hi := (mem_filter.mp hi).2
      constructor <;> nlinarith)
    unfold d at hh'; linarith
  rw [min_eq_right hp]
  let a := (q:ℝ)*(1-r)/2
  have ha : 0 ≤ a := by unfold a; exact div_nonneg (mul_nonneg hq.le (by linarith)) (by norm_num)
  have he : (q:ℝ)*a = (q:ℝ)^2/2-2*V := by unfold a; linarith
  have hqa : 2*a ≤ (q:ℝ) := by unfold a; nlinarith
  rcases le_total x ((q:ℝ)/2) with hl|hl
  · let M := (range q).filter fun t : ℕ => (t:ℝ) ≤ a
    refine ⟨M,?_,?_⟩
    · intro T ht hh'
      obtain ⟨t,h,ht'⟩ := hk _ ht hh' (q+a) (-1)
      have ht1 := hu _ (ht h)
      refine ⟨t,h,mem_filter.mpr ⟨ht h,?_⟩⟩
      by_contra! hgt
      nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < (q:ℝ)-t by linarith),
        mul_nonneg (show 0 ≤ (q:ℝ)/2-x by linarith) (show 0 ≤ (q:ℝ)/2+a-x by linarith)]
    · have h := card_span M 0 a ha (fun i hi => ⟨Nat.cast_nonneg _,(mem_filter.mp hi).2⟩)
      unfold a at h; linarith
  · let M := (range q).filter fun t : ℕ => (q:ℝ)-a ≤ t
    refine ⟨insert 0 M,?_,?_⟩
    · intro T ht hh'
      obtain ⟨t,h,ht'⟩ := hk _ ht hh' (q-a) (-1)
      refine ⟨t,h,mem_insert.mpr ?_⟩
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      refine Or.inr (mem_filter.mpr ⟨ht h,?_⟩)
      have ht1 : (0:ℝ)<t := by exact_mod_cast Nat.pos_of_ne_zero ht0
      by_contra! hlt
      nlinarith [mul_pos ht1 (sub_pos.mpr hlt),
        mul_nonneg (show 0 ≤ x-(q:ℝ)/2 by linarith) (show 0 ≤ x-(q:ℝ)/2+a by linarith)]
    · have h : (#M:ℝ) ≤ a := by
        rcases M.eq_empty_or_nonempty with he' | ⟨t, ht⟩
        · simpa [he'] using ha
        have h := hu _ (mem_filter.mp ht).1
        have e := card_span M (q-a) (q-1) (by linarith [(mem_filter.mp ht).2]) (by
          intro i hi; exact ⟨(mem_filter.mp hi).2,by linarith [hu i (mem_filter.mp hi).1]⟩)
        linarith
      have h' : (#(insert 0 M):ℝ) ≤ #M+1 := by exact_mod_cast card_insert_le 0 M
      unfold a at h; linarith
end P.Speeds
end

/-! ## Summing the cost over speeds -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {α : Type*}

lemma sum_cap {T : Finset α} {f : α → ℝ} {b : ℝ} {l : ℕ}
    (hc : #T ≤ l) (hb : 0 ≤ b) (hf : ∀ c ∈ T, f c ≤ b) : ∑ c ∈ T, f c ≤ l*b := by
  have hh := sum_le_card_nsmul T f b hf
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb)

lemma sum_speeds (s : α → ℕ) (r : α → ℝ) (T : Finset α) (b : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hc : ∀ U ⊆ T, ∀ v : ℕ, (∀ a ∈ U, s a = v) → #U ≤ 2)
    (hs : ∀ a ∈ T, b ≤ s a ∧ (9:ℝ)^(s a)*r a ≤ 9^b*K^2) :
    ∑ a ∈ T, cost (r a) ≤ 3*K := by
  let f := fun a => s a - b
  let n := T.sup f + 1
  have hf : ∀ a ∈ T, f a ∈ range n := fun a ha => mem_range.mpr (Nat.lt_succ_of_le (le_sup ha))
  rw [← sum_fiberwise_of_maps_to hf]
  calc
    _ ≤ ∑ j ∈ range n, (2*K)*((1:ℝ)/3)^j := by
      apply sum_le_sum
      intro j _
      let U := T.filter fun a => f a = j
      have hu : ∀ a ∈ U, s a = b+j := by
        intro a ha
        obtain ⟨ha',hj⟩ := mem_filter.mp ha
        have hh := (hs a ha').1
        unfold f at hj; omega
      have hcu := hc U (filter_subset _ _) (b+j) hu
      rw [mul_assoc]
      norm_cast at hcu
      have hh := sum_cap (f:=fun a => cost (r a)) (b:=K*(1/3)^j) hcu (by positivity) (by
        intro a ha
        have h := (hs a (mem_filter.mp ha).1).2
        rw [hu a ha, pow_add] at h
        apply min_le_of_left_le
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity,?_⟩
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, div_pow]
        norm_num
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (9:ℝ)^j)]
        apply le_of_mul_le_mul_left _ (by positivity : 0 < (9:ℝ)^b)
        linarith)
      push_cast at hh
      exact hh
    _ ≤ 3*K := by
      rw [← mul_sum,geom_sum_eq (by norm_num : (1:ℝ)/3 ≠ 1)]
      have h : 2*K*(((1/3:ℝ)^n-1)/(1/3-1)) = 3*K-3*(K*((1/3:ℝ)^n)) := by ring
      rw [h]; linarith [mul_nonneg hK (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/3) n)]
lemma sum_expensive (Z : Finset α) (i s : α → ℕ) (p t : α → Bool) (r : α → ℝ)
    (hr : ∀ a ∈ Z, 0 ≤ r a ∧ r a ≤ 1)
    (hinj : ∀ a ∈ Z, ∀ b ∈ Z, i a = i b → s a = s b → p a = p b → t a = t b → a = b)
    (hh : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, i a < i b → i a < i c → b = c)
    (hs : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, s a ≠ s b → s b = s c → i b = i c ∧ p b = p c)
    (ht : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, s a < s b → s a < s c → i c ≤ i a → i c ≤ i b →
      (9:ℝ)^(s c)*r c ≤ 7/6*(if i b = i c then 9^(s b)*r b else 1/200) + 1/6*9^(s a)) :
    ∑ a ∈ Z, cost (r a) ≤ 13/6 := by
  rcases Z.eq_empty_or_nonempty with hz|hz
  · simp [hz]; norm_num
  obtain ⟨o,ho,ho'⟩ := Z.exists_min_image i hz
  obtain ⟨a,ha,ha'⟩ := Z.exists_min_image s hz
  let T := Z.filter fun b => ¬s b = s a
  have hT : T ⊆ Z := filter_subset _ _
  have haT : ∀ b ∈ T, s a < s b := by
    intro b hb
    exact lt_of_le_of_ne (ha' _ (hT hb)) (Ne.symm (mem_filter.mp hb).2)
  rcases T.eq_empty_or_nonempty with hTe|hTe
  · have hsame : ∀ b ∈ Z, s b = s a := by
      intro b hb
      by_contra h
      have : b ∈ T := mem_filter.mpr ⟨hb,h⟩
      rw [hTe] at this; exact notMem_empty _ this
    let S := Z.filter fun b => i b = i o
    have h1 : #S ≤ 4 := by
      have h : #S ≤ #(univ : Finset (Bool × Bool)) := by
        apply card_le_card_of_injOn (fun c => (p c,t c)) (fun _ _ => mem_univ _)
        intro b hb c hc he
        obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
        obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
        exact hinj b hb1 c hc1 (hb2.trans hc2.symm) ((hsame _ hb1).trans (hsame _ hc1).symm)
          (congrArg Prod.fst he) (congrArg Prod.snd he)
      simpa using h
    have h2 : #{c ∈ Z | ¬ i c = i o} ≤ 1 := by
      apply card_le_one.mpr
      intro b hb c hc
      obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
      obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
      exact hh _ ho _ hb1 _ hc1 (lt_of_le_of_ne (ho' _ hb1) (Ne.symm hb2))
        (lt_of_le_of_ne (ho' _ hc1) (Ne.symm hc2))
    have h3 := card_filter_add_card_filter_not (s:=Z) (fun c => i c = i o)
    have h4 : #Z ≤ 5 := by unfold S at h1; omega
    have h5 := sum_cap (f:=fun c => cost (r c)) h4 (by norm_num : (0:ℝ) ≤ 5/12) (fun _ _ => cost_max _)
    push_cast at h5; linarith
  obtain ⟨u,hu,hu'⟩ := T.exists_min_image s hTe
  have hcard : ∀ U ⊆ Z, ∀ v : ℕ, (∀ b ∈ U, s b = v) → #U ≤ 2 := by
    intro U hU v hv
    have h : #U ≤ #(univ : Finset Bool) := by
      apply card_le_card_of_injOn t (fun _ _ => mem_univ _)
      intro b hb c hc he
      have h1 : s b = s c := (hv b hb).trans (hv c hc).symm
      have h2 : i b = i c ∧ p b = p c := by
        by_cases e : s a = s b
        · exact hs u (hT hu) b (hU hb) c (hU hc) (by have := haT u hu; omega) h1
        · exact hs a ha b (hU hb) c (hU hc) e h1
      exact hinj _ (hU hb) _ (hU hc) h2.1 h1 h2.2 he
    simpa using h
  rw [← sum_filter_add_sum_filter_not Z (fun c => s c = s a)]
  have h1 := hcard (Z.filter fun c => s c = s a) (filter_subset _ _) (s a)
    (fun c hc => (mem_filter.mp hc).2)
  have h2 := sum_cap (f:=fun c => cost (r c)) h1 (by norm_num : (0:ℝ) ≤ 5/12) (fun _ _ => cost_max _)
  push_cast at h2
  suffices h : ∑ b ∈ T, cost (r b) ≤ 4/3 by
    unfold T at h; linarith
  have h9 : 9*(9:ℝ)^(s a) ≤ 9^(s u) := by
    rw [mul_comm, ←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (haT u hu)
  by_cases hex : ∃ b ∈ T, i o < i b
  · obtain ⟨b,hb,hb'⟩ := hex
    have e9 : 1 ≤ (9:ℝ)^(s u) := one_le_pow₀ (by norm_num)
    have h3 : ∑ c ∈ T.erase b, cost (r c) ≤ 3*(1/6) := by
      apply sum_speeds s r _ (s u) _ (by norm_num)
        (fun U hU => hcard U (hU.trans (erase_subset _ _) |>.trans hT))
      intro c hc
      obtain ⟨hne,hc⟩ := mem_erase.mp hc
      have hc1 := hT hc
      have he : i c = i o := by
        have hle := ho' _ hc1
        by_contra h
        exact hne (hh _ ho _ hc1 _ (hT hb) (by omega) hb')
      refine ⟨hu' _ hc,?_⟩
      have hh' := ht _ ha _ (hT hb) _ hc1 (haT _ hb) (haT _ hc)
        (he.trans_le (ho' _ ha)) (by omega)
      rw [if_neg (by omega : ¬i b = i c)] at hh'
      linarith
    rw [← sum_erase_add T _ hb]
    linarith [cost_max (r b)]
  push Not at hex
  have hmin : ∀ b ∈ T, i b = i o := fun b hb => le_antisymm (hex b hb) (ho' _ (hT hb))
  let B := T.filter fun b => s b = s u
  have hB : B ⊆ T := filter_subset _ _
  obtain ⟨b,hb,hb'⟩ := B.exists_min_image r ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  have hb1 := hB hb
  have hb2 := (mem_filter.mp hb).2
  obtain ⟨hr0,hr1⟩ := hr _ (hT hb1)
  have h3 := sum_cap (f:=fun c => cost (r c)) (hcard B (hB.trans hT) (s u) (fun c hc => (mem_filter.mp hc).2))
    (show 0 ≤ (1-r b)/2 by linarith) (by
      intro c hc
      exact min_le_of_right_le (by linarith [hb' c hc]))
  push_cast at h3
  let C := T.filter fun c => ¬ s c = s u
  have h4 : ∑ c ∈ C, cost (r c) ≤ 3*((r b + 1/3)/3) := by
    apply sum_speeds s r _ (s u+1) _ (by positivity)
      (fun U hU => hcard U (hU.trans (filter_subset _ _) |>.trans hT))
    intro c hc
    obtain ⟨hc,hne⟩ := mem_filter.mp hc
    refine ⟨lt_of_le_of_ne (hu' c hc) (Ne.symm hne),?_⟩
    have he := (hmin b hb1).trans (hmin c hc).symm
    have hh' := ht _ ha _ (hT hb1) _ (hT hc) (haT _ hb1) (haT _ hc)
      ((hmin c hc).trans_le (ho' _ ha)) he.ge
    rw [if_pos he,hb2] at hh'
    have hh2 : 7/6 * r b + 1/54 ≤ (r b+1/3)^2 := by nlinarith [sq_nonneg (r b-1/4)]
    have hh3 := mul_le_mul_of_nonneg_left hh2 (show 0 ≤ (9:ℝ)^(s u) by positivity)
    rw [pow_succ]; linarith
  rw [←sum_filter_add_sum_filter_not T (fun c => s c = s u)]
  unfold B at h3
  unfold C at h4
  linarith
end P.Speeds
end

/-! ## Generic projection of a finite family of source lines -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {ι : Type} [Fintype ι]

def lin (w : ι → ℝ) : MvPolynomial ι ℝ := ∑ u, MvPolynomial.C (w u) * MvPolynomial.X u

lemma eval_lin (c w : ι → ℝ) : MvPolynomial.eval c (lin w) = c ⬝ᵥ w := by
  simp [lin, dotProduct, mul_comm]

lemma lin_ne_zero {w : ι → ℝ} (h : w ≠ 0) : lin w ≠ 0 := by
  intro h0
  have := eval_lin w w
  rw [h0, map_zero] at this
  exact h (dotProduct_self_eq_zero.mp this.symm)

/-- A vector orthogonal to f but not to g. -/
lemma exists_orth {f g : ι → ℝ} (h : ∀ r : ℝ, g ≠ r • f) : ∃ c : ι → ℝ, c ⬝ᵥ f = 0 ∧ c ⬝ᵥ g ≠ 0 := by
  let r := (g ⬝ᵥ f) / (f ⬝ᵥ f)
  let c := g - r • f
  have hcf : c ⬝ᵥ f = 0 := by
    simp only [c, sub_dotProduct, smul_dotProduct, smul_eq_mul, r]
    by_cases hf : f ⬝ᵥ f = 0
    · have : f = 0 := dotProduct_self_eq_zero.mp hf
      simp [this]
    · field_simp; ring
  refine ⟨c, hcf, ?_⟩
  intro h0
  have : c ⬝ᵥ c = 0 := by
    conv_lhs => rw [show c = g - r • f from rfl]
    change c ⬝ᵥ (g - r • f) = 0
    rw [dotProduct_sub, dotProduct_smul, h0, hcf]; simp
  have h1 : c = 0 := dotProduct_self_eq_zero.mp this
  exact h r (sub_eq_zero.mp h1)

lemma span_of_prod {w f w' f' : ι → ℝ} (hf : ∀ r : ℝ, f' ≠ r • f)
    (h : ∀ c : ι → ℝ, (c ⬝ᵥ w) * (c ⬝ᵥ f') = (c ⬝ᵥ w') * (c ⬝ᵥ f)) : ∃ r : ℝ, w = r • f := by
  by_contra! hno
  obtain ⟨c0, h1, h2⟩ := exists_orth hf
  obtain ⟨c, h3, h4⟩ := exists_orth hno
  have e0 := h c0
  rw [h1, mul_zero] at e0
  have hc0w : c0 ⬝ᵥ w = 0 := (mul_eq_zero.mp e0).resolve_right h2
  have e1 := h c
  rw [h3, mul_zero] at e1
  have hcf' : c ⬝ᵥ f' = 0 := (mul_eq_zero.mp e1).resolve_left h4
  have e2 := h (c + c0)
  simp only [add_dotProduct, h1, h3, hc0w, hcf', add_zero, zero_add, mul_zero] at e2
  exact (mul_ne_zero h4 h2) e2

lemma common_ratio {w f w' f' : ι → ℝ} (hf : ∀ r : ℝ, f' ≠ r • f) (hf' : ∀ r : ℝ, f ≠ r • f')
    (h : ∀ c : ι → ℝ, (c ⬝ᵥ w) * (c ⬝ᵥ f') = (c ⬝ᵥ w') * (c ⬝ᵥ f)) :
    ∃ r : ℝ, w = r • f ∧ w' = r • f' := by
  obtain ⟨r, hr⟩ := span_of_prod hf h
  obtain ⟨r', hr'⟩ := span_of_prod (w := w') (f := f') (w' := w) (f' := f) hf' (fun c => (h c).symm)
  obtain ⟨c0, h1, h2⟩ := exists_orth hf
  obtain ⟨c1, h3, h4⟩ := exists_orth hf'
  have e := h (c0 + c1)
  subst hr hr'
  simp only [add_dotProduct, dotProduct_smul, smul_eq_mul, h1, h3, add_zero, zero_add] at e
  have : (r - r') * ((c1 ⬝ᵥ f) * (c0 ⬝ᵥ f')) = 0 := by linarith
  have h5 := (mul_eq_zero.mp this).resolve_right (mul_ne_zero h4 h2)
  have h6 : r = r' := by linarith
  exact ⟨r, rfl, by rw [h6]⟩


lemma near_generic {κ : Type} (K : Finset κ) (p : κ → MvPolynomial ι ℝ)
    (h : ∀ i ∈ K, p i ≠ 0) (c₀ : ι → ℝ) (P : (ι → ℝ) → Prop) (hP : ∀ᶠ c in 𝓝 c₀, P c) :
    ∃ c : ι → ℝ, P c ∧ ∀ i ∈ K, MvPolynomial.eval c (p i) ≠ 0 := by
  obtain ⟨r,hr,hpr⟩ := Metric.eventually_nhds_iff.mp hP
  let s := fun i => Metric.ball (c₀ i) r
  have hs : ∀ i, (s i).Infinite := by
    intro i
    unfold s
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  by_contra! hno
  have : ∏ i ∈ K, p i = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    have hp : P x := hpr ((dist_pi_lt_iff hr).mpr fun i => hx i (Set.mem_univ _))
    obtain ⟨i,hi,h0⟩ := hno x hp
    rw [map_prod,map_zero]
    exact prod_eq_zero hi h0
  obtain ⟨i,hi,h0⟩ := prod_eq_zero_iff.mp this
  exact h i hi h0

def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
@[simp] lemma sgn_ne (b : Bool) : sgn b ≠ 0 := by cases b <;> norm_num [sgn]

structure Ray (ι : Type) where
  O : ι → ℝ
  w : ι → ℝ
  i : ℕ
  s : ℕ
  p : Bool
  t : Bool
  A : ℝ → ℝ
  B : ℝ → ℝ
  hA : Continuous A
  hB : Continuous B
  a0 : A 0 = 0
  b0 : B 0 = 0

namespace Ray
variable (a : Ray ι)
def key := (a.i,a.s,a.p,a.t)
def W (δ : ℝ) := δ^(a.i+1)
def om (δ : ℝ) := a.W δ * 9^a.s * sgn a.p
def pos (x : ℝ) := a.O + x • a.w
def Y (c : ι → ℝ) (δ x : ℝ) :=
  (c ⬝ᵥ a.O + a.A δ) + (c ⬝ᵥ a.w + a.B δ)*x + a.om δ*x^2
def sites (c : ι → ℝ) (δ : ℝ) (t : ℕ) := pt t (a.Y c δ t)
def d (c : ι → ℝ) (δ : ℝ) (z : Plane) := z 1 - a.Y c δ (z 0)
def V (c : ι → ℝ) (δ : ℝ) (z : Plane) := a.d c δ z / a.om δ
def r (q : ℕ) (c : ι → ℝ) (δ : ℝ) (z : Plane) := 4*a.V c δ z / (q:ℝ)^2
def live (q : ℕ) (c : ι → ℝ) (δ : ℝ) (z : Plane) :=
  Hit (a.sites c δ) z (range q)
def sec (c : ι → ℝ) (δ x x₀ : ℝ) := c ⬝ᵥ a.w + a.B δ + a.om δ*(x+x₀)

@[simp] lemma om0 : a.om 0 = 0 := by simp [om,W]
lemma om_ne {δ : ℝ} (h : 0 < δ) : a.om δ ≠ 0 := by
  unfold om W
  exact mul_ne_zero (by positivity) (sgn_ne _)
lemma om_cont : Continuous a.om := by unfold om W; fun_prop
lemma Y_cont (c : ι → ℝ) : Continuous (fun v : ℝ × ℝ => a.Y c v.1 v.2) := by
  have := a.om_cont
  have := a.hB
  have := a.hA
  unfold Y; fun_prop
lemma sec_cont (c : ι → ℝ) (x₀ : ℝ) : Continuous (fun v : ℝ × ℝ => a.sec c v.1 v.2 x₀) := by
  have := a.om_cont
  have := a.hB
  unfold sec; fun_prop
@[simp] lemma Y0 (c : ι → ℝ) (x : ℝ) : a.Y c 0 x = c ⬝ᵥ a.O + x*(c ⬝ᵥ a.w) := by
  simp [Y,a.a0,a.b0,mul_comm]
@[simp] lemma sec0 (c : ι → ℝ) (x x₀ : ℝ) : a.sec c 0 x x₀ = c ⬝ᵥ a.w := by
  simp [sec,a.b0]
lemma sec_eq (c : ι → ℝ) (δ x x₀ : ℝ) :
    a.Y c δ x = a.Y c δ x₀ + (x-x₀)*a.sec c δ x x₀ := by unfold Y sec; ring

lemma mark_live {q : ℕ} (hq : 0<q) {c : ι → ℝ} {δ : ℝ} (hδ : 0<δ)
    {z : Plane} (hz : a.live q c δ z) :
    z 0 ∈ Set.Icc (0:ℝ) q ∧ 0 ≤ a.V c δ z ∧ a.V c δ z ≤ z 0*(q-z 0) ∧
    ∃ M, Covers q (a.sites c δ) z M ∧
    (#M:ℝ) ≤ 1 + (if a.V c δ z < 1/4 then 0 else q * cost (a.r q c δ z)) := by
  have ho := a.om_ne hδ
  have hy : z 1 = (c ⬝ᵥ a.O + a.A δ) + (c ⬝ᵥ a.w + a.B δ)*z 0 + a.om δ*((z 0)^2+a.V c δ z) := by
    unfold V d Y; field_simp; ring
  obtain ⟨h1,h2,h3,h4,h5⟩ := marked (by exact_mod_cast hq : (0:ℝ)<q)
    (fun T _ h => par_key (f:=a.sites c δ) ho (fun t => rfl) rfl hy h) hz
  exact ⟨⟨h1,h2⟩,h3,h4,h5⟩

lemma live_bd {q : ℕ} (hq : 0<q) {c : ι → ℝ} {δ : ℝ} (hδ : 0<δ)
    {z : Plane} (hz : a.live q c δ z) :
    0 ≤ a.r q c δ z ∧ a.r q c δ z ≤ 1 ∧
    |a.d c δ z| = a.W δ * ((q:ℝ)^2/4) * (9^a.s * a.r q c δ z) ∧
    |a.d c δ z| ≤ a.W δ * 9^a.s * ((q:ℝ)^2/4) ∧
    (1/4 ≤ a.V c δ z → a.W δ / 4 ≤ |a.d c δ z|) := by
  obtain ⟨_,h1,h2,_⟩ := a.mark_live hq hδ hz
  have h3 : a.d c δ z = a.W δ * 9^a.s * sgn a.p * a.V c δ z :=
    (mul_div_cancel₀ _ (a.om_ne hδ)).symm
  have h4 : 0 < a.W δ := pow_pos hδ _
  have h5 : 4*a.V c δ z ≤ (q:ℝ)^2 := by nlinarith [sq_nonneg ((q:ℝ)-2*z 0)]
  have ha : |a.d c δ z| = a.W δ * 9^a.s * a.V c δ z := by
    rw [h3,abs_mul,abs_mul,sgn_abs,abs_of_nonneg (by positivity : 0 ≤ a.W δ * 9^a.s),
        abs_of_nonneg h1,mul_one]
  rw [ha]
  unfold r
  refine ⟨by positivity,(div_le_iff₀ (by positivity : 0<(q:ℝ)^2)).mpr (by linarith),?_,?_,?_⟩
  · field_simp
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · intro h6
    have h7 : a.W δ ≤ a.W δ*9^a.s := le_mul_of_one_le_right h4.le (one_le_pow₀ (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_left h6 (show 0 ≤ a.W δ * 9^a.s by positivity)]
end Ray

structure Config (I : Finset (Ray ι)) (N : ℕ) (c₀ : ι → ℝ) : Prop where
  sp : ∀ a ∈ I, a.s < N
  slope : ∀ a ∈ I, c₀ ⬝ᵥ a.w = 9^(N-1-a.s)
  same : ∀ a ∈ I, ∀ b ∈ I, a.key = b.key ↔ a.w = b.w
  uniq : ∀ a ∈ I, ∀ b ∈ I, a.w = b.w → a.O = b.O → a = b
  indep : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a.w ≠ b.w → a.w ≠ c.w → b.w ≠ c.w →
    ∀ r : ℝ, a.w - c.w ≠ r • (a.w - b.w)
  join : ∀ a ∈ I, ∀ b ∈ I, ∀ x, a.pos x = b.pos x → ∀ c δ, a.Y c δ x = b.Y c δ x

def detP (a b d : Ray ι) : MvPolynomial ι ℝ :=
  lin (a.O-b.O)*lin (a.w-d.w)-lin (a.O-d.O)*lin (a.w-b.w)
def slopeP (a b : Ray ι) := lin (a.w-b.w)
def baseP (a b : Ray ι) := lin (a.O-b.O)
def Compatible (p : MvPolynomial ι ℝ) (c : ι → ℝ) : Prop :=
  MvPolynomial.eval c p = 0 → p = 0

lemma generic {I : Finset (Ray ι)} (c₀ : ι → ℝ) (P : (ι → ℝ) → Prop) (hP : ∀ᶠ c in 𝓝 c₀, P c) :
    ∃ c, P c ∧ ∀ a ∈ I, ∀ b ∈ I, Compatible (slopeP a b) c ∧ Compatible (baseP a b) c ∧
      ∀ d ∈ I, Compatible (detP a b d) c := by
  let S := (I ×ˢ I).image (fun p => slopeP p.1 p.2) ∪ (I ×ˢ I).image (fun p => baseP p.1 p.2) ∪
    (I ×ˢ I ×ˢ I).image (fun p => detP p.1 p.2.1 p.2.2)
  obtain ⟨c,hc,hg⟩ := near_generic (S.erase 0) id (fun i hi => (mem_erase.mp hi).1) c₀ P hP
  have he : ∀ p ∈ S, Compatible p c := by
    intro p hp h
    by_contra hn
    exact hg p (mem_erase.mpr ⟨hn,hp⟩) h
  refine ⟨c,hc,?_⟩
  intro a ha b hb
  refine ⟨he _ (mem_union_left _ (mem_union_left _ ?_)),he _ (mem_union_left _ (mem_union_right _ ?_)),?_⟩
  · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  · exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  · intro d hd
    exact he _ (mem_union_right _ (mem_image.mpr ⟨(a,b,d),by simp [ha,hb,hd],rfl⟩))
end P.Speeds
end

/-! ## Uniform comparisons via secants at the common source point -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {ι : Type} [Fintype ι] {I : Finset (Ray ι)} {N q : ℕ} {c₀ c : ι → ℝ} {a b d : Ray ι}

lemma gap_ev (hq : 0 < q) {x : ℝ} (h : a.Y c 0 x ≠ b.Y c 0 x) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (0,x), 0 < v.1 →
      ∀ z : Plane, z 0 = v.2 → a.live q c v.1 z → b.live q c v.1 z → False := by
  let F := fun l : Ray ι => fun u : ℝ × ℝ => l.W u.1 * 9^l.s * ((q:ℝ)^2/4)
  have h1 : Continuous (fun u => F a u + F b u) := by unfold F Ray.W; fun_prop
  have h2 := ((a.Y_cont c).sub (b.Y_cont c)).abs
  have h3 : F a (0,x) + F b (0,x) < |a.Y c 0 x - b.Y c 0 x| := by
    simpa [F,Ray.W] using abs_pos.mpr (sub_ne_zero.mpr h)
  filter_upwards [h1.continuousAt.eventually_lt h2.continuousAt h3] with v hv hδ z hz ha hb
  have h4 := (a.live_bd hq hδ ha).2.2.2.1
  have h5 := (b.live_bd hq hδ hb).2.2.2.1
  have e := abs_sub (a.d c v.1 z) (b.d c v.1 z)
  unfold Ray.d at e
  rw [sub_sub_sub_cancel_left, hz, abs_sub_comm] at e
  unfold Ray.d at h4 h5
  rw [hz] at h4 h5
  exact (not_lt_of_ge (e.trans (add_le_add h4 h5))) hv

lemma same_ev (hq : 0 < q) (h : Compatible (baseP a b) c) (hw : a.w=b.w)
    (hO : a.O ≠ b.O) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z, a.live q c δ z → b.live q c δ z → False := by
  have e : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ Set.Icc (0:ℝ) q, 0 < δ →
      ∀ z : Plane, z 0 = x → a.live q c δ z → b.live q c δ z → False := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    apply gap_ev hq
    simp only [Ray.Y0,hw]
    intro h'
    apply lin_ne_zero (sub_ne_zero.mpr hO)
    apply h
    rw [baseP,eval_lin,dotProduct_sub]; linarith only [h']
  filter_upwards [e.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ he hd z ha hb
  exact he _ (a.mark_live hq hd ha).1 hd z rfl ha hb

lemma intersect_eq (hI : Config I N c₀) (ha : a ∈ I) (hb : b ∈ I) (hd : d ∈ I)
    (hab : a.w ≠ b.w) (had : a.w ≠ d.w) (hbd : b.w ≠ d.w)
    (hs : Compatible (slopeP a b) c) (hg : Compatible (detP a b d) c) {x : ℝ}
    (e : a.Y c 0 x = b.Y c 0 x) (e' : a.Y c 0 x = d.Y c 0 x) :
    a.pos x = b.pos x ∧ a.pos x = d.pos x := by
  simp only [Ray.Y0] at e e'
  have en : c ⬝ᵥ (a.w-b.w) ≠ 0 := by
    intro h
    exact lin_ne_zero (sub_ne_zero.mpr hab) (hs (by rw [slopeP,eval_lin,h]))
  have hg0 : detP a b d = 0 := by
    apply hg
    rw [detP,map_sub,map_mul,map_mul,eval_lin,eval_lin,eval_lin,eval_lin]
    have e1 : c ⬝ᵥ (a.O-b.O) = -x * (c ⬝ᵥ (a.w-b.w)) := by simp only [dotProduct_sub]; linarith
    have e2 : c ⬝ᵥ (a.O-d.O) = -x * (c ⬝ᵥ (a.w-d.w)) := by simp only [dotProduct_sub]; linarith
    rw [e1,e2]; ring
  obtain ⟨r,h1,h2⟩ := common_ratio (hI.indep _ ha _ hb _ hd hab had hbd)
    (hI.indep _ ha _ hd _ hb had hab hbd.symm) (w:=a.O-b.O) (w':=a.O-d.O) (by
      intro t
      have := congrArg (MvPolynomial.eval t) hg0
      simp only [detP,map_sub,map_mul,eval_lin,map_zero] at this
      exact sub_eq_zero.mp this)
  have h3 : (x+r)*(c ⬝ᵥ (a.w-b.w)) = 0 := by
    have e3 := congrArg (fun w => c ⬝ᵥ w) h1
    simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul] at *
    linarith
  have h4 : r = -x := by linarith [(mul_eq_zero.mp h3).resolve_right en]
  rw [h4] at h1 h2
  constructor
  · ext j
    have := congrFun h1 j
    simp only [Ray.pos, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith
  · ext j
    have := congrFun h2 j
    simp only [Ray.pos, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith

def Compare (q : ℕ) (c : ι → ℝ) (δ : ℝ) (a b d : Ray ι) (g : ℝ) :=
  ∀ z, a.live q c δ z → b.live q c δ z → d.live q c δ z →
    |b.d c δ z - d.d c δ z| ≤ g * |a.d c δ z - b.d c δ z|

lemma cmp_ev (hI : Config I N c₀) (hq : 0<q) (ha : a ∈ I) (hb : b ∈ I) (hd : d ∈ I)
    (hab : a.w ≠ b.w) (had : a.w ≠ d.w) (hbd : b.w ≠ d.w)
    (hs : Compatible (slopeP a b) c) (hg : Compatible (detP a b d) c) {g : ℝ}
    (h : |c ⬝ᵥ b.w - c ⬝ᵥ d.w| < g * |c ⬝ᵥ a.w - c ⬝ᵥ b.w|) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Compare q c δ a b d g := by
  have e : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ x ∈ Set.Icc (0:ℝ) q, 0 < δ → ∀ z : Plane, z 0 = x →
      a.live q c δ z → b.live q c δ z → d.live q c δ z →
      |b.d c δ z - d.d c δ z| ≤ g * |a.d c δ z - b.d c δ z| := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    by_cases e : a.Y c 0 x = b.Y c 0 x
    swap
    · filter_upwards [gap_ev hq e] with v hv hδ z hz h1 h2 _
      exact (hv hδ z hz h1 h2).elim
    by_cases e' : a.Y c 0 x = d.Y c 0 x
    swap
    · filter_upwards [gap_ev hq e'] with v hv hδ z hz h1 _ h3
      exact (hv hδ z hz h1 h3).elim
    obtain ⟨h1,h2⟩ := intersect_eq hI ha hb hd hab had hbd hs hg e e'
    have C1 := ((b.sec_cont c x).sub (d.sec_cont c x)).abs
    have C2 := continuous_const (y:=g) |>.mul ((a.sec_cont c x).sub (b.sec_cont c x)).abs
    have he : |b.sec c 0 x x - d.sec c 0 x x| < g * |a.sec c 0 x x - b.sec c 0 x x| := by
      simpa using h
    filter_upwards [C1.continuousAt.eventually_lt C2.continuousAt he] with v hv hδ z hz _ _ _
    have h3 := hI.join _ ha _ hb _ h1 c v.1
    have h4 := hI.join _ ha _ hd _ h2 c v.1
    have ev : ∀ l l' : Ray ι, l.Y c v.1 x = l'.Y c v.1 x →
        |l.d c v.1 z - l'.d c v.1 z| =
          |v.2-x| * |l.sec c v.1 v.2 x - l'.sec c v.1 v.2 x| := by
      intro l l' h5
      unfold Ray.d
      rw [sub_sub_sub_cancel_left, abs_sub_comm, hz, l.sec_eq c v.1 v.2 x, l'.sec_eq c v.1 v.2 x,
        h5, add_sub_add_left_eq_sub, ←mul_sub,abs_mul]
    rw [ev _ _ (h3.symm.trans h4), ev _ _ h3, mul_left_comm g]
    exact mul_le_mul_of_nonneg_left hv.le (abs_nonneg _)
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ he hδ z h1 h2 h3
  exact he _ (a.mark_live hq hδ h1).1 hδ z rfl h1 h2 h3

def low (N : ℕ) (s : ℕ) : ℝ := 9^(N-1-s)
lemma low_sep {s t N : ℕ} (ht : t<N) (h : s<t) : 9 * low N t ≤ low N s := by
  unfold low
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def Gaps (a b d : Ray ι) (M : ℝ) (c : ι → ℝ) : Prop :=
  (a.s ≠ b.s → b.s = d.s → |c ⬝ᵥ b.w - c ⬝ᵥ d.w| < (1/(100*M)) * |c ⬝ᵥ a.w - c ⬝ᵥ b.w|) ∧
  (a.s < b.s → a.s < d.s → |c ⬝ᵥ b.w - c ⬝ᵥ d.w| < (1/6) * |c ⬝ᵥ a.w - c ⬝ᵥ b.w|)

lemma gaps_ev (hI : Config I N c₀) (ha : a ∈ I) (hb : b ∈ I) (hd : d ∈ I) {M : ℝ} (hm : 0<M) :
    ∀ᶠ c in 𝓝 c₀, Gaps a b d M c := by
  have g : ∀ g : ℝ, |low N b.s - low N d.s| < g * |low N a.s - low N b.s| →
      ∀ᶠ c : ι → ℝ in 𝓝 c₀, |c ⬝ᵥ b.w - c ⬝ᵥ d.w| < g * |c ⬝ᵥ a.w - c ⬝ᵥ b.w| := by
    intro g hg
    have cf (l : Ray ι) : Continuous (fun c : ι → ℝ => c ⬝ᵥ l.w) := by unfold dotProduct; fun_prop
    apply ((cf b).sub (cf d)).abs.continuousAt.eventually_lt
      ((continuous_const (y:=g)).mul ((cf a).sub (cf b)).abs).continuousAt
    change |c₀ ⬝ᵥ b.w - c₀ ⬝ᵥ d.w| < g * |c₀ ⬝ᵥ a.w - c₀ ⬝ᵥ b.w|
    simp only [hI.slope _ ha,hI.slope _ hb,hI.slope _ hd]
    exact hg
  have h1 : 0 < low N b.s := by unfold low; positivity
  have h2 : 0 < low N a.s := by unfold low; positivity
  have h3 : 0 < low N d.s := by unfold low; positivity
  unfold Gaps
  apply Eventually.and
  · by_cases h : a.s ≠ b.s ∧ b.s = d.s
    · have he : low N a.s ≠ low N b.s := by
        rcases h.1.lt_or_gt with e|e
        · linarith [low_sep (hI.sp _ hb) e]
        · linarith [low_sep (hI.sp _ ha) e]
      filter_upwards [g (1/(100*M)) (by rw [← h.2,sub_self,abs_zero]; exact mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr he)))] with c hc _ _
      exact hc
    · exact Eventually.of_forall (fun _ h1 h2 => (h ⟨h1,h2⟩).elim)
  · by_cases h : a.s < b.s ∧ a.s < d.s
    · have hb' := low_sep (hI.sp _ hb) h.1
      have hd' := low_sep (hI.sp _ hd) h.2
      filter_upwards [g (1/6) (by rw [abs_lt]; constructor <;> linarith [le_abs_self (low N a.s-low N b.s)])] with c hc _ _
      exact hc
    · exact Eventually.of_forall (fun _ h1 h2 => (h ⟨h1,h2⟩).elim)
end P.Speeds
end

/-! ## Choosing a simultaneous perturbation -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {ι : Type} [Fintype ι] {I : Finset (Ray ι)} {N q : ℕ} {c₀ c : ι → ℝ} {a b d : Ray ι} {δ M : ℝ}

def tuned3 (q : ℕ) (M : ℝ) (c : ι → ℝ) (δ : ℝ) (a b d : Ray ι) :=
  (∃ g : ℝ, 0 < g ∧ Compare q c δ a b d g ∧ δ * M * (1+2*g) < 1/4) ∧
  (a.s ≠ b.s → b.s=d.s → Compare q c δ a b d (1/(100*M))) ∧
  (a.s < b.s → a.s<d.s → Compare q c δ a b d (1/6))

structure Tuned (I : Finset (Ray ι)) (q : ℕ) (M : ℝ) (c : ι → ℝ) (δ : ℝ) : Prop where
  h0 : 0 < δ
  h1 : δ ≤ 1
  hm : δ*M ≤ 1/1000
  uniq : ∀ a ∈ I, ∀ b ∈ I, ∀ z, a.live q c δ z → b.live q c δ z → a.w = b.w → a=b
  trip : ∀ a ∈ I, ∀ b ∈ I, ∀ d ∈ I, a.w ≠ b.w → a.w ≠ d.w → b.w ≠ d.w → tuned3 q M c δ a b d

set_option maxHeartbeats 600000 in
lemma get_tuned (hI : Config I N c₀) (hq : 0<q) (hm : 0<M) :
    ∃ c δ, Tuned I q M c δ := by
  have he : ∀ᶠ c in 𝓝 c₀, ∀ a ∈ I, ∀ b ∈ I, ∀ d ∈ I, Gaps a b d M c :=
    (eventually_all_finset I).mpr fun _ ha => (eventually_all_finset I).mpr fun _ hb =>
    (eventually_all_finset I).mpr fun _ hd => gaps_ev hI ha hb hd hm
  obtain ⟨c,hc,hg⟩ := generic (I:=I) c₀ _ he
  have h1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a ∈ I, ∀ b ∈ I, ∀ z, a.live q c δ z → b.live q c δ z →
       a.w=b.w → a=b := by
    refine (eventually_all_finset I).mpr fun a ha => (eventually_all_finset I).mpr fun b hb => ?_
    by_cases h : a.w=b.w ∧ a ≠ b
    · have hn : a.O ≠ b.O := fun e => h.2 (hI.uniq _ ha _ hb h.1 e)
      filter_upwards [same_ev hq (hg _ ha _ hb).2.1 h.1 hn] with δ hv z h1 h2 _
      exact (hv z h1 h2).elim
    · exact Eventually.of_forall fun _ _ _ _ hw => by_contra fun hn => h ⟨hw,hn⟩
  have h2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a ∈ I, ∀ b ∈ I, ∀ d ∈ I, a.w ≠ b.w → a.w ≠ d.w →
      b.w ≠ d.w → tuned3 q M c δ a b d := by
    refine (eventually_all_finset I).mpr fun a ha => (eventually_all_finset I).mpr fun b hb =>
      (eventually_all_finset I).mpr fun d hd => ?_
    by_cases h : a.w ≠ b.w ∧ a.w ≠ d.w ∧ b.w ≠ d.w
    swap
    · exact Eventually.of_forall fun _ h1 h2 h3 => (h ⟨h1,h2,h3⟩).elim
    have hcmp := @cmp_ev _ _ _ _ _ _ _ _ _ _ hI hq ha hb hd h.1 h.2.1 h.2.2
        (hg _ ha _ hb).1 ((hg _ ha _ hb).2.2 d hd)
    have hh : 0 < |c ⬝ᵥ a.w - c ⬝ᵥ b.w| := by
      apply abs_pos.mpr
      intro hne
      exact lin_ne_zero (sub_ne_zero.mpr h.1) ((hg _ ha _ hb).1 (by rw [slopeP,eval_lin,dotProduct_sub,hne]))
    let g := (|c ⬝ᵥ b.w - c ⬝ᵥ d.w| + 1) / |c ⬝ᵥ a.w - c ⬝ᵥ b.w|
    have g0 : 0 < g := by unfold g; positivity
    have g1 : |c ⬝ᵥ b.w - c ⬝ᵥ d.w| < g * |c ⬝ᵥ a.w - c ⬝ᵥ b.w| := by
      unfold g; rw [div_mul_cancel₀ _ hh.ne']; linarith
    have ge : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*M*(1+2*g) < 1/4 := by
      have e : Set.Ioo (0:ℝ) (1/4/(1+2*g)/M) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by positivity)
      filter_upwards [e] with δ hδ
      exact (lt_div_iff₀ (show 0 < 1+2*g by positivity)).mp ((lt_div_iff₀ hm).mp hδ.2)
    have e1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), a.s ≠ b.s → b.s=d.s → Compare q c δ a b d (1/(100*M)) := by
      by_cases hsp : a.s ≠ b.s ∧ b.s = d.s
      · filter_upwards [hcmp ((hc _ ha _ hb _ hd).1 hsp.1 hsp.2)] with δ hh _ _
        exact hh
      · exact Eventually.of_forall (fun _ h1 h2 => (hsp ⟨h1,h2⟩).elim)
    have e2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), a.s < b.s → a.s < d.s → Compare q c δ a b d (1/6) := by
      by_cases hsp : a.s < b.s ∧ a.s < d.s
      · filter_upwards [hcmp ((hc _ ha _ hb _ hd).2 hsp.1 hsp.2)] with δ hh _ _
        exact hh
      · exact Eventually.of_forall (fun _ h1 h2 => (hsp ⟨h1,h2⟩).elim)
    filter_upwards [hcmp g1,ge,e1,e2] with δ h1 h2 h3 h4 _ _ _
    exact ⟨⟨g,g0,h1,h2⟩,h3,h4⟩
  have h3 : Set.Ioo (0:ℝ) (min 1 (1/1000/M)) ∈ 𝓝[>] (0:ℝ) :=
    Ioo_mem_nhdsGT (lt_min one_pos (by positivity))
  obtain ⟨δ,hδ,h1,h2⟩ := ((eventually_mem_set.mpr h3).and (h1.and h2)).exists
  have h4 := lt_min_iff.mp hδ.2
  exact ⟨c,δ,hδ.1,h4.1.le,(lt_div_iff₀ hm |>.mp h4.2).le,h1,h2⟩

lemma Ray.step (hδ : 0 < δ) (h1 : δ ≤ 1) (h : a.i < b.i) :
    b.W δ ≤ δ * a.W δ := by
  unfold Ray.W
  calc δ^(b.i+1) ≤ δ^(a.i+1+1) := pow_le_pow_of_le_one hδ.le h1 (by omega)
       _ = _ := by rw [pow_succ]; ring
lemma Ray.weak (hδ : 0 < δ) (h1 : δ ≤ 1) (h : a.i ≤ b.i) :
    b.W δ ≤ a.W δ := pow_le_pow_of_le_one hδ.le h1 (by omega)

variable {z : Plane}
def Expensive (q : ℕ) (c : ι → ℝ) (δ : ℝ) (z : Plane) (a : Ray ι) :=
  a.live q c δ z ∧ 1/4 ≤ a.V c δ z

lemma general_bd (hI : Config I N c₀) (hq : 0<q) (hδ : 0<δ) (ha : a ∈ I)
    (h : Expensive q c δ z a) :
    a.W δ /4 ≤ |a.d c δ z| ∧ |a.d c δ z| ≤ a.W δ * ((9:ℝ)^N*q^2) := by
  obtain ⟨_,_,_,h1,h2⟩ := a.live_bd hq hδ h.1
  have hw : 0 < a.W δ := pow_pos hδ _
  refine ⟨h2 h.2,h1.trans ?_⟩
  rw [mul_assoc]
  gcongr
  · norm_num
  · exact (hI.sp _ ha).le
  · nlinarith [sq_nonneg (q:ℝ)]

lemma higher_impossible (a b d : Ray ι) (hδ : 0<δ) (h1 : δ ≤ 1) (hm : 0<M)
    (h : tuned3 q M c δ a b d) (ha : Expensive q c δ z a) (hb : Expensive q c δ z b)
    (hd : Expensive q c δ z d) (hda : d.i < a.i) (hdb : d.i < b.i)
    (hA : |a.d c δ z| ≤ a.W δ * M) (hB : |b.d c δ z| ≤ b.W δ * M)
    (hD : d.W δ /4 ≤ |d.d c δ z|) : False := by
  obtain ⟨g,hg,hc,hg'⟩ := h.1
  have hw : 0 < d.W δ := pow_pos hδ _
  have h2 := hA.trans (mul_le_mul_of_nonneg_right (Ray.step hδ h1 hda) hm.le)
  have h3 := hB.trans (mul_le_mul_of_nonneg_right (Ray.step hδ h1 hdb) hm.le)
  have h4 := (abs_sub _ _).trans (add_le_add h2 h3)
  have h5 := (hc z ha.1 hb.1 hd.1).trans (mul_le_mul_of_nonneg_left h4 hg.le)
  have h6 : |d.d c δ z| ≤ |b.d c δ z| + |b.d c δ z-d.d c δ z| := by
    simpa using abs_sub (b.d c δ z) (b.d c δ z - d.d c δ z)
  linarith only [h3,h5,h6,hD,mul_lt_mul_of_pos_right hg' hw]

lemma same_sign {b d : Ray ι} (hδ : 0<δ) (hb : Expensive q c δ z b) (hd : Expensive q c δ z d)
    (h : |b.d c δ z-d.d c δ z| < |b.d c δ z|) : b.p = d.p := by
  have e : ∀ l : Ray ι, Expensive q c δ z l → 0 ≤ l.W δ * 9^l.s * l.V c δ z ∧
      l.d c δ z = l.W δ * 9^l.s * l.V c δ z * sgn l.p := by
    intro l hl
    have h1 : 0 < l.V c δ z := by linarith [hl.2]
    have h2 : 0 < l.W δ := pow_pos hδ _
    refine ⟨by positivity,?_⟩
    have he : l.d c δ z = l.om δ * l.V c δ z := (mul_div_cancel₀ _ (l.om_ne hδ)).symm
    rw [he,Ray.om]; ring
  obtain ⟨h1,e1⟩ := e b hb
  obtain ⟨h2,e2⟩ := e d hd
  rw [e1,e2] at h
  cases he : b.p <;> cases he' : d.p <;> try rfl
  all_goals simp only [he,he',sgn] at h
  all_goals norm_num [abs_of_nonneg h1] at h
  all_goals linarith [abs_lt.mp h]
end P.Speeds
end

/-! ## Charging a probe and double counting over all probes -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {ι : Type} [Fintype ι] {I : Finset (Ray ι)} {N q : ℕ} {c₀ c : ι → ℝ} {a b d : Ray ι}
  {δ M : ℝ} {z : Plane}

lemma tuned_equal (h : Tuned I q M c δ) (hm : 0 < M)
    (ha : Expensive q c δ z a) (hb : Expensive q c δ z b) (hd : Expensive q c δ z d)
    (hA : |a.d c δ z| ≤ a.W δ * M) (hB : |b.d c δ z| ≤ b.W δ * M)
    (hD : |d.d c δ z| ≤ d.W δ * M) (hB' : b.W δ /4 ≤ |b.d c δ z|)
    (hD' : d.W δ /4 ≤ |d.d c δ z|)
    (hba : b.i ≤ a.i) (hbd : b.i ≤ d.i)
    (hc : Compare q c δ a b d (1/(100*M))) : b.i = d.i ∧ b.p = d.p := by
  have h0 := h.h0
  have hw : 0 < b.W δ := pow_pos h0 _
  have h1 := hA.trans (mul_le_mul_of_nonneg_right (Ray.weak h0 h.h1 hba) hm.le)
  have h2 := (abs_sub _ _).trans (add_le_add h1 hB)
  have h3 := (hc z ha.1 hb.1 hd.1).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have e : 1/(100*M) * (b.W δ*M + b.W δ*M) = b.W δ/50 := by field_simp; ring
  rw [e] at h3
  refine ⟨?_,same_sign h0 hb hd (by linarith only [h3,hB',hw])⟩
  by_contra hn
  have h4 := hD.trans (mul_le_mul_of_nonneg_right (Ray.step h0 h.h1 (lt_of_le_of_ne hbd hn)) hm.le)
  have h5 : |b.d c δ z| ≤ |b.d c δ z - d.d c δ z| + |d.d c δ z| := by
    simpa using abs_add_le (b.d c δ z-d.d c δ z) (d.d c δ z)
  linarith only [h3,h4,h5,hB',hw,mul_le_mul_of_nonneg_right h.hm hw.le]

lemma tuned_later (h : Tuned I q M c δ) (hq : 0<q)
    (ha : Expensive q c δ z a) (hb : Expensive q c δ z b) (hd : Expensive q c δ z d)
    (hB : |b.d c δ z| ≤ b.W δ * M) (hm : 0<M)
    (hda : d.i ≤ a.i) (hdb : d.i ≤ b.i)
    (hc : Compare q c δ a b d (1/6)) :
    (9:ℝ)^d.s*d.r q c δ z ≤ 7/6*(if b.i = d.i then 9^b.s*b.r q c δ z else 1/200) + 1/6*9^a.s := by
  have h0 := h.h0
  have hw : 0 < d.W δ := pow_pos h0 _
  let R := d.W δ * ((q:ℝ)^2/4)
  have hR : 0<R := by unfold R; positivity
  have hA' := (a.live_bd hq h0 ha.1).2.2.2.1
  have hA : |a.d c δ z| ≤ R*9^a.s := by
    unfold R
    rw [mul_right_comm]
    refine hA'.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Ray.weak h0 h.h1 hda) (by positivity)) (by positivity)
  have hB' : |b.d c δ z| ≤ R * (if b.i = d.i then 9^b.s*b.r q c δ z else 1/200) := by
    split_ifs with he
    · have e : d.W δ = b.W δ := by simp only [Ray.W,he]
      unfold R; rw [e]
      exact (b.live_bd hq h0 hb.1).2.2.1.le
    have h1 := hB.trans (mul_le_mul_of_nonneg_right (Ray.step h0 h.h1 (lt_of_le_of_ne hdb (Ne.symm he))) hm.le)
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h2 : (1:ℝ) ≤ (q:ℝ)^2 := by nlinarith
    unfold R
    linarith only [h1,mul_le_mul_of_nonneg_right h.hm hw.le,mul_le_mul_of_nonneg_left h2 hw.le,hw]
  have h1 := hc z ha.1 hb.1 hd.1
  have h2 := abs_sub (a.d c δ z) (b.d c δ z)
  have h3 : |d.d c δ z| ≤ |b.d c δ z| + |b.d c δ z-d.d c δ z| := by
    simpa using abs_sub (b.d c δ z) (b.d c δ z - d.d c δ z)
  have h4 : |d.d c δ z| = R*(9^d.s*d.r q c δ z) := (d.live_bd hq h0 hd.1).2.2.1
  apply le_of_mul_le_mul_left _ hR
  linarith only [h1,h2,h3,h4,hA,hB']

set_option maxHeartbeats 500000 in
lemma probe_sum (hI : Config I N c₀) (hq : 0 < q) (h : Tuned I q ((9:ℝ)^N*q^2) c δ)
    (z : Plane) (Z : Finset (Ray ι)) (hZ : ∀ a ∈ Z, a ∈ I ∧ Expensive q c δ z a) :
    ∑ a ∈ Z, cost (a.r q c δ z) ≤ 13/6 := by
  let M := (9:ℝ)^N*q^2
  have hm : 0<M := by unfold M; positivity
  have bd := fun a ha => general_bd hI hq h.h0 (hZ a ha).1 (hZ a ha).2
  have hu : ∀ a ∈ Z, ∀ b ∈ Z, a.w = b.w → a=b :=
    fun a ha b hb => h.uniq _ (hZ a ha).1 _ (hZ b hb).1 z (hZ a ha).2.1 (hZ b hb).2.1
  have ts : ∀ a ∈ Z, ∀ b ∈ Z, ∀ d ∈ Z, a ≠ b → a ≠ d → b ≠ d → tuned3 q M c δ a b d := by
    intro a ha b hb d hd hab had hbd
    exact h.trip _ (hZ a ha).1 _ (hZ b hb).1 _ (hZ d hd).1 (mt (hu a ha b hb) hab)
      (mt (hu a ha d hd) had) (mt (hu b hb d hd) hbd)
  have high : ∀ d ∈ Z, ∀ a ∈ Z, ∀ b ∈ Z, d.i<a.i → d.i<b.i → a=b := by
    intro d hd a ha b hb h1 h2
    by_contra hn
    have h3 : a ≠ d := fun he => by rw [he] at h1; omega
    have h4 : b ≠ d := fun he => by rw [he] at h2; omega
    exact higher_impossible a b d h.h0 h.h1 hm (ts a ha b hb d hd hn h3 h4)
      (hZ a ha).2 (hZ b hb).2 (hZ d hd).2 h1 h2 (bd a ha).2 (bd b hb).2 (bd d hd).1
  have eq : ∀ a ∈ Z, ∀ b ∈ Z, ∀ d ∈ Z, a.s ≠ b.s → b.s=d.s → b.i ≤ d.i →
      b.i=d.i ∧ b.p=d.p := by
    intro a ha b hb d hd h1 h2 h3
    by_cases he : b=d
    · simp [he]
    have h4 : b.i ≤ a.i := by
      by_contra! hlt
      exact he (high a ha b hb d hd hlt (hlt.trans_le h3))
    have h5 := ts a ha b hb d hd (fun hh => h1 (congrArg Ray.s hh))
      (fun hh => h1 ((congrArg Ray.s hh).trans h2.symm)) he
    exact tuned_equal h hm (hZ a ha).2 (hZ b hb).2 (hZ d hd).2 (bd a ha).2 (bd b hb).2
      (bd d hd).2 (bd b hb).1 (bd d hd).1 h4 h3 (h5.2.1 h1 h2)
  apply sum_expensive Z Ray.i Ray.s Ray.p Ray.t _ _ _ high
  · intro a ha b hb d hd h1 h2
    rcases le_total b.i d.i with h3|h3
    · exact eq a ha b hb d hd h1 h2 h3
    · obtain ⟨e1,e2⟩ := eq a ha d hd b hb (h2 ▸ h1) h2.symm h3
      exact ⟨e1.symm,e2.symm⟩
  · intro a ha b hb d hd h1 h2 h3 h4
    apply tuned_later h hq (hZ a ha).2 (hZ b hb).2 (hZ d hd).2 (bd b hb).2 hm h3 h4
    by_cases he : b=d
    · subst d
      intro z _ _ _
      rw [sub_self,abs_zero]; positivity
    exact (ts a ha b hb d hd (fun hh => h1.ne (congrArg Ray.s hh))
      (fun hh => h2.ne (congrArg Ray.s hh)) he).2.2 h1 h2
  · intro a ha
    have hx := a.live_bd hq h.h0 (hZ a ha).2.1
    exact ⟨hx.1,hx.2.1⟩
  · intro a ha b hb h1 h2 h3 h4
    exact hu a ha b hb ((hI.same _ (hZ a ha).1 _ (hZ b hb).1).mp (by simp [Ray.key,h1,h2,h3,h4]))

lemma budget (hI : Config I N c₀) (hq : 0 < q) (h : Tuned I q ((9:ℝ)^N*q^2) c δ) (z : Plane) :
    ∃ F : Ray ι → Finset ℕ, (∀ a ∈ I, Covers q (a.sites c δ) z (F a)) ∧
      (∑ a ∈ I, (#(F a):ℝ)) ≤ #(I.image Ray.key) + 13/6*(q:ℝ) := by
  let S := I.filter fun a => a.live q c δ z
  let Z := S.filter fun a => ¬ a.V c δ z < 1/4
  have hS : #S ≤ #(I.image Ray.key) := by
    apply card_le_card_of_injOn Ray.key (fun a ha => mem_image_of_mem _ (mem_filter.mp ha).1)
    intro a ha b hb hk
    obtain ⟨ha',ha''⟩ := mem_filter.mp ha
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb
    exact h.uniq _ ha' _ hb' _ ha'' hb'' ((hI.same _ ha' _ hb').mp hk)
  have hZ := probe_sum hI hq h z Z (by
    intro a ha
    obtain ⟨ha',hn⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp ha').1,(mem_filter.mp ha').2,le_of_not_gt hn⟩)
  have he (a : Ray ι) : ∃ M, Covers q (a.sites c δ) z M ∧
      (#M:ℝ) ≤ if a.live q c δ z then 1 + (if a.V c δ z < 1/4 then 0 else q*cost (a.r q c δ z)) else 0 := by
    by_cases ha : a.live q c δ z
    · rw [if_pos ha]; exact (a.mark_live hq h.h0 ha).2.2.2
    rw [if_neg ha]
    refine ⟨∅,?_,by simp⟩
    intro T ht hh
    exact (ha (convexHull_mono (Finset.coe_subset.mpr (image_subset_image ht)) hh)).elim
  choose F hF hB using he
  refine ⟨F,fun a _ => hF a,?_⟩
  have h1 := sum_le_sum (s:=I) (fun a _ => hB a)
  rw [←sum_filter] at h1
  change (∑ a ∈ I, (#(F a):ℝ)) ≤ ∑ a ∈ S, (1 + (if a.V c δ z < 1/4 then 0 else q * cost (a.r q c δ z))) at h1
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul,mul_one] at h1
  have h2 : (#S:ℝ) ≤ #(I.image Ray.key) := by exact_mod_cast hS
  have h3 := mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α:=ℝ) q)
  unfold Z at h3
  rw [mul_sum,sum_filter] at h3
  simp only [ite_not] at h3
  linarith

lemma box_bound (hI : Config I N c₀) (hq : 0 < q) {n k : ℕ} {ε : ℝ} (he : 0 < ε) (hw : Works k ε)
    (hP : ∀ c δ, ∃ P : Finset Plane, #P ≤ n ∧ ∀ a ∈ I, ∀ t ∈ range q, a.sites c δ t ∈ P)
    (hsmall : ε*n < (q:ℝ)/2) :
    (#I:ℝ)*((q:ℝ)/2) ≤ k*((#(I.image Ray.key):ℝ)+13/6*(q:ℝ)) := by
  obtain ⟨c,δ,h⟩ := get_tuned hI hq (show (0:ℝ)<9^N*q^2 by positivity)
  obtain ⟨P,hcard,hmem⟩ := hP c δ
  obtain ⟨Q,hQ,hnet⟩ := hw P
  choose F hF hB using budget hI hq h
  have per : ∀ a ∈ I, (q:ℝ)/2 ≤ ∑ z ∈ Q, (#(F z a):ℝ) := by
    intro a ha
    let U := Q.biUnion fun z => F z a
    let T := range q \ U
    have h1 := card_biUnion_le (s:=Q) (t:=fun z => F z a)
    have h2 : q ≤ #T + ∑ z ∈ Q, #(F z a) := by
      have h3 : q - #U ≤ #T := by simpa [T] using le_card_sdiff U (range q)
      change #U ≤ _ at h1
      omega
    have h3 : (q:ℝ) ≤ #T + ∑ z ∈ Q, (#(F z a):ℝ) := by exact_mod_cast h2
    by_contra! hn
    let C := convexHull ℝ (↑(T.image (a.sites c δ)) : Set Plane)
    have hs : T.image (a.sites c δ) ⊆ P.filter (· ∈ C) := by
      intro t ht
      refine mem_filter.mpr ⟨?_,subset_convexHull ℝ _ (mem_coe.mpr ht)⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact hmem _ ha _ (mem_sdiff.mp hi).1
    have hinj : Function.Injective (a.sites c δ) := by
      intro i j heq
      have hh := congrArg (fun p : Plane => p 0) heq
      change (i:ℝ)=(j:ℝ) at hh; exact_mod_cast hh
    have hc := card_le_card hs
    rw [card_image_of_injective _ hinj] at hc
    obtain ⟨z,hz,hzc⟩ := hnet C (convex_convexHull ℝ _) (by
      calc ε*(#P:ℝ) ≤ ε*n := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) he.le
       _ < #T := by linarith
       _ ≤ _ := by exact_mod_cast hc)
    obtain ⟨i,hi,him⟩ := hF z _ ha T sdiff_subset hzc
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨z,hz,him⟩)
  have hh := sum_le_sum per
  rw [sum_const,nsmul_eq_mul,sum_comm] at hh
  have hB' := sum_le_sum (s:=Q) (fun z _ => hB z)
  rw [sum_const,nsmul_eq_mul] at hB'
  exact (hh.trans hB').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (by positivity))
end P.Speeds
end

/-! ## Two time coordinates and noncollinearity of the directions -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
def pairs (m : ℕ) : Finset (Fin (m+1) × Fin (m+1)) :=
  univ.filter fun p => 0 < p.1 ∧ p.1 < p.2

lemma card_pairs (m : ℕ) : 2 * #(pairs m) = m * (m - 1) := by
  have h : #(pairs m) = ∑ v : Fin (m+1), ((v : ℕ) - 1) := by
    rw [pairs, card_filter, ← univ_product_univ, sum_product_right]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    have : (univ.filter fun u : Fin (m+1) => 0 < u ∧ u < v) = Ioo 0 v := by ext u; simp
    rw [this, Fin.card_Ioo]
    simp
  rw [h, Fin.sum_univ_eq_sum_range (fun i => i - 1) (m+1), sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.zero_sub, add_zero]
  rw [mul_comm, sum_range_id_mul_two]

abbrev Ax (m : ℕ) := Option (Fin (m+1))
abbrev Pr (m : ℕ) := Fin (m+1) × Fin (m+1)
abbrev Kind (m : ℕ) := ℕ × Pr m × Bool × Bool

variable {m N : ℕ}
def kinds (m N : ℕ) : Finset (Kind m) := range N ×ˢ pairs m ×ˢ univ ×ˢ univ

lemma mem_ks {k : Kind m} (hk : k ∈ kinds m N) :
    k.1 < N ∧ 0 < k.2.1.1 ∧ k.2.1.1 < k.2.1.2 := by simpa [kinds,pairs] using hk

lemma num_ks (m N : ℕ) : #(kinds m N) = 2*N*m*(m-1) := by
  have h := card_pairs m
  simp only [kinds,card_product, card_range,card_univ,Fintype.card_bool]
  rw [mul_assoc (2*N),←h]; ring

def stepN (N : ℕ) (k : Kind m) : Ax m → ℕ
  | none => 9^(N-1-k.1)
  | some j => if j=k.2.1.1 ∨ j=k.2.1.2 then 3^k.1 else 0
def posDir (k : Kind m) : Ax m → Bool
  | none => true
  | some j => if j=k.2.1.1 then k.2.2.2 else (k.2.2.1 == k.2.2.2)
def dir (N : ℕ) (k : Kind m) (u : Ax m) : ℝ := sgn (posDir k u) * stepN N k u
lemma dir_none (k : Kind m) : dir N k none = low N k.1 := by simp [dir,sgn,posDir,stepN,low]
lemma dir_left (k : Kind m) : dir N k (some k.2.1.1) = sgn k.2.2.2 * 3^k.1 := by
  simp [dir,posDir,stepN]
lemma dir_right {k : Kind m} (hk : k ∈ kinds m N) :
    dir N k (some k.2.1.2) = sgn (k.2.2.1 == k.2.2.2) * 3^k.1 := by
  simp [dir,posDir,stepN,(mem_ks hk).2.2.ne']
lemma dir_abs (k : Kind m) (u : Fin (m+1)) :
    |dir N k (some u)| = if u=k.2.1.1 ∨ u=k.2.1.2 then (3:ℝ)^k.1 else 0 := by
  rw [dir,abs_mul,sgn_abs,one_mul,abs_of_nonneg (Nat.cast_nonneg _),stepN]
  split_ifs <;> simp
lemma dir_le (k : Kind m) (u : Fin (m+1)) : |dir N k (some u)| ≤ 3^k.1 := by
  rw [dir_abs]; split_ifs <;> first | exact le_rfl | positivity
lemma dir_sq (k : Kind m) {j : Fin (m+1)} :
    (dir N k (some j))^2 = if j=k.2.1.1 ∨ j=k.2.1.2 then (9:ℝ)^k.1 else 0 := by
  rw [←sq_abs, dir_abs]
  split_ifs
  · rw [←pow_mul,mul_comm k.1,pow_mul]; norm_num
  · norm_num

lemma dir_norm {k : Kind m} (hk : k ∈ kinds m N) :
    dir N k ⬝ᵥ dir N k = (low N k.1)^2 + 2*9^k.1 := by
  have h := (mem_ks hk).2.2.ne
  have he (u : Ax m) :
      dir N k u * dir N k u = (if u = none then (low N k.1)^2 else 0) +
        (if u = some k.2.1.1 then (9:ℝ)^k.1 else 0) + (if u = some k.2.1.2 then (9:ℝ)^k.1 else 0) := by
    rw [← sq]
    cases u with
    | none => simp [dir_none]
    | some u =>
      rw [dir_sq]
      by_cases hu : u = k.2.1.1
      · subst u; simp [h]
      · simp [hu]
  rw [dotProduct]
  simp_rw [he]
  simp [sum_add_distrib,two_mul,add_assoc]

lemma low_inj {s t : ℕ} (hs : s<N) (ht : t<N) (e : low N s=low N t) : s=t := by
  have h1 : 0 < low N s := by unfold low; positivity
  rcases lt_trichotomy s t with h | h | h
  · linarith [low_sep ht h]
  · exact h
  · linarith [low_sep hs h]

lemma dir_inj {k l : Kind m} (hk : k ∈ kinds m N) (hl : l ∈ kinds m N)
    (e : dir N k = dir N l) : k=l := by
  have hs : k.1=l.1 := low_inj (mem_ks hk).1 (mem_ks hl).1
    (by rw [←dir_none k, ←dir_none l, e])
  have hp : ∀ j : Fin (m+1), j=k.2.1.1 ∨ j=k.2.1.2 → j=l.2.1.1 ∨ j=l.2.1.2 := by
    intro j hj
    by_contra hn
    have h := congrArg abs (congrFun e (some j))
    rw [dir_abs,dir_abs,if_pos hj,if_neg hn] at h
    exact (by positivity : (0:ℝ)<3^k.1).ne' h
  have hl1 := (mem_ks hk).2.2
  have hl2 := (mem_ks hl).2.2
  have hj : k.2.1 = l.2.1 := by
    apply Prod.ext <;> rcases hp _ (Or.inl rfl) with h1|h1 <;>
      rcases hp _ (Or.inr rfl) with h2|h2 <;> omega
  have h1 := dir_left (N:=N) k
  have h2 := dir_right hk
  rw [e,hj,dir_left,hs] at h1
  rw [e,hj,dir_right hl,hs] at h2
  have h3 : (3:ℝ)^l.1 ≠ 0 := by positivity
  have h4 := mul_right_cancel₀ h3 h1
  have h5 := mul_right_cancel₀ h3 h2
  refine Prod.ext hs (Prod.ext hj ?_)
  generalize k.2.2 = a at h4 h5 ⊢
  generalize l.2.2 = b at h4 h5 ⊢
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [sgn] at *

lemma sphere_not_mid {E : Type} [Fintype E] {A B C : E → ℝ} (hab : A ≠ B)
    (he : A ⬝ᵥ A = B ⬝ᵥ B) (hf : A ⬝ᵥ A = C ⬝ᵥ C) {r : ℝ} (h0 : 0 < r) (h1 : r<1)
    (hc : ∀ i, C i = (1-r)*A i+r*B i) : False := by
  have hC : C = (1-r) • A + r • B := funext hc
  have h2 : (A-B) ⬝ᵥ (A-B) ≠ 0 := fun e => hab (sub_eq_zero.mp (dotProduct_self_eq_zero.mp e))
  have eq : C ⬝ᵥ C = (1-r)*(A ⬝ᵥ A) + r*(B ⬝ᵥ B) - r*(1-r)*((A-B) ⬝ᵥ (A-B)) := by
    rw [hC]
    simp only [dotProduct_add,add_dotProduct,dotProduct_sub,sub_dotProduct,smul_dotProduct,dotProduct_smul,
      smul_eq_mul]
    ring
  rw [←he,←hf] at eq
  have h3 : r*(1-r)*((A-B) ⬝ᵥ (A-B)) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero h0.ne' (sub_pos.mpr h1).ne') h2 h3

lemma mid_order {k l d : Kind m} (hk : k ∈ kinds m N) (hl : l ∈ kinds m N) (hd : d ∈ kinds m N)
    (hab : dir N k ≠ dir N l) (ho : k.1 ≤ l.1) {r : ℝ} (h0 : 0<r) (h1 : r<1)
    (hc : ∀ u, dir N d u = (1-r)*dir N k u + r*dir N l u) : False := by
  have e := hc none
  rw [dir_none,dir_none,dir_none] at e
  rcases ho.eq_or_lt with h|h
  · rw [h] at e
    have he := low_inj (mem_ks hd).1 (mem_ks hl).1 (show low N d.1 = low N l.1 by linarith)
    exact sphere_not_mid hab (by rw [dir_norm hk,dir_norm hl,h])
      (C:=dir N d) (by rw [dir_norm hk,dir_norm hd,h,he]) h0 h1 hc
  have hA : 0 < low N k.1 := by unfold low; positivity
  have hB : 0 < low N l.1 := by unfold low; positivity
  have hC : 0 < low N d.1 := by unfold low; positivity
  have h2 : low N l.1 < low N k.1 := by linarith [low_sep (mem_ks hl).1 h]
  have h3 : low N d.1 < low N k.1 := by nlinarith
  have h4 : low N l.1 < low N d.1 := by nlinarith
  have h5 : k.1<d.1 := by
    rcases lt_trichotomy k.1 d.1 with h5 | h5 | h5
    · exact h5
    · rw [h5] at h3; exact (lt_irrefl _ h3).elim
    · linarith [low_sep (mem_ks hk).1 h5]
  have h6 : d.1<l.1 := by
    rcases lt_trichotomy d.1 l.1 with h6 | h6 | h6
    · exact h6
    · rw [h6] at h4; exact (lt_irrefl _ h4).elim
    · linarith [low_sep (mem_ks hd).1 h6]
  have hr : 1/2 < r := by
    have hs := low_sep (mem_ks hd).1 h5
    nlinarith [mul_pos h0 hB]
  let j := l.2.1.1
  have h7 : r*3^l.1 ≤ 3^d.1+(1-r)*3^k.1 := by
    have ee : r*dir N l (some j) = dir N d (some j)-(1-r)*dir N k (some j) := by
      linarith [hc (some j)]
    have hsub := abs_sub (dir N d (some j)) ((1-r)*dir N k (some j))
    rw [←ee,abs_mul,abs_of_pos h0, dir_abs, if_pos (Or.inl rfl : j=l.2.1.1 ∨ j=l.2.1.2),
      abs_mul,abs_of_pos (sub_pos.mpr h1)] at hsub
    refine hsub.trans (add_le_add (dir_le d j) (mul_le_mul_of_nonneg_left (dir_le k j) (by linarith)))
  have h8 : (3:ℝ)^d.1 * 3 ≤ 3^l.1 := by rw [←pow_succ]; exact pow_le_pow_right₀ (by norm_num) h6
  have h9 : (3:ℝ)^k.1 ≤ 3^d.1 := pow_le_pow_right₀ (by norm_num) h5.le
  nlinarith only [h7, mul_le_mul_of_nonneg_left h8 h0.le, mul_le_mul_of_nonneg_left h9 (sub_pos.mpr h1).le,
    mul_lt_mul_of_pos_right hr (show (0:ℝ)<3^d.1 by positivity)]

lemma dir_mid {k l d : Kind m} (hk : k ∈ kinds m N) (hl : l ∈ kinds m N) (hd : d ∈ kinds m N)
    (hab : dir N k ≠ dir N l) {r : ℝ} (h0 : 0<r) (h1 : r<1)
    (hc : ∀ u, dir N d u = (1-r)*dir N k u + r*dir N l u) : False := by
  rcases le_total k.1 l.1 with h|h
  · exact mid_order hk hl hd hab h h0 h1 hc
  exact mid_order hl hk hd hab.symm h (sub_pos.mpr h1) (by linarith) (fun u => by linarith [hc u])

lemma dir_indep {k l d : Kind m} (hk : k ∈ kinds m N) (hl : l ∈ kinds m N) (hd : d ∈ kinds m N)
    (hab : dir N k ≠ dir N l) (had : dir N k ≠ dir N d) (hbd : dir N l ≠ dir N d) (r : ℝ) :
    dir N k - dir N d ≠ r • (dir N k - dir N l) := by
  intro e
  have ee (u) : dir N k u - dir N d u = r*(dir N k u - dir N l u) := congrFun e u
  rcases lt_trichotomy r 0 with h|h|h
  · refine dir_mid hd hl hk hbd.symm (r:=(-r)/(1-r)) (by exact div_pos (by linarith) (by linarith))
      (by rw [div_lt_iff₀ (by linarith : 0 < 1-r)]; linarith) ?_
    intro u
    have hn : 1-r ≠ 0 := by linarith
    field_simp; linarith [ee u]
  · apply had; ext u; rw [h] at ee; linarith [ee u]
  · rcases lt_trichotomy r 1 with h'|h'|h'
    · exact dir_mid hk hl hd hab h h' (fun u => by linarith [ee u])
    · apply hbd; ext u; rw [h'] at ee; linarith [ee u]
    · refine dir_mid hk hd hl had (r:=1/r) (by positivity) ((div_lt_iff₀ h).mpr (by linarith)) ?_
      intro u
      field_simp; linarith [ee u]

end P.Speeds
end

/-! ## The quadratic map and the resulting family of parabolas -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {m N : ℕ}

def idx (j : Pr m) : ℕ := (Fintype.equivFin (Pr m) j).val

lemma idx_inj {j j' : Pr m} (h : idx j = idx j') : j = j' :=
  (Fintype.equivFin (Pr m)).injective (Fin.ext h)

def quad (P : Ax m → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ pairs m, δ^(idx j+1) * (P (some j.1)*P (some j.2))

def bilin (P w : Ax m → ℝ) (δ : ℝ) : ℝ :=
  ∑ j ∈ pairs m, δ^(idx j+1) * (P (some j.1)*w (some j.2)+w (some j.1)*P (some j.2))

lemma quad_line (P w : Ax m → ℝ) (δ x : ℝ) :
    quad (P+x•w) δ = quad P δ + bilin P w δ * x + quad w δ * x^2 := by
  unfold quad bilin
  rw [sum_mul,sum_mul,← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma dir_prod {k : Kind m} (hk : k ∈ kinds m N) {j : Pr m} (hj : j ∈ pairs m) (h : j≠k.2.1) :
    dir N k (some j.1)*dir N k (some j.2)=0 := by
  have h1 := (mem_ks hk).2.2
  have h2 := (mem_filter.mp hj).2.2
  by_cases e1 : j.1=k.2.1.1 ∨ j.1=k.2.1.2
  · have e2 : ¬(j.2=k.2.1.1 ∨ j.2=k.2.1.2) := by
      intro he; apply h; apply Prod.ext <;> rcases e1 with e1|e1 <;> rcases he with he|he <;> omega
    simp [dir,stepN,e2]
  · simp [dir,stepN,e1]

lemma quad_dir {k : Kind m} (hk : k ∈ kinds m N) (δ : ℝ) :
    quad (dir N k) δ = δ^(idx k.2.1+1)*9^k.1*sgn k.2.2.1 := by
  have hk' : k.2.1 ∈ pairs m := (mem_product.mp (mem_product.mp hk).2).1
  have he : sgn k.2.2.2 * sgn (k.2.2.1 == k.2.2.2) = sgn k.2.2.1 := by
    cases k.2.2.1 <;> cases k.2.2.2 <;> norm_num [sgn]
  have e : ((3:ℝ)^k.1)^2 = 9^k.1 := by rw [←pow_mul,mul_comm k.1,pow_mul]; norm_num
  unfold quad
  rw [sum_eq_single_of_mem _ hk' (fun j hj hn => by rw [dir_prod hk hj hn,mul_zero])]
  rw [dir_left,dir_right hk,←e]
  conv_rhs => rw [←he]
  ring

def make (N : ℕ) (k : Kind m) (O : Ax m → ℝ) : Ray (Ax m) where
  O := O
  w := dir N k
  i := idx k.2.1
  s := k.1
  p := k.2.2.1
  t := k.2.2.2
  A := quad O
  B := bilin O (dir N k)
  hA := by unfold quad; fun_prop
  hB := by unfold bilin; fun_prop
  a0 := by simp [quad]
  b0 := by simp [bilin]

def embY (c : Ax m → ℝ) (δ : ℝ) (P : Ax m → ℝ) := c ⬝ᵥ P + quad P δ
lemma Y_make {k : Kind m} (hk : k ∈ kinds m N) (c O : Ax m → ℝ) (δ x : ℝ) :
    (make N k O).Y c δ x = embY c δ ((make N k O).pos x) := by
  simp only [Ray.Y,make,Ray.om,Ray.W,Ray.pos,embY,quad_line,quad_dir hk,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

def family (N : ℕ) (X : Kind m → Finset (Ax m → ℝ)) : Finset (Ray (Ax m)) :=
  (kinds m N).biUnion fun k => (X k).image (make N k)

lemma fam_mem {X : Kind m → Finset (Ax m → ℝ)} {a : Ray (Ax m)} (h : a ∈ family N X) :
    ∃ k ∈ kinds m N, ∃ O ∈ X k, make N k O = a := by
  obtain ⟨k,hk,hl⟩ := mem_biUnion.mp h
  exact ⟨k,hk,mem_image.mp hl⟩

lemma fam_card (N : ℕ) (X : Kind m → Finset (Ax m → ℝ)) :
    #(family N X) = ∑ k ∈ kinds m N, #(X k) := by
  unfold family
  rw [card_biUnion]
  · exact sum_congr rfl fun k _ => card_image_of_injective _ (fun _ _ h => congrArg Ray.O h)
  · intro k hk l hl hn
    apply disjoint_left.mpr
    intro a h1 h2
    obtain ⟨o,_,rfl⟩ := mem_image.mp h1
    obtain ⟨o',_,he⟩ := mem_image.mp h2
    exact hn (dir_inj hk hl (congrArg Ray.w he.symm))

def code (k : Kind m) := (idx k.2.1,k.1,k.2.2.1,k.2.2.2)
lemma code_inj : Function.Injective (code (m:=m)) := by
  intro k l h
  simp only [code,Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext (idx_inj h.1) (Prod.ext h.2.2.1 h.2.2.2))

lemma fam_key (N : ℕ) (X : Kind m → Finset (Ax m → ℝ)) :
    #((family N X).image Ray.key) ≤ 2*N*m*(m-1) := by
  rw [←num_ks]
  refine (card_le_card (t:=(kinds m N).image code) ?_).trans card_image_le
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨k,hk,O,_,rfl⟩ := fam_mem hb
  exact mem_image.mpr ⟨k,hk,rfl⟩

def center (m : ℕ) (u : Ax m) : ℝ := if u=none then 1 else 0
lemma fam_config (N : ℕ) (X : Kind m → Finset (Ax m → ℝ)) :
    Config (family N X) N (center m) := by
  constructor
  · intro a ha
    obtain ⟨k,hk,O,_,rfl⟩ := fam_mem ha
    exact (mem_ks hk).1
  · intro a ha
    obtain ⟨k,hk,O,_,rfl⟩ := fam_mem ha
    change center m ⬝ᵥ dir N k = low N k.1
    simp [center,dotProduct,dir_none]
  · intro a ha b hb
    obtain ⟨k,hk,O,_,rfl⟩ := fam_mem ha
    obtain ⟨l,hl,P,_,rfl⟩ := fam_mem hb
    change code k = code l ↔ dir N k = dir N l
    exact ⟨fun h => congrArg (dir N) (code_inj h), fun h => congrArg code (dir_inj hk hl h)⟩
  · intro a ha b hb
    obtain ⟨k,hk,O,_,rfl⟩ := fam_mem ha
    obtain ⟨l,hl,P,_,rfl⟩ := fam_mem hb
    change dir N k=dir N l → O=P → _
    intro h1 h2
    rw [dir_inj hk hl h1,h2]
  · intro a ha b hb d hd
    obtain ⟨k,hk,O,_,rfl⟩ := fam_mem ha
    obtain ⟨l,hl,P,_,rfl⟩ := fam_mem hb
    obtain ⟨j,hj,R,_,rfl⟩ := fam_mem hd
    exact dir_indep hk hl hj
  · intro a ha b hb
    obtain ⟨k,hk,O,_,rfl⟩ := fam_mem ha
    obtain ⟨l,hl,P,_,rfl⟩ := fam_mem hb
    intro x he c δ
    rw [Y_make hk,Y_make hl,he]
end P.Speeds
end

/-! ## Counting and realizing full lines in the product box -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {m N q H G L : ℕ}

def box (D : Ax m → ℕ) := Fintype.piFinset fun u : Ax m => range (D u)
def dims (m H G L : ℕ) : Ax m → ℕ
  | none => H
  | some j => if j=0 then L else G
def shrink (D : Ax m → ℕ) (N q : ℕ) (k : Kind m) (u : Ax m) : ℕ :=
  D u - q * stepN N k u
def orig (N q : ℕ) (k : Kind m) (g : Ax m → ℕ) (u : Ax m) : ℝ :=
  (g u : ℝ) + if posDir k u then 0 else (q:ℝ)*stepN N k u
def bases (D : Ax m → ℕ) (N q : ℕ) (k : Kind m) : Finset (Ax m → ℝ) :=
  (box (shrink D N q k)).image (orig N q k)

lemma bcard (D : Ax m → ℕ) : #(box D) = ∏ u, D u := by simp [box,Fintype.card_piFinset]
lemma dprod (m H G L : ℕ) : (∏ u, dims m H G L u) = H*L*G^m := by
  rw [Fintype.prod_option,Fin.prod_univ_succ]
  simp [dims,mul_assoc]
lemma ocard (D : Ax m → ℕ) (N q : ℕ) (k : Kind m) :
    #(bases D N q k) = ∏ u, shrink D N q k u := by
  have hi : Function.Injective (orig N q k) := by
    intro g f he
    ext u
    have h := congrFun he u
    unfold orig at h
    exact_mod_cast add_right_cancel h
  rw [bases, card_image_of_injective _ hi, bcard]

lemma inside {d s a t q : ℕ} (hb : a < d - q*s) (ht : t < q) (p : Bool) :
    ∃ z : ℕ, z < d ∧ (z:ℝ) = ((a:ℝ) + if p then 0 else (q:ℝ)*s) + t*(sgn p*s) := by
  have h1 := Nat.mul_le_mul_right s ht.le
  cases p
  · refine ⟨a+q*s-t*s,by omega,?_⟩
    rw [Nat.cast_sub (by omega : t*s ≤ a+q*s)]
    simp [sgn]; ring
  · refine ⟨a+t*s,by omega,?_⟩
    simp [sgn]

lemma sites_in (D : Ax m → ℕ) (N q : ℕ) (c : Ax m → ℝ) (δ : ℝ) :
    ∃ P : Finset Plane, #P ≤ q * ∏ u, D u ∧
      ∀ a ∈ family N (bases D N q), ∀ t ∈ range q, a.sites c δ t ∈ P := by
  let F := fun w : ℕ × (Ax m → ℕ) => pt w.1 (embY c δ (fun u => w.2 u))
  refine ⟨(range q ×ˢ box D).image F,card_image_le.trans ?_,?_⟩
  · rw [card_product,card_range,bcard]
  intro a ha t ht
  obtain ⟨k,hk,O,hO,rfl⟩ := fam_mem ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hO
  have e (u : Ax m) := inside (d:=D u) (s:=stepN N k u) (a:=g u)
    (mem_range.mp (Fintype.mem_piFinset.mp hg u)) (mem_range.mp ht) (posDir k u)
  choose f hf he using e
  refine mem_image.mpr ⟨(t,f),mem_product.mpr ⟨ht,Fintype.mem_piFinset.mpr fun u => mem_range.mpr (hf u)⟩,?_⟩
  have eq : (fun u => (f u:ℝ)) = (make N k (orig N q k g)).pos t := funext he
  change pt t (embY c δ (fun u => f u)) = pt t ((make N k (orig N q k g)).Y c δ t)
  rw [Y_make hk,eq]

lemma width {k : Kind m} (hk : k ∈ kinds m N) (q H G L : ℕ) :
    #(bases (dims m H G L) N q k) * H * G^2 =
      (H*L*G^m) * (H - q*9^(N-1-k.1)) * (G-q*3^k.1)^2 := by
  let D := dims m H G L
  let f := fun (R : ℕ) (u : Ax m) => if u=none then R else 1
  let g := fun (R : ℕ) (u : Ax m) => if u=some k.2.1.1 ∨ u=some k.2.1.2 then R else 1
  have hf (R : ℕ) : (∏ u, f R u) = R := by simp [f]
  have hg (R : ℕ) : (∏ u, g R u) = R^2 := by
    have hp : (univ.filter fun u : Ax m => u=some k.2.1.1 ∨ u=some k.2.1.2) =
        {some k.2.1.1,some k.2.1.2} := by ext u; simp
    unfold g
    rw [← prod_filter,hp,prod_const,card_pair (by simpa using (mem_ks hk).2.2.ne)]
  rw [ocard,←dprod m H G L]
  conv_lhs =>
    arg 1; arg 2; rw [←hf H]
  conv_lhs => arg 2; rw [←hg G]
  conv_rhs =>
    arg 1; arg 2; rw [←hf (H-q*9^(N-1-k.1))]
  conv_rhs => arg 2; rw [←hg (G-q*3^k.1)]
  rw [←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl ?_
  intro u _
  obtain ⟨_,hl,hr⟩ := mem_ks hk
  cases u with
  | none => simp [shrink,dims,stepN,f,g,mul_comm]
  | some j =>
    by_cases h : j=k.2.1.1 ∨ j=k.2.1.2
    · have h' : j ≠ 0 := by rcases h with h|h <;> omega
      simp [shrink,dims,stepN,f,g,h,h',mul_comm]
    · simp [shrink,stepN,f,g,h]
end P.Speeds
end

/-! ## Coverage by geometric sums -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Speeds
variable {m N q L : ℕ}

def Gside (N q : ℕ) := 4*q*3^(N-1)
def Hside (N q : ℕ) := 16*q*9^(N-1)
def gridN (m N q : ℕ) := (Gside N q)^(m+2)
def support (m N q L : ℕ) := dims m (Hside N q) (Gside N q) L
def rays (m N q L : ℕ) := family N (bases (support m N q L) N q)
def covered (N s : ℕ) : ℝ := 1 - 1/16*(1/9)^s - 1/2*(1/3)^(N-1-s)

lemma n_id (m N q L : ℕ) :
    q*(Hside N q*L*(Gside N q)^m) = L*gridN m N q := by
  have he : q*Hside N q = (Gside N q)^2 := by
    unfold Gside Hside
    rw [mul_pow, ←pow_mul, mul_comm (N-1), pow_mul]
    norm_num; ring
  unfold gridN
  rw [pow_add]
  calc _ = L*(Gside N q)^m*(q*Hside N q) := by ring
       _ = _ := by rw [he]; ring

lemma avg_cover (hn : 10 ≤ N) : (91/100:ℝ)*N ≤ ∑ s ∈ range N, covered N s := by
  have hn' : (10:ℝ) ≤ N := by exact_mod_cast hn
  have h1 : ∑ s ∈ range N, ((1:ℝ)/9)^s ≤ 9/8 := by
    rw [geom_sum_eq (by norm_num : (1:ℝ)/9 ≠ 1)]
    have e : (1:ℝ)/9-1 = -(8/9) := by norm_num
    rw [e,div_neg]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/9) N]
  have h2 : ∑ s ∈ range N, ((1:ℝ)/3)^s ≤ 3/2 := by
    rw [geom_sum_eq (by norm_num : (1:ℝ)/3 ≠ 1)]
    have e : (1:ℝ)/3-1 = -(2/3) := by norm_num
    rw [e,div_neg]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/3) N]
  unfold covered
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,←mul_sum,
    sum_range_reflect (fun s => ((1:ℝ)/3)^s)]
  linarith

lemma avg_kinds (hn : 10 ≤ N) (m : ℕ) :
    (91/100:ℝ) * #(kinds m N) ≤ ∑ k ∈ kinds m N, covered N k.1 := by
  let S := pairs m ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)
  change (91/100:ℝ)*#(range N ×ˢ S) ≤ ∑ k ∈ range N ×ˢ S, covered N k.1
  rw [card_product,card_range,sum_product]
  simp only [sum_const,nsmul_eq_mul,←mul_sum,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left (avg_cover hn) (Nat.cast_nonneg (α:=ℝ) (#S))]

lemma Hstep {s : ℕ} (hs : s<N) (q : ℕ) :
    (q:ℝ)*9^(N-1-s) = (Hside N q:ℝ) * (1/16*(1/9)^s) := by
  have e : (9:ℝ)^(N-1) = 9^(N-1-s)*9^s := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  unfold Hside
  push_cast
  rw [e,div_pow]
  field_simp; simp

lemma Gstep {s : ℕ} (hs : s<N) (q : ℕ) :
    (q:ℝ)*3^s = (Gside N q:ℝ) * (1/4*(1/3)^(N-1-s)) := by
  have e : (3:ℝ)^(N-1) = 3^s*3^(N-1-s) := by rw [←pow_add,Nat.add_sub_of_le (by omega : s≤N-1)]
  unfold Gside
  push_cast
  rw [e,div_pow]
  field_simp; simp

lemma lower_coverage {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) :
    1-u-2*v ≤ (1-u)*(1-v)^2 := by
  linarith [mul_nonneg (sub_nonneg.mpr hu') (sq_nonneg v), mul_nonneg hu hv]

lemma per_kind {k : Kind m} (hk : k ∈ kinds m N) (hq : 0 < q) (L : ℕ) :
    ((L*gridN m N q:ℕ):ℝ)*covered N k.1 ≤ (#(bases (support m N q L) N q k):ℝ)*q := by
  let H := Hside N q
  let G := Gside N q
  have hs := (mem_ks hk).1
  have hp : 0 < H := by unfold H Hside; positivity
  have hg : 0 < G := by unfold G Gside; positivity
  let u := 1/16*((1:ℝ)/9)^k.1
  let v := 1/4*((1:ℝ)/3)^(N-1-k.1)
  have hu : u ≤ 1 := by
    have e := pow_le_one₀ (by norm_num : (0:ℝ)≤1/9) (by norm_num : (1:ℝ)/9 ≤ 1) (n:=k.1)
    unfold u; linarith
  have hv : v ≤ 1 := by
    have e := pow_le_one₀ (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1:ℝ)/3 ≤ 1) (n:=N-1-k.1)
    unfold v; linarith
  have hu0 : 0 ≤ u := by unfold u; positivity
  have hv0 : 0 ≤ v := by unfold v; positivity
  have h1 : (q:ℝ)*9^(N-1-k.1) = H*u := Hstep hs q
  have h2 : (q:ℝ)*3^k.1 = G*v := Gstep hs q
  have hH : q*9^(N-1-k.1) ≤ H := by
    have hh := h1.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
    exact_mod_cast hh
  have hG : q*3^k.1 ≤ G := by
    have hh := h2.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg _) hv)
    exact_mod_cast hh
  have h3 := width hk q H G L
  have h4 := congrArg Nat.cast (α:=ℕ) (β:=ℝ) h3
  push_cast [Nat.cast_sub hH,Nat.cast_sub hG] at h4
  rw [h1,h2] at h4
  have h5 : covered N k.1 ≤ (1-u)*(1-v)^2 := by
    have h' := lower_coverage hu0 hu hv0
    unfold covered
    unfold u v at *
    linarith only [h']
  refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans ?_
  apply le_of_mul_le_mul_right _ (show 0 < (H:ℝ)*G^2 by positivity)
  rw [← n_id]
  change (((q*(H*L*G^m):ℕ):ℝ)*_)*_ ≤ (#(bases (dims m H G L) N q k):ℝ)*q*_
  push_cast
  linarith only [congrArg (fun t : ℝ => t*q) h4]

lemma total_rays (hn : 10 ≤ N) (hq : 0 < q) (m L : ℕ) :
    ((L*gridN m N q:ℕ):ℝ) * (91/100 * #(kinds m N)) ≤ (#(rays m N q L):ℝ)*q := by
  refine (mul_le_mul_of_nonneg_left (avg_kinds hn m) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum,rays,fam_card,Nat.cast_sum,sum_mul]
  exact sum_le_sum fun _ hk => per_kind hk hq L

lemma rich_ineq {k : ℕ} {ε : ℝ} (he : 0 < ε) (hw : Works k ε) (hn : 10 ≤ N) (hq : 0 < q)
    (hsmall : ε * ((L * gridN m N q:ℕ):ℝ) < q/2) :
    ((L*gridN m N q:ℕ):ℝ)*(91/100 * #(kinds m N))/2 ≤
      k * ((#(kinds m N):ℝ)+13/6*q) := by
  have hP := sites_in (support m N q L) N q
  unfold support at hP
  simp_rw [dprod,n_id] at hP
  have h := box_bound (fam_config _ _) hq he hw hP hsmall
  have hkey : #((rays m N q L).image Ray.key) ≤ #(kinds m N) := by rw [num_ks]; exact fam_key _ _
  have hk' : (#((rays m N q L).image Ray.key):ℝ) ≤ #(kinds m N) := by exact_mod_cast hkey
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (add_le_add_left hk' _) (Nat.cast_nonneg _)))
  change _ ≤ (#(rays m N q L):ℝ)*((q:ℝ)/2)
  linarith [total_rays hn hq m L]
end P.Speeds
end

/-! ## The number of copies, the choice of parameters, and the final result -/

noncomputable section
open Finset Real
open scoped Classical
namespace P.Speeds

lemma finite_growth {k m N q : ℕ} {ε : ℝ}
    (hk : 0 < k) (he : 0 < ε) (hw : Works k ε)
    (hn : 10 ≤ N) (hm : 22 ≤ m) (hq : q = 8*N*m*(m-1))
    (hfit : 16*(gridN m N q:ℝ) ≤ k) :
    3*(q:ℝ)/128 ≤ k*ε := by
  have hnp : 0<N := by omega
  have hmp : 0 < m := by omega
  have hs : 0 < m-1 := by omega
  have hq' : 0<q := by rw [hq]; positivity
  have hk' : (0:ℝ)<k := by positivity
  let n := gridN m N q
  have hn0 : (0:ℝ)<n := by unfold n gridN Gside; positivity
  change 16*(n:ℝ) ≤ k at hfit
  let L := ⌊(64/3:ℝ)*k/n⌋₊
  have hu : (L:ℝ)*n ≤ 64/3*k := (le_div_iff₀ hn0).mp (Nat.floor_le (by positivity))
  have hl : (64/3-1/16)*(k:ℝ) < L*n := by
    have h : (64/3:ℝ)*k/n < L+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hn0] at h
    linarith
  have hd : (#(kinds m N):ℝ) = q/4 := by
    rw [num_ks,hq]; push_cast; ring
  by_contra! hlt
  have he' : ε * ((L * gridN m N q:ℕ):ℝ) < q/2 := by
    change ε*((L*n:ℕ):ℝ) < (q:ℝ)/2
    rw [Nat.cast_mul]
    linarith only [hlt,mul_le_mul_of_nonneg_left hu he.le]
  have hc := rich_ineq he hw hn hq' he'
  rw [Nat.cast_mul,hd] at hc
  change (L:ℝ)*n*(91/100*((q:ℝ)/4))/2 ≤ _ at hc
  have hq0 : (0:ℝ)<q := by positivity
  linarith only [hc, mul_lt_mul_of_pos_right hl hq0, mul_pos hk' hq0]

lemma final_gain {J u x N m : ℝ} (hu : 0 < u) (hx : x = J/u) (hx0 : 88 ≤ x)
    (hN : 3*u/2 ≤ N) (hm : x/4 ≤ m) :
    J^2/(60*u) ≤ 3*(8*N*m*(m-1))/128 := by
  have h1 : 0 < x := by linarith
  have h2 : 0 < N := by linarith
  have h3 : 0 < m := by linarith
  have h4 : (21/22)*(x/4) ≤ m-1 := by linarith
  have hJ : J=x*u := by rw [hx,div_mul_cancel₀ _ hu.ne']
  calc
    _ = (1/60)*u*x^2 := by rw [hJ]; field_simp
    _ ≤ 3*(8*(3*u/2)*(x/4)*((21/22)*(x/4)))/128 := by
      linarith only [show 0 < u*x^2 by positivity]
    _ ≤ _ := by gcongr

lemma large_finish {k : ℕ} {ε : ℝ} (hk : 3 ≤ k) (he : 0 < ε) (hw : Works k ε)
    (hJ : 560 ≤ log k) : log k ^2 / (60 * log (log k)) ≤ k * ε := by
  let J := log (k:ℝ)
  let u := log J
  let x := J/u
  have hk' : 0<k := by omega
  have hu : 6.3 ≤ u := (grow_basic hJ).1
  have hx : 88 ≤ x := (grow_basic hJ).2
  let N := ⌈3*u/2⌉₊
  let m := ⌈x/4⌉₊
  let q := 8*N*m*(m-1)
  have hu' : 0<u := by linarith
  have hx' : 0<x := by linarith
  have hN : 3*u/2 ≤ N := Nat.le_ceil _
  have hm : x/4 ≤ m := Nat.le_ceil _
  have hN' : (N:ℝ) < 3*u/2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm' : (m:ℝ) < x/4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN0 : 10 ≤ N := by
    have hh : 9 < N := Nat.lt_ceil.mpr (by push_cast; linarith)
    omega
  have hm0 : 22 ≤ m := by
    have : (22:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hN1 : u ≤ 20/3 → (N:ℝ) ≤ 10 := by
    intro h
    have : N ≤ 10 := Nat.ceil_le.mpr (by push_cast; linarith)
    exact_mod_cast this
  have hsize := size_bound hJ (u:=u) rfl (x:=x) rfl hN' hN1 (by exact_mod_cast hN0)
    hm' (by exact_mod_cast hm0)
  have hm1 : 1 ≤ m := by omega
  have hN2 : 1 ≤ N := by omega
  have eq : (q:ℝ) = 8*N*m*((m:ℝ)-1) := by unfold q; push_cast [Nat.cast_sub hm1]; rfl
  have hqp : 0<q := by
    have : 0 < N := by omega
    have : 0 < m-1 := by omega
    have : 0 < m := by omega
    unfold q; positivity
  have hfit : 16*(gridN m N q:ℝ) ≤ k := by
    have hg : 0 < (Gside N q:ℝ) := by unfold Gside; positivity
    have h : 0 < (gridN m N q:ℝ) := by rw [gridN,Nat.cast_pow]; exact pow_pos hg _
    apply (Real.log_le_log_iff (by positivity : 0 < 16*(gridN m N q:ℝ))
      (by positivity : (0:ℝ)<k)).mp
    rw [log_mul (by norm_num) h.ne',gridN,Nat.cast_pow,log_pow]
    have e : log (Gside N q:ℝ) = log (4*(8*N*m*((m:ℝ)-1))) + ((N:ℝ)-1)*log 3 := by
      unfold Gside
      push_cast
      rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_sub hN2,eq]
      norm_num
    rw [e,Nat.cast_add,Nat.cast_ofNat]
    exact hsize
  refine le_trans ?_ (finite_growth hk' he hw hN0 hm0 (show q = _ from rfl) hfit)
  rw [eq]
  exact final_gain hu' rfl hx hN hm
end P.Speeds
end

theorem P.main : P.Target := by
  intro k hk ε he hlt hw
  rcases le_total (Real.log k) 560 with h|h
  · exact P.Speeds.small_finish hk he hw h hlt
  · exact (not_lt_of_ge (P.Speeds.large_finish hk he hw h)) hlt

end WeakNets.GrowthLower
