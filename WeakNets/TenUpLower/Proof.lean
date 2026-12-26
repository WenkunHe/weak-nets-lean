import Mathlib
import WeakNets.TenUpLower.Statement

namespace WeakNets.TenUpLower

/-!
# Weighted comparisons on a stretched grid for k ≥ 22

The comparison classes, geometric separation, budget and split potential
come from the accepted grid proofs. We refine the charge at the last
comparison of each row. On either side of its cut, the nearest quarter
of the columns get a negative sign, and all remaining columns a positive
sign. This moves query weights between two consecutive stages. The unused
budgets at these stages account for the change in total charge.

The two rate tables use integer discriminant tests and the same signs.
The coefficients at successive stages allow all interior unused budgets
to cancel. No enumeration of the orders or positions of the probes is
needed. All numerical tests are checked by the Lean kernel.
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

def node (X : Finset ℝ) (T : Finset Plane) (q : Plane) (y : ℝ) : Finset ℝ :=
  if y < q 1 then block X T y (q 0) else ∅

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


def active (T : Finset Plane) (y : ℝ) : ℕ := (T.filter fun p => y < p 1).card

lemma active_le (T : Finset Plane) (y : ℝ) : active T y ≤ T.card :=
  card_filter_le _ _

lemma active_insert {T : Finset Plane} {q : Plane} (hq : q ∉ T) {y : ℝ}
    (hy : y < q 1) : active (insert q T) y = active T y + 1 := by
  simp [active, filter_insert, hy, hq]

def value (v : ℝ → ℝ) (m : ℕ) : ℝ := v m / m

lemma total_value {v : ℝ → ℝ} (hv : v 0 = 0) (m : ℕ) :
    (m:ℝ) * value v m = v m := by
  by_cases hm : m = 0
  · simp [hm, hv]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)

def score (X : Finset ℝ) (T : Finset Plane) (y : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∑ x ∈ X, value v (block X T y x).card

def Split (v : ℝ → ℝ) (B D : ℝ) : Prop :=
  v 0 = 0 ∧ ∀ l r : ℝ, 0 ≤ l → 0 ≤ r →
    v (l+r) ≤ v l + v r + B * (l+r) + D

/-- Inserting a key changes just its own comparison class. Its width costs B
per column and the split itself costs D, even when one child is empty. -/
lemma row_step (X : Finset ℝ) (T : Finset Plane) (q : Plane) (hq : q ∉ T) (y : ℝ)
    {v : ℝ → ℝ} {B D : ℝ} (hv : Split v B D) :
    score X T y v + B * 0 + D * (active T y : ℝ) ≤
    score X (insert q T) y v + B * (node X T q y).card + D * (active (insert q T) y : ℝ) := by
  by_cases hy : y < q 1
  case neg => simp [node, hy, score, insert_above X T q _ y hy, active, filter_insert]
  rw [node, ite_eq_left hy, active_insert hq hy, Nat.cast_add, Nat.cast_one]
  let Bk := block X T y (q 0)
  let L := Bk.filter (fun a => a < q 0)
  let R := Bk.filter (fun a => ¬ a < q 0)
  have hc : (L.card : ℝ) + (R.card : ℝ) = Bk.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := Bk) (fun a => a < q 0)
  have hcost := hv.2 L.card R.card (by positivity) (by positivity)
  rw [hc] at hcost
  have hb : Bk ⊆ X := filter_subset _ _
  have hout : (∑ x ∈ X \ Bk, value v (block X T y x).card) =
      ∑ x ∈ X \ Bk, value v (block X (insert q T) y x).card := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    rw [unaffected hy hx hn]
  have hold : (∑ x ∈ Bk, value v (block X T y x).card) = v Bk.card := by
    calc
      _ = ∑ _x ∈ Bk, value v Bk.card := by
        exact sum_congr rfl fun x hx => by rw [block_eq hx]
      _ = _ := by rw [sum_const, nsmul_eq_mul, total_value hv.1]
  have hleft : (∑ x ∈ L, value v (block X (insert q T) y x).card) = v L.card := by
    calc
      _ = ∑ _x ∈ L, value v L.card := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hx, hlt⟩ := mem_filter.mp hx
        rw [insert_below _ _ _ _ _ hy, block_eq hx]
        simp only [hlt, iff_true, L, Bk]
      _ = _ := by rw [sum_const, nsmul_eq_mul, total_value hv.1]
  have hright : (∑ x ∈ R, value v (block X (insert q T) y x).card) = v R.card := by
    calc
      _ = ∑ _x ∈ R, value v R.card := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨hx, hlt⟩ := mem_filter.mp hx
        rw [insert_below _ _ _ _ _ hy, block_eq hx]
        simp only [hlt, iff_false, R, Bk]
      _ = _ := by rw [sum_const, nsmul_eq_mul, total_value hv.1]
  have hnew : (∑ x ∈ Bk, value v (block X (insert q T) y x).card) =
      v L.card + v R.card := by
    rw [← hleft, ← hright]
    exact (sum_filter_add_sum_filter_not Bk (fun a => a < q 0) _).symm
  unfold score
  rw [← sum_sdiff hb, ← sum_sdiff hb (f := fun x => value v (block X (insert q T) y x).card),
    hout, hold, hnew]
  change _ + v Bk.card + _ + _ ≤ _ + _ + B * Bk.card + _
  linarith only [hcost]

/-- The accumulated node width C works simultaneously for all choices of
potential, so it need not be computed from an explicit ordering of the probes. -/
def pays (X : Finset ℝ) (T : Finset Plane) (y C : ℝ) : Prop :=
  ∀ v B D, Split v B D →
    v X.card ≤ score X T y v + B * C + D * (active T y : ℝ)

lemma total_cost {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    (T : Finset Plane) (ht : ∀ p ∈ Q, p ∉ T → ∀ t ∈ T, t 1 ≤ p 1) :
    ∃ C : ℝ → ℝ, (∑ y ∈ Y, C y) ≤ T.card * A ∧ ∀ y, pays X T y (C y) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h0|hT
    · subst T
      refine ⟨fun _ => 0, by simp, ?_⟩
      intro y v B D hv
      simp [score, block, active, nsmul_eq_mul, total_value hv.1]
    obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun p => p 1) hT
    have hh : ∀ p ∈ Q, p ∉ T.erase q → q 1 ≤ p 1 := by
      intro p hp hpt
      by_cases hq' : p = q
      · subst p; exact le_rfl
      exact ht p hp (fun hmem => hpt (mem_erase.mpr ⟨hq',hmem⟩)) q hq
    obtain ⟨C,hC,hpay⟩ := ih (T.erase q) (erase_ssubset hq) (by
      intro p hp hpt t ht'
      exact (hmax t (mem_erase.mp ht').2).trans (hh p hp hpt))
    refine ⟨fun y => C y + (node X (T.erase q) q y).card, ?_, ?_⟩
    · rw [sum_add_distrib]
      have hc : ((T.erase q).card : ℝ) + 1 = T.card := by
        exact_mod_cast card_erase_add_one hq
      rw [← hc, add_mul, one_mul]
      exact add_le_add hC (budget_node h q hh)
    · intro y v B D hv
      have step := row_step X (T.erase q) q (notMem_erase q T) y hv
      rw [insert_erase hq] at step
      linarith only [step, hpay y v B D hv]

/-- Each line is below the quadratic by its discriminant, or because it
has nonpositive slope. -/
def admissible (L b a r m : ℝ) : Prop :=
  0 < L ∧ 0 ≤ b ∧ 0 ≤ r ∧ 0 ≤ m ∧ ∀ d : ℕ,
    a ≤ b * d ∨ (a - b*d)^2 ≤ 4*L*(r / 2^d + m)

lemma budget_nonneg {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ}
    (h : budget X Y Q A) : 0 ≤ A := by
  simpa using h (fun _ => ∅) (by simp) (fun _ _ => Or.inl (by simp))

/-- Restrict to rows below the probe before deleting it. -/
lemma erase_budget {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ}
    (h : budget X Y Q A) (q : Plane) :
    budget X (Y.filter fun y => y < q 1) (Q.erase q) A := by
  intro F hF hav
  let G := fun y => if y < q 1 then F y else ∅
  have sub : ∀ y ∈ Y, G y ⊆ X := by
    intro y hy
    unfold G
    split
    · exact hF y (mem_filter.mpr ⟨hy,by assumption⟩)
    · exact empty_subset _
  have get (y : ℝ) (hy : y ∈ Y) (x : ℝ) (hx : x ∈ G y) :
      y ∈ Y.filter (fun z => z < q 1) ∧ x ∈ F y := by
    unfold G at hx
    split at hx
    · exact ⟨mem_filter.mpr ⟨hy,by assumption⟩,hx⟩
    · simp at hx
  have avoid : ∀ p ∈ Q, avoids Y G p := by
    intro p hp
    by_cases he : p = q
    · subst p
      exact Or.inl fun y hy x hx => (mem_filter.mp (get y hy x hx).1).2
    rcases hav p (mem_erase.mpr ⟨he,hp⟩) with ht | ⟨z,hz⟩
    · left
      intro y hy x hx
      exact ht y (get y hy x hx).1 x (get y hy x hx).2
    · right
      refine ⟨z, ?_⟩
      intro y hy hlt x hx
      exact hz y (get y hy x hx).1 hlt x (get y hy x hx).2
  rw [sum_filter]
  refine le_trans (le_of_eq ?_) (h G sub avoid)
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y < q 1 <;> simp [G,hy]

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

lemma addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, ih, sum_range_succ]

lemma sound_lines {L b a r m : ℕ} (hL : 0 < L) (ha : a ≤ b*32)
    (h : ∀ d : ℕ, d < 32 → (a-b*d)^2 * 2^d ≤ 4*L*(r+m*2^d)) :
    admissible L b a r m := by
  refine ⟨by exact_mod_cast hL, by positivity, by positivity, by positivity, ?_⟩
  intro d
  by_cases hda : a ≤ b*d
  · left
    exact_mod_cast hda
  right
  have hd : d < 32 := by
    by_contra! hn
    exact hda (ha.trans (Nat.mul_le_mul_left b hn))
  have he := (Nat.cast_le (α := ℝ)).mpr (h d hd)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (le_of_not_ge hda)] at he
  push_cast at he
  calc
    _ ≤ 4*(L:ℝ)*(r+m*2^d)/2^d := (le_div_iff₀ (by positivity)).mpr he
    _ = _ := by field_simp

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- The special charge for the last comparison in a row. U and V are
the sums of the signs on the two children. -/
def bill (L b t n x y U V : ℝ) : ℝ :=
  L*(x^2+y^2) + b*n*(x+y) - t*(U*y+V*x)

def Handles (L b t a r m e : ℝ) : Prop :=
  admissible L b a r m ∧ 0 ≤ t ∧ t < L ∧ 0 ≤ e ∧ ∀ d : ℕ,
    ∃ S W : ℝ, a - b*((d:ℝ)+1) ≤ S ∧ 2*S-t ≤ W ∧
    S^2 ≤ 2*(L+t)*(r/2^d+m+e) ∧ W^2 ≤ 8*(L-t)*(r/2^d+m+e) ∧
    4*S^2 + W^2 ≤ 16*L*(r/2^d+m+e)

lemma mixed_bill {x y n S W L t H : ℝ} (hL : 0 < L) (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hW : 2*S-t ≤ W) (h : 4*S^2+W^2 ≤ 16*L*H) :
    S*n*(x+y) ≤ L*(x^2+y^2) + t*n*x/2 + H*n^2 := by
  have h1 : W*n*x/2 + S*n*y ≤ L*(x^2+y^2) + H*n^2 := by
    apply le_of_mul_le_mul_left _ hL
    linarith only [sq_nonneg (4*L*x-W*n), sq_nonneg (2*L*y-S*n),
      mul_le_mul_of_nonneg_right h (sq_nonneg n)]
  linarith only [h1, mul_le_mul_of_nonneg_right hW (mul_nonneg hn hx)]

lemma line_bill {L b t a r m e n x y U V : ℝ} (h : Handles L b t a r m e)
    (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : U = -x ∨ U = x - n/2) (hv : V = -y ∨ V = y - n/2) (d : ℕ) :
    (a-b*d)*n*(x+y) - (r/2^d + m)*n^2 ≤ bill L b t n x y U V + e*n^2 := by
  obtain ⟨S,W,hS,hW,h1,h2,h3⟩ := h.2.2.2.2 d
  have hL := h.1.1
  have ht := h.2.1
  have hf := h.2.2.1
  let H := r/2^d+m+e
  have hbase := mul_le_mul_of_nonneg_right hS (mul_nonneg hn (add_nonneg hx hy))
  suffices hs : S*n*(x+y) ≤ L*(x^2+y^2) - t*(U*y+V*x) + (r/2^d+m+e)*n^2 by
    unfold bill
    linarith only [hs,hbase]
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · have haux : S*n*(x+y) ≤ (L+t)*(x+y)^2/2 + H*n^2 := by
      apply le_of_mul_le_mul_left _ (show 0 < L+t by positivity)
      unfold H
      linarith only [sq_nonneg ((L+t)*(x+y)-S*n),mul_le_mul_of_nonneg_right h1 (sq_nonneg n)]
    unfold H at haux
    linarith only [haux,mul_nonneg (sub_nonneg.mpr hf.le) (sq_nonneg (x-y))]
  · linarith only [mixed_bill hL hn hx hW h3 (y:=y)]
  · linarith only [mixed_bill hL hn hy hW h3 (y:=x)]
  · have haux : W*n*(x+y)/2 ≤ (L-t)*(x+y)^2/2 + H*n^2 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hf)
      unfold H
      linarith only [sq_nonneg (2*(L-t)*(x+y)-W*n),mul_le_mul_of_nonneg_right h2 (sq_nonneg n)]
    unfold H at haux
    linarith only [haux,mul_le_mul_of_nonneg_right hW (mul_nonneg hn (add_nonneg hx hy)),
      mul_nonneg (add_nonneg hL.le ht) (sq_nonneg (x-y))]

lemma final_potential {L b t a r m e n : ℝ} (ok : Handles L b t a r m e) (hn : 0 ≤ n) :
    ∃ v : ℝ → ℝ, Split v (b*n) (m*n^2) ∧
      (∀ t, 0 ≤ t → v t ≤ L*t^2) ∧ (a-r-m)*n^2 ≤ v n ∧
      ∀ x y U V, 0 ≤ x → 0 ≤ y → (U = -x ∨ U = x - n/2) → (V = -y ∨ V = y - n/2) →
        v (x+y) ≤ bill L b t n x y U V + e*n^2 := by
  have h := ok.1
  obtain ⟨hL,hb,hr,hm,hd⟩ := h
  let f (t : ℝ) (d : ℕ) := (a-b*d)*n*t - (r / 2^d + m)*n^2
  let S (t : ℝ) : Set ℝ := insert 0 (Set.range (f t))
  let v (t : ℝ) := sSup (S t)
  have up (t : ℝ) (ht : 0 ≤ t) (z : ℝ) (hz : z ∈ S t) : z ≤ L*t^2 := by
    rcases hz with rfl | ⟨d,rfl⟩
    · positivity
    unfold f
    rcases hd d with h | h
    · have hh := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn) ht
      exact (sub_nonpos.mpr (hh.trans (by positivity))).trans (by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < 4*L by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg n),
      sq_nonneg (2*L*t - (a-b*d)*n)]
  have bd (t : ℝ) (ht : 0 ≤ t) : BddAbove (S t) := ⟨_, up t ht⟩
  have nn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ v t := le_csSup (bd t ht) (Or.inl rfl)
  have lo (t : ℝ) (ht : 0 ≤ t) (d : ℕ) : f t d ≤ v t :=
    le_csSup (bd t ht) (Or.inr ⟨d,rfl⟩)
  have hi (t : ℝ) (ht : 0 ≤ t) : v t ≤ L*t^2 :=
    csSup_le ⟨0,Or.inl rfl⟩ (up t ht)
  refine ⟨v, ⟨le_antisymm (by simpa using hi 0 le_rfl) (nn 0 le_rfl), ?_⟩, hi, ?_, ?_⟩
  · intro x y hx hy
    apply csSup_le (show (S (x+y)).Nonempty from ⟨0,Or.inl rfl⟩)
    intro z hz
    rcases hz with rfl | ⟨d,rfl⟩
    · have := nn x hx
      have := nn y hy
      positivity
    calc
      _ = f x (d+1) + f y (d+1) + b*n*(x+y) + m*n^2 := by
        unfold f
        rw [pow_succ (2:ℝ) d, Nat.cast_add, Nat.cast_one, ← div_div]
        ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add (lo x hx _) (lo y hy _)) le_rfl) le_rfl
  · have h0 := lo n hn 0
    simp only [f, Nat.cast_zero, mul_zero, sub_zero, pow_zero, div_one] at h0
    linarith only [h0]


  · intro x y U V hx hy hu hv
    apply csSup_le (show (S (x+y)).Nonempty from ⟨0,Or.inl rfl⟩)
    intro z hz
    rcases hz with rfl|⟨d,rfl⟩
    · have hut : U ≤ x := by rcases hu with h|h <;> linarith
      have hvt : V ≤ y := by rcases hv with h|h <;> linarith
      have h1 := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hut hy) (mul_le_mul_of_nonneg_right hvt hx)) ok.2.1
      unfold bill
      linarith only [h1, mul_nonneg ok.2.1 (sq_nonneg (x-y)),
        mul_nonneg (sub_nonneg.mpr ok.2.2.1.le) (add_nonneg (sq_nonneg x) (sq_nonneg y)),
        mul_nonneg (mul_nonneg hb hn) (add_nonneg hx hy),mul_nonneg ok.2.2.2.1 (sq_nonneg n)]
    · exact line_bill ok hn hx hy hu hv d

/-- Take up to d members of S with largest score. Every upper subset
is either contained in this selection or contains d selected members. -/
lemma upper_part (S : Finset ℝ) (w : ℝ → ℝ) (d : ℕ) :
    ∃ H ⊆ S, H.card ≤ d ∧ ∀ T ⊆ S,
      (∀ x ∈ T, ∀ z ∈ S, w x ≤ w z → z ∈ T) → T ⊆ H ∨ (H ⊆ T ∧ H.card = d) := by
  induction d generalizing S with
  | zero => exact ⟨∅,empty_subset _,le_rfl,fun _ _ _ => Or.inr ⟨empty_subset _,rfl⟩⟩
  | succ d ih =>
    rcases S.eq_empty_or_nonempty with h|hs
    · subst S
      exact ⟨∅,empty_subset _,Nat.zero_le _,fun _ h _ => Or.inl h⟩
    obtain ⟨z,hz,hmax⟩ := S.exists_max_image w hs
    obtain ⟨H,hH,hc,hupper⟩ := ih (S.erase z)
    have hn : z ∉ H := fun h => notMem_erase _ _ (hH h)
    have he := card_insert_of_notMem hn
    refine ⟨insert z H,insert_subset hz (hH.trans (erase_subset _ _)),by omega,?_⟩
    intro T hT hu
    rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact Or.inl (empty_subset _)
    have hzt := hu x hx z hz (hmax x (hT hx))
    have hsmall : T.erase z ⊆ S.erase z := erase_subset_erase _ hT
    rcases hupper (T.erase z) hsmall (by
      intro a ha b hb hw
      exact mem_erase.mpr ⟨(mem_erase.mp hb).1,hu a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 hw⟩)
      with h|⟨h,hc'⟩
    · left
      intro a ha
      by_cases hh : a = z
      · exact mem_insert.mpr (Or.inl hh)
      exact mem_insert_of_mem (h (mem_erase.mpr ⟨hh,ha⟩))
    · exact Or.inr ⟨insert_subset hzt (h.trans (erase_subset _ _)),by omega⟩

def signOf (H : Finset ℝ) (x : ℝ) : ℝ := if x ∈ H then -1 else 1

lemma sum_signOf (H S : Finset ℝ) :
    (∑ x ∈ S, signOf H x) = (S.card:ℝ) - 2 * (S.filter (· ∈ H)).card := by
  have he (x : ℝ) : signOf H x = 1 - 2 * (if x ∈ H then (1:ℝ) else 0) := by
    by_cases h : x ∈ H <;> norm_num [signOf,h]
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp

def sideSum (σ : ℝ → ℝ) (n : ℝ) (S : Finset ℝ) : Prop :=
    (∑ x ∈ S, σ x) = -(S.card:ℝ) ∨ (∑ x ∈ S, σ x) = (S.card:ℝ) - n/2

lemma sign_side {H S : Finset ℝ} {d : ℕ} {n : ℝ} (hn : n = 4*(d:ℝ))
    (ht : S ⊆ H ∨ (H ⊆ S ∧ H.card = d)) : sideSum (signOf H) n S := by
  simp only [sideSum, sum_signOf]
  rcases ht with h|⟨h,hc⟩
  · left
    rw [filter_true_of_mem h]
    ring
  · right
    have he : S.filter (· ∈ H) = H := by ext; simp; grind
    rw [he,hc,hn]
    ring

/-- The same signs work on all rows. In each child of the last split,
the columns nearest the new cut have sign -1 up to a quarter of X. -/
lemma get_signs (X : Finset ℝ) (T : Finset Plane) (q : Plane) {d : ℕ} (hn : X.card = 4*d) :
    ∃ σ : ℝ → ℝ, (∀ x, σ x = -1 ∨ σ x = 1) ∧ (0 ≤ ∑ x ∈ X, σ x) ∧
      ∀ y, sideSum σ X.card ((block X T y (q 0)).filter fun x => x < q 0) ∧
           sideSum σ X.card ((block X T y (q 0)).filter fun x => ¬ x < q 0) := by
  let S := X.filter fun x => x < q 0
  let R := X.filter fun x => ¬ x < q 0
  obtain ⟨H,hH,hc,hupper⟩ := upper_part S id d
  obtain ⟨J,hJ,hc',hlower⟩ := upper_part R Neg.neg d
  let σ (x : ℝ) := if x < q 0 then signOf H x else signOf J x
  have hS (x : ℝ) (h : x < q 0) : σ x = signOf H x := by simp [σ,h]
  have hR (x : ℝ) (h : ¬ x < q 0) : σ x = signOf J x := by simp [σ,h]
  have hn' : (X.card:ℝ) = 4*(d:ℝ) := by exact_mod_cast hn
  refine ⟨σ,?_,?_,?_⟩
  · intro x
    unfold σ signOf
    split_ifs <;> simp
  · rw [← sum_filter_add_sum_filter_not X (fun x => x < q 0) σ]
    change 0 ≤ (∑ x ∈ S, σ x) + ∑ x ∈ R, σ x
    rw [sum_congr (s₂:=S) rfl (fun x hx => hS x (mem_filter.mp hx).2),
        sum_congr (s₂:=R) rfl (fun x hx => hR x (mem_filter.mp hx).2),
        sum_signOf, sum_signOf]
    have h1 : (S.filter (· ∈ H)).card ≤ d :=
      (card_le_card fun x hx => (mem_filter.mp hx).2).trans hc
    have h2 : (R.filter (· ∈ J)).card ≤ d :=
      (card_le_card fun x hx => (mem_filter.mp hx).2).trans hc'
    have ht : (S.card:ℝ)+R.card = X.card := by
      exact_mod_cast card_filter_add_card_filter_not (s:=X) (fun x => x < q 0)
    linarith only [ht, hn', (Nat.cast_le (α:=ℝ)).mpr h1, (Nat.cast_le (α:=ℝ)).mpr h2]
  intro y
  constructor
  · unfold sideSum
    rw [sum_congr rfl (fun x hx => hS x (mem_filter.mp hx).2)]
    apply sign_side hn'
    apply hupper
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_block.mp ha).1,hb⟩
    intro x hx z hz hw
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hzx,hzq⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_block.mpr ⟨hzx,?_⟩,hzq⟩
    intro p hp hpy
    have he := (mem_block.mp ha).2 p hp hpy
    change x ≤ z at hw
    grind
  · unfold sideSum
    rw [sum_congr rfl (fun x hx => hR x (mem_filter.mp hx).2)]
    apply sign_side hn'
    apply hlower
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_block.mp ha).1,hb⟩
    intro x hx z hz hw
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hzx,hzq⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_block.mpr ⟨hzx,?_⟩,hzq⟩
    intro p hp hpy
    have he := (mem_block.mp ha).2 p hp hpy
    change -x ≤ -z at hw
    grind

def Valid (L b t : ℕ) (g : ℕ → ℕ) : Prop :=
  g 0 = L ∧ t < L ∧ ∀ s : ℕ, ∃ a r m e : ℝ,
    Handles L b t a r m e ∧ (g (s+1):ℝ) ≤ a-r-((s:ℝ)+1)*m-e

def testLine (L b t a r m e : ℕ) : Bool :=
  decide (0 < L) && decide (t < L) && decide (a ≤ b*32) &&
    (List.range 32).all fun d =>
      let S := a-b*(d+1)
      let W := 2*S-t
      let H := r+(m+e)*2^d
      decide ((a-b*d)^2 * 2^d ≤ 4*L*(r+m*2^d)) &&
      decide (S^2 * 2^d ≤ 2*(L+t)*H) &&
      decide (W^2 * 2^d ≤ 8*(L-t)*H) &&
      decide ((4*S^2+W^2)*2^d ≤ 16*L*H)

lemma div_scaled {M K r m e d : ℕ}
    (h : M*2^d ≤ K*(r+(m+e)*2^d)) :
    (M:ℝ) ≤ K * ((r:ℝ)/2^d + m + e) := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast at hh
  calc
    _ ≤ (K:ℝ) * (r+(m+e)*2^d) / 2^d := (le_div_iff₀ (by positivity)).mpr hh
    _ = _ := by field_simp; ring

lemma testLine_sound {L b t a r m e : ℕ} (ok : testLine L b t a r m e = true) :
    Handles L b t a r m e := by
  simp only [testLine, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨hL,ht⟩,ha⟩,hd⟩ := ok
  have hl : (t:ℝ) < L := by exact_mod_cast ht
  refine ⟨sound_lines hL ha (fun d h => (hd d h).1.1.1), by positivity, hl, by positivity, ?_⟩
  intro d
  by_cases h : d < 32
  · obtain ⟨⟨⟨_,h1⟩,h2⟩,h3⟩ := hd d h
    let S := a-b*(d+1)
    let W := 2*S-t
    have hs : (a:ℝ) ≤ (S:ℝ) + b*((d:ℝ)+1) := by
      exact_mod_cast (show a ≤ S+b*(d+1) by unfold S; omega)
    have hw : 2*(S:ℝ) ≤ (W:ℝ)+t := by
      exact_mod_cast (show 2*S ≤ W+t by unfold W; omega)
    have e1 := div_scaled h1
    have e2 := div_scaled h2
    have e3 := div_scaled h3
    rw [Nat.cast_mul, Nat.cast_sub ht.le] at e2
    push_cast at e1 e2 e3
    refine ⟨S,W,by linarith only [hs],by linarith only [hw],e1,e2,e3⟩
  · have hs : (a:ℝ) ≤ b*((d:ℝ)+1) := by
      exact_mod_cast ha.trans (Nat.mul_le_mul_left b (show 32 ≤ d+1 by omega))
    refine ⟨0,0,sub_nonpos.mpr hs, by simp, ?_, ?_, ?_⟩
    all_goals
      have hf := sub_pos.mpr hl
      norm_num
      positivity

lemma row_good {L b t s g : ℕ} (a r m e : ℕ)
    (ok : testLine L b t a r m e = true)
    (hv : g + r + (s+1)*m + e ≤ a) :
    ∃ a r m e : ℝ, Handles L b t a r m e ∧ (g:ℝ) ≤ a-r-((s:ℝ)+1)*m-e := by
  refine ⟨_,_,_,_,testLine_sound ok,?_⟩
  have hs := (Nat.cast_le (α:=ℝ)).mpr hv
  push_cast at hs
  linarith only [hs]

def gA (j : ℕ) : ℕ :=
  if j < 15 then [1000000, 554999, 456679, 392605, 348213, 324724, 308886, 297649, 289997, 287148, 285180, 283838, 282974, 282474, 282268].getD j 0 else 282257

theorem validA : Valid 1000000 55000 300000 gA := by
  refine ⟨by decide +kernel,by decide,?_⟩
  intro s
  by_cases hh : s < 14
  · interval_cases s
    · exact row_good 905000 96748 133820 119433 (by decide +kernel) (by decide +kernel)
    · exact row_good 719259 76491 73677 38735 (by decide +kernel) (by decide +kernel)
    · exact row_good 673485 81768 58937 22301 (by decide +kernel) (by decide +kernel)
    · exact row_good 569322 88642 30584 10131 (by decide +kernel) (by decide +kernel)
    · exact row_good 506250 81125 18973 5536 (by decide +kernel) (by decide +kernel)
    · exact row_good 462471 71494 13186 2975 (by decide +kernel) (by decide +kernel)
    · exact row_good 430306 64603 9522 1400 (by decide +kernel) (by decide +kernel)
    · exact row_good 415000 96971 3504 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 399444 91056 2360 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 387000 85580 1624 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 376818 81100 1080 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 368333 77367 666 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 361154 74208 344 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 355000 71500 88 0 (by decide +kernel) (by decide +kernel)
  · have hn : ¬ s+1 < 15 := by omega
    exact row_good 352782 70525 0 0 (by decide +kernel) (by simp [gA,hn])

def gB (j : ℕ) : ℕ :=
  if j < 13 then [1000000, 559999, 480350, 415884, 366392, 342457, 325463, 313513, 305000, 303038, 301840, 301178, 300931].getD j 0 else 300923

theorem validB : Valid 1000000 60000 450000 gB := by
  refine ⟨by decide +kernel,by decide,?_⟩
  intro s
  by_cases hh : s < 12
  · interval_cases s
    · exact row_good 835000 90108 105280 79613 (by decide +kernel) (by decide +kernel)
    · exact row_good 705757 85256 64464 11223 (by decide +kernel) (by decide +kernel)
    · exact row_good 705757 86439 64169 10927 (by decide +kernel) (by decide +kernel)
    · exact row_good 595591 104801 30347 3010 (by decide +kernel) (by decide +kernel)
    · exact row_good 529487 91077 19151 198 (by decide +kernel) (by decide +kernel)
    · exact row_good 493333 82400 14245 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 457143 73714 9988 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 430000 67200 7225 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 415556 98667 1539 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 404000 93120 904 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 394545 88582 435 0 (by decide +kernel) (by decide +kernel)
    · exact row_good 386667 84800 78 0 (by decide +kernel) (by decide +kernel)
  · have hn : ¬ s+1 < 13 := by omega
    exact row_good 384853 83930 0 0 (by decide +kernel) (by simp [gB,hn])

def width (X : Finset ℝ) (T : Finset Plane) (y x : ℝ) : ℝ :=
  (block X T y x).card

def toll (L t σ u v : ℝ) : ℝ := L*u + t*σ*(u-v)

lemma sum_toll (U : Finset ℝ) (L t : ℝ) (σ : ℝ → ℝ) (a : ℝ) :
    (∑ x ∈ U, toll L t (σ x) U.card a) =
      L*(U.card:ℝ)^2 + t*(∑ x ∈ U, σ x)*((U.card:ℝ)-a) := by
  unfold toll
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum]
  ring

lemma last_split {X : Finset ℝ} {T : Finset Plane} {q : Plane} {y : ℝ}
    {L b t a r m e C : ℝ} (hc : pays X T y C) (hy : y < q 1)
    (h : Handles L b t a r m e) (σ : ℝ → ℝ)
    (hσ : sideSum σ X.card ((block X T y (q 0)).filter fun x => x < q 0) ∧
          sideSum σ X.card ((block X T y (q 0)).filter fun x => ¬ x < q 0)) :
    (a-r-((active T y:ℝ)+1)*m-e)*(X.card:ℝ)^2 ≤
      (∑ x ∈ X, toll L t (σ x) (width X (insert q T) y x) (width X T y x)) +
      b*X.card*(C+(node X T q y).card) := by
  obtain ⟨v,hs,hu,hl,hf⟩ := final_potential h (Nat.cast_nonneg X.card)
  let B := block X T y (q 0)
  let U := B.filter fun x => x < q 0
  let V := B.filter fun x => ¬ x < q 0
  let f := fun x => toll L t (σ x) (width X (insert q T) y x) (width X T y x)
  have he : (U.card:ℝ) + V.card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=B) (fun x => x < q 0)
  have hb : B ⊆ X := filter_subset _ _
  have hout : (∑ x ∈ X \ B, value v (block X T y x).card) ≤ ∑ x ∈ X \ B, f x := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    have hp := block_pos T y hx
    simp only [f,toll,width,unaffected hy hx hn,sub_self,mul_zero,add_zero,value]
    apply (div_le_iff₀ hp).mpr
    rw [mul_assoc,← pow_two]
    exact hu _ hp.le
  have hold : (∑ x ∈ B, value v (block X T y x).card) = v B.card := by
    calc
      _ = ∑ _x ∈ B, value v B.card := by
        exact sum_congr rfl fun x hx => by rw [block_eq hx]
      _ = _ := by rw [sum_const,nsmul_eq_mul,total_value hs.1]
  have hleft : (∑ x ∈ U, f x) = ∑ x ∈ U, toll L t (σ x) U.card B.card := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    unfold f width
    rw [insert_below _ _ _ _ _ hy, block_eq hx]
    simp only [hlt, iff_true, U, B]
  have hright : (∑ x ∈ V, f x) = ∑ x ∈ V, toll L t (σ x) V.card B.card := by
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    unfold f width
    rw [insert_below _ _ _ _ _ hy, block_eq hx]
    simp only [hlt, iff_false, V, B]
  have hin : v B.card ≤ (∑ x ∈ B, f x) + b*X.card*B.card + e*(X.card:ℝ)^2 := by
    have hcost := hf U.card V.card (∑ x ∈ U, σ x) (∑ x ∈ V, σ x)
      (by positivity) (by positivity) hσ.1 hσ.2
    rw [← sum_filter_add_sum_filter_not B (fun x => x < q 0) f,hleft,hright,
      sum_toll,sum_toll,← he]
    unfold bill at hcost
    linarith only [hcost]
  have hscore : score X T y v ≤ (∑ x ∈ X, f x) + b*X.card*B.card + e*(X.card:ℝ)^2 := by
    rw [score,← sum_sdiff hb,← sum_sdiff hb (f:=f),hold]
    linarith only [hout,hin]
  rw [node,ite_eq_left hy]
  change _ ≤ (∑ x ∈ X, f x) + b*X.card*(C+B.card)
  linarith only [hl,hscore,hc v _ _ hs]

def slack (X Y : Finset ℝ) (Q : Finset Plane) (A : ℝ) : ℝ :=
  ∑ x ∈ X, (A - ∑ y ∈ Y, width X Q y x)

lemma slack_nonneg {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ}
    (h : budget X Y Q A) : 0 ≤ slack X Y Q A :=
  sum_nonneg fun x _ => sub_nonneg.mpr (budget_end h x)

lemma toll_budget {X Y : Finset ℝ} {Q : Finset Plane} {q : Plane} {A L t : ℝ}
    (h : budget X Y Q A) (ht : 0 ≤ t)
    (σ : ℝ → ℝ) (hσ : ∀ x, σ x = -1 ∨ σ x = 1) :
    (∑ y ∈ Y, ∑ x ∈ X, toll L t (σ x) (width X Q y x)
        (if y < q 1 then width X (Q.erase q) y x else 0)) +
      (L-t) * slack X Y Q A ≤
      L * X.card * A + t * slack X (Y.filter fun y => y < q 1) (Q.erase q) A := by
  rw [sum_comm,slack,slack,mul_sum,mul_sum]
  have he : L * X.card * A = ∑ _x ∈ X, L*A := by rw [sum_const,nsmul_eq_mul]; ring
  rw [he,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have ha : 0 ≤ A - ∑ y ∈ Y, width X Q y x := sub_nonneg.mpr (budget_end h x)
  have hb : 0 ≤ A - ∑ y ∈ Y.filter (fun y => y < q 1), width X (Q.erase q) y x :=
    sub_nonneg.mpr (budget_end (erase_budget h q) x)
  simp only [toll,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_filter]
  rcases hσ x with hs|hs <;> rw [hs] <;>
    linarith only [mul_nonneg ht ha,mul_nonneg ht hb]

lemma no_active {Q : Finset Plane} {y : ℝ} (hy : ∀ z ∈ Q, ¬ y < z 1) :
    active Q y = 0 ∧ ∀ X x, width X Q y x = (X.card:ℝ) := by
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro z h
    exact hy z (mem_filter.mp h).1 (mem_filter.mp h).2
  intro X x
  have he : block X Q y x = X := by
    apply filter_true_of_mem
    intro a _ z hz h
    exact (hy z hz h).elim
  rw [width,he]

lemma one_bound {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} {k d L b t : ℕ}
    {g : ℕ → ℕ} (v : Valid L b t g) (h : budget X Y Q A) (hn : X.card = 4*d)
    (hq : Q.card ≤ k) {q : Plane} (hm : q ∈ Q) (hmax : ∀ z ∈ Q, z 1 ≤ q 1) :
    (∑ y ∈ Y, (g (active Q y):ℝ)*(X.card:ℝ)^2) +
        ((L:ℝ)-t) * slack X Y Q A ≤
      ((L:ℝ)+b*k) * X.card * A +
        t * slack X (Y.filter fun y => y < q 1) (Q.erase q) A := by
  let T := Q.erase q
  let Z := Y.filter fun y => y < q 1
  have he : insert q T = Q := insert_erase hm
  have hh : budget X Z T A := erase_budget h q
  obtain ⟨C,hC,hpay⟩ := total_cost hh T (fun _ hp hn => (hn hp).elim)
  obtain ⟨σ,hσ,hpos,hchild⟩ := get_signs X T q hn
  let F (y x : ℝ) := toll L t (σ x) (width X Q y x)
    (if y < q 1 then width X T y x else 0)
  have hrow (y : ℝ) :
      (g (active Q y):ℝ)*(X.card:ℝ)^2 ≤ (∑ x ∈ X, F y x) +
        (b:ℝ)*X.card*((if y < q 1 then C y else 0) + (node X T q y).card) := by
    by_cases hy : y < q 1
    · obtain ⟨a,r,m,e,hline,hg⟩ := v.2.2 (active T y)
      have hs := last_split (hpay y) hy hline σ (hchild y)
      have ha := active_insert (notMem_erase q Q) hy
      rw [he] at hs ha
      simp only [F,ite_eq_left hy,ha]
      exact (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans hs
    · obtain ⟨ha,hw⟩ := no_active (Q:=Q) (y:=y)
        (fun z hz hlt => hy (hlt.trans_le (hmax z hz)))
      simp only [F,ha,v.1,hw,hy,ite_false,node,card_empty,Nat.cast_zero,add_zero,mul_zero]
      rw [sum_toll]
      linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hpos)
        (Nat.cast_nonneg (α:=ℝ) X.card)]
  have hs := sum_le_sum (s:=Y) (fun y _ => hrow y)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← sum_filter] at hs
  have hw : (∑ y ∈ Z, C y) + (∑ y ∈ Y, ((node X T q y).card:ℝ)) ≤ (k:ℝ)*A := by
    have hnode := budget_node (T:=T) h q (by
      intro z hz hn
      by_cases hzq : z = q
      · subst z; exact le_rfl
      exact (hn (mem_erase.mpr ⟨hzq,hz⟩)).elim)
    have ht : (T.card:ℝ)+1 = Q.card := by exact_mod_cast card_erase_add_one hm
    refine (add_le_add hC hnode).trans ?_
    have hp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq : (Q.card:ℝ) ≤ k) (budget_nonneg h)
    linarith only [hp, congrArg (fun x : ℝ => x*A) ht]
  have hf : (∑ y ∈ Y, ∑ x ∈ X, F y x) + ((L:ℝ)-t)*slack X Y Q A ≤
      (L:ℝ)*X.card*A + t*slack X Z T A := toll_budget h (Nat.cast_nonneg _) σ hσ
  have hcost := mul_le_mul_of_nonneg_left hw (show 0 ≤ (b:ℝ)*X.card by positivity)
  change (∑ y ∈ Y, (g (active Q y):ℝ)*(X.card:ℝ)^2) + _ ≤
    ((L:ℝ)+b*k)*X.card*A + t*slack X Z T A
  linarith only [hs,hcost,hf]

lemma slack_le (X Y : Finset ℝ) (Q : Finset Plane) (A : ℝ) :
    slack X Y Q A ≤ X.card*A := by
  rw [slack, sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact sub_le_self _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)

def shiftedGain (g : ℕ → ℕ) (p j : ℕ) := if p ≤ j then g (j-p) else 0

lemma empty_charge {X Y : Finset ℝ} {A : ℝ} {k L b t : ℕ} {g : ℕ → ℕ}
    (h : budget X Y ∅ A) (v : Valid L b t g) :
    (∑ y ∈ Y, (g (active ∅ y):ℝ)*(X.card:ℝ)^2) +
        ((L:ℝ)-t) * slack X Y ∅ A ≤ ((L:ℝ)+b*k) * X.card * A := by
  have hs := mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (slack_nonneg h)
  have hp : 0 ≤ (b:ℝ)*k*X.card*A := by have := budget_nonneg h; positivity
  have he : slack X Y ∅ A = X.card*(A-Y.card*X.card) := by
    simp [slack,width,block,nsmul_eq_mul,mul_sub]
  rw [he] at hs ⊢
  simp only [active, filter_empty, card_empty, v.1, sum_const, nsmul_eq_mul]
  linarith only [hs,hp]

/-- S p is the unused uniform query budget after p deletions. Use the
same sequence for both rate tables. -/
lemma chain_bound {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} {k d : ℕ}
    (h : budget X Y Q A) (hn : X.card = 4*d) (hq : Q.card ≤ k) :
    ∃ S : ℕ → ℝ, S 0 = slack X Y Q A ∧
      (∀ p, 0 ≤ S p) ∧ (∀ p, S p ≤ X.card * A) ∧ (∀ p, k < p → S p = 0) ∧
      ∀ p L b t g, Valid L b t g →
        (∑ y ∈ Y, (shiftedGain g p (active Q y):ℝ)*(X.card:ℝ)^2) +
          ((L:ℝ)-t) * S p ≤
        ((L:ℝ)+b*((k-p:ℕ):ℝ))*X.card*A + t*S (p+1) := by
  have ha := budget_nonneg h
  induction Q using Finset.strongInductionOn generalizing k Y with
  | _ Q ih =>
    rcases Q.eq_empty_or_nonempty with he|hQ
    · subst Q
      let S := fun p : ℕ => if p = 0 then slack X Y ∅ A else 0
      refine ⟨S, by simp [S], ?_, ?_, ?_, ?_⟩
      · intro p
        unfold S
        split
        · exact slack_nonneg h
        · exact le_rfl
      · intro p
        unfold S
        split
        · exact slack_le _ _ _ _
        · positivity
      · intro p hp
        simp [S,show p ≠ 0 by omega]
      · intro p L b t g v
        cases p with
        | zero =>
          simpa only [shiftedGain,Nat.zero_le,ite_true,Nat.sub_zero,S,ite_false,
            Nat.succ_ne_zero,mul_zero,add_zero] using empty_charge (k:=k) h v
        | succ p =>
          simp [active,shiftedGain,S]
          positivity
    obtain ⟨q,hm,hmax⟩ := Q.exists_max_image (fun q => q 1) hQ
    have hsmall : (Q.erase q).card ≤ k - 1 := by
      rw [card_erase_of_mem hm]
      exact Nat.sub_le_sub_right hq 1
    obtain ⟨R,hR,hR0,hR1,hR2,hR3⟩ :=
      ih (Q.erase q) (erase_ssubset hm) (erase_budget h q) hsmall
    let S : ℕ → ℝ := fun p => Nat.casesOn p (slack X Y Q A) R
    refine ⟨S,rfl,?_,?_,?_,?_⟩
    · rintro (_|p)
      · exact slack_nonneg h
      · exact hR0 p
    · rintro (_|p)
      · exact slack_le _ _ _ _
      · exact hR1 p
    · rintro (_|p) hp
      · omega
      · exact hR2 p (by have := card_pos.mpr hQ; omega)
    intro p L b t g v
    cases p with
    | zero =>
      have hu := one_bound v h hn hq hm hmax
      simp only [shiftedGain,Nat.zero_le,ite_true,Nat.sub_zero,S,hR]
      exact hu
    | succ p =>
      have hs := hR3 p L b t g v
      rw [show k-1-p = k-(p+1) by omega,sum_filter] at hs
      change _ + ((L:ℝ)-t)*R p ≤ _ + (t:ℝ)*R (p+1)
      refine le_trans (le_of_eq (congrArg (fun z : ℝ => z + ((L:ℝ)-t)*R p) ?_)) hs
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y < q 1
      · have he := active_insert (notMem_erase q Q) hy
        rw [insert_erase hm] at he
        simp [he,hy,shiftedGain]
      · have he := (no_active (Q:=Q) (y:=y)
          (fun z hz hlt => hy (hlt.trans_le (hmax z hz)))).1
        simp [hy,he,shiftedGain]

def wA (p : ℕ) : ℕ := [1000000,368330,0,20286].getD p 0
def wB (p : ℕ) : ℕ :=
  [0,76671,295963,216333,200722,170257,147120,128298,112470,96275,82858,71276,
    61294,52558,44914,38268,32666,27925,23882,20425,17467,14935,12770,10917,64364].getD p 0

def carry (p : ℕ) := wA p*300000 + wB p*450000
def capacity (p : ℕ) := wA p*700000 + wB p*550000
def slope (p : ℕ) := wA p*55000 + wB p*60000
def fee (k p : ℕ) := (wA p + wB p)*1000000 + slope p*(k-p)
def levels (k : ℕ) := min k 24 + 1
def residual (k : ℕ) := if k < 24 then 0 else carry 24
def price (k : ℕ) := addUp (fee k) (levels k) + residual k
def income (p j : ℕ) :=
  wA p * shiftedGain gA p j + wB p * shiftedGain gB p j

lemma carry_le (p : ℕ) (hp : p < 24) : carry p ≤ capacity (p+1) := by
  have test : (List.range 24).all (fun i => decide (carry i ≤ capacity (i+1))) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp test) p (List.mem_range.mpr hp))

lemma price_le (k : ℕ) (hk : 22 ≤ k) : 4*price k ≤ 1000000000000*(k+5) := by
  by_cases h : k < 24
  · interval_cases k <;> decide +kernel
  have h0 : price 24 = 7238794020000 := by decide +kernel
  have h1 : addUp slope 25 = 197611560000 := by decide +kernel
  have he : price k = price 24 + addUp slope 25 * (k-24) := by
    have hl : levels k = 25 := by unfold levels; omega
    have hr : residual k = residual 24 := by simp [residual,h]
    suffices hu : addUp (fee k) 25 = addUp (fee 24) 25 + addUp slope 25 * (k-24) by
      rw [price,price,hl,hr,show levels 24 = 25 by decide,hu,add_right_comm]
    rw [addUp_eq,addUp_eq,addUp_eq,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have ht : k-p = 24-p + (k-24) := by have := mem_range.mp hp; omega
    unfold fee
    rw [ht]
    ring
  rw [he,h0,h1]
  omega

lemma coverage {j k : ℕ} (hj : j ≤ k) :
    1000000000000 ≤ ∑ p ∈ range (levels k), income p j := by
  by_cases h : j < 24
  · have test : (List.range 24).all (fun i =>
        decide (1000000000000 ≤ addUp (fun p => income p i) (i+1))) = true := by
      decide +kernel
    have hs := of_decide_eq_true ((List.all_eq_true.mp test) j (List.mem_range.mpr h))
    change 1000000000000 ≤ addUp (fun p => income p j) (j+1) at hs
    rw [addUp_eq] at hs
    exact hs.trans (sum_le_sum_of_subset_of_nonneg
      (range_mono (show j+1 ≤ levels k by unfold levels; omega)) (by intros; omega))
  · have ht : 1000000000000 ≤ addUp (fun p => wA p*282257+wB p*300923) 25 := by
      decide +kernel
    rw [addUp_eq] at ht
    rw [show levels k = 25 by unfold levels; omega]
    refine ht.trans (sum_le_sum fun p hp => ?_)
    have hp' : p ≤ j := by have := mem_range.mp hp; omega
    have hga (s : ℕ) : 282257 ≤ gA s := by
      by_cases he : s < 15
      · interval_cases s <;> decide +kernel
      · simp [gA,he]
    have hgb (s : ℕ) : 300923 ≤ gB s := by
      by_cases he : s < 13
      · interval_cases s <;> decide +kernel
      · simp [gB,he]
    simp only [income,shiftedGain,ite_eq_left hp']
    exact add_le_add (Nat.mul_le_mul_left _ (hga _)) (Nat.mul_le_mul_left _ (hgb _))

lemma carries {S : ℕ → ℝ} {N : ℝ} {k : ℕ}
    (hS : ∀ p, 0 ≤ S p) (hN : ∀ p, S p ≤ N) (hz : ∀ p, k < p → S p = 0) :
    (∑ p ∈ range (levels k), (carry p:ℝ)*S (p+1)) ≤
    (∑ p ∈ range (levels k), (capacity p:ℝ)*S p) + residual k*N := by
  let u := min k 24
  have he : (carry u:ℝ)*S (u+1) ≤ residual k*N := by
    by_cases h : k < 24
    · simp [u,min_eq_left h.le,hz k.succ (Nat.lt_succ_self k),residual,h]
    · simp only [u,min_eq_right (le_of_not_gt h),residual,h,ite_false]
      exact mul_le_mul_of_nonneg_left (hN _) (by positivity)
  have hb : (∑ p ∈ range u, (carry p:ℝ)*S (p+1)) ≤
      ∑ p ∈ range u, (capacity (p+1):ℝ)*S (p+1) := by
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (carry_le p (lt_of_lt_of_le (mem_range.mp hp) (min_le_right k 24)))) (hS _)
  unfold levels
  rw [sum_range_succ, sum_range_succ' (f:=fun p => (capacity p:ℝ)*S p)]
  exact add_le_add (hb.trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (hS _)))) he

lemma finite_count {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} {k d : ℕ}
    (h : budget X Y Q A) (hn : X.card = 4*d) (hq : Q.card ≤ k) :
    (Y.card:ℝ) * (1000000000000 * (X.card:ℝ)^2) ≤ (price k : ℝ) * X.card * A := by
  obtain ⟨S,_,hS,hN,hz,hp⟩ := chain_bound h hn hq
  have hh (p : ℕ) :
      (∑ y ∈ Y, (income p (active Q y):ℝ) * (X.card:ℝ)^2) +
        (capacity p:ℝ)*S p ≤ (fee k p:ℝ)*X.card*A + (carry p:ℝ)*S (p+1) := by
    have h1 := mul_le_mul_of_nonneg_left (hp p _ _ _ _ validA) (Nat.cast_nonneg (α:=ℝ) (wA p))
    have h2 := mul_le_mul_of_nonneg_left (hp p _ _ _ _ validB) (Nat.cast_nonneg (α:=ℝ) (wB p))
    have hi : (∑ y ∈ Y, (income p (active Q y):ℝ) * (X.card:ℝ)^2) =
        wA p * (∑ y ∈ Y, (shiftedGain gA p (active Q y):ℝ)*(X.card:ℝ)^2) +
        wB p * (∑ y ∈ Y, (shiftedGain gB p (active Q y):ℝ)*(X.card:ℝ)^2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      unfold income
      push_cast
      ring
    rw [hi]
    unfold capacity fee slope carry
    push_cast at h1 h2 ⊢
    linarith only [h1,h2]
  have hs := sum_le_sum (s:=range (levels k)) (fun p _ => hh p)
  rw [sum_add_distrib, sum_add_distrib, sum_comm, ← sum_mul, ← sum_mul] at hs
  have hlow : (Y.card:ℝ)*(1000000000000*(X.card:ℝ)^2) ≤
      ∑ y ∈ Y, ∑ p ∈ range (levels k), (income p (active Q y):ℝ) * (X.card:ℝ)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun y _ => ?_
    have he := (Nat.cast_le (α:=ℝ)).mpr (coverage ((active_le Q y).trans hq))
    rw [Nat.cast_sum,Nat.cast_ofNat] at he
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  rw [price, Nat.cast_add, addUp_eq, Nat.cast_sum]
  linarith only [hlow,hs,carries hS hN hz]

lemma grid_necessary {k n d : ℕ} {ε : ℝ} (hdv : n = 4*d)
    (hn : 0 < (n:ℝ)) (hw : Works k ε) :
    (1000000000000 : ℝ) * (n:ℝ)^2 ≤ (price k : ℝ) * ε * ((n:ℝ)+k)^2 := by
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
  have hs := finite_count hb (hc.trans hdv) hQ
  rw [hc,hd] at hs
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs]

/-- The retained grid has side n in an original grid of side n+k.
Allow any real ε, using an arbitrarily large finite n. -/
lemma necessary {k : ℕ} {ε : ℝ}
    (hw : Works k ε) :
    (1000000000000:ℝ) ≤ price k * ε := by
  by_contra! hlt
  let D := (1000000000000:ℝ) - price k * ε
  have hD : 0 < D := sub_pos.mpr hlt
  obtain ⟨d,hd⟩ := exists_nat_gt (max 1 ((2 * (k:ℝ) + (k:ℝ)^2) * 1000000000000 / D))
  let n := 4*d
  have hn := hd.trans_le (show (d:ℝ) ≤ n from Nat.cast_le.mpr (by unfold n; omega))
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn
  have hn0 := lt_trans zero_lt_one hn1
  have hstrict := (div_lt_iff₀ hD).mp hn2
  have hnum : 2 * (n:ℝ) * k + (k:ℝ)^2 ≤ n * (2 * (k:ℝ) + (k:ℝ)^2) := by
    linarith only [mul_le_mul_of_nonneg_right hn1.le (sq_nonneg (k:ℝ))]
  have hh := grid_necessary (n:=n) (d:=d) rfl hn0 hw
  apply lt_irrefl ((n:ℝ)^2 * D)
  calc
    _ ≤ ((n:ℝ)+k)^2 * D := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn0.le (le_add_of_nonneg_right (Nat.cast_nonneg _)) 2) hD.le
    _ ≤ (2 * (n:ℝ) * k + (k:ℝ)^2) * 1000000000000 := by unfold D; linarith only [hh]
    _ ≤ n * (2 * (k:ℝ) + (k:ℝ)^2) * 1000000000000 :=
      mul_le_mul_of_nonneg_right hnum (by norm_num)
    _ = n * ((2 * (k:ℝ) + (k:ℝ)^2) * 1000000000000) := by ring
    _ < n * (n * D) := mul_lt_mul_of_pos_left hstrict hn0
    _ = (n:ℝ)^2 * D := by ring


end P.GridBound


open P.GridBound Finset
namespace P.GridExtra
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def numerator (k : ℕ) : ℕ :=
  [2420,2288,2172,2069,1977,1895,1820,1752,1689,1631,1578,1528].getD (k-10) 0

lemma numerical (k : ℕ) (hl : 10 ≤ k) (hu : k ≤ 21) :
    price k * numerator k < 1000000000000 * 10000 := by
  interval_cases k <;> decide +kernel

theorem stronger (k : ℕ) (hl : 10 ≤ k) (hu : k ≤ 21) (ε : ℝ)
    (hw : P.Works k ε) : (numerator k : ℝ) / 10000 < ε := by
  have pn : (price k : ℝ) * (numerator k : ℝ) < 1000000000000 * 10000 := by
    exact_mod_cast numerical k hl hu
  have h := necessary hw
  by_contra! hle
  have hm := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (price k) : (0:ℝ) ≤ price k)
  linarith only [h,hm,pn]


/- The price is linear in k from 24 on. The sizes 22 and 23 are checked directly. -/
lemma price_lt (k : ℕ) (hk : 22 ≤ k) : 4*price k < 1000000000000*(k+5) := by
  by_cases h : k < 24
  · interval_cases k <;> decide +kernel
  have h0 : price 24 = 7238794020000 := by decide +kernel
  have h1 : addUp slope 25 = 197611560000 := by decide +kernel
  have he : price k = price 24 + addUp slope 25 * (k-24) := by
    have hl : levels k = 25 := by unfold levels; omega
    have hr : P.GridBound.residual k = P.GridBound.residual 24 := by simp [P.GridBound.residual,h]
    suffices hu : addUp (fee k) 25 = addUp (fee 24) 25 + addUp slope 25 * (k-24) by
      rw [price,price,hl,hr,show levels 24 = 25 by decide,hu,add_right_comm]
    rw [addUp_eq,addUp_eq,addUp_eq,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have ht : k-p = 24-p + (k-24) := by have := mem_range.mp hp; omega
    unfold fee
    rw [ht]
    ring
  rw [he,h0,h1]
  omega


theorem strict_from22 (k : ℕ) (hk : 22 ≤ k) (ε : ℝ) (hw : P.Works k ε) :
    4 / ((k : ℝ) + 5) < ε := by
  have hg := necessary hw
  have hp : (4:ℝ) * price k < 1000000000000 * ((k:ℝ)+5) := by
    exact_mod_cast price_lt k hk
  have hd : 0 < (k:ℝ)+5 := by positivity
  by_contra! hc
  have hb := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mp hc)
    (Nat.cast_nonneg (price k) : (0:ℝ) ≤ price k)
  linarith only [hp,hb,mul_le_mul_of_nonneg_right hg hd.le]

end P.GridExtra

theorem P.main : P.Target := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε h hw; have t := P.GridExtra.stronger 10 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 11 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 12 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 13 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 14 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 15 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 16 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 17 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 18 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 19 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 20 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro ε h hw; have t := P.GridExtra.stronger 21 (by norm_num) (by norm_num) ε hw; norm_num [P.GridExtra.numerator] at t h; linarith
  · intro k hk ε h hw; exact absurd (P.GridExtra.strict_from22 k hk ε hw) (not_lt.mpr h)

end

end WeakNets.TenUpLower
