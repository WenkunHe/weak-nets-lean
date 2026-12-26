import Mathlib
import WeakNets.TenToTwentyLower.Statement

namespace WeakNets.TenToTwentyLower

/-!
# A finite stretched-grid bound with rational split potentials

The comparison classes, stretched grid and geometric separation lemmas are
from the accepted k-log proof. Here we charge a potential for each class.
The potential is a supremum of lines. Its split and endpoint inequalities
need only arithmetic, which allows short integer certificates.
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

lemma potential {L b a r m n : ℝ} (h : admissible L b a r m) (hn : 0 ≤ n) :
    ∃ v : ℝ → ℝ, Split v (b*n) (m*n^2) ∧
      (∀ t, 0 ≤ t → v t ≤ L*t^2) ∧ (a-r-m)*n^2 ≤ v n := by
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
  refine ⟨v, ⟨le_antisymm (by simpa using hi 0 le_rfl) (nn 0 le_rfl), ?_⟩, hi, ?_⟩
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

lemma pay_row {X : Finset ℝ} {Q : Finset Plane} {y C L b a r m : ℝ}
    (hc : pays X Q y C) (h : admissible L b a r m) :
    (a-r-((active Q y : ℝ)+1)*m) * (X.card : ℝ)^2 ≤
      L * (∑ x ∈ X, ((block X Q y x).card : ℝ)) + b * X.card * C := by
  obtain ⟨v,hs,hu,hl⟩ := potential h (Nat.cast_nonneg X.card)
  have hsum : score X Q y v ≤ L * (∑ x ∈ X, ((block X Q y x).card : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hg := block_pos Q y hx
    apply (div_le_iff₀ hg).mpr
    rw [mul_assoc, ← pow_two]
    exact hu _ hg.le
  linarith only [hsum, hl, hc v _ _ hs]

/-- Sum over all rows, allowing each row its own comparison bound.
The tree term costs only one budget per probe. -/
lemma pay_all {X Y : Finset ℝ} {Q : Finset Plane} {A L b : ℝ}
    (h : budget X Y Q A) (hL : 0 ≤ L) (hb : 0 ≤ b)
    (f : ℕ → ℝ)
    (hf : ∀ j ≤ Q.card, ∃ a r m : ℝ,
      admissible L b a r m ∧ f j ≤ a-r-((j:ℝ)+1)*m) :
    (∑ y ∈ Y, f (active Q y) * (X.card:ℝ)^2) ≤
      (L+b*Q.card) * (X.card:ℝ) * A := by
  obtain ⟨C,hC,hpay⟩ := total_cost h Q (fun _ hp hn => (hn hp).elim)
  have hw : (∑ y ∈ Y, ∑ x ∈ X, ((block X Q y x).card:ℝ)) ≤ X.card * A := by
    rw [sum_comm]
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul X (fun x => ∑ y ∈ Y, ((block X Q y x).card:ℝ)) A
        (fun x _ => budget_end h x)
  calc
    _ ≤ ∑ y ∈ Y, (L * (∑ x ∈ X, ((block X Q y x).card:ℝ)) + b * X.card * C y) := by
      refine sum_le_sum fun y _ => ?_
      obtain ⟨a,r,m,ha,ha'⟩ := hf _ (active_le Q y)
      exact (mul_le_mul_of_nonneg_right ha' (sq_nonneg _)).trans (pay_row (hpay y) ha)
    _ = L * (∑ y ∈ Y, ∑ x ∈ X, ((block X Q y x).card:ℝ)) + b * X.card * ∑ y ∈ Y, C y := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ L * (X.card * A) + b * X.card * (Q.card * A) :=
      add_le_add (mul_le_mul_of_nonneg_left hw hL) (mul_le_mul_of_nonneg_left hC (by positivity))
    _ = _ := by ring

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

def gain (w p j : ℕ) : ℝ :=
  if p ≤ j then ((w / (j-p+1) : ℕ) : ℝ) else 0

lemma uniform_aux (w j : ℕ) (hw : 0 < (w:ℝ)) :
    ∃ a r m : ℝ, admissible w 0 a r m ∧ gain w 0 j ≤ a-r-((j:ℝ)+1)*m := by
  let s := (j:ℝ)+1
  have hs : 0 < s := by unfold s; positivity
  refine ⟨2*w/s, 0, w/s^2, ⟨hw,le_rfl,le_rfl,by positivity,?_⟩,?_⟩
  · intro d
    right
    simp only [zero_mul,sub_zero,zero_div,zero_add]
    apply le_of_eq
    ring
  · have hd : ((w / (j+1) : ℕ) : ℝ) * s ≤ w := by
      unfold s
      exact_mod_cast Nat.div_mul_le_self w (j+1)
    simp only [gain, Nat.zero_le, ite_true, Nat.sub_zero]
    refine ((le_div_iff₀ hs).mpr hd).trans (le_of_eq ?_)
    change (w:ℝ)/s = 2*w/s - 0 - s*(w/s^2)
    field_simp
    ring

/-- The uniform-column selection after deleting the p highest probes,
with integer rounding down. -/
lemma uniform {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    (w p : ℕ) :
    (∑ y ∈ Y, gain w p (active Q y) * (X.card:ℝ)^2) ≤ (w:ℝ) * X.card * A := by
  induction p generalizing Y Q with
  | zero =>
    by_cases hw : w = 0
    · simp [hw,gain]
    have hw' : 0 < (w:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
    simpa only [zero_mul,add_zero] using pay_all h hw'.le le_rfl (gain w 0)
      (fun j _ => uniform_aux w j hw')
  | succ p ih =>
    rcases Q.eq_empty_or_nonempty with he|hQ
    · have ha := budget_nonneg h
      simp [he,active,gain]
      positivity
    obtain ⟨q,hq,hmax⟩ := Q.exists_max_image (fun z => z 1) hQ
    refine le_trans (le_of_eq ?_) (ih (erase_budget h q))
    rw [sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y < q 1
    · have he := active_insert (notMem_erase q Q) hy
      rw [insert_erase hq] at he
      simp [he, hy, gain]
    · have he : active Q y = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro z hz
        obtain ⟨hz,hlt⟩ := mem_filter.mp hz
        exact hy (hlt.trans_le (hmax z hz))
      simp [hy, he, gain]

/-- Everything in a certificate is natural-number data. The last triple
repeats after the end of the list. Weights are indexed starting from zero,
so w p is the weight for deleting p+1 probes. -/
structure Profile where
  L : ℕ
  b : ℕ
  terms : List (ℕ × ℕ × ℕ)
  last : ℕ × ℕ × ℕ
  weights : List ℕ

def Profile.row (c : Profile) (j : ℕ) := c.terms.getD j c.last
def Profile.w (c : Profile) (p : ℕ) := c.weights.getD p 0

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

lemma addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp, ih, sum_range_succ]

def extra (c : Profile) (j : ℕ) := addUp (fun p => c.w p / (j-p)) j
def price (c : Profile) (k : ℕ) := c.L + c.b * k + addUp c.w k

def verifyRow (c : Profile) (j : ℕ) : Bool :=
  let t := c.row j
  let a := t.1
  let r := t.2.1
  let m := t.2.2
  decide (c.L + r + (j+1)*m ≤ a + extra c j) &&
  decide (a ≤ c.b * 32) &&
  (List.range 32).all fun d =>
    decide ((a-c.b*d)^2 * 2^d ≤ 4*c.L*(r+m*2^d))

def verify (c : Profile) (K : ℕ) : Bool :=
  decide (0 < c.L) && (List.range (K+1)).all (verifyRow c)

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

lemma verify_pos {c : Profile} {K : ℕ} (ok : verify c K = true) : 0 < c.L := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

lemma sound_row {c : Profile} {K : ℕ} (ok : verify c K = true) {j : ℕ} (hj : j ≤ K) :
    ∃ a r m : ℝ, admissible c.L c.b a r m ∧
      (c.L:ℝ) - extra c j ≤ a-r-((j:ℝ)+1)*m := by
  have hv := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) j
    (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  simp only [verifyRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨hrow,ha⟩,hd⟩ := hv
  refine ⟨_,_,_, sound_lines (verify_pos ok) ha hd,?_⟩
  have hh := (Nat.cast_le (α := ℝ)).mpr hrow
  push_cast at hh
  linarith only [hh]

lemma extra_eq (c : Profile) {j k : ℕ} (hj : j ≤ k) :
    (extra c j : ℝ) = ∑ p ∈ range k, gain (c.w p) (p+1) j := by
  rw [extra, addUp_eq, Nat.cast_sum]
  trans ∑ p ∈ range j, gain (c.w p) (p+1) j
  · refine sum_congr rfl fun p hp => ?_
    have hp' : p+1 ≤ j := mem_range.mp hp
    simp only [gain, ite_eq_left hp', show j-(p+1)+1 = j-p by omega]
  · refine sum_subset (range_mono hj) fun p _ hp => ?_
    have hp' : ¬ p+1 ≤ j := fun hh => hp (mem_range.mpr hh)
    simp [gain,hp']

lemma charge_extra {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} {k : ℕ}
    (h : budget X Y Q A) (hq : Q.card ≤ k) (c : Profile) :
    (∑ y ∈ Y, (extra c (active Q y) : ℝ) * (X.card:ℝ)^2) ≤
      (addUp c.w k : ℝ) * X.card * A := by
  have hs := sum_le_sum (s := range k) (fun p _ => uniform h (c.w p) (p+1))
  rw [sum_comm] at hs
  rw [addUp_eq, Nat.cast_sum, sum_mul, sum_mul]
  refine le_trans (le_of_eq ?_) hs
  refine sum_congr rfl fun y _ => ?_
  rw [extra_eq c ((active_le Q y).trans hq), sum_mul]

/-- Finite weighted inequality, including the case of fewer than k probes. -/
lemma finite_count {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} {k K : ℕ} {c : Profile}
    (h : budget X Y Q A) (hq : Q.card ≤ k) (ok : verify c K = true) (hk : k ≤ K) :
    (Y.card:ℝ) * (c.L * (X.card:ℝ)^2) ≤ (price c k : ℝ) * X.card * A := by
  have hbase := pay_all h (Nat.cast_nonneg c.L) (Nat.cast_nonneg c.b)
    (fun j => (c.L:ℝ) - extra c j) (fun _ hj => sound_row ok (hj.trans (hq.trans hk)))
  have hsum := add_le_add hbase (charge_extra h hq c)
  rw [← sum_add_distrib] at hsum
  have hA := budget_nonneg h
  calc
    _ = ∑ _y ∈ Y, (c.L:ℝ) * (X.card:ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((c.L:ℝ) + c.b * Q.card) * X.card * A + (addUp c.w k:ℝ) * X.card * A := by
      refine le_trans (le_of_eq ?_) hsum
      refine sum_congr rfl fun y _ => ?_
      ring
    _ = ((c.L:ℝ) + c.b * Q.card + addUp c.w k) * X.card * A := by ring
    _ ≤ _ := by
      unfold price
      push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) (by positivity))) le_rfl)
        (by positivity)) hA

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def c0 : Profile :=
  ⟨1000000, 110000,
  [(2000000, 0, 1000000), (1109612, 207815, 145899), (851038, 150929, 61820), (720819, 129896, 30231), (662970, 170707, 6379), (627681, 155180, 2756), (599374, 142725, 300)],
  (595572, 141057, 0),
  [390001, 290351, 254826, 217936, 199538, 186261, 176289, 169084, 163357, 158619, 154603, 151133, 148090, 145388, 142964]⟩
theorem ok0 : verify c0 15 = true := by decide +kernel
theorem price10 : 2313 * price c0 10 ≤ 10000 * c0.L := by decide +kernel
theorem price11 : 2179 * price c0 11 ≤ 10000 * c0.L := by decide +kernel
theorem price12 : 2062 * price c0 12 ≤ 10000 * c0.L := by decide +kernel
theorem price13 : 1959 * price c0 13 ≤ 10000 * c0.L := by decide +kernel
theorem price14 : 1866 * price c0 14 ≤ 10000 * c0.L := by decide +kernel
theorem price15 : 1784 * price c0 15 ≤ 10000 * c0.L := by decide +kernel
def c1 : Profile :=
  ⟨1000000, 71000,
  [(2000000, 0, 1000000), (1072056, 137109, 181974), (785927, 96479, 79541), (642720, 103273, 36862), (570569, 111632, 18010), (522131, 97876, 11656), (488739, 88392, 7959), (463877, 122335, 443), (455429, 117536, 1)],
  (455411, 117527, 0),
  [429001, 334675, 297664, 263473, 245256, 232063, 221755, 208832, 200781, 194457, 189215, 184747, 180865, 177441, 174384, 171638, 169139, 166861, 164766, 162827]⟩
theorem ok1 : verify c1 20 = true := by decide +kernel
theorem price16 : 1709 * price c1 16 ≤ 10000 * c1.L := by decide +kernel
theorem price17 : 1641 * price c1 17 ≤ 10000 * c1.L := by decide +kernel
theorem price18 : 1578 * price c1 18 ≤ 10000 * c1.L := by decide +kernel
theorem price19 : 1521 * price c1 19 ≤ 10000 * c1.L := by decide +kernel
theorem price20 : 1469 * price c1 20 ≤ 10000 * c1.L := by decide +kernel

lemma grid_necessary {k K n : ℕ} {ε : ℝ} {c : Profile}
    (ok : verify c K = true) (hk : k ≤ K) (hn : 0 < (n:ℝ)) (hw : Works k ε) :
    (c.L : ℝ) * (n:ℝ)^2 ≤ (price c k : ℝ) * ε * ((n:ℝ)+k)^2 := by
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
  have hs := finite_count hb hQ ok hk
  rw [hc,hd] at hs
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs]

/-- The retained grid has side n in an original grid of side n+k.
Allow any real ε, using an arbitrarily large finite n. -/
lemma necessary {k K : ℕ} {ε : ℝ} {c : Profile}
    (ok : verify c K = true) (hk : k ≤ K) (hw : Works k ε) :
    (c.L:ℝ) ≤ price c k * ε := by
  by_contra! hlt
  let D := (c.L:ℝ) - price c k * ε
  have hD : 0 < D := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((2 * (k:ℝ) + (k:ℝ)^2) * c.L / D))
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn
  have hn0 := lt_trans zero_lt_one hn1
  have hstrict := (div_lt_iff₀ hD).mp hn2
  have hnum : 2 * (n:ℝ) * k + (k:ℝ)^2 ≤ n * (2 * (k:ℝ) + (k:ℝ)^2) := by
    linarith only [mul_le_mul_of_nonneg_right hn1.le (sq_nonneg (k:ℝ))]
  have hh := grid_necessary ok hk hn0 hw
  apply lt_irrefl ((n:ℝ)^2 * D)
  calc
    _ ≤ ((n:ℝ)+k)^2 * D := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn0.le (le_add_of_nonneg_right (Nat.cast_nonneg _)) 2) hD.le
    _ ≤ (2 * (n:ℝ) * k + (k:ℝ)^2) * c.L := by unfold D; linarith only [hh]
    _ ≤ n * (2 * (k:ℝ) + (k:ℝ)^2) * c.L :=
      mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ = n * ((2 * (k:ℝ) + (k:ℝ)^2) * c.L) := by ring
    _ < n * (n * D) := mul_lt_mul_of_pos_left hstrict hn0
    _ = (n:ℝ)^2 * D := by ring

lemma explicit_bound {k K : ℕ} {c : Profile} (ok : verify c K = true)
    (hk : k ≤ K) (t : ℕ) (ht : t * price c k ≤ 10000 * c.L) :
    ∀ ε : ℝ, ε < (t:ℝ)/10000 → ¬ Works k ε := by
  intro ε he hw
  have hL := verify_pos ok
  have hp : 0 < (price c k:ℝ) := by
    unfold price
    positivity
  have hh := (Nat.cast_le (α := ℝ)).mpr ht
  push_cast at hh
  linarith only [necessary ok hk hw, hh, mul_lt_mul_of_pos_left he hp]

end P.GridBound

open P.GridBound in
theorem P.main : P.Target := by
  unfold P.Target
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using explicit_bound ok0 (by decide : 10 ≤ 15) 2313 price10
  · simpa only [Nat.cast_ofNat] using explicit_bound ok0 (by decide : 11 ≤ 15) 2179 price11
  · simpa only [Nat.cast_ofNat] using explicit_bound ok0 (by decide : 12 ≤ 15) 2062 price12
  · simpa only [Nat.cast_ofNat] using explicit_bound ok0 (by decide : 13 ≤ 15) 1959 price13
  · simpa only [Nat.cast_ofNat] using explicit_bound ok0 (by decide : 14 ≤ 15) 1866 price14
  · simpa only [Nat.cast_ofNat] using explicit_bound ok0 (by decide : 15 ≤ 15) 1784 price15
  · simpa only [Nat.cast_ofNat] using explicit_bound ok1 (by decide : 16 ≤ 20) 1709 price16
  · simpa only [Nat.cast_ofNat] using explicit_bound ok1 (by decide : 17 ≤ 20) 1641 price17
  · simpa only [Nat.cast_ofNat] using explicit_bound ok1 (by decide : 18 ≤ 20) 1578 price18
  · simpa only [Nat.cast_ofNat] using explicit_bound ok1 (by decide : 19 ≤ 20) 1521 price19
  · simpa only [Nat.cast_ofNat] using explicit_bound ok1 (by decide : 20 ≤ 20) 1469 price20

end

end WeakNets.TenToTwentyLower
