import Mathlib
import WeakNets.EveryKLower.Statement

namespace WeakNets.EveryKLower

/-!
# A finite stretched-grid lower bound for planar weak nets

The grid has n+k rows and columns. After seeing the probes, retain n rows and
n columns with good separation. Each row is partitioned by the comparisons
with probes above it. Sum the log size of the class of each retained cell.

Insert probes in order of increasing height. The classes about to split form
one selection that the net must keep small. For each fixed column, its final
classes form another such selection. These two uses of the net property give
opposite bounds on the same sum. The proof uses natural logs throughout.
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

lemma log_budget {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    {x : ℝ} (hx : x ∈ X) {b : ℝ} (hb : 0 < b) :
    (∑ y ∈ Y, value X Q y x) ≤ Y.card * Real.log b + A / b - Y.card := by
  have hs := sum_le_sum (s := Y) (f := fun y => value X Q y x)
      (g := fun y => Real.log b + (block X Q y x).card / b - 1) (by
    intro y _
    have hg := block_pos Q y hx
    have ht := Real.log_le_sub_one_of_pos (div_pos hg hb)
    rw [Real.log_div hg.ne' hb.ne'] at ht
    unfold value
    linarith)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one] at hs
  exact hs.trans (sub_le_sub (add_le_add le_rfl
    (div_le_div_of_nonneg_right (budget_end h x) hb.le)) le_rfl)

lemma finite_count {X Y : Finset ℝ} {Q : Finset Plane} {A : ℝ} (h : budget X Y Q A)
    {n : ℕ} (hX : X.card = n) (hY : Y.card = n) {b : ℝ} (hb : 0 < b) :
    (n:ℝ)^2 * Real.log n ≤
    n * (n * Real.log b + A / b - n) + (Q.card : ℝ) * (A * Real.log 2) := by
  have hs := energy_bound h Q (fun p hp hn => (hn hp).elim)
  have h0 : energy X Y ∅ = (n:ℝ)^2 * Real.log n := by
    simp [energy, value, block, hX, hY, nsmul_eq_mul, pow_two, mul_assoc]
  have hend : energy X Y Q ≤ n * (n * Real.log b + A / b - n) := by
    unfold energy
    rw [sum_comm]
    have hx := sum_le_card_nsmul X (fun x => ∑ y ∈ Y, value X Q y x)
      (Y.card * Real.log b + A / b - Y.card) (fun x hmem => log_budget h hmem hb)
    rwa [nsmul_eq_mul, hX, hY] at hx
  rw [h0] at hs
  exact hs.trans (add_le_add hend le_rfl)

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

/-- The grid forces a finite inequality for every positive n. Taking the log
tangent at ε n makes the cost of the discarded cells a linear function of n. -/
lemma necessary {k n : ℕ} {ε : ℝ} (he : 0 < ε) (hn : 0 < (n:ℝ)) (hw : Works k ε) :
    (n:ℝ)^2 * (Real.log (1 / ε) - k * ε * Real.log 2) ≤
    (2 * (n:ℝ) * k + (k:ℝ)^2) * (1 + k * ε * Real.log 2) := by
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
  have hs := finite_count hb hc hd (mul_pos he hn)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hQ : (Q.card:ℝ) ≤ k)
    (show 0 ≤ ε * ((n:ℝ)+k)^2 * Real.log 2 by positivity)
  have hh := hs.trans (add_le_add le_rfl hmul)
  have hdiv : (n:ℝ) * (ε * ((n:ℝ)+k)^2 / (ε * n)) = ((n:ℝ)+k)^2 := by
    field_simp
  rw [Real.log_mul he.ne' hn.ne', mul_sub, mul_add, hdiv] at hh
  rw [Real.log_div one_ne_zero he.ne', Real.log_one]
  linarith only [hh]

end P.GridBound

/-- Use a grid large enough that the dropped rows and columns fit in the strict gap. -/
theorem P.main : P.Target := by
  intro k ε he _ hk hw
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  change (k : ℝ) * ε < Real.log (1 / ε) / Real.log 2 at hk
  let D := Real.log (1 / ε) - k * ε * Real.log 2
  let C := 1 + k * ε * Real.log 2
  have hD : 0 < D := sub_pos.mpr ((lt_div_iff₀ hl).mp hk)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((2 * (k:ℝ) + (k:ℝ)^2) * C / D))
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn
  have hn0 := lt_trans zero_lt_one hn1
  have hstrict := (div_lt_iff₀ hD).mp hn2
  have hnum : 2 * (n:ℝ) * k + (k:ℝ)^2 ≤ n * (2 * (k:ℝ) + (k:ℝ)^2) := by
    linarith only [mul_le_mul_of_nonneg_right hn1.le (sq_nonneg (k:ℝ))]
  apply lt_irrefl ((n:ℝ)^2 * D)
  calc
    _ ≤ (2 * (n:ℝ) * k + (k:ℝ)^2) * C := P.GridBound.necessary he hn0 hw
    _ ≤ n * (2 * (k:ℝ) + (k:ℝ)^2) * C := mul_le_mul_of_nonneg_right hnum hC.le
    _ = n * ((2 * (k:ℝ) + (k:ℝ)^2) * C) := by ring
    _ < n * (n * D) := mul_lt_mul_of_pos_left hstrict hn0
    _ = (n:ℝ)^2 * D := by ring

end

end WeakNets.EveryKLower
