import Mathlib
import WeakNets.EveryKLower.Statement

namespace WeakNets.EveryKLower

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

theorem P.main : P.Target := by
  intro k hk ε he _ hlt hw
  have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h : P.GridBound.KK * Real.log (1/ε) ≤ k * ε := by
    rcases le_total k 10000 with h | h
    · exact P.GridBound.small_case he h hw
    · exact P.GridBound.large_case he h hw
  have e : 3 / (4 * Real.log 2) * Real.logb 2 (1 / ε) = P.GridBound.KK * Real.log (1/ε) := by
    unfold P.GridBound.KK Real.logb
    field_simp
  rw [e] at hlt
  linarith

end

end WeakNets.EveryKLower
