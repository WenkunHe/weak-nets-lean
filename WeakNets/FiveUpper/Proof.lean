import Mathlib
import WeakNets.FiveUpper.Statement

namespace WeakNets.FiveUpper

/-!
# Five probes at threshold 4/9

The file starts with preliminary lemmas, the construction of a deepest point
and the case of high depth. At lower depth use
three sectors in the dual plane, and a centerpoint on a subset of
one of the small caps. Removing all ranges containing this centerpoint
leaves a family admitting a single Helly point in each sector.
-/
open Classical Set Filter Topology
noncomputable section
namespace P.Fan
set_option maxHeartbeats 1000000

abbrev Sites := Finset Plane
abbrev Form := StrongDual ℝ Plane
def hull (S : Sites) : Set Plane := convexHull ℝ (S : Set Plane)
lemma cv (S : Sites) : Convex ℝ (hull S) := convex_convexHull _ _
lemma cmp (S : Sites) : IsCompact (hull S) := S.finite_toSet.isCompact_convexHull ℝ
lemma inHull {S : Sites} {p : Plane} (hp : p ∈ S) : p ∈ hull S :=
  subset_convexHull ℝ (S : Set Plane) hp

/-- Helly with repetitions, for hulls in a finite family. -/
lemma pierce (F : Finset Sites)
    (tri : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ p ∈ A, p ∈ B ∧ p ∈ C) :
    ∃ p, ∀ A ∈ F, p ∈ hull A := by
  suffices h : (⋂ A ∈ F, hull A).Nonempty by
    obtain ⟨p,hp⟩ := h
    exact ⟨p, mem_iInter₂.mp hp⟩
  apply Convex.helly_theorem' (𝕜 := ℝ) fun X _ => cv X
  intro I hI hi
  rw [finrank_euclideanSpace_fin] at hi
  have hh : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
  rcases hh with h|h|h|h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨0,by simp⟩
  · obtain ⟨A,rfl⟩ := Finset.card_eq_one.mp h
    have a := hI (show A ∈ ({A} : Finset Sites) by simp)
    obtain ⟨p,pa,_⟩ := tri A a A a A a
    exact ⟨p,by simpa using inHull pa⟩
  · obtain ⟨A,B,_,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨p,pa,pb,_⟩ := tri A (hI (by simp)) B (hI (by simp)) B (hI (by simp))
    exact ⟨p,by simp [inHull pa,inHull pb]⟩
  · obtain ⟨A,B,C,_,_,_,rfl⟩ := Finset.card_eq_three.mp h
    obtain ⟨p,pa,pb,pc⟩ := tri A (hI (by simp)) B (hI (by simp)) C (hI (by simp))
    exact ⟨p,by simp [inHull pa,inHull pb,inHull pc]⟩

def cap (P : Sites) (o : Plane) (u : Form) : Sites :=
  P.filter fun p => 0 < u (p-o)
def cut (P : Sites) (o : Plane) (u w : Form) (t : ℝ) : Sites :=
  P.filter fun p => 0 < w (p-o) + t * u (p-o)
def depth (P : Sites) (m : ℕ) (o : Plane) : Prop :=
  ∀ S ⊆ P, m < S.card → o ∈ hull S

variable {P : Sites} {o : Plane} {m : ℕ} {u w : Form}

lemma depth_cap (h : depth P m o) (f : Form) : (cap P o f).card ≤ m := by
  by_contra! hgt
  have hh := h (cap P o f) (Finset.filter_subset _ _) hgt
  have sub : (cap P o f : Set Plane) ⊆ {p | f o < f p} := by
    intro p hp
    have a := (Finset.mem_filter.mp (show p ∈ cap P o f from hp)).2
    rwa [map_sub, sub_pos] at a
  have bad := convexHull_min sub (convex_halfSpace_gt f.isLinear _) hh
  exact lt_irrefl (f o) bad

lemma depth_cut (h : depth P m o) (u w : Form) (t : ℝ) :
    (cut P o u w t).card ≤ m := by
  simpa [cap,cut] using depth_cap h (w + t • u)

lemma enter {s t : ℝ} (hst : s ≤ t) {p : Plane} (hp : p ∈ cut P o u w s)
    (hu : 0 ≤ u (p-o)) : p ∈ cut P o u w t := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨a,b.trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_right hst hu) _)⟩

lemma leave {s t : ℝ} (hst : s ≤ t) {p : Plane} (hp : p ∈ cut P o u w t)
    (hu : u (p-o) ≤ 0) : p ∈ cut P o u w s := by
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨a,b.trans_le
    (add_le_add_right (mul_le_mul_of_nonpos_right hst hu) _)⟩

lemma middle {s t r : ℝ} (h : s ≤ t) (h' : t ≤ r) :
    cut P o u w s ∩ cut P o u w r ⊆ cut P o u w t := by
  intro p hp
  obtain ⟨a,b⟩ := Finset.mem_inter.mp hp
  rcases le_total 0 (u (p-o)) with hu|hu
  · exact enter h a hu
  · exact leave h' b hu

/-- The overlap of the two outer sets is disjoint from the middle set
when the three have no common site. -/
lemma three_count {A B C X Y Z : Sites}
    (ha : A ⊆ X) (hb : B ⊆ Y) (hc : C ⊆ Z)
    (hmid : X ∩ Z ⊆ Y) (hno : ¬∃ p ∈ A, p ∈ B ∧ p ∈ C) :
    A.card + B.card + C.card ≤ (X ∪ Z).card + Y.card := by
  have hu := Finset.card_le_card (Finset.union_subset_union ha hc)
  have hd : Disjoint (A ∩ C) B := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact hno ⟨p,(Finset.mem_inter.mp hp).1,hq,(Finset.mem_inter.mp hp).2⟩
  have hi := Finset.card_le_card (Finset.union_subset
    ((Finset.inter_subset_inter ha hc).trans hmid) hb)
  rw [Finset.card_union_of_disjoint hd] at hi
  have he := Finset.card_union_add_card_inter A C
  omega

def Group (P : Sites) (o : Plane) (u w : Form) (m : ℕ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, s ≤ t → 3 * ((cut P o u w s ∪ cut P o u w t).card + m) ≤ 4 * P.card

def Hit (P : Sites) (o : Plane) (u w : Form) (x y : Plane) : Prop :=
  ∀ S : Sites, 4 * P.card < 9 * S.card → ∀ t : ℝ, S ⊆ cut P o u w t →
    x ∈ hull S ∨ y ∈ hull S

lemma group_probe {I : Set ℝ} (hd : depth P m o) (hg : Group P o u w m I) :
    ∃ x, ∀ S : Sites, 4 * P.card < 9 * S.card → ∀ t ∈ I,
      S ⊆ cut P o u w t → x ∈ hull S := by
  let F := P.powerset.filter fun S => 4 * P.card < 9 * S.card ∧
    ∃ t ∈ I, S ⊆ cut P o u w t
  have tri : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ p ∈ A, p ∈ B ∧ p ∈ C := by
    intro A ha B hb C hc
    obtain ⟨ha',s,hs,hA⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb',t,ht,hB⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨hc',r,hr,hC⟩ := (Finset.mem_filter.mp hc).2
    have aux : ∀ {X Y Z : Sites} {a b c : ℝ}, X ⊆ cut P o u w a →
        Y ⊆ cut P o u w b → Z ⊆ cut P o u w c → a ∈ I → c ∈ I → a ≤ b → b ≤ c →
        4 * P.card < 3 * (X.card + Y.card + Z.card) → ∃ p ∈ X, p ∈ Y ∧ p ∈ Z := by
      intro X Y Z a b c hx hy hz ia ic ab bc big
      by_contra hn
      have hh := three_count hx hy hz (middle ab bc) hn
      have he := hg a ia c ic (ab.trans bc)
      have hh' := depth_cut hd u w b
      omega
    rcases le_total s t with st|ts
    · rcases le_total t r with tr|rt
      · exact aux hA hB hC hs hr st tr (by omega)
      rcases le_total s r with sr|rs
      · obtain ⟨p,a,c,b⟩ := aux hA hC hB hs ht sr rt (by omega)
        exact ⟨p,a,b,c⟩
      · obtain ⟨p,c,a,b⟩ := aux hC hA hB hr ht rs st (by omega)
        exact ⟨p,a,b,c⟩
    · rcases le_total s r with sr|rs
      · obtain ⟨p,b,a,c⟩ := aux hB hA hC ht hr ts sr (by omega)
        exact ⟨p,a,b,c⟩
      rcases le_total t r with tr|rt
      · obtain ⟨p,b,c,a⟩ := aux hB hC hA ht hs tr rs (by omega)
        exact ⟨p,a,b,c⟩
      · obtain ⟨p,c,b,a⟩ := aux hC hB hA hr hs rt ts (by omega)
        exact ⟨p,a,b,c⟩
  obtain ⟨x,hx⟩ := pierce F tri
  refine ⟨x,fun S h t ht hs => hx S (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hs.trans (Finset.filter_subset _ _)),h,t,ht,hs⟩)⟩

lemma two_groups (hd : depth P m o) (I : Set ℝ)
    (h : Group P o u w m I) (h' : Group P o u w m Iᶜ) :
    ∃ x y, Hit P o u w x y := by
  obtain ⟨x,hx⟩ := group_probe hd h
  obtain ⟨y,hy⟩ := group_probe hd h'
  refine ⟨x,y,fun S hs t ht => ?_⟩
  by_cases a : t ∈ I
  · exact Or.inl (hx S hs t a ht)
  · exact Or.inr (hy S hs t a ht)


section
set_option maxHeartbeats 1000000

variable {P : Sites} {o : Plane} {m : ℕ} {u w : Form}

lemma union_bound {s t : ℝ} (hst : s ≤ t) :
    (cut P o u w s ∪ cut P o u w t).card + (cut P o u w s ∩ cap P o u).card ≤
    (cut P o u w s).card + (cut P o u w t ∩ cap P o u).card := by
  have hu : cut P o u w s ∪ cut P o u w t ⊆
      cut P o u w s ∪ (cut P o u w t ∩ cap P o u) := by
    intro p hp
    rw [Finset.mem_union] at hp ⊢
    rcases hp with a|a
    · exact Or.inl a
    rcases le_or_gt (u (p-o)) 0 with h|h
    · exact Or.inl (leave hst a h)
    exact Or.inr (Finset.mem_inter.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,h⟩⟩)
  have hi : cut P o u w s ∩ cap P o u ⊆
      cut P o u w s ∩ (cut P o u w t ∩ cap P o u) := by
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hp
    exact Finset.mem_inter.mpr ⟨a,Finset.mem_inter.mpr ⟨enter hst a (Finset.mem_filter.mp b).2.le,b⟩⟩
  exact (Nat.add_le_add (Finset.card_le_card hu) (Finset.card_le_card hi)).trans_eq
    (Finset.card_union_add_card_inter _ _)

lemma high (hd : depth P m o) (hm : 9 * m ≤ 5 * P.card)
    (hu : (cap P o u).card + m ≤ P.card) (w : Form) :
    ∃ x y, Hit P o u w x y := by
  apply two_groups hd {t | 2 * (cut P o u w t ∩ cap P o u).card + m ≤ P.card}
  · intro s _ t ht hst
    change 2 * (cut P o u w t ∩ cap P o u).card + m ≤ P.card at ht
    have h := union_bound (P := P) (o := o) (u := u) (w := w) hst
    have hs := depth_cut hd u w s
    omega
  · intro s hs t _ hst
    change ¬2 * (cut P o u w s ∩ cap P o u).card + m ≤ P.card at hs
    have h := union_bound (P := P) (o := o) (u := u) (w := w) hst
    have ha := depth_cut hd u w s
    have hb := Finset.card_le_card (show cut P o u w t ∩ cap P o u ⊆ cap P o u from Finset.inter_subset_right)
    omega

end

section
set_option maxHeartbeats 1000000

def Frame (u w : Form) : Prop := ∀ f : Form, ∃ a b : ℝ, ∀ p, f p = a * u p + b * w p

lemma coords (f : Form) (p : Plane) :
    f p = f !₂[1,0] * p 0 + f !₂[0,1] * p 1 := by
  have hp : p = p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  calc
    f p = f (p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane)) := congrArg f hp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

lemma complete {u : Form} (hu : ∃ p, 0 < u p) : ∃ w, Frame u w := by
  let a := u !₂[1,0]
  let b := u !₂[0,1]
  have eq (p) : u p = a * p 0 + b * p 1 := coords u p
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hb
      obtain ⟨p,hp⟩ := hu
      rw [eq p,ha,hb] at hp
      linarith
    refine ⟨EuclideanSpace.proj 0,fun f => ⟨f !₂[0,1] / b,f !₂[1,0],fun p => ?_⟩⟩
    change f p = _ * u p + _ * p 0
    rw [coords f,eq p,ha]
    field_simp
    ring
  · refine ⟨EuclideanSpace.proj 1,fun f =>
      ⟨f !₂[1,0] / a,f !₂[0,1] - f !₂[1,0] / a * b,fun p => ?_⟩⟩
    change f p = _ * u p + _ * p 1
    rw [coords f,eq p]
    field_simp
    ring

variable {P : Sites} {o : Plane} {m : ℕ} {u w : Form}

lemma Frame.inj (hf : Frame u w) {a b : Plane} (ha : u a = u b) (hb : w a = w b) :
    a = b := by
  apply PiLp.ext
  intro i
  obtain ⟨c,d,h⟩ := hf (EuclideanSpace.proj i)
  change EuclideanSpace.proj i a = EuclideanSpace.proj i b
  rw [h a,h b,ha,hb]

lemma Frame.neg (hf : Frame u w) : Frame u (-w) := by
  intro f
  obtain ⟨a,b,h⟩ := hf f
  refine ⟨a,-b,fun p => ?_⟩
  simpa using h p

lemma Frame.flip (hf : Frame u w) : Frame (-u) w := by
  intro f
  obtain ⟨a,b,h⟩ := hf f
  exact ⟨-a,b,fun p => by simpa using h p⟩

lemma rescale {S : Sites} (hs : S ⊆ P) {a b : ℝ} (hb : 0 < b)
    (h : ∀ p ∈ S, 0 < a * u (p-o) + b * w (p-o)) :
    S ⊆ cut P o u w (a/b) := by
  intro p hp
  refine Finset.mem_filter.mpr ⟨hs hp,?_⟩
  apply pos_of_mul_pos_left _ hb.le
  rw [add_mul,mul_right_comm (a / b), div_mul_cancel₀ _ hb.ne']
  linarith only [h p hp]

lemma split_sep (hf : Frame u w) {S : Sites} (hs : S ⊆ P) (ho : o ∉ hull S) :
    (∃ t, S ⊆ cut P o u w t) ∨ (∃ t, S ⊆ cut P o u (-w) t) := by
  obtain ⟨f,c,hc,hf'⟩ := geometric_hahn_banach_point_closed (cv S) (cmp S).isClosed ho
  obtain ⟨a,b,h⟩ := hf f
  have he : ∀ᶠ t : ℝ in 𝓝 b, ∀ p ∈ S, 0 < a * u (p-o) + t * w (p-o) := by
    apply S.eventually_all.mpr
    intro p hp
    have hh := sub_pos.mpr (hc.trans (hf' p (inHull hp)))
    rw [← map_sub,h] at hh
    have hcon : Continuous (fun t => a * u (p-o) + t * w (p-o)) := by fun_prop
    exact continuousAt_const.eventually_lt hcon.continuousAt hh
  obtain ⟨t,ht,ha⟩ : ∃ t : ℝ, t ≠ 0 ∧ ∀ p ∈ S, 0 < a * u (p-o) + t * w (p-o) := by
    by_cases h0 : b = 0
    · subst b
      obtain ⟨t,ht,ha⟩ := he.exists_lt
      exact ⟨t,ht.ne,ha⟩
    exact ⟨b,h0,he.self_of_nhds⟩
  rcases lt_or_gt_of_ne ht with hn|hp
  · right
    refine ⟨_,rescale (u := u) (w := -w) (a := a) hs (neg_pos.mpr hn) ?_⟩
    intro p hp
    change 0 < a * u (p-o) + (-t) * (-(w (p-o)))
    rw [neg_mul_neg]
    exact ha p hp
  · exact Or.inl ⟨_,rescale hs hp ha⟩

def Success (P : Sites) : Prop :=
  ∃ Q : Sites, Q.card ≤ 5 ∧ ∀ S ⊆ P, 4 * P.card < 9 * S.card →
    ∃ p ∈ Q, p ∈ hull S

lemma finish (hf : Frame u w) (hp : ∃ x y, Hit P o u w x y)
    (hn : ∃ x y, Hit P o u (-w) x y) : Success P := by
  obtain ⟨a,b,hab⟩ := hp
  obtain ⟨c,d,hcd⟩ := hn
  refine ⟨{o,a,b,c,d},?_,?_⟩
  · have h1 := Finset.card_insert_le o ({a,b,c,d} : Sites)
    have h2 := Finset.card_insert_le a ({b,c,d} : Sites)
    have h3 := Finset.card_insert_le b ({c,d} : Sites)
    have h4 := Finset.card_insert_le c ({d} : Sites)
    have h5 := Finset.card_singleton d
    omega
  intro S hs h
  by_cases ho : o ∈ hull S
  · exact ⟨o,by simp,ho⟩
  rcases split_sep hf hs ho with ⟨t,ht⟩|⟨t,ht⟩
  · rcases hab S h t ht with ha|hb
    · exact ⟨a,by simp,ha⟩
    · exact ⟨b,by simp,hb⟩
  · rcases hcd S h t ht with hc|hd
    · exact ⟨c,by simp,hc⟩
    · exact ⟨d,by simp,hd⟩

end

section
set_option maxHeartbeats 1400000

variable {P S : Sites} {o p q : Plane} {m : ℕ} {u w : Form} {s t : ℝ}

/-- The two sites straddle the given ray. The second one may be behind the origin
but the line of slope s guarantees that their crossing is forward. -/
lemma along {p q : Plane} (hp : p ∈ S) (hq : q ∈ S)
    (hu : 0 < u (p-o)) (hs : w (p-o) + s * u (p-o) = 0)
    (hn : w (p-o) + t * u (p-o) < 0)
    (hq1 : 0 < w (q-o) + t * u (q-o)) (hq2 : 0 < w (q-o) + s * u (q-o)) :
    ∃ x ∈ hull S, 0 < u (x-o) ∧ w (x-o) + t * u (x-o) = 0 := by
  let a := w (q-o) + t * u (q-o)
  let b := -(w (p-o) + t * u (p-o))
  have ha : 0 < a := hq1
  have hb : 0 < b := neg_pos.mpr hn
  have hc := add_pos ha hb
  have he : a / (a+b) + b / (a+b) = 1 := by
    rw [← add_div,div_self hc.ne']
  let x := (a / (a+b)) • p + (b / (a+b)) • q
  have hX : x ∈ hull S := cv S (inHull hp) (inHull hq)
    (div_nonneg ha.le hc.le) (div_nonneg hb.le hc.le) he
  have lin (f : Form) : f (x-o) = (a * f (p-o) + b * f (q-o)) / (a+b) := by
    change f ((a / (a+b)) • p + (b / (a+b)) • q - o) = _
    rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_sub,map_sub]
    field_simp
    ring
  refine ⟨x,hX,?_,?_⟩
  · rw [lin]
    apply div_pos _ hc
    calc
      _ = (w (q-o) + s * u (q-o)) * u (p-o) := by
        unfold a b
        linear_combination -u (q-o) * hs
      _ > 0 := mul_pos hq2 hu
  · rw [lin, lin,← mul_div_assoc,← add_div]
    unfold a b
    ring

def roots (P : Sites) (o : Plane) (u w : Form) :=
  P.image fun p => -(w (p-o)) / u (p-o)

lemma ray_bound (hs : S ⊆ P) (hj : m ≤ S.card)
    (hold : ¬∃ x ∈ hull S, 0 < u (x-o) ∧ w (x-o) + t * u (x-o) = 0)
    (hstart : ∃ p ∈ S, 0 < u (p-o) ∧ w (p-o) + t * u (p-o) < 0) :
    ∃ s ∈ roots P o u w, t < s ∧ (cut P o u w s).card + m ≤ P.card := by
  let V := S.filter fun p => 0 < u (p-o) ∧ w (p-o) + t * u (p-o) < 0
  let f := fun p : Plane => -(w (p-o)) / u (p-o)
  have hv : V.Nonempty := by
    obtain ⟨p,hp,h⟩ := hstart
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,h⟩⟩
  obtain ⟨p,hp,hmin⟩ := V.exists_min_image f hv
  obtain ⟨hp',hu,hn⟩ := Finset.mem_filter.mp hp
  have he : w (p-o) + f p * u (p-o) = 0 := by
    unfold f
    rw [div_mul_cancel₀ _ hu.ne',add_neg_cancel]
  have ht : t < f p := by
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [he,hn]
  refine ⟨f p, Finset.mem_image.mpr ⟨p,hs hp',rfl⟩,ht,?_⟩
  have dis : Disjoint (cut P o u w (f p)) S := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have hx := (Finset.mem_filter.mp hq).2
    by_cases hqu : 0 < w (q-o) + t * u (q-o)
    · exact hold (along hp' hq' hu he hn hqu hx)
    have hpos : 0 < u (q-o) := by
      by_contra! h
      exact hqu (hx.trans_le (add_le_add_right (mul_le_mul_of_nonpos_right ht.le h) _))
    have hneg : w (q-o) + t * u (q-o) < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt hqu) fun h => hold ⟨q,inHull hq',hpos,h⟩
    have hle := hmin q (Finset.mem_filter.mpr ⟨hq',hpos,hneg⟩)
    have hstrict : f q < f p := by
      rw [show f q = -w (q-o) / u (q-o) from rfl,div_lt_iff₀ hpos]
      linarith only [hx]
    exact hstrict.not_ge hle
  have sub : cut P o u w (f p) ∪ S ⊆ P :=
    Finset.union_subset (Finset.filter_subset _ _) hs
  have hcard := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at hcard
  omega

lemma split_ray (hs : S ⊆ P) (hj : m ≤ S.card)
    (hold : ¬∃ x ∈ hull S, 0 < u (x-o) ∧ w (x-o) + t * u (x-o) = 0)
    (hstart : ∃ p ∈ S, 0 < u (p-o)) :
    (∃ a ∈ roots P o u w, t < a ∧ (cut P o u w a).card + m ≤ P.card) ∨
    (∃ b ∈ roots P o u (-w), -t < b ∧ (cut P o u (-w) b).card + m ≤ P.card) := by
  obtain ⟨p,hp,hu⟩ := hstart
  rcases lt_or_gt_of_ne (show w (p-o) + t * u (p-o) ≠ 0 from
      fun h => hold ⟨p,inHull hp,hu,h⟩) with a|a
  · exact Or.inl (ray_bound hs hj hold ⟨p,hp,hu,a⟩)
  right
  apply ray_bound hs hj
  · rintro ⟨x,hx,hux,h⟩
    change -(w (x-o)) + -t * u (x-o) = 0 at h
    exact hold ⟨x,hx,hux,by linarith⟩
  · refine ⟨p,hp,hu,?_⟩
    change -(w (p-o)) + -t * u (p-o) < 0
    linarith

lemma overlap (h : ∀ t : ℝ,
    (∃ a ∈ roots P o u w, t < a ∧ (cut P o u w a).card + m ≤ P.card) ∨
    (∃ b ∈ roots P o u (-w), -t < b ∧ (cut P o u (-w) b).card + m ≤ P.card)) :
    ∃ a b : ℝ, 0 < a + b ∧ (cut P o u w a).card + m ≤ P.card ∧
      (cut P o u (-w) b).card + m ≤ P.card := by
  let A := (roots P o u w).filter fun a => (cut P o u w a).card + m ≤ P.card
  have ha : A.Nonempty := by
    obtain ⟨b,_,hb⟩ := (insert 0 (roots P o u (-w))).exists_max_image id
      (Finset.insert_nonempty _ _)
    rcases h (-b) with ⟨a,ha,_,hx⟩|⟨c,hc,ht,_⟩
    · exact ⟨a,Finset.mem_filter.mpr ⟨ha,hx⟩⟩
    · have hh : c ≤ b := hb c (Finset.mem_insert_of_mem hc)
      linarith
  obtain ⟨a,hA,hmax⟩ := A.exists_max_image id ha
  rcases h a with ⟨c,hc,hlt,hx⟩|⟨b,_,ht,hb⟩
  · exact False.elim (hlt.not_ge (hmax c (Finset.mem_filter.mpr ⟨hc,hx⟩)))
  exact ⟨a,b,by linarith,(Finset.mem_filter.mp hA).2,hb⟩

end

section
set_option maxHeartbeats 1000000

def core (F : Finset Sites) := ⋂ S ∈ F, hull S
lemma mem_core {F : Finset Sites} {p : Plane} :
    p ∈ core F ↔ ∀ S ∈ F, p ∈ hull S := mem_iInter₂

variable {F : Finset Sites} {P : Sites} {m : ℕ} {o : Plane} {u w : Form}

lemma core_compact (h : F.Nonempty) : IsCompact (core F) := by
  obtain ⟨S,hS⟩ := h
  apply (cmp S).of_isClosed_subset
  · exact isClosed_iInter fun T => isClosed_iInter fun _ => (cmp T).isClosed
  exact fun _ hx => mem_core.mp hx S hS

lemma core_convex (F : Finset Sites) : Convex ℝ (core F) :=
  convex_iInter fun S => convex_iInter fun _ => cv S

lemma extremal (h : ∃ o, depth P m o)
    (_hm : 0 < m) (hn : ¬∃ o, depth P (m-1) o) :
    ∃ (F : Finset Sites) (S : Sites),
      F.Nonempty ∧ (core F).Nonempty ∧ S ⊆ P ∧ m ≤ S.card ∧
      Disjoint (core F) (hull S) ∧
      (∀ T ∈ F, T ⊆ P ∧ m ≤ T.card) ∧ (∀ p ∈ core F, depth P m p) := by
  let G := P.powerset.filter fun S => m < S.card
  let H := P.powerset.filter fun S => m ≤ S.card
  let L := H.powerset.filter fun F => G ⊆ F ∧ (core F).Nonempty
  have hL : L.Nonempty := by
    obtain ⟨o,ho⟩ := h
    refine ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,Finset.Subset.refl _,o,mem_core.mpr ?_⟩⟩
    · intro S hS
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_filter.mpr ⟨a,b.le⟩
    · intro S hS
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hS
      exact ho S (Finset.mem_powerset.mp a) b
  obtain ⟨F,hF,hmax⟩ := L.exists_max_image Finset.card hL
  obtain ⟨hFH,hGF,hc⟩ := Finset.mem_filter.mp hF
  have hsub := Finset.mem_powerset.mp hFH
  obtain ⟨o,ho⟩ := hc
  have hfail : ¬depth P (m-1) o := fun hd => hn ⟨o,hd⟩
  unfold depth at hfail
  push Not at hfail
  obtain ⟨S,hs,hs',hs''⟩ := hfail
  have hms : m ≤ S.card := by omega
  have hSF : S ∉ F := fun hin => hs'' (mem_core.mp ho S hin)
  have hdis : Disjoint (core F) (hull S) := by
    rw [Set.disjoint_left]
    intro p hp hp'
    have hi : insert S F ∈ L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_,p,mem_core.mpr ?_⟩
      · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hms⟩) hsub
      · exact hGF.trans (Finset.subset_insert _ _)
      intro T hT
      rcases Finset.mem_insert.mp hT with rfl|hT
      · exact hp'
      exact mem_core.mp hp T hT
    have hle := hmax (insert S F) hi
    rw [Finset.card_insert_of_notMem hSF] at hle
    omega
  have hne : F.Nonempty := by
    by_contra he
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact Set.disjoint_left.mp hdis
      (mem_core.mpr (fun T hT => False.elim (he ⟨T,hT⟩))) (inHull hp)
  refine ⟨F,S,hne,⟨o,ho⟩,hs,hms,hdis,?_,?_⟩
  · intro T hT
    obtain ⟨a,b⟩ := Finset.mem_filter.mp (hsub hT)
    exact ⟨Finset.mem_powerset.mp a,b⟩
  intro p hp T hT htm
  exact mem_core.mp hp T (hGF (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,htm⟩))

lemma no_extension (hF : F.Nonempty) (ho : o ∈ core F)
    (hmax : IsMaxOn u (core F) o) (hf : Frame u w) (t : ℝ) :
    ∃ S ∈ F, ¬∃ x ∈ hull S, 0 < u (x-o) ∧ w (x-o) + t * u (x-o) = 0 := by
  by_contra! hc
  choose! x hx hu hw using hc
  obtain ⟨T,hT,hmin⟩ := F.exists_min_image (fun S => u (x S-o)) hF
  have hp : x T ∈ core F := by
    apply mem_core.mpr
    intro S hS
    have h1 := hu S hS
    have h2 := hu T hT
    let r := u (x T-o) / u (x S-o)
    have hr : r ∈ Icc (0:ℝ) 1 :=
      ⟨(div_pos h2 h1).le,(div_le_one h1).mpr (hmin S hS)⟩
    have hh : r * u (x S-o) = u (x T-o) := div_mul_cancel₀ _ h1.ne'
    have he : x T-o = r • (x S-o) := by
      apply hf.inj
      · rw [map_smul,smul_eq_mul,hh]
      rw [map_smul,smul_eq_mul]
      linear_combination (hw T hT) - r * (hw S hS) + t * hh
    have hxT := (cv S).add_smul_sub_mem (mem_core.mp ho S hS) (hx S hS) hr
    rwa [← he,add_sub_cancel] at hxT
  have hh : u (x T) ≤ u o := hmax hp
  have hh' := hu T hT
  rw [map_sub] at hh'
  exact (not_lt_of_ge hh) (sub_pos.mp hh')

end


set_option maxHeartbeats 1400000
section
variable {P S W : Sites} {m : ℕ} {o z p : Plane} {a b c : Form} {s t : ℝ}

lemma center (W : Sites) : ∃ z, ∀ S : Sites, z ∉ hull S → 3 * (S ∩ W).card ≤ 2 * W.card := by
  let F := W.powerset.filter fun S => 2 * W.card < 3 * S.card
  have tri : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ p ∈ A, p ∈ B ∧ p ∈ C := by
    intro A hA B hB C hC
    obtain ⟨ha,ba⟩ := Finset.mem_filter.mp hA
    obtain ⟨hb,bb⟩ := Finset.mem_filter.mp hB
    obtain ⟨hc,bc⟩ := Finset.mem_filter.mp hC
    by_contra hn
    have hh := three_count (Finset.mem_powerset.mp ha) (Finset.mem_powerset.mp hb)
      (Finset.mem_powerset.mp hc) Finset.inter_subset_left hn
    rw [Finset.union_self] at hh
    omega
  obtain ⟨z,hz⟩ := pierce F tri
  refine ⟨z,fun S h => ?_⟩
  by_contra! hh
  have hin := hz (S ∩ W) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    Finset.inter_subset_right,hh⟩)
  exact h (convexHull_mono (𝕜 := ℝ)
    (show (↑(S ∩ W) : Set Plane) ⊆ S from fun _ hx => (Finset.mem_inter.mp hx).1) hin)

abbrev sweep (P : Sites) (o : Plane) (a b : Form) (t : ℝ) := cut P o (b-a) a t
def sector (P : Sites) (o : Plane) (a b : Form) (S : Sites) : Prop :=
  ∃ t ∈ Icc (0:ℝ) 1, S ⊆ sweep P o a b t

lemma sweep_mem : p ∈ sweep P o a b t ↔
    p ∈ P ∧ 0 < (1-t) * a (p-o) + t * b (p-o) := by
  rw [sweep,cut,Finset.mem_filter]
  change (p ∈ P ∧ 0 < a (p-o) + t * (b (p-o) - a (p-o))) ↔ _
  ring_nf

lemma sweep_sub (ht : t ∈ Icc (0:ℝ) 1) :
    sweep P o a b t ⊆ cap P o a ∪ cap P o b := by
  intro p hp
  obtain ⟨hP,hh⟩ := sweep_mem.mp hp
  rw [Finset.mem_union]
  by_cases ha : 0 < a (p-o)
  · exact Or.inl (Finset.mem_filter.mpr ⟨hP,ha⟩)
  right
  refine Finset.mem_filter.mpr ⟨hP,?_⟩
  by_contra! hb
  exact (not_lt_of_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (not_lt.mp ha))
    (mul_nonpos_of_nonneg_of_nonpos ht.1 hb))) hh

lemma sweep_later (ht : t ∈ Icc (0:ℝ) 1) (hst : s ≤ t) :
    sweep P o a b t ⊆ sweep P o a b s ∪ cap P o b := by
  intro p hp
  rw [Finset.mem_union]
  rcases Finset.mem_union.mp (sweep_sub ht hp) with h|h
  · by_cases hb : 0 < b (p-o)
    · exact Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,hb⟩)
    left
    apply leave hst hp
    change b (p-o) - a (p-o) ≤ 0
    exact sub_nonpos.mpr ((not_lt.mp hb).trans (Finset.mem_filter.mp h).2.le)
  exact Or.inr h

lemma sector.symm (h : sector P o a b S) : sector P o b a S := by
  obtain ⟨t,⟨ht,ht'⟩,hs⟩ := h
  refine ⟨1-t,⟨by linarith,by linarith⟩,fun p hp => ?_⟩
  obtain ⟨hP,hpos⟩ := sweep_mem.mp (hs hp)
  exact sweep_mem.mpr ⟨hP,by linarith⟩

lemma into_sector (hs : S ⊆ P) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ p ∈ S, 0 < x * a (p-o) + y * b (p-o)) : sector P o a b S := by
  by_cases hh : x+y ≤ 0
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,fun p hp => False.elim ?_⟩
    have h1 : x = 0 := by linarith
    have h2 : y = 0 := by linarith
    simpa [h1,h2] using h p hp
  have he : 0 < x+y := not_le.mp hh
  refine ⟨y/(x+y),⟨div_nonneg hy he.le,(div_le_one he).mpr (by linarith)⟩,fun p hp =>
    sweep_mem.mpr ⟨hs hp,?_⟩⟩
  rw [show 1 - y / (x + y) = x / (x + y) by field_simp; ring,
    div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  exact div_pos (h p hp) he

def Covers (P : Sites) (o : Plane) (a b c : Form) : Prop :=
  ∀ S ⊆ P, o ∉ hull S → sector P o a b S ∨ sector P o a c S ∨ sector P o b c S

lemma fan_covers (hf : Frame a b) (hzero : ∀ p, a p + b p + c p = 0) :
    Covers P o a b c := by
  intro S hs ho
  obtain ⟨f,r,h1,h2⟩ := geometric_hahn_banach_point_closed (cv S) (cmp S).isClosed ho
  obtain ⟨x,y,hf'⟩ := hf f
  have hpos (p) (hp : p ∈ S) : 0 < x * a (p-o) + y * b (p-o) := by
    rw [← hf',map_sub,sub_pos]
    exact h1.trans (h2 p (inHull hp))
  by_cases hxy : 0 ≤ x ∧ 0 ≤ y
  · exact Or.inl (into_sector hs hxy.1 hxy.2 hpos)
  right
  rcases le_total y x with h|h
  · have hy : 0 ≤ -y := by by_contra! ht; exact hxy ⟨by linarith,by linarith⟩
    left
    apply into_sector hs (sub_nonneg.mpr h) hy
    intro p hp
    have he : c (p-o) = -a (p-o) - b (p-o) := by linarith only [hzero (p-o)]
    rw [he]
    linarith only [hpos p hp]
  · have hx : 0 ≤ -x := by by_contra! ht; exact hxy ⟨by linarith,by linarith⟩
    right
    apply into_sector hs (sub_nonneg.mpr h) hx
    intro p hp
    have he : c (p-o) = -a (p-o) - b (p-o) := by linarith only [hzero (p-o)]
    rw [he]
    linarith only [hpos p hp]

/-- The outer *subsets* can be bounded more sharply than their supporting caps. -/
lemma sweep_probe (hd : depth P m o) (z : Plane)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
      ∀ Z : Sites, Z ⊆ sweep P o a b t → z ∉ hull Z →
        3 * ((sweep P o a b s ∪ Z).card + m) ≤ 4 * P.card) :
    ∃ x, ∀ S : Sites, 4 * P.card < 9 * S.card → z ∉ hull S →
      sector P o a b S → x ∈ hull S := by
  let F := P.powerset.filter fun S => 4 * P.card < 9 * S.card ∧
    z ∉ hull S ∧ sector P o a b S
  have tri : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∃ p ∈ A, p ∈ B ∧ p ∈ C := by
    intro A ha B hb C hc
    obtain ⟨ha',ha0,s,hs,hA⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb',hb0,t,ht,hB⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨hc',hc0,r,hr,hC⟩ := (Finset.mem_filter.mp hc).2
    have aux : ∀ {X Y Z : Sites} {i j k : ℝ}, X ⊆ sweep P o a b i →
        Y ⊆ sweep P o a b j → Z ⊆ sweep P o a b k → z ∉ hull Z →
        i ∈ Icc (0:ℝ) 1 → k ∈ Icc (0:ℝ) 1 → i ≤ j → j ≤ k →
        4 * P.card < 3 * (X.card + Y.card + Z.card) → ∃ p ∈ X, p ∈ Y ∧ p ∈ Z := by
      intro X Y Z i j k hx hy hz hn hi hk ij jk big
      by_contra hno
      have hm : sweep P o a b i ∩ Z ⊆ sweep P o a b j :=
        (Finset.inter_subset_inter (Finset.Subset.refl _) hz).trans (middle ij jk)
      have hh := three_count hx hy (Finset.Subset.refl Z) hm hno
      have he := h i hi k hk (ij.trans jk) Z hz hn
      have hh' := depth_cut hd (b-a) a j
      unfold sweep at *
      omega
    rcases le_total s t with st|ts
    · rcases le_total t r with tr|rt
      · exact aux hA hB hC hc0 hs hr st tr (by omega)
      rcases le_total s r with sr|rs
      · obtain ⟨p,a,c,b⟩ := aux hA hC hB hb0 hs ht sr rt (by omega)
        exact ⟨p,a,b,c⟩
      · obtain ⟨p,c,a,b⟩ := aux hC hA hB hb0 hr ht rs st (by omega)
        exact ⟨p,a,b,c⟩
    · rcases le_total s r with sr|rs
      · obtain ⟨p,b,a,c⟩ := aux hB hA hC hc0 ht hr ts sr (by omega)
        exact ⟨p,a,b,c⟩
      rcases le_total t r with tr|rt
      · obtain ⟨p,b,c,a⟩ := aux hB hC hA ha0 ht hs tr rs (by omega)
        exact ⟨p,a,b,c⟩
      · obtain ⟨p,c,b,a⟩ := aux hC hB hA ha0 hr hs rt ts (by omega)
        exact ⟨p,a,b,c⟩
  obtain ⟨x,hx⟩ := pierce F tri
  refine ⟨x,?_⟩
  rintro S hbig hmiss ⟨t,ht,hst⟩
  exact hx S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hst.trans (Finset.filter_subset _ _)),hbig,hmiss,t,ht,hst⟩)

end

set_option maxHeartbeats 1400000
section
variable {P S W : Sites} {o z p q : Plane} {a b c : Form} {s t : ℝ}

lemma first_sites (f : Plane → ℝ) (r : ℕ) (T : Sites) (h : r ≤ T.card) :
    ∃ W ⊆ T, W.card = r ∧ ∀ p ∈ W, ∀ q ∈ T, q ∉ W → f p ≤ f q := by
  induction r generalizing T with
  | zero => exact ⟨∅,Finset.empty_subset _,rfl,by simp⟩
  | succ r ih =>
    obtain ⟨p,hp,hmin⟩ := T.exists_min_image f (Finset.card_pos.mp (by omega))
    obtain ⟨V,hV,hc,hm⟩ := ih (T.erase p) (by rw [Finset.card_erase_of_mem hp]; omega)
    have hn : p ∉ V := fun h => Finset.notMem_erase _ _ (hV h)
    refine ⟨insert p V,Finset.insert_subset hp (hV.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hn,hc],?_⟩
    intro u hu q hq hq'
    have hq0 : q ≠ p := by rintro rfl; exact hq' (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact hmin q hq
    exact hm u hu q (Finset.mem_erase.mpr ⟨hq0,hq⟩) fun h => hq' (Finset.mem_insert_of_mem h)

lemma ratio_pos (hp : p ∈ cap P o b) :
    p ∈ sweep P o a b t ↔ 0 < (1-t) * (a (p-o) / b (p-o)) + t := by
  obtain ⟨hP,hb⟩ := Finset.mem_filter.mp hp
  rw [sweep_mem,and_iff_right hP]
  symm
  rw [← mul_lt_mul_iff_of_pos_right hb,zero_mul,add_mul,mul_assoc,div_mul_cancel₀ _ hb.ne']

lemma ratio_neg (hp : p ∈ cap P o b) (hsum : ∀ x, a x + b x + c x = 0) :
    a (p-o) / b (p-o) < -1 ↔ p ∈ cap P o c := by
  obtain ⟨hP,hb⟩ := Finset.mem_filter.mp hp
  rw [div_lt_iff₀ hb,cap,Finset.mem_filter,and_iff_right hP]
  constructor <;> intro h <;> linarith only [h,hsum (p-o)]

/-- Once the sweep reaches W, the rest of its target cap is already included. -/
def LastPart (P : Sites) (o : Plane) (a b : Form) (W : Sites) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, Disjoint (sweep P o a b t) W ∨
    cap P o b ⊆ sweep P o a b t ∪ W

lemma last_ratio
    (hr : ∀ p ∈ W, p ∈ cap P o b → ∀ q ∈ cap P o b, q ∉ W →
      a (p-o) / b (p-o) ≤ a (q-o) / b (q-o))
    (ha : Disjoint W (cap P o a)) : LastPart P o a b W := by
  intro t ht
  by_cases hd : Disjoint (sweep P o a b t) W
  · exact Or.inl hd
  obtain ⟨p,hp,hpw⟩ := Finset.not_disjoint_iff.mp hd
  have hb : p ∈ cap P o b := (Finset.mem_union.mp (sweep_sub ht hp)).resolve_left
    (Finset.disjoint_left.mp ha hpw)
  right
  intro q hq
  rw [Finset.mem_union]
  by_cases hq' : q ∈ W
  · exact Or.inr hq'
  left
  apply (ratio_pos hq).mpr
  exact ((ratio_pos hb).mp hp).trans_le (add_le_add_left
    (mul_le_mul_of_nonneg_left (hr p hpw hb q hq hq') (sub_nonneg.mpr ht.2)) _)

/-- Take the last r sites in B outside A. Since r ≥ |B ∩ C|, all of B ∩ C
is in W. In the sweep from A to C, B ∩ C is also the last part to enter. -/
lemma two_tails (hsum : ∀ x, a x + b x + c x = 0) (r : ℕ)
    (hl : (cap P o b ∩ cap P o c).card ≤ r)
    (hu : r ≤ (cap P o b \ cap P o a).card) :
    ∃ W : Sites, W.card = r ∧ W ⊆ cap P o b ∧ cap P o b ∩ cap P o c ⊆ W ∧
      LastPart P o a b W ∧ LastPart P o a c W := by
  let A := cap P o a
  let B := cap P o b
  let C := cap P o c
  let f := fun p : Plane => a (p-o) / b (p-o)
  obtain ⟨W,hW,hsize,hr⟩ := first_sites f r (B \ A) hu
  have hwb : W ⊆ B := hW.trans Finset.sdiff_subset
  have hwa : Disjoint W A := Finset.disjoint_left.mpr fun p h => (Finset.mem_sdiff.mp (hW h)).2
  have hcomp (p) (hp : p ∈ W) (q) (hq : q ∈ B) (hn : q ∉ W) : f p ≤ f q := by
    by_cases hqa : q ∈ A
    · have hpa : a (p-o) ≤ 0 := le_of_not_gt fun h =>
        Finset.disjoint_left.mp hwa hp (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hwb hp)).1,h⟩)
      exact (div_nonpos_of_nonpos_of_nonneg hpa (Finset.mem_filter.mp (hwb hp)).2.le).trans
        (div_nonneg (Finset.mem_filter.mp hqa).2.le (Finset.mem_filter.mp hq).2.le)
    exact hr p hp q (Finset.mem_sdiff.mpr ⟨hq,hqa⟩) hn
  have hbc : B ∩ C ⊆ W := by
    intro q hq
    by_contra hn
    obtain ⟨qb,qc⟩ := Finset.mem_inter.mp hq
    have hall : W ⊆ B ∩ C := by
      intro p hp
      exact Finset.mem_inter.mpr ⟨hwb hp,(ratio_neg (hwb hp) hsum).mp
        ((hcomp p hp q qb hn).trans_lt ((ratio_neg qb hsum).mpr qc))⟩
    have heq := Finset.eq_of_subset_of_card_le hall (hl.trans hsize.ge)
    exact hn (heq.symm ▸ hq)
  refine ⟨W,hsize,hwb,hbc,last_ratio (fun p hp _ => hcomp p hp) hwa,last_ratio ?_ hwa⟩
  intro p hp pc q qc hq
  have hz (x) : a x + c x + b x = 0 := by linarith only [hsum x]
  have hp' := (ratio_neg pc hz).mpr (hwb hp)
  have hq' : q ∉ B := fun h => hq (hbc (Finset.mem_inter.mpr ⟨h,qc⟩))
  exact hp'.le.trans (le_of_not_gt fun h => hq' ((ratio_neg qc hz).mp h))

end

set_option maxHeartbeats 1600000
section
variable {P A B C W X Z : Sites} {o z : Plane} {a b c : Form} {m : ℕ}

lemma saved (hx : X ⊆ A ∪ B) (hz : Z ⊆ A ∪ B) (hd : Disjoint X W) :
    (X ∪ Z).card + (B ∩ W).card ≤ (A ∪ B).card + (Z ∩ W).card := by
  have hs : (X ∪ Z) ∪ (B ∩ W) ⊆ A ∪ B :=
    Finset.union_subset (Finset.union_subset hx hz)
      (Finset.inter_subset_left.trans Finset.subset_union_right)
  have hi : (X ∪ Z) ∩ (B ∩ W) ⊆ Z ∩ W := by
    intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hp
    have hw := (Finset.mem_inter.mp h2).2
    exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp h1).resolve_left
      (fun h => Finset.disjoint_left.mp hd h hw),hw⟩
  exact (Finset.card_union_add_card_inter _ _).symm.trans_le
    (Nat.add_le_add (Finset.card_le_card hs) (Finset.card_le_card hi))

lemma after_entry (hz : Z ⊆ X ∪ B) (hb : B ⊆ X ∪ W) :
    (X ∪ Z).card ≤ X.card + (Z ∩ W).card := by
  have hsub : X ∪ Z ⊆ X ∪ (Z ∩ W) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hx|hz'
    · exact Finset.mem_union_left _ hx
    rcases Finset.mem_union.mp (hz hz') with hx|hb'
    · exact Finset.mem_union_left _ hx
    rcases Finset.mem_union.mp (hb hb') with hx|hw
    · exact Finset.mem_union_left _ hx
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz',hw⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma saved_probe (hd : depth P m o) (hl : LastPart P o a b W)
    (hz : ∀ S : Sites, z ∉ hull S → 3 * (S ∩ W).card ≤ 2 * W.card)
    (hw : W.card + 3*m ≤ 2*P.card)
    (hu : 3 * ((cap P o a ∪ cap P o b).card + m) + 2 * W.card ≤
       4 * P.card + 3 * (cap P o b ∩ W).card) :
    ∃ x, ∀ S : Sites, 4 * P.card < 9 * S.card → z ∉ hull S →
      sector P o a b S → x ∈ hull S := by
  apply sweep_probe hd
  intro s hs t ht hst Z hZ hno
  have hcount := hz Z hno
  rcases hl s hs with h1|h2
  · have he := saved (sweep_sub hs) (hZ.trans (sweep_sub ht)) h1
    omega
  have he := after_entry (hZ.trans (sweep_later ht hst)) h2
  have hm : (sweep P o a b s).card ≤ m := depth_cut hd _ _ _
  omega

lemma card_profiles (ha : A ⊆ P) (hb : B ⊆ P) (hc : C ⊆ P)
    (a0 : A.card + m ≤ P.card) (b0 : B.card + m ≤ P.card) (c0 : C.card + m ≤ P.card)
    (hdis : B ∩ C ⊆ B \ A)
    (hbudget : A.card + B.card + C.card + 3*m ≤ (A ∪ B ∪ C).card + 2*P.card)
    (h1 : (A ∪ B).card ≥ (A ∪ C).card) (h2 : (A ∪ C).card ≥ (B ∪ C).card)
    (hm : P.card ≤ 2*m) :
    3*((B ∪ C).card + m) ≤ 4*P.card ∧
    ∃ r : ℕ, (B ∩ C).card ≤ r ∧ r ≤ (B \ A).card ∧ r + 3*m ≤ 2*P.card ∧
      3*((A ∪ B).card + m) + 2*r ≤ 4*P.card + 3*r ∧
      3*((A ∪ C).card + m) + 2*r ≤ 4*P.card + 3*(B ∩ C).card := by
  have hU := Finset.card_union_le A B
  have hV := Finset.card_union_le A C
  have hK := Finset.card_union_add_card_inter B C
  have hD := Finset.card_sdiff_add_card B A
  rw [Finset.union_comm B A] at hD
  have hW : (B ∩ C).card + 3*m ≤ 2*P.card := by
    have hle := Finset.card_union_le A (B ∪ C)
    rw [Finset.union_assoc] at hbudget
    omega
  have hR : (B ∩ C).card ≤ (B \ A).card := by
    exact Finset.card_le_card hdis
  have hI : (A ∪ B).card + (A ∪ C).card ≤ P.card + A.card + (B ∩ C).card := by
    have hsub : (A ∪ B) ∪ (A ∪ C) ⊆ P :=
      Finset.union_subset (Finset.union_subset ha hb) (Finset.union_subset ha hc)
    have hint : (A ∪ B) ∩ (A ∪ C) ⊆ A ∪ (B ∩ C) := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_inter] at hp ⊢
      tauto
    have hh := Nat.add_le_add (Finset.card_le_card hsub)
      ((Finset.card_le_card hint).trans (Finset.card_union_le _ _))
    rw [Finset.card_union_add_card_inter] at hh
    omega
  constructor
  · omega
  let r := max ((B ∩ C).card) (3*((A ∪ B).card + m) - 4*P.card)
  refine ⟨r,le_max_left _ _,?_,?_,?_,?_⟩ <;> unfold r <;> omega

end

set_option maxHeartbeats 1800000
section
variable {P : Sites} {o : Plane} {a b c : Form} {m : ℕ}

structure FanData (P : Sites) (m : ℕ) (o : Plane) (a b c : Form) : Prop where
  dep : depth P m o
  large : P.card ≤ 2*m
  sumz : ∀ p, a p + b p + c p = 0
  cover : Covers P o a b c
  sa : (cap P o a).card + m ≤ P.card
  sb : (cap P o b).card + m ≤ P.card
  sc : (cap P o c).card + m ≤ P.card
  budget : (cap P o a).card + (cap P o b).card + (cap P o c).card + 3*m ≤
     (cap P o a ∪ cap P o b ∪ cap P o c).card + 2*P.card

lemma FanData.swap12 (h : FanData P m o a b c) : FanData P m o b a c := by
  refine ⟨h.dep,h.large,fun x => ?_,?_,h.sb,h.sa,h.sc,?_⟩
  · linarith only [h.sumz x]
  · intro S hs ho
    rcases h.cover S hs ho with r|r|r
    · exact Or.inl r.symm
    · exact Or.inr (Or.inr r)
    exact Or.inr (Or.inl r)
  rw [Finset.union_comm (cap P o b) (cap P o a)]
  have := h.budget
  omega

lemma FanData.swap23 (h : FanData P m o a b c) : FanData P m o a c b := by
  refine ⟨h.dep,h.large,fun x => ?_,?_,h.sa,h.sc,h.sb,?_⟩
  · linarith only [h.sumz x]
  · intro S hs ho
    rcases h.cover S hs ho with r|r|r
    · exact Or.inr (Or.inl r)
    · exact Or.inl r
    exact Or.inr (Or.inr r.symm)
  rw [Finset.union_assoc,Finset.union_comm (cap P o c) (cap P o b),← Finset.union_assoc]
  have := h.budget
  omega

lemma FanData.sorted (h : FanData P m o a b c)
    (h1 : (cap P o a ∪ cap P o b).card ≥ (cap P o a ∪ cap P o c).card)
    (h2 : (cap P o a ∪ cap P o c).card ≥ (cap P o b ∪ cap P o c).card) : Success P := by
  let A := cap P o a
  let B := cap P o b
  let C := cap P o c
  have hdis : B ∩ C ⊆ B \ A := by
    intro p hp
    obtain ⟨hb,hc⟩ := Finset.mem_inter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hb,fun ha => ?_⟩
    linarith only [h.sumz (p-o),(Finset.mem_filter.mp ha).2,(Finset.mem_filter.mp hb).2,
      (Finset.mem_filter.mp hc).2]
  obtain ⟨hbc,r,hl,hu,hr,hab,hac⟩ := card_profiles (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) h.sa h.sb h.sc hdis h.budget h1 h2 h.large
  obtain ⟨W,hsize,hwb,hwbc,hb,hc⟩ := two_tails h.sumz r hl hu
  obtain ⟨z,hz⟩ := center W
  have hr' : W.card + 3*m ≤ 2*P.card := by rw [hsize]; exact hr
  have e1 : B ∩ W = W := Finset.inter_eq_right.mpr hwb
  obtain ⟨x,hx⟩ := saved_probe h.dep hb hz hr' (by
    change 3 * ((A ∪ B).card + m) + 2 * W.card ≤ 4 * P.card + 3 * (B ∩ W).card
    rw [e1,hsize]
    exact hab)
  have ee : (B ∩ C).card ≤ (C ∩ W).card := Finset.card_le_card
    (Finset.subset_inter Finset.inter_subset_right hwbc)
  obtain ⟨y,hy⟩ := saved_probe h.dep hc hz hr' (by
    rw [hsize]
    exact hac.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 ee) _))
  obtain ⟨v,hv⟩ := sweep_probe (a := b) (b := c) h.dep z (by
    intro s hs t ht _ Z hZ _
    have hle := Finset.card_le_card (Finset.union_subset (sweep_sub (P := P) (o := o)
      (a := b) (b := c) hs) (hZ.trans (sweep_sub ht)))
    exact (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hle m)).trans hbc)
  refine ⟨{o,z,x,y,v},?_,?_⟩
  · have h1 := Finset.card_insert_le o ({z,x,y,v} : Sites)
    have h2 := Finset.card_insert_le z ({x,y,v} : Sites)
    have h3 := Finset.card_insert_le x ({y,v} : Sites)
    have h4 := Finset.card_insert_le y ({v} : Sites)
    have h5 := Finset.card_singleton v
    omega
  intro S hs hbig
  by_cases ho : o ∈ hull S
  · exact ⟨o,by simp,ho⟩
  by_cases hm : z ∈ hull S
  · exact ⟨z,by simp,hm⟩
  rcases h.cover S hs ho with hS|hS|hS
  · exact ⟨x,by simp,hx S hbig hm hS⟩
  · exact ⟨y,by simp,hy S hbig hm hS⟩
  exact ⟨v,by simp,hv S hbig hm hS⟩

lemma FanData.part_sorted (h : FanData P m o a b c)
    (h1 : (cap P o a ∪ cap P o b).card ≥ (cap P o a ∪ cap P o c).card) : Success P := by
  rcases le_total (cap P o b ∪ cap P o c).card (cap P o a ∪ cap P o c).card with h2|h2
  · exact h.sorted h1 h2
  rcases le_total (cap P o b ∪ cap P o c).card (cap P o a ∪ cap P o b).card with h3|h3
  · exact h.swap12.sorted (by rw [Finset.union_comm (cap P o b) (cap P o a)]; exact h3) h2
  exact h.swap12.swap23.sorted (by rw [Finset.union_comm (cap P o b) (cap P o a)]; exact h3)
    (by rw [Finset.union_comm (cap P o b) (cap P o a),Finset.union_comm (cap P o c) (cap P o a)]
        exact h1)

lemma FanData.win (h : FanData P m o a b c) : Success P := by
  rcases le_total (cap P o a ∪ cap P o b).card (cap P o a ∪ cap P o c).card with h1|h1
  · exact h.swap23.part_sorted h1
  exact h.part_sorted h1

end

set_option maxHeartbeats 1600000
section
variable {P S : Sites} {o : Plane} {u w : Form} {m : ℕ}

lemma low_fan (hd : depth P m o) (hm : P.card ≤ 2*m) (hf : Frame u w)
    (hu : (cap P o (-u)).card + m ≤ P.card)
    (hs : S ⊆ P) (hs' : m ≤ S.card) (hp : ∀ p ∈ S, 0 < u (p-o))
    {i j : ℝ} (hij : 0 < i + j) (hi : (cut P o u w i).card + m ≤ P.card)
    (hj : (cut P o u (-w) j).card + m ≤ P.card) : Success P := by
  let a := (i+j) • (-u)
  let b := w + i • u
  let c := -w + j • u
  have ha (x) : a x = (i+j) * (-u x) := rfl
  have hb (x) : b x = w x + i * u x := rfl
  have hc (x) : c x = -(w x) + j * u x := rfl
  have hsum (x) : a x + b x + c x = 0 := by rw [ha,hb,hc]; ring
  have hf' : Frame a b := by
    intro f
    obtain ⟨v,r,hh⟩ := hf f
    refine ⟨(r*i-v)/(i+j),r,fun x => ?_⟩
    rw [hh,ha,hb,← mul_assoc,div_mul_cancel₀ _ hij.ne']
    ring
  have hA : cap P o a = cap P o (-u) := by
    ext p
    rw [cap,cap,Finset.mem_filter,Finset.mem_filter,ha,mul_pos_iff_of_pos_left hij]
    rfl
  have hB : (cap P o b).card + m ≤ P.card := hi
  have hC : (cap P o c).card + m ≤ P.card := hj
  apply FanData.win (m := m) (o := o) (a := a) (b := b) (c := c)
  refine ⟨hd,hm,hsum,fan_covers hf' hsum,by rwa [hA],hB,hC,?_⟩
  have hsbc : S ⊆ cap P o b ∪ cap P o c := by
    intro p h
    rw [Finset.mem_union,cap,cap,Finset.mem_filter,Finset.mem_filter,hb,hc]
    have ht := mul_pos hij (hp p h)
    rcases lt_or_ge 0 (w (p-o) + i * u (p-o)) with h1|h1
    · exact Or.inl ⟨hs h,h1⟩
    exact Or.inr ⟨hs h,by linarith only [h1,ht]⟩
  have hdis : Disjoint (cap P o a) S := by
    rw [hA,Finset.disjoint_left]
    intro p h1 h2
    exact (not_lt_of_ge (neg_nonpos.mpr (hp p h2).le)) (Finset.mem_filter.mp h1).2
  have hle := Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl (cap P o a)) hsbc)
  rw [Finset.card_union_of_disjoint hdis,← Finset.union_assoc] at hle
  omega

end

set_option maxHeartbeats 1400000

variable {P : Sites} {m : ℕ}

lemma positive_success (h : ∃ o, depth P m o)
    (hm : 0 < m) (hn : ¬∃ o, depth P (m-1) o) : Success P := by
  obtain ⟨F,S,hF,hc,hs,hs',hd,hsize,hdep⟩ := extremal h hm hn
  have hk := core_compact hF
  obtain ⟨u,a,b,ha,hab,hb⟩ := geometric_hahn_banach_compact_closed (core_convex F)
    hk (cv S) (cmp S).isClosed hd
  obtain ⟨o,ho,hmax⟩ := hk.exists_isMaxOn hc u.continuous.continuousOn
  have hp : ∀ p ∈ S, 0 < u (p-o) := by
    intro p hsp
    rw [map_sub,sub_pos]
    exact ((ha o ho).trans hab).trans (hb p (inHull hsp))
  have hsub : cap P o (-u) ∪ S ⊆ P := Finset.union_subset (Finset.filter_subset _ _) hs
  have hdis : Disjoint (cap P o (-u)) S := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (not_lt_of_ge (neg_nonpos.mpr (hp p h2).le)) (Finset.mem_filter.mp h1).2
  have hu : (cap P o (-u)).card + m ≤ P.card := by
    have hc' := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at hc'
    omega
  obtain ⟨p,hp'⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨w,hf⟩ := complete (show ∃ z, 0 < u z from ⟨p-o,hp p hp'⟩)
  rcases le_or_gt (9 * m) (5 * P.card) with hsmall|hlarge
  · exact finish hf.flip (high (hdep o ho) hsmall hu w) (high (hdep o ho) hsmall hu (-w))
  have hpair : ∃ i j : ℝ, 0 < i+j ∧ (cut P o u w i).card + m ≤ P.card ∧
      (cut P o u (-w) j).card + m ≤ P.card := by
    apply overlap
    intro t
    obtain ⟨T,hT,ht⟩ := no_extension hF ho hmax hf t
    obtain ⟨htp,htm⟩ := hsize T hT
    apply split_ray htp htm ht
    have hc' := Finset.card_le_card (Finset.union_subset htp hs)
    have hcount := Finset.card_union_add_card_inter T S
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (T ∩ S).card by omega)
    exact ⟨q,(Finset.mem_inter.mp hq).1,hp q (Finset.mem_inter.mp hq).2⟩
  obtain ⟨i,j,hij,hi,hj⟩ := hpair
  exact low_fan (hdep o ho) (by omega) hf hu hs hs' hp hij hi hj

lemma success (P : Sites) : Success P := by
  have ex : ∃ m, ∃ o, depth P m o := by
    refine ⟨P.card,0,fun S hs h => False.elim ?_⟩
    exact h.not_ge (Finset.card_le_card hs)
  let m := Nat.find ex
  have hm : ∃ o, depth P m o := Nat.find_spec ex
  by_cases h : 0 < m
  · exact positive_success hm h (Nat.find_min ex (show m-1 < m by omega))
  obtain ⟨o,ho⟩ := hm
  exact ⟨{o},by simp,fun S hs hbig => ⟨o,by simp,ho S hs (by omega)⟩⟩

end P.Fan
end

open P.Fan in
theorem P.main : P.Target := by
  refine ⟨4 / 9,by norm_num,?_⟩
  intro P
  obtain ⟨Q,hQ,h⟩ := success P
  refine ⟨Q,hQ,fun C hC hbig => ?_⟩
  let S := P.filter (· ∈ C)
  have sub : S ⊆ P := Finset.filter_subset _ _
  have big : 4 * P.card < 9 * S.card := by
    have a : (4 : ℝ) * P.card < 9 * S.card := by
      change 4 / 9 * (P.card : ℝ) < S.card at hbig
      linarith
    exact_mod_cast a
  obtain ⟨p,hp,hin⟩ := h S sub big
  exact ⟨p,hp,convexHull_min (show (S : Set Plane) ⊆ C from
    fun _ hx => (Finset.mem_filter.mp hx).2) hC hin⟩

end WeakNets.FiveUpper
