import Mathlib
import WeakNets.FourUpper.Statement

namespace WeakNets.FourUpper

namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

abbrev Reg := Set Plane
def num (P : Finset Plane) (A : Reg) : ℝ := ↑(P.filter (· ∈ A)).card
def bit (A : Reg) (x : Plane) : ℝ := if x ∈ A then 1 else 0

variable {P : Finset Plane} {F : Finset Reg} {A B C : Reg}

lemma asSum (P : Finset Plane) (A : Reg) :
    num P A = ∑ x ∈ P, bit A x := by simp [num, bit, Finset.sum_boole]

lemma subNum (P : Finset Plane) {A B : Reg} (h : A ⊆ B) :
    num P A ≤ num P B := by
  unfold num
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right P (fun _ _ hx => h hx))

lemma total (P : Finset Plane) (A : Reg) : num P A ≤ P.card := by
  unfold num
  exact_mod_cast Finset.card_filter_le _ _

lemma subadd (P : Finset Plane) (A B : Reg) :
    num P (A ∪ B) ≤ num P A + num P B := by
  simp only [asSum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> norm_num [bit,ha,hb]

lemma disj (P : Finset Plane) {A B : Reg} (h : ∀ x ∈ A, x ∉ B) :
    num P A + num P B ≤ P.card := by
  rw [asSum,asSum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ P, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases ha : x ∈ A
      · simp [bit,ha,h x ha]
      · simp [bit,ha]; split <;> norm_num
    _ = _ := by simp

def big (P : Finset Plane) (A : Reg) : Prop := (7:ℝ)/15 * P.card < num P A
def Tri (A B C : Reg) := ∃ p ∈ A, p ∈ B ∧ p ∈ C
lemma triSwap (h : Tri A B C) : Tri B A C := by
  obtain ⟨p,a,b,c⟩ := h
  exact ⟨p,b,a,c⟩
lemma triEnd (h : Tri A B C) : Tri A C B := by
  obtain ⟨p,a,b,c⟩ := h
  exact ⟨p,a,c,b⟩

/-- Sort a triple by any total comparison. -/
lemma sort3 {ι : Type} (r : ι → ι → Prop) (ht : ∀ i j, r i j ∨ r j i)
    (_tr : ∀ {i j k}, r i j → r j k → r i k)
    (G : Reg → ι → Prop)
    (step : ∀ {X Y Z i j k}, G X i → G Y j → G Z k → r i j → r j k → Tri X Y Z)
    {a b c : ι} (ha : G A a) (hb : G B b) (hc : G C c) :
    Tri A B C := by
  have aux : ∀ {X Y Z i j k}, G X i → G Y j → G Z k → r i j → Tri X Y Z := by
    intro X Y Z i j k x y z h
    rcases ht j k with e|e
    · exact step x y z h e
    rcases ht i k with f|f
    · exact triEnd (step x z y f e)
    · exact triEnd (triSwap (step z x y f h))
  rcases ht a b with e|e
  · exact aux ha hb hc e
  · exact triSwap (aux hb ha hc e)

lemma pierce {G : Reg → Prop} (hc : ∀ X ∈ F, Convex ℝ X)
    (hg : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, G A → G B → G C → Tri A B C) :
    ∃ q : Plane, ∀ X ∈ F, G X → q ∈ X := by
  let S := F.filter G
  have tri : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, Tri A B C := by
    intro A ha B hb C hd
    obtain ⟨fa,sa⟩ := Finset.mem_filter.mp ha
    obtain ⟨fb,sb⟩ := Finset.mem_filter.mp hb
    obtain ⟨fc,sc⟩ := Finset.mem_filter.mp hd
    exact hg A fa B fb C fc sa sb sc
  suffices h : (⋂₀ (S : Set Reg)).Nonempty by
    obtain ⟨p,hp⟩ := h
    exact ⟨p,fun X hx sx => mem_sInter.mp hp X (Finset.mem_filter.mpr ⟨hx,sx⟩)⟩
  apply Convex.helly_theorem_set' (𝕜 := ℝ) fun X hx => hc X (Finset.mem_filter.mp hx).1
  intro I hI hi
  rw [finrank_euclideanSpace_fin] at hi
  have hh : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
  rcases hh with h|h|h|h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨0,by simp⟩
  · obtain ⟨A,rfl⟩ := Finset.card_eq_one.mp h
    have a := hI (show A ∈ ({A} : Finset Reg) by simp)
    obtain ⟨p,pa,_⟩ := tri A a A a A a
    exact ⟨p,by simpa using pa⟩
  · obtain ⟨A,B,_,rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨p,pa,pb,_⟩ := tri A (hI (by simp)) B (hI (by simp)) B (hI (by simp))
    exact ⟨p,by simp [pa,pb]⟩
  · obtain ⟨A,B,C,_,_,_,rfl⟩ := Finset.card_eq_three.mp h
    obtain ⟨p,pa,pb,pc⟩ := tri A (hI (by simp)) B (hI (by simp)) C (hI (by simp))
    exact ⟨p,by simp [pa,pb,pc]⟩

inductive Ray where
  | plus (s : ℝ)
  | mid
  | minus (s : ℝ)
deriving Inhabited

def Ray.l : Ray → ℝ → ℝ → ℝ
  | .plus s, x, y => x + s*y
  | .mid, _, y => y
  | .minus s, x, y => -(x + s*y)

def cap (X Y : Plane → ℝ) (a : Ray) : Reg := {z | 0 < a.l (X z) (Y z)}
def negY (Y : Plane → ℝ) : Reg := {z | Y z < 0}

/-- A finite direction suffices to certify that a hull is missed. -/
def serves (P : Finset Plane) (X Y : Plane → ℝ) (t : ℝ) (A : Reg) :=
  ∃ a : Ray, A ⊆ cap X Y a ∧ num P (cap X Y a) ≤ t

end
end P.Caps

namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

variable {P : Finset Plane} {F : Finset Reg} {A B C S H : Reg}
variable {X Y : Plane → ℝ} {t : ℝ}

/-- D is the set of sites that have left the rotating open halfplane. -/
def past (X Y : Plane → ℝ) : Reg := {z | Y z < 0 ∨ Y z = 0 ∧ 0 < X z}
def drop (X Y : Plane → ℝ) : Ray → Reg
  | .plus s => past X Y \ cap X Y (.plus s)
  | .mid => past X Y
  | .minus s => past X Y ∪ (cap X Y .mid \ cap X Y (.minus s))

def Step (D H E G : Reg) := D ⊆ E ∧ H \ G ⊆ E \ D
def before (X Y : Plane → ℝ) (i j : Ray) :=
  Step (drop X Y i) (cap X Y i) (drop X Y j) (cap X Y j)

lemma Step.trans {D H E G J K : Reg} (a : Step D H E G) (b : Step E G J K) :
    Step D H J K := by
  refine ⟨a.1.trans b.1,?_⟩
  rintro x ⟨h,k⟩
  by_cases g : x ∈ G
  · obtain ⟨j,e⟩ := b.2 (show x ∈ G \ K from ⟨g,k⟩)
    exact ⟨j,fun d => e (a.1 d)⟩
  · obtain ⟨e,d⟩ := a.2 (show x ∈ H \ G from ⟨h,g⟩)
    exact ⟨b.1 e,d⟩

lemma before_trans {i j k : Ray} (a : before X Y i j) (b : before X Y j k) :
    before X Y i k := Step.trans a b

lemma plmid (X Y : Plane → ℝ) (a : ℝ) : before X Y (.plus a) .mid := by
  refine ⟨sdiff_subset,?_⟩
  rintro x ⟨h,k⟩
  change 0 < X x + a * Y x at h
  change ¬0 < Y x at k
  refine ⟨?_,fun e => e.2 h⟩
  rcases lt_or_eq_of_le (not_lt.mp k) with z|z
  · exact Or.inl z
  · exact Or.inr ⟨z,by simpa [z] using h⟩

lemma midmi (X Y : Plane → ℝ) (a : ℝ) : before X Y .mid (.minus a) := by
  refine ⟨subset_union_left,?_⟩
  rintro x ⟨h,k⟩
  refine ⟨Or.inr ⟨h,k⟩,?_⟩
  change 0 < Y x at h
  rintro (e|e)
  · exact lt_asymm h e
  · exact h.ne e.1.symm

lemma plpl (X Y : Plane → ℝ) {a b : ℝ} (h : a ≤ b) :
    before X Y (.plus a) (.plus b) := by
  constructor
  · rintro x ⟨hx,h1⟩
    refine ⟨hx,?_⟩
    change ¬0 < X x + a * Y x at h1
    change ¬0 < X x + b * Y x
    have hh : Y x ≤ 0 := hx.elim (fun z => z.le) (fun z => z.1.le)
    linarith only [not_lt.mp h1,mul_le_mul_of_nonpos_right h hh]
  · rintro x ⟨ha,hb⟩
    refine ⟨⟨Or.inl ?_,hb⟩,fun e => e.2 ha⟩
    change 0 < X x + a * Y x at ha
    change ¬0 < X x + b * Y x at hb
    by_contra! hk
    linarith only [ha,not_lt.mp hb,mul_le_mul_of_nonneg_right h hk]

lemma mimi (X Y : Plane → ℝ) {a b : ℝ} (h : a ≤ b) :
    before X Y (.minus a) (.minus b) := by
  constructor
  · rintro x (hx|⟨hp,hx⟩)
    · exact Or.inl hx
    · refine Or.inr ⟨hp,?_⟩
      change ¬0 < -(X x + a * Y x) at hx
      change 0 < Y x at hp
      change ¬0 < -(X x + b * Y x)
      linarith only [not_lt.mp hx,mul_le_mul_of_nonneg_right h hp.le]
  · rintro x ⟨ha,hb⟩
    have pos : 0 < Y x := by
      change 0 < -(X x + a * Y x) at ha
      change ¬0 < -(X x + b * Y x) at hb
      by_contra! hk
      linarith only [ha,not_lt.mp hb,mul_le_mul_of_nonpos_right h hk]
    refine ⟨Or.inr ⟨pos,hb⟩,?_⟩
    rintro ((e|e)|e)
    · exact lt_asymm pos e
    · exact pos.ne e.1.symm
    · exact e.2 ha

lemma before_total (X Y : Plane → ℝ) (i j : Ray) : before X Y i j ∨ before X Y j i := by
  cases i <;> cases j
  · exact (le_total _ _).imp (plpl X Y) (plpl X Y)
  · exact Or.inl (plmid _ _ _)
  · exact Or.inl (before_trans (plmid _ _ _) (midmi _ _ _))
  · exact Or.inr (plmid _ _ _)
  · exact Or.inl ⟨Subset.rfl,by simp⟩
  · exact Or.inl (midmi _ _ _)
  · exact Or.inr (before_trans (plmid _ _ _) (midmi _ _ _))
  · exact Or.inr (midmi _ _ _)
  · exact (le_total _ _).imp (mimi X Y) (mimi X Y)

lemma terminal (X Y : Plane → ℝ) (i : Ray) :
    Step (drop X Y i) (cap X Y i) univ (negY Y) := by
  refine ⟨subset_univ _,?_⟩
  rintro x ⟨h,k⟩
  refine ⟨trivial,?_⟩
  change ¬Y x < 0 at k
  cases i with
  | plus a => exact fun e => e.2 h
  | mid =>
    change 0 < Y x at h
    rintro (e|e)
    · exact k e
    · exact h.ne e.1.symm
  | minus a =>
    rintro ((e|e)|e)
    · exact k e
    · change 0 < -(X x + a * Y x) at h
      rw [e.1,mul_zero,add_zero] at h
      linarith only [e.2,h]
    · exact e.2 h

lemma monoBit {U V : Reg} (h : U ⊆ V) (x : Plane) : bit U x ≤ bit V x := by
  by_cases e : x ∈ U
  · simp [bit,e,h e]
  · simp [bit,e]; split <;> norm_num

lemma stepBit {D H E G : Reg} (a : Step D H E G) (x : Plane) :
    bit H x + bit D x ≤ bit G x + bit E x := by
  have d := monoBit a.1 x
  by_cases e : x ∈ H \ G
  · obtain ⟨p,q⟩ := a.2 e
    simp [bit,p,q,e.1,e.2]
  · have b : bit H x ≤ bit G x := by
      by_cases h : x ∈ H
      · have g : x ∈ G := Classical.byContradiction fun g => e ⟨h,g⟩
        simp [bit,h,g]
      · simp [bit,h]; split <;> norm_num
    exact add_le_add b d

lemma stepBits {D E J K L : Reg} (h : ¬Tri A B C)
    (a : A ⊆ H) (b : B ⊆ K) (c : C ⊆ L)
    (ab : Step D H E K) (bc : Step E K J L)
    (x : Plane) : bit A x + bit B x + bit C x ≤ bit K x + bit L x + bit J x - bit D x := by
    have l1 := monoBit ab.1 x
    have l2 := monoBit bc.1 x
    have s1 := stepBit ab x
    have s2 := stepBit bc x
    have u := monoBit a x
    have v := monoBit b x
    have w := monoBit c x
    by_cases p : x ∈ A
    · by_cases q : x ∈ B
      · have n : x ∉ C := fun r => h ⟨x,p,q,r⟩
        have pq : bit A x = bit B x := by simp [bit,p,q]
        have z : bit C x = 0 := by simp [bit,n]
        linarith only [pq,z,v,s2,l1]
      · have z : bit B x = 0 := by simp [bit,q]
        linarith only [u,w,z,s1,l2]
    · have z : bit A x = 0 := by simp [bit,p]
      linarith only [v,w,z,l1,l2]


/-- If the two directions are more than half a turn apart, all entries by
the earlier direction have dropped by the later one. The strict count
assumption guarantees this half-turn condition without measuring angles. -/
lemma far {i j : Ray} (long : (P.card:ℝ) <
    num P (cap X Y j) + num P (drop X Y j) - num P (drop X Y i)) :
    ∀ x, bit (drop X Y i) x + bit (cap X Y i) x ≤ bit (drop X Y j) x := by
  have short : ¬ (drop X Y j ∩ cap X Y j ⊆ drop X Y i) := by
    intro h
    have bound : num P (cap X Y j) + num P (drop X Y j) - num P (drop X Y i) ≤
        num P univ := by
      simp only [asSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro x _
      have m : x ∈ drop X Y j → x ∈ cap X Y j → x ∈ drop X Y i :=
        fun u v => h ⟨u,v⟩
      simp only [bit,mem_univ,ite_true]
      split_ifs <;> norm_num1
      tauto
    exact long.not_ge (bound.trans (total _ _))
  obtain ⟨p,⟨dj,hj⟩,ni⟩ := not_subset.mp short
  cases j with
  | plus b => exact False.elim (dj.2 hj)
  | mid =>
    change 0 < Y p at hj
    rcases dj with h|h
    · exact False.elim (lt_asymm hj h)
    · exact False.elim (hj.ne h.1.symm)
  | minus b =>
    have pastP : p ∈ past X Y := dj.resolve_right (fun h => h.2 hj)
    cases i with
    | mid => exact False.elim (ni pastP)
    | minus a => exact False.elim (ni (Or.inl pastP))
    | plus a =>
      have ha : 0 < X p + a * Y p :=
        Classical.byContradiction (fun h => ni ⟨pastP,h⟩)
      have yp : Y p ≤ 0 := pastP.elim (fun r => r.le) (fun r => r.1.le)
      change 0 < -(X p + b*Y p) at hj
      have h : a ≤ b := by
        by_contra! h
        linarith only [ha,hj,mul_le_mul_of_nonpos_right h.le yp]
      intro x
      by_cases e : x ∈ cap X Y (.plus a)
      · have g : x ∈ drop X Y (.minus b) := by
          rcases lt_or_ge 0 (Y x) with k|k
          · refine Or.inr ⟨k,?_⟩
            change 0 < X x + a*Y x at e
            change ¬0 < -(X x + b*Y x)
            linarith only [e,mul_le_mul_of_nonneg_right h k.le]
          · left
            rcases lt_or_eq_of_le k with r|r
            · exact Or.inl r
            · change 0 < X x + a*Y x at e
              exact Or.inr ⟨r,by simpa [r] using e⟩
        have k : x ∉ drop X Y (.plus a) := fun z => z.2 e
        simp [bit,e,g,k]
      · have sub : drop X Y (.plus a) ⊆ drop X Y (.minus b) :=
          sdiff_subset.trans subset_union_left
        simpa [bit,e] using monoBit sub x

structure Label (P : Finset Plane) (X Y : Plane → ℝ) (t : ℝ) where
  A : Reg
  i : Ray
  heavy : big P A
  sub : A ⊆ cap X Y i
  bound : num P (cap X Y i) ≤ t

namespace Label
abbrev region (a : Label P X Y t) := cap X Y a.i
abbrev D (a : Label P X Y t) := drop X Y a.i

variable {a b c d e f g : Label P X Y t}

def Bad (a b c : Label P X Y t) :=
  before X Y a.i b.i ∧ before X Y b.i c.i ∧ ¬Tri a.A b.A c.A

lemma badCount (h : Bad a b c) :
    (7:ℝ)/5 * P.card < num P b.region + num P c.region + num P c.D - num P a.D := by
  have cnt : num P a.A + num P b.A + num P c.A ≤
      num P b.region + num P c.region + num P c.D - num P a.D := by
    simp only [asSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ =>
      stepBits h.2.2 a.sub b.sub c.sub h.1 h.2.1 x
  have ha := a.heavy
  have hb := b.heavy
  have hc := c.heavy
  unfold big at ha hb hc
  linarith only [cnt,ha,hb,hc]

lemma badFar (ht : t ≤ (3:ℝ)/5 * P.card) (u : Bad a b c) (v : Bad c d e) :
    ∀ x, bit a.D x + bit a.region x ≤ bit e.D x := by
  apply far (P:=P)
  have t1 : num P b.region ≤ t := b.bound
  have t2 : num P c.region ≤ t := c.bound
  have t3 : num P d.region ≤ t := d.bound
  change (P.card:ℝ) < num P e.region + num P e.D - num P a.D
  linarith only [badCount u,badCount v,ht,t1,t2,t3]

/-- For the three bad triples, the common region of the middle supports
cannot overlap the common region of either outer triple. -/
lemma chainBit (ht : t ≤ (3:ℝ)/5 * P.card)
    (u : Bad a b c) (v : Bad c d e) (w : Bad e f g) (x : Plane) :
    bit a.A x + bit b.A x + bit c.A x + bit d.A x + bit e.A x + bit f.A x + bit g.A x ≤
    bit b.region x + bit d.region x + bit f.region x + bit g.region x + bit g.D x - bit a.D x := by
  have m : bit c.D x + bit c.region x ≤ bit e.D x ∨
      (bit a.D x + bit a.region x ≤ bit c.D x ∧ bit e.D x + bit e.region x ≤ bit g.D x) := by
    rcases le_or_gt (bit c.D x + bit c.region x) (bit e.D x) with z|z
    · exact Or.inl z
    right
    have step : 1 + bit e.D x ≤ bit c.D x + bit c.region x := by
      unfold bit at z ⊢
      split_ifs at z ⊢ <;> norm_num at z <;> norm_num
    have small (A : Reg) : bit A x ≤ 1 := by unfold bit; split <;> norm_num
    constructor
    · linarith only [step,badFar ht u v x,small c.region]
    · linarith only [step,badFar ht v w x,small e.region]
  rcases m with m|⟨l,r⟩
  · have l : bit a.A x + bit b.A x + bit c.A x ≤ bit b.region x + bit c.region x +
        bit c.D x - bit a.D x := stepBits u.2.2 a.sub b.sub c.sub u.1 u.2.1 x
    have r : bit e.A x + bit f.A x + bit g.A x ≤ bit f.region x + bit g.region x +
        bit g.D x - bit e.D x := stepBits w.2.2 e.sub f.sub g.sub w.1 w.2.1 x
    have d' : bit d.A x ≤ bit d.region x := monoBit d.sub x
    linarith only [l,r,m,d']
  · have mid : bit c.A x + bit d.A x + bit e.A x ≤ bit d.region x + bit e.region x +
        bit e.D x - bit c.D x := stepBits v.2.2 c.sub d.sub e.sub v.1 v.2.1 x
    have a' : bit a.A x ≤ bit a.region x := monoBit a.sub x
    have b' : bit b.A x ≤ bit b.region x := monoBit b.sub x
    have f' : bit f.A x ≤ bit f.region x := monoBit f.sub x
    have g' : bit g.A x ≤ bit g.region x := monoBit g.sub x
    linarith only [mid,l,r,a',b',f',g']

lemma noChain (ht : t ≤ (3:ℝ)/5 * P.card) (hu : num P (negY Y) ≤ P.card - t)
    (u : Bad a b c) (v : Bad c d e) (w : Bad e f g) : False := by
  have cnt : num P a.A + num P b.A + num P c.A + num P d.A +
      num P e.A + num P f.A + num P g.A ≤
      num P b.region + num P d.region + num P f.region + num P g.region + num P g.D - num P a.D := by
    simp only [asSum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ => chainBit ht u v w x
  have last : num P g.region + num P g.D ≤ num P (negY Y) + num P univ := by
    simp only [asSum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => stepBit (terminal X Y g.i) x
  have ha := a.heavy
  have hb := b.heavy
  have hc := c.heavy
  have hd := d.heavy
  have he := e.heavy
  have hf := f.heavy
  have hg := g.heavy
  unfold big at ha hb hc hd he hf hg
  have tb : num P b.region ≤ t := b.bound
  have td : num P d.region ≤ t := d.bound
  have tf : num P f.region ≤ t := f.bound
  have nonneg : 0 ≤ num P a.D := by unfold num; positivity
  have pos : 0 ≤ (P.card:ℝ) := by positivity
  linarith only [ha,hb,hc,hd,he,hf,hg,cnt,last,hu,total P univ,tb,td,tf,ht,nonneg,pos]

def one (c : Label P X Y t) := ∃ a b, Bad a b c
def two (e : Label P X Y t) := ∃ c d, one c ∧ Bad c d e

lemma hit (cv : ∀ A ∈ F, Convex ℝ A) (G : Label P X Y t → Prop)
    (safe : ∀ a b c, G a → G b → G c → ¬Bad a b c) :
    ∃ q : Plane, ∀ a, a.A ∈ F → G a → q ∈ a.A := by
  obtain ⟨q,hq⟩ : ∃ q : Plane, ∀ A ∈ F, (∃ a, A = a.A ∧ G a) → q ∈ A := by
    apply pierce cv
    rintro A _ B _ C _ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    refine sort3 (fun i j : Label P X Y t => before X Y i.i j.i)
      (fun _ _ => before_total X Y _ _) (fun h k => before_trans h k)
      (fun U i => U = i.A ∧ G i) ?_ ha hb hc
    rintro U V W i j k ⟨rfl,gi⟩ ⟨rfl,gj⟩ ⟨rfl,gk⟩ ij jk
    by_contra h
    exact safe i j k gi gj gk ⟨ij,jk,h⟩
  exact ⟨q,fun a fa ga => hq _ fa ⟨a,rfl,ga⟩⟩

end Label

lemma high (cv : ∀ A ∈ F, Convex ℝ A) (X : Plane → ℝ) (ht : t ≤ (3:ℝ)/5 * P.card)
    (hu : num P (negY Y) ≤ P.card - t) :
    ∃ q r s : Plane, ∀ A ∈ F, big P A → serves P X Y t A → q ∈ A ∨ r ∈ A ∨ s ∈ A := by
  obtain ⟨q,hq⟩ := Label.hit cv (fun a : Label P X Y t => ¬a.one)
    (fun a b _ _ _ nc h => nc ⟨a,b,h⟩)
  obtain ⟨r,hr⟩ := Label.hit cv (fun a : Label P X Y t => a.one ∧ ¬a.two)
    (fun a b _ ga _ gc h => gc.2 ⟨a,b,ga.1,h⟩)
  obtain ⟨s,hs⟩ := Label.hit cv (fun a : Label P X Y t => a.two) (by
    rintro a b c ⟨i,j,⟨k,l,u⟩,v⟩ _ _ w
    exact Label.noChain ht hu u v w)
  refine ⟨q,r,s,?_⟩
  rintro A fa ha ⟨i,sub,bd⟩
  let a : Label P X Y t := ⟨A,i,ha,sub,bd⟩
  by_cases h : a.one
  · by_cases k : a.two
    · exact Or.inr (Or.inr (hs a fa k))
    · exact Or.inr (Or.inl (hr a fa ⟨h,k⟩))
  · exact Or.inl (hq a fa h)

end
end P.Caps
namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

variable {P : Finset Plane} {F : Finset Reg} {A B C S H : Reg}
variable {X Y U V : Plane → ℝ} {t : ℝ}

/-- At most one incidence outside the middle halfplane. -/
lemma middleCount (ha : big P A) (hb : big P B) (hc : big P C)
    (as' : A ⊆ S) (bs : B ⊆ S) (cs : C ⊆ S)
    (bh : B ⊆ H) (ac : A ∩ C ⊆ H)
    (hs : num P S + num P H ≤ (7:ℝ)/5 * P.card) : Tri A B C := by
  by_contra he
  have h : num P A + num P B + num P C ≤ num P S + num P H := by
    simp only [asSum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have nt : ¬(x ∈ A ∧ x ∈ B ∧ x ∈ C) := fun h => he ⟨x,h⟩
    have xa : x ∈ A → x ∈ S := @as' x
    have xb : x ∈ B → x ∈ S := @bs x
    have xc : x ∈ C → x ∈ S := @cs x
    have xm : x ∈ B → x ∈ H := @bh x
    have xy : x ∈ A → x ∈ C → x ∈ H := fun a c => ac ⟨a,c⟩
    unfold bit
    split_ifs <;> norm_num1
    all_goals tauto
  unfold big at *
  linarith

def light (P : Finset Plane) (t : ℝ) (U : Plane → ℝ) :=
  num P {x | 0 < U x} ≤ P.card - t

def arc (U V : Plane → ℝ) (s : ℝ) : Reg := {x | 0 < (1-s)*U x + s*V x}

def inArc (P : Finset Plane) (t : ℝ) (U V : Plane → ℝ) (A : Reg) (s : ℝ) :=
  big P A ∧ 0 ≤ s ∧ s ≤ 1 ∧ A ⊆ arc U V s ∧ num P (arc U V s) ≤ t

lemma arcSub {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1) :
    arc U V s ⊆ {x | 0 < U x} ∪ {x | 0 < V x} := by
  intro x hx
  change 0 < (1-s)*U x + s*V x at hx
  change 0 < U x ∨ 0 < V x
  by_contra! h
  exact hx.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h.1)
    (mul_nonpos_of_nonneg_of_nonpos hs h.2))

lemma arcMid {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    arc U V a ∩ arc U V c ⊆ arc U V b := by
  intro x hx
  change 0 < (1-a)*U x + a*V x ∧ 0 < (1-c)*U x + c*V x at hx
  change 0 < (1-b)*U x + b*V x
  rcases le_total (U x) (V x) with e|e
  · linarith only [hx.1,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  · linarith only [hx.2,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr e)]

lemma pierceArc (cv : ∀ A ∈ F, Convex ℝ A) (ht : (3:ℝ)/5 * P.card ≤ t)
    (hu : light P t U) (hv : light P t V) :
    ∃ q : Plane, ∀ A ∈ F, (∃ s, inArc P t U V A s) → q ∈ A := by
  apply pierce cv
  rintro A _ B _ C _ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  refine sort3 (· ≤ ·) le_total (fun h k => le_trans h k) (inArc P t U V) ?_ ha hb hc
  rintro X Y Z i j k ⟨x,xi,xj,xs,_⟩ ⟨y,yi,yj,ys,yt⟩ ⟨z,zi,zj,zs,_⟩ ij jk
  apply middleCount x y z (xs.trans (arcSub xi xj)) (ys.trans (arcSub yi yj))
    (zs.trans (arcSub zi zj)) ys ((inter_subset_inter xs zs).trans (arcMid ij jk))
  unfold light at hu hv
  linarith only [subadd P {x | 0 < U x} {x | 0 < V x},hu,hv,ht,yt]

lemma makeArc {a : Ray} (ha : big P A) (h : A ⊆ cap X Y a)
    (hn : num P (cap X Y a) ≤ t) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u+v)
    (eq : ∀ x, u*U x + v*V x = a.l (X x) (Y x)) :
    ∃ s, inArc P t U V A s := by
  have he : arc U V (v/(u+v)) = cap X Y a := by
    ext x
    change 0 < (1-v/(u+v))*U x + (v/(u+v))*V x ↔ 0 < a.l (X x) (Y x)
    rw [← eq x, ← div_pos_iff_of_pos_right hp (a := u*U x + v*V x)]
    field_simp
    ring
  exact ⟨_,ha,div_nonneg hv hp.le,(div_le_one hp).mpr (by linarith),he.symm ▸ h,
    by rw [he]; exact hn⟩

lemma low (cv : ∀ A ∈ F, Convex ℝ A) (ht : (3:ℝ)/5 * P.card ≤ t)
    {b c : ℝ} (hbc : b < c)
    (hu : num P (negY Y) ≤ P.card - t)
    (hv : num P (cap X Y (.minus b)) ≤ P.card - t)
    (hw : num P (cap X Y (.plus c)) ≤ P.card - t) :
    ∃ q r s : Plane, ∀ A ∈ F, big P A → serves P X Y t A → q ∈ A ∨ r ∈ A ∨ s ∈ A := by
  let U := fun z => -Y z
  let V := fun z => -(X z + b*Y z)
  let W := fun z => X z + c*Y z
  have hU : light P t U := by simpa [light,negY,U] using hu
  have hV : light P t V := hv
  have hW : light P t W := hw
  obtain ⟨q,hq⟩ := pierceArc cv ht hU hV
  obtain ⟨r,hr⟩ := pierceArc cv ht hU hW
  obtain ⟨s,hs⟩ := pierceArc cv ht hV hW
  refine ⟨q,r,s,?_⟩
  rintro A fa ha ⟨a,h,hn⟩
  have pos : 0 < c-b := sub_pos.mpr hbc
  cases a with
  | mid =>
    right; right
    apply hs A fa
    refine makeArc ha h hn (1/(c-b)) (1/(c-b)) (by positivity) (by positivity) (by positivity) ?_
    intro z
    simp only [Ray.l,V,W]
    field_simp
    ring
  | plus d =>
    rcases le_total d c with e|e
    · right; left
      apply hr A fa
      refine makeArc ha h hn (c-d) 1 (by linarith) (by norm_num) (by linarith) ?_
      intro z
      simp only [Ray.l,U,W]
      ring
    · right; right
      apply hs A fa
      have hp : 0 ≤ (d-c)/(c-b) := div_nonneg (sub_nonneg.mpr e) pos.le
      refine makeArc ha h hn _ (1+(d-c)/(c-b)) hp (by linarith) (by linarith) ?_
      intro z
      simp only [Ray.l,V,W]
      field_simp
      ring
  | minus d =>
    rcases le_total b d with e|e
    · left
      apply hq A fa
      refine makeArc ha h hn (d-b) 1 (by linarith) (by norm_num) (by linarith) ?_
      intro z
      simp only [Ray.l,U,V]
      ring
    · right; right
      apply hs A fa
      have hp : 0 ≤ (b-d)/(c-b) := div_nonneg (sub_nonneg.mpr e) pos.le
      refine makeArc ha h hn (1+(b-d)/(c-b)) _ (by linarith) hp (by linarith) ?_
      intro z
      simp only [Ray.l,V,W]
      field_simp
      ring

end
end P.Caps
namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

/-- A dense choice with no antipodal pairs. -/
structure Dir where
  k : ℝ
  s : ℝ
  ok : (0 < k ∧ ¬Irrational s) ∨ (k < 0 ∧ Irrational s)

def Dir.ev (d : Dir) (x : Plane) := d.k * (x 0 + d.s*x 1)
lemma Dir.cont (d : Dir) : Continuous d.ev := by unfold Dir.ev; fun_prop

def Dir.openSide (d : Dir) (p : Plane) : Reg := {x | d.ev p < d.ev x}

lemma Dir.ne (d : Dir) : d.k ≠ 0 := d.ok.elim (fun h => h.1.ne') (fun h => h.1.ne)

def ratio (a f : Dir) := f.k / a.k
def coeff (a f : Dir) := f.k * (f.s-a.s)

lemma sameDir {a f : Dir} (h : coeff a f = 0) : 0 < ratio a f := by
  have e := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left f.ne)
  unfold ratio
  rcases a.ok with a1|a1 <;> rcases f.ok with f1|f1
  · exact div_pos f1.1 a1.1
  · exact (a1.2 (e ▸ f1.2)).elim
  · exact (f1.2 (e.symm ▸ a1.2)).elim
  · exact div_pos_of_neg_of_neg f1.1 a1.1

def ray (a f : Dir) : Ray :=
  if 0 < coeff a f then .plus (ratio a f / coeff a f)
  else if coeff a f < 0 then .minus (ratio a f / coeff a f)
  else .mid

def cx (p x : Plane) := x 1 - p 1
def cy (a : Dir) (p x : Plane) := a.ev x - a.ev p

lemma transform (a f : Dir) (p x : Plane) :
    f.ev x - f.ev p = coeff a f * cx p x + ratio a f * cy a p x := by
  have hn := a.ne
  unfold coeff ratio cx cy Dir.ev
  field_simp
  ring

lemma signChange (a f : Dir) (x y : ℝ) :
    0 < coeff a f * x + ratio a f * y ↔ 0 < (ray a f).l x y := by
  unfold ray
  split_ifs with h k
  · have e : coeff a f * x + ratio a f * y =
        coeff a f * (x + ratio a f / coeff a f * y) := by field_simp
    rw [e,mul_pos_iff_of_pos_left h]
    rfl
  · have e : coeff a f * x + ratio a f * y =
        -coeff a f * (-(x + ratio a f / coeff a f * y)) := by
      have hn := k.ne
      field_simp
    rw [e,mul_pos_iff_of_pos_left (neg_pos.mpr k)]
    rfl
  · have hz : coeff a f = 0 := by linarith
    rw [hz,zero_mul,zero_add,mul_pos_iff_of_pos_left (sameDir hz)]
    rfl

lemma capEq (a f : Dir) (p : Plane) :
    cap (cx p) (cy a p) (ray a f) = f.openSide p := by
  ext x
  change 0 < (ray a f).l (cx p x) (cy a p x) ↔ f.ev p < f.ev x
  rw [← signChange,← transform,sub_pos]

def move (a : Dir) (p : Plane) (r t : ℝ) : Plane :=
  !₂[p 0 + t * (1/a.k + a.s*r),p 1 - t*r]

lemma move_cont (a : Dir) (p : Plane) (r : ℝ) : Continuous (move a p r) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun t => (move a p r t).ofLp) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp [move] <;> fun_prop

lemma move_zero (a : Dir) (p : Plane) (r : ℝ) : move a p r 0 = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [move]

lemma moveA (a : Dir) (p : Plane) (r t : ℝ) :
    a.ev (move a p r t) = a.ev p + t := by
  have hn := a.ne
  simp [move,Dir.ev]
  field_simp
  ring

lemma moveF (a f : Dir) (p : Plane) (r t : ℝ) :
    f.ev (move a p r t) - f.ev p = t * (coeff a f * (-r) + ratio a f * 1) := by
  rw [transform a]
  have h : cx p (move a p r t) = -(t*r) := by simp [cx,move]
  rw [h,cy,moveA]
  ring

end
end P.Caps
namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

abbrev Cut := Dir × Plane

def side (i : Cut) : Reg := {x | i.1.ev i.2 ≤ i.1.ev x}
def meet (I : Finset Cut) : Reg := {x | ∀ i ∈ I, x ∈ side i}
def wt (P : Finset Plane) (i : Cut) := num P (side i)

variable {P : Finset Plane} {I J : Finset Cut}

lemma closedMeet (I : Finset Cut) : IsClosed (meet I) := by
  have h : meet I = ⋂ i ∈ I, side i := by ext; simp [meet]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const i.1.cont

lemma reverseMeet (h : I ⊆ J) : meet J ⊆ meet I := fun _ hx i hi => hx i (h hi)

lemma emptyCuts (h : ¬ (meet I).Nonempty) : I.Nonempty := by
  by_contra hh
  rw [Finset.not_nonempty_iff_eq_empty.mp hh] at h
  exact h ⟨0,by simp [meet]⟩

lemma fullFeasible (I : Finset Cut) (hp : P.Nonempty) :
    (meet (I.filter fun i => (P.card : ℝ) ≤ wt P i)).Nonempty := by
  obtain ⟨x,hx⟩ := hp
  refine ⟨x,?_⟩
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  unfold wt num at h
  have e : P.filter (· ∈ side i) = P :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by exact_mod_cast h)
  exact (Finset.mem_filter.mp (show x ∈ P.filter (· ∈ side i) by rw [e]; exact hx)).2

/-- Use the largest weight threshold for which the constraints are infeasible.
Insert as many ties as possible before selecting a violated cut. -/
lemma critical (hp : P.Nonempty) (h : ¬ (meet I).Nonempty) :
    ∃ t : ℝ, ∃ J : Finset Cut, ∃ a : Cut,
      t < P.card ∧ (meet J).Nonempty ∧
      (∀ i ∈ I, t < wt P i → i ∈ J) ∧ (∀ i ∈ J, t ≤ wt P i) ∧
      t ≤ wt P a ∧ (∀ p ∈ meet J, p ∉ side a) := by
  let ge (r : ℝ) := I.filter (fun i => r ≤ wt P i)
  let B := I.filter (fun i => ¬ (meet (ge (wt P i))).Nonempty)
  have hB : B.Nonempty := by
    obtain ⟨i,hi,hm⟩ := I.exists_min_image (wt P) (emptyCuts h)
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,fun m => h (m.mono (reverseMeet ?_))⟩⟩
    exact fun j hj => Finset.mem_filter.mpr ⟨hj,hm _ hj⟩
  obtain ⟨s,hs,hsmax⟩ := B.exists_max_image (wt P) hB
  let t := wt P s
  have bad : ¬ (meet (ge t)).Nonempty := (Finset.mem_filter.mp hs).2
  have ht : t < P.card := by
    by_contra! e
    apply bad
    refine (fullFeasible I hp).mono (reverseMeet ?_)
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,e.trans b⟩
  let G := I.filter (fun i => t < wt P i)
  have ok : (meet G).Nonempty := by
    by_contra w
    obtain ⟨i,hi,hm⟩ := G.exists_min_image (wt P) (emptyCuts w)
    obtain ⟨ii,it⟩ := Finset.mem_filter.mp hi
    apply it.not_ge
    apply hsmax i
    refine Finset.mem_filter.mpr ⟨ii,fun m => w (m.mono (reverseMeet ?_))⟩
    exact fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hm _ hj⟩
  let T := (ge t).powerset.filter (fun J => G ⊆ J ∧ (meet J).Nonempty)
  have tn : T.Nonempty := by
    refine ⟨G,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,Finset.Subset.refl _,ok⟩⟩
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,b.le⟩
  obtain ⟨J,jt,jm⟩ := T.exists_max_image Finset.card tn
  obtain ⟨jp,gj,jn⟩ := Finset.mem_filter.mp jt
  have sub := Finset.mem_powerset.mp jp
  have miss : ∃ a ∈ ge t, a ∉ J := by
    by_contra! q
    exact bad (jn.mono (reverseMeet (fun i hi => q i hi)))
  obtain ⟨a,at',aj⟩ := miss
  refine ⟨t,J,a,ht,jn,(fun i hi h' => gj (Finset.mem_filter.mpr ⟨hi,h'⟩)),
    (fun i hi => (Finset.mem_filter.mp (sub hi)).2),(Finset.mem_filter.mp at').2,?_⟩
  intro p pj pa
  have ins : insert a J ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset at' sub),
      gj.trans (Finset.subset_insert _ _),p,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|e
    · exact pa
    · exact pj _ e
  have hd := jm _ ins
  rw [Finset.card_insert_of_notMem aj] at hd
  omega

lemma openBound {t : ℝ} {T : Finset Dir} {p : Plane}
    (h : ∀ i ∈ T ×ˢ P, t < wt P i → p ∈ side i) (hn : 0 ≤ t) :
    ∀ f ∈ T, num P (f.openSide p) ≤ t := by
  intro f hf
  by_contra! e
  have ns : (P.filter (· ∈ f.openSide p)).Nonempty := by
    apply Finset.card_pos.mp
    unfold num at e
    exact_mod_cast (hn.trans_lt e)
  obtain ⟨x,hx,xm⟩ := Finset.exists_min_image _ f.ev ns
  obtain ⟨xp,xf⟩ := Finset.mem_filter.mp hx
  have w : num P (f.openSide p) ≤ wt P (f,x) := by
    have s : P.filter (· ∈ f.openSide p) ⊆ P.filter (· ∈ side (f,x)) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,xm y hy⟩
    unfold wt num
    exact_mod_cast Finset.card_le_card s
  exact (show f.ev p < f.ev x from xf).not_ge
    (h (f,x) (Finset.mem_product.mpr ⟨hf,xp⟩) (e.trans_le w))

end
end P.Caps
namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

variable {P : Finset Plane} {J : Finset Cut} {p : Plane} {a : Dir} {t : ℝ}

def tight (p : Plane) (i : Cut) := i.1.ev p = i.1.ev i.2

lemma active (hp : p ∈ meet J) (hm : IsMaxOn a.ev (meet J) p) (r : ℝ) :
    ∃ i ∈ J, tight p i ∧ 0 < (ray a i.1).l r (-1) := by
  by_contra! hn
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), 0 < s → move a p r s ∈ meet J := by
    have e : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i ∈ J, 0 < s → move a p r s ∈ side i := by
      apply J.eventually_all.mpr
      intro i hi
      by_cases he : tight p i
      · have hh := hn i hi he
        have he' : coeff a i.1 * r + ratio a i.1 * (-1) ≤ 0 :=
          not_lt.mp fun h => hh.not_gt ((signChange a i.1 _ _).mp h)
        filter_upwards with s hs
        change i.1.ev i.2 ≤ i.1.ev (move a p r s)
        unfold tight at he
        linarith only [moveF a i.1 p r s,he,mul_nonpos_of_nonneg_of_nonpos hs.le he']
      · have hlt : i.1.ev i.2 < i.1.ev (move a p r 0) := by
          rw [move_zero]
          exact lt_of_le_of_ne (hp _ hi) (Ne.symm he)
        have h := (continuousAt_const.eventually_lt
          (i.1.cont.comp (move_cont a p r)).continuousAt hlt)
        filter_upwards [h] with s hs _
        exact le_of_lt hs
    filter_upwards [e] with s hs hpos
    exact fun i hi => hs i hi hpos
  obtain ⟨s,hs,hs'⟩ := ev.exists_gt
  have h : a.ev (move a p r s) ≤ a.ev p := hm (hs' hs)
  rw [moveA] at h
  linarith

def Ray.slope : Ray → ℝ
  | .plus s => s
  | .minus s => s
  | .mid => 0

lemma activePair (hp : p ∈ meet J) (hm : IsMaxOn a.ev (meet J) p) :
    ∃ b c : ℝ, b < c ∧
      (∃ i ∈ J, tight p i ∧ ray a i.1 = .plus b) ∧
      (∃ i ∈ J, tight p i ∧ ray a i.1 = .minus c) := by
  let f := fun i : Cut => (ray a i.1).slope
  obtain ⟨i0,hi0,_⟩ := active hp hm 0
  obtain ⟨i,hi,imax⟩ := J.exists_max_image f ⟨i0,hi0⟩
  let S := J.filter (fun j => tight p j ∧ ray a j.1 = .plus (f j))
  have hS : S.Nonempty := by
    obtain ⟨j,hj,ht,h⟩ := active hp hm (f i)
    refine ⟨j,Finset.mem_filter.mpr ⟨hj,ht,?_⟩⟩
    have hle := imax j hj
    unfold f at hle ⊢
    cases e : ray a j.1 with
    | plus b => rfl
    | mid => norm_num [e,Ray.l] at h
    | minus c =>
      rw [e,Ray.slope] at hle
      rw [e,Ray.l] at h
      unfold f at h
      linarith
  obtain ⟨k,hk,kmin⟩ := S.exists_min_image f hS
  obtain ⟨ki,kt,ke⟩ := Finset.mem_filter.mp hk
  obtain ⟨j,hj,ht,h⟩ := active hp hm (f k)
  cases e : ray a j.1 with
  | plus b =>
    have fe : f j = b := by simp [f,e,Ray.slope]
    have hl := kmin j (Finset.mem_filter.mpr ⟨hj,ht,by rw [fe,e]⟩)
    rw [e,Ray.l] at h
    linarith
  | mid => norm_num [e,Ray.l] at h
  | minus c =>
    rw [e,Ray.l] at h
    exact ⟨f k,c,by linarith,⟨k,ki,kt,ke⟩,j,hj,ht,e⟩

lemma tightOpp {i : Cut} (ht : t ≤ wt P i) (he : tight p i) {u v : Ray}
    (hu : ray a i.1 = u) (hv : ∀ x y, v.l x y = -u.l x y) :
    num P (cap (cx p) (cy a p) v) ≤ P.card - t := by
  have hd : ∀ z ∈ cap (cx p) (cy a p) v, z ∉ side i := by
    intro z hz hi
    change 0 < v.l (cx p z) (cy a p z) at hz
    rw [hv,← hu] at hz
    have hh : i.1.ev p ≤ i.1.ev z := (show tight p i from he).le.trans hi
    have hx : 0 ≤ (ray a i.1).l (cx p z) (cy a p z) := by
      by_contra! hneg
      have rev : i.1.ev z < i.1.ev p := by
        have hm : 0 < (ray a i.1).l (cx z p) (cy a z p) := by
          unfold cx cy at hneg ⊢
          cases er : ray a i.1 <;> rw [er] at hneg <;> simp only [Ray.l] at hneg ⊢ <;> linarith only [hneg]
        exact (show p ∈ i.1.openSide z by
          rw [← capEq a i.1 z]
          exact hm)
      exact rev.not_ge hh
    linarith
  unfold wt at ht
  linarith only [disj P hd,ht]

end
end P.Caps
namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

variable {P : Finset Plane} {F : Finset Reg} {K : Reg} {T : Finset Dir}

def core (P : Finset Plane) (T : Finset Dir) : Reg :=
  meet ((T ×ˢ P).filter fun i => (P.card : ℝ) ≤ wt P i)

lemma finiteSolve (hp : P.Nonempty) (cv : ∀ A ∈ F, Convex ℝ A)
    (hk : IsCompact K) (hw : core P T ⊆ K) :
    ∃ p q r s : Plane, p ∈ K ∧
      ∀ A ∈ F, big P A → (∃ f ∈ T, A ⊆ f.openSide p) → q ∈ A ∨ r ∈ A ∨ s ∈ A := by
  let I := T ×ˢ P
  by_cases hi : (meet I).Nonempty
  · obtain ⟨p,pm⟩ := hi
    have pk := hw (reverseMeet (Finset.filter_subset _ _) pm)
    have db := openBound (T:=T) (P:=P) (p:=p) (t:=0) (fun i h _ => pm i h) le_rfl
    refine ⟨p,p,p,p,pk,?_⟩
    rintro A _ bg ⟨f,hf,ha⟩
    have h0 : 0 ≤ (P.card : ℝ) := by positivity
    unfold big at bg
    exfalso
    linarith only [h0,bg,subNum P ha,db _ hf]
  obtain ⟨t,J,i,tn,jn,inc,jw,iw,miss⟩ := critical (P:=P) hp hi
  have hw' : meet J ⊆ K := by
    apply Subset.trans _ hw
    apply reverseMeet
    intro j hj
    obtain ⟨jg,jt⟩ := Finset.mem_filter.mp hj
    exact inc _ jg (tn.trans_le jt)
  have jc : IsCompact (meet J) := hk.of_isClosed_subset (closedMeet J) hw'
  obtain ⟨p,pj,hm⟩ := jc.exists_isMaxOn jn i.1.cont.continuousOn
  have ht : 0 ≤ t := by
    by_contra! e
    apply hi
    refine ⟨p,?_⟩
    intro j hj
    exact pj _ (inc _ hj (e.trans_le (by unfold wt num; positivity)))
  have bound := openBound (P:=P) (T:=T) (p:=p) (t:=t) (fun j hg h => pj _ (inc _ hg h)) ht
  have h1 : num P (negY (cy i.1 p)) ≤ P.card - t := by
    have h' : ∀ x ∈ negY (cy i.1 p), x ∉ side i := by
      intro x hx hs
      exact miss p pj (le_trans (show i.1.ev i.2 ≤ i.1.ev x from hs)
        (sub_neg.mp (show i.1.ev x - i.1.ev p < 0 from hx)).le)
    unfold wt at iw
    linarith only [disj P h',iw]
  have sol : ∃ q r s : Plane, ∀ A ∈ F, big P A → serves P (cx p) (cy i.1 p) t A →
      q ∈ A ∨ r ∈ A ∨ s ∈ A := by
    rcases le_total t ((3:ℝ)/5*P.card) with e|e
    · exact high cv (cx p) e h1
    obtain ⟨b,c,bc,⟨j,jj,ej,aj⟩,k,kk,ek,ak⟩ := activePair pj hm
    apply low cv e bc h1
    · exact tightOpp (jw _ jj) ej aj (by intro x y; rfl)
    · exact tightOpp (jw _ kk) ek ak (by intro x y; simp [Ray.l])
  obtain ⟨q,r,s,sol'⟩ := sol
  refine ⟨p,q,r,s,hw' pj,?_⟩
  rintro A ha bg ⟨f,hf,h⟩
  apply sol' _ ha bg
  refine ⟨ray i.1 f,?_⟩
  rw [capEq]
  exact ⟨h,bound f hf⟩

end
end P.Caps
namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

def horizontal : Dir := ⟨1,0,Or.inl ⟨one_pos,by simp⟩⟩

lemma adapted {k s : ℝ} (hk : k ≠ 0) {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝 s, p r) :
    ∃ d : Dir, d.k = k ∧ p d.s := by
  rcases lt_or_gt_of_ne hk with e|e
  · obtain ⟨r,hr,hq⟩ := mem_closure_iff_nhds.mp (dense_irrational s) {r | p r} h
    exact ⟨⟨k,r,Or.inr ⟨e,hq⟩⟩,rfl,hr⟩
  · obtain ⟨r,hr,hr'⟩ := mem_closure_iff_nhds.mp
      ((Rat.denseRange_cast (𝕜:=ℝ)) s) {r | p r} h
    exact ⟨⟨k,r,Or.inl ⟨e,fun h => h hr'⟩⟩,rfl,hr⟩

lemma linear_coords (f : StrongDual ℝ Plane) (p : Plane) :
    f p = f !₂[1,0] * p 0 + f !₂[0,1] * p 1 := by
  have hp : p = p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  calc
    f p = f (p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane)) := congrArg f hp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

open Filter Topology

lemma perturb {a : ℝ} {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 a, p t) :
    ∃ t, t ≠ 0 ∧ p t := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨t,ht,hp⟩ := h.exists_lt
    exact ⟨t,ht.ne,hp⟩
  · exact ⟨a,ha,h.self_of_nhds⟩

def hull (S : Finset Plane) := convexHull ℝ (S : Reg)

lemma separation (p : Plane) (S : Finset Plane) (hp : p ∉ hull S) :
    ∃ d : Dir, ∀ x ∈ S, d.ev p < d.ev x := by
  obtain ⟨f,u,hq,hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (S : Reg)) (S.finite_toSet.isCompact_convexHull ℝ).isClosed hp
  let a := f !₂[1,0]
  let b := f !₂[0,1]
  let g := fun (x : Plane) (t : ℝ) => t*x 0 + b*x 1
  have hg : ∀ x, Continuous (g x) := by intro x; unfold g; fun_prop
  have hs : ∀ᶠ t in 𝓝 a, ∀ x ∈ S, g p t < g x t := by
    apply S.eventually_all.mpr
    intro x hx
    have h := hq.trans (hf x (subset_convexHull ℝ (S : Reg) hx))
    rw [linear_coords,linear_coords f x] at h
    exact (hg p).continuousAt.eventually_lt (hg x).continuousAt h
  obtain ⟨k,hk,h⟩ := perturb hs
  let v := fun (x : Plane) (r : ℝ) => k * (x 0 + r*x 1)
  have hc : ∀ x, Continuous (v x) := by intro x; unfold v; fun_prop
  have he (x : Plane) : v x (b/k) = g x k := by unfold v g; field_simp
  have hr : ∀ᶠ r in 𝓝 (b/k), ∀ x ∈ S, v p r < v x r := by
    apply S.eventually_all.mpr
    intro x hx
    apply (hc p).continuousAt.eventually_lt (hc x).continuousAt
    rw [he,he]
    exact h x hx
  obtain ⟨d,dk,hd⟩ := adapted hk hr
  exact ⟨d,fun x hx => by unfold Dir.ev; rw [dk]; exact hd _ hx⟩

lemma hullSub {S : Finset Plane} {p : Plane} {d : Dir}
    (h : ∀ x ∈ S, d.ev p < d.ev x) : hull S ⊆ d.openSide p := by
  apply convexHull_min (show (S : Reg) ⊆ d.openSide p from fun x hx => h x hx)
  intro x hx y hy r s hr hs hrs
  change d.ev p < d.ev x at hx
  change d.ev p < d.ev y at hy
  change d.ev p < d.ev (r • x + s • y)
  have e : d.ev (r • x + s • y) = r*d.ev x + s*d.ev y := by
    simp [Dir.ev]
    ring
  rw [e]
  have t := congrArg (fun v => v * d.ev p) hrs
  rcases hr.eq_or_lt with hz|hr'
  · rw [← hz] at hrs ⊢
    simp at hrs
    simpa [hrs] using hy
  · linarith only [t,mul_lt_mul_of_pos_left hx hr',mul_le_mul_of_nonneg_left hy.le hs]

/-- Compactness reduces strict separation for a first probe to a finite set
of directions. For a probe z one may replace it by a representative p. -/
lemma finiteDirs (P : Finset Plane) {K : Reg} (hk : IsCompact K) :
    ∃ T : Finset Dir, ∀ z ∈ K, ∃ p : Plane, ∀ S : Finset Plane, S ⊆ P →
      p ∉ hull S → ∃ d ∈ T, hull S ⊆ d.openSide z := by
  have sep : ∀ (p : Plane) (S : Finset Plane), ∃ d : Dir, p ∉ hull S →
      ∀ x ∈ S, d.ev p < d.ev x := by
    intro p S
    by_cases h : p ∉ hull S
    · obtain ⟨d,hd⟩ := separation p S h
      exact ⟨d,fun _ => hd⟩
    · exact ⟨horizontal,fun g => False.elim (h g)⟩
  choose D hD using sep
  let U := fun p : Plane => {z : Plane | ∀ S ∈ P.powerset, p ∉ hull S →
    ∀ x ∈ S, (D p S).ev z < (D p S).ev x}
  have op : ∀ p, IsOpen (U p) := by
    intro p
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change ∀ᶠ w in 𝓝 z, ∀ S ∈ P.powerset, p ∉ hull S →
      ∀ x ∈ S, (D p S).ev w < (D p S).ev x
    apply P.powerset.eventually_all.mpr
    intro S hs
    by_cases hp : p ∉ hull S
    · have h' : ∀ᶠ w in 𝓝 z, ∀ x ∈ S, (D p S).ev w < (D p S).ev x := by
        apply S.eventually_all.mpr
        intro x hx
        exact (D p S).cont.continuousAt.eventually_lt continuousAt_const (hz S hs hp x hx)
      exact h'.mono (fun _ h _ => h)
    · exact Eventually.of_forall fun _ h => False.elim (hp h)
  have cov : K ⊆ ⋃ p, U p := fun z _ =>
    mem_iUnion.mpr ⟨z,fun S _ => hD z S⟩
  obtain ⟨L,hL⟩ := hk.elim_finite_subcover U op cov
  refine ⟨L.biUnion fun p => P.powerset.image (D p),?_⟩
  intro z hz
  obtain ⟨p,pl,he⟩ := mem_iUnion₂.mp (hL hz)
  refine ⟨p,?_⟩
  intro S hs hp
  have sp := Finset.mem_powerset.mpr hs
  exact ⟨D p S,Finset.mem_biUnion.mpr ⟨p,pl,Finset.mem_image_of_mem _ sp⟩,
    hullSub (he S sp hp)⟩

end
end P.Caps

namespace P.Caps
noncomputable section
open Classical Set Filter Topology
set_option maxHeartbeats 900000

variable {P : Finset Plane}

lemma coreLower (hp : P.Nonempty) {T : Finset Dir} {p : Plane} (pm : p ∈ core P T)
    (f : Dir) (hf : f ∈ T) : ∃ x ∈ P, f.ev x ≤ f.ev p := by
  obtain ⟨x,xp,xm⟩ := P.exists_min_image f.ev hp
  have full : P.filter (· ∈ side (f,x)) = P := Finset.filter_true_of_mem fun y hy => xm y hy
  refine ⟨x,xp,pm (f,x) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf,xp⟩,?_⟩)⟩
  unfold wt num
  rw [full]

lemma window (hp : P.Nonempty) :
    ∃ (D : Finset Dir) (K : Reg), IsCompact K ∧ ∀ T : Finset Dir, D ⊆ T → core P T ⊆ K := by
  obtain ⟨r,hr,h1,_⟩ := exists_irrational_btwn (show (1:ℝ) < 2 by norm_num)
  let b : Dir := ⟨-1,r,Or.inr ⟨by norm_num,hr⟩⟩
  let c : Dir := ⟨-1,-r,Or.inr ⟨by norm_num,hr.neg⟩⟩
  let D : Finset Dir := {horizontal,b,c}
  let g := fun x : Plane => |horizontal.ev x| + |b.ev x| + |c.ev x|
  obtain ⟨N,hN⟩ := (P.finite_toSet.image g).bddAbove
  let B : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Icc (-(2*N)) (2*N)}
  have hB : IsCompact B := isCompact_pi_infinite (fun _ => isCompact_Icc)
  let K : Reg := WithLp.toLp 2 '' B
  refine ⟨D,K,hB.image (PiLp.continuous_toLp 2 _),?_⟩
  intro T hT p pm
  obtain ⟨x,xp,ex⟩ := coreLower hp pm horizontal (hT (by simp [D]))
  obtain ⟨y,yp,ey⟩ := coreLower hp pm b (hT (by simp [D]))
  obtain ⟨z,zp,ez⟩ := coreLower hp pm c (hT (by simp [D]))
  have hx : g x ≤ N := hN (mem_image_of_mem g xp)
  have hy : g y ≤ N := hN (mem_image_of_mem g yp)
  have hz : g z ≤ N := hN (mem_image_of_mem g zp)
  unfold g at hx hy hz
  have pa : -N ≤ horizontal.ev p := by
    linarith only [ex,hx,neg_le_abs (horizontal.ev x),abs_nonneg (b.ev x),abs_nonneg (c.ev x)]
  have pb : -N ≤ b.ev p := by
    linarith only [ey,hy,neg_le_abs (b.ev y),abs_nonneg (horizontal.ev y),abs_nonneg (c.ev y)]
  have pc : -N ≤ c.ev p := by
    linarith only [ez,hz,neg_le_abs (c.ev z),abs_nonneg (horizontal.ev z),abs_nonneg (b.ev z)]
  simp only [horizontal,b,c,Dir.ev,zero_mul,one_mul,add_zero] at pa pb pc
  refine ⟨p.ofLp,?_,rfl⟩
  intro i
  fin_cases i <;> simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,mem_Icc] <;> constructor
  · linarith
  · linarith
  · rcases le_total (p 1) 0 with e|e
    · linarith only [pa,pc,mul_le_mul_of_nonpos_right h1.le e]
    · linarith
  · rcases le_total (p 1) 0 with e|e
    · linarith
    · linarith only [pa,pb,mul_le_mul_of_nonneg_right h1.le e]

theorem four (hp : P.Nonempty) :
    ∃ p q r s : Plane, ∀ A : Reg, Convex ℝ A → big P A →
      p ∈ A ∨ q ∈ A ∨ r ∈ A ∨ s ∈ A := by
  obtain ⟨D,K,hk,hw⟩ := window hp
  obtain ⟨T,ht⟩ := finiteDirs P hk
  let F := P.powerset.image hull
  have cv : ∀ A ∈ F, Convex ℝ A := by
    intro A ha
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp ha
    exact convex_convexHull ℝ _
  obtain ⟨z,q,r,s,zk,h⟩ := finiteSolve hp cv hk (hw (D ∪ T) Finset.subset_union_left)
  obtain ⟨p,hd⟩ := ht z zk
  refine ⟨p,q,r,s,?_⟩
  intro A ac ah
  let S := P.filter (· ∈ A)
  have sp : S ⊆ P := Finset.filter_subset _ _
  have ha : hull S ⊆ A := convexHull_min (fun x hx => (Finset.mem_filter.mp hx).2) ac
  by_cases inH : p ∈ hull S
  · exact Or.inl (ha inH)
  have bg : big P (hull S) := by
    have ss : S ⊆ P.filter (· ∈ hull S) :=
      fun x hx => Finset.mem_filter.mpr ⟨sp hx,subset_convexHull ℝ (S : Reg) hx⟩
    apply lt_of_lt_of_le ah
    change (S.card : ℝ) ≤ ↑(P.filter (· ∈ hull S)).card
    exact_mod_cast Finset.card_le_card ss
  obtain ⟨f,ft,hf⟩ := hd S sp inH
  have mem := Finset.mem_image_of_mem hull (Finset.mem_powerset.mpr sp)
  exact Or.inr ((h (hull S) mem bg ⟨f,Finset.mem_union_right _ ft,hf⟩).imp
    (@ha q) (Or.imp (@ha r) (@ha s)))

theorem works : Works 4 (7/15) := by
  intro P
  rcases P.eq_empty_or_nonempty with he|hn
  · subst P
    exact ⟨∅,by simp,by simp⟩
  obtain ⟨p,q,r,s,h⟩ := four hn
  refine ⟨{p,q,r,s},?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
  intro A hc hb
  rcases h _ hc hb with a|a|a|a
  · exact ⟨p,by simp,a⟩
  · exact ⟨q,by simp,a⟩
  · exact ⟨r,by simp,a⟩
  · exact ⟨s,by simp,a⟩

end
end P.Caps

theorem P.main : P.Target := ⟨7/15,by norm_num,P.Caps.works⟩

end WeakNets.FourUpper
