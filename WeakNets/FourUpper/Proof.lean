import Mathlib
import WeakNets.FourUpper.Statement

namespace WeakNets.FourUpper

namespace P
namespace W
noncomputable section
open Classical Finset
set_option maxHeartbeats 900000

abbrev F := ZMod 2
abbrev J := Fin 6
abbrev K := Fin 7
abbrev Perm := Equiv.Perm J
abbrev V := J → ℕ

section
variable {A : Type}
def sortV {n : ℕ} (l : A → ℝ) (x : Fin n → A) : Fin n → A :=
  x ∘ Tuple.sort (l ∘ x)

lemma delsort {n : ℕ} (l : A → ℝ) (x : Fin (n+1) → A) (i : Fin (n+1)) :
    sortV l x ∘ i.succAbove =
      sortV l (x ∘ (Tuple.sort (l ∘ x) i).succAbove) := by
  let s := Tuple.sort (l ∘ x)
  obtain ⟨hm, hs⟩ := Tuple.eq_sort_iff.mp (show s = Tuple.sort (l ∘ x) from rfl)
  have ex (k : Fin n) : ∃ j, (s i).succAbove j = s (i.succAbove k) :=
    Fin.exists_succAbove_eq_iff.mpr (s.injective.ne (Fin.succAbove_ne i k))
  choose t ht using ex
  have inj : Function.Injective t := by
    intro a b e
    apply Fin.succAbove_right_injective (p := i)
    apply s.injective
    rw [← ht, ← ht, e]
  let p := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card t).mpr ⟨inj,rfl⟩)
  have hp : p = Tuple.sort (l ∘ (x ∘ (s i).succAbove)) := by
    refine Tuple.eq_sort_iff.mpr ⟨?_,?_⟩
    · intro a b h
      change l (x ((s i).succAbove (t a))) ≤ l (x ((s i).succAbove (t b)))
      rw [ht,ht]
      exact hm ((Fin.strictMono_succAbove _).monotone h)
    · intro a b h e
      change l (x ((s i).succAbove (t a))) = l (x ((s i).succAbove (t b))) at e
      rw [ht,ht] at e
      apply (Fin.strictMono_succAbove (s i)).le_iff_le.mp
      change (s i).succAbove (t a) ≤ (s i).succAbove (t b)
      rw [ht,ht]
      exact hs ((Fin.strictMono_succAbove i).monotone h) e
  funext a
  change x (s (i.succAbove a)) = x ((s i).succAbove (Tuple.sort (l ∘ (x ∘ (s i).succAbove)) a))
  rw [← hp]
  exact congrArg x (ht a).symm

end
def flip : Perm := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
lemma flip2 (x : J) : flip (flip x) = x := by revert x; decide
lemma flip0 : flip 0 = 2 := by decide
lemma flip2' : flip 2 = 0 := by decide

def sw (s : Perm) := flip.trans s
def good (s : Perm) := s 0 < s 2
instance : DecidablePred good := fun s => inferInstanceAs (Decidable (s 0 < s 2))
def reps : Finset Perm := univ.filter good
@[simp] lemma mem_reps (s : Perm) : s ∈ reps ↔ good s := by simp [reps]
@[simp] lemma sw2 (s : Perm) : sw (sw s) = s := by ext a; simp [sw, flip2]
@[simp] lemma sw_good (s : Perm) : good (sw s) ↔ ¬ good s := by
  simp only [good,sw,Equiv.trans_apply,flip0,flip2',not_lt]
  exact lt_iff_le_not_ge.trans (and_iff_left_of_imp fun h => not_le.mpr (lt_of_le_of_ne h (s.injective.ne (by decide))))
def canon (s : Perm) : Perm := if good s then s else sw s
lemma can_mem (s : Perm) : canon s ∈ reps := by
  unfold canon; split <;> simp_all
lemma can_sw (s : Perm) : canon (sw s) = canon s := by
  simp only [canon,sw_good,sw2]; split_ifs <;> tauto
lemma can_id {s : Perm} (h : s ∈ reps) : canon s = s := ite_eq_left ((mem_reps _).mp h)
lemma can_trans (s p : Perm) : canon ((canon s).trans p) = canon (s.trans p) := by
  by_cases h : good s
  · rw [show canon s = s from ite_eq_left h]
  · rw [show canon s = sw s from ite_eq_right h]
    exact can_sw (s.trans p)
lemma rerep (p : Perm) (f g : Perm → F) (hg : ∀ s, g (sw s) = g s)
    (e : ∀ s, f s = g (s.trans p)) :
    ∑ s ∈ reps, f s = ∑ s ∈ reps, g s := by
  refine sum_bij' (fun s _ => canon (s.trans p)) (fun s _ => canon (s.trans p.symm))
    (fun _ _ => can_mem _) (fun _ _ => can_mem _) ?_ ?_ ?_
  · intro s h
    rw [can_trans, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl, can_id h]
  · intro s h
    rw [can_trans, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl, can_id h]
  · intro s _
    rw [e]; unfold canon; split <;> simp [hg]

abbrev Base (n : ℕ) := J → Fin (n+1)
variable {n : ℕ}
def path (b : Base n) (s : Perm) (k : K) (j : J) : ℕ :=
  (b j).val + if (s j).val < k.val then 1 else 0
def mirror (v : V) : V := v ∘ flip
def bord (n : ℕ) (x y : V) := ∀ j, x j = y j ∨ (x j = n ∧ y j = 0)
def wrap {m : ℕ} (n : ℕ) (x y : Fin m → V) :=
  ∀ j, (∀ i, x i j = y i j) ∨ (∀ i, x i j = n ∧ y i j = 0)
lemma wrap.bord' {m n : ℕ} {x y : Fin m → V} (h : wrap n x y) (i : Fin m) : bord n (x i) (y i) :=
  fun j => (h j).imp (fun e => e i) (fun e => e i)
def Inv {m : ℕ} (n : ℕ) (f : (Fin m → V) → F) : Prop :=
  (∀ x, f (mirror ∘ x) = f x) ∧ (∀ x y, wrap n x y → f x = f y)
def facet (n : ℕ) (f : (J → V) → F) (i : K) (s : Perm) : F :=
  ∑ b : Base n, f (path b s ∘ i.succAbove)
lemma facet_sw (f : (J → V) → F) (h : Inv (n+1) f) (i : K) (s : Perm) :
    facet n f i (sw s) = facet n f i s := by
  let e : Base n ≃ Base n := ⟨fun b => b ∘ flip, fun b => b ∘ flip,
    fun b => by ext; simp [flip2], fun b => by ext; simp [flip2]⟩
  apply Fintype.sum_equiv e
  intro b
  rw [← h.1 (path (e b) s ∘ i.succAbove)]
  congr 1; funext a j
  simp [e,Function.comp,mirror,path,sw,flip2]
  rfl

lemma mid_zero (f : (J → V) → F) (h : Inv (n+1) f) (i : K) (hi : i ≠ 0) (hj : i ≠ 6) :
    ∑ s ∈ reps, facet n f i s = 0 := by
  have hi' : 0 < i.val ∧ i.val < 6 := (by decide : ∀ j : K, j ≠ 0 → j ≠ 6 → 0 < j.val ∧ j.val < 6) i hi hj
  unfold K at i
  let a : Fin 6 := ⟨i.val-1,by omega⟩
  let b : Fin 6 := ⟨i.val,by omega⟩
  let p := Equiv.swap a b
  have hab : a ≠ b := by apply Fin.ne_of_val_ne; simp [a,b]; omega
  have he (s : Perm) : facet n f i (s.trans p) = facet n f i s := by
    refine sum_congr rfl fun z _ => ?_
    congr 1; funext k j
    have key : ∀ a b t : Fin 6, ∀ i : Fin 7, a.val+1=b.val → i.val ≠ b.val →
        ((Equiv.swap a b t).val < i.val ↔ t.val < i.val) := by
      intro a b t i h h'
      simp only [Equiv.swap_apply_def]; split_ifs <;> subst_vars <;> omega
    have e := key a b (s j) (i.succAbove k) (by change i.val-1+1=i.val; omega)
      (fun eq => Fin.succAbove_ne i k (Fin.ext eq))
    simp only [Function.comp_apply,path,Equiv.trans_apply,p,e]
  refine sum_involution (fun s _ => canon (s.trans p)) ?_ ?_ (fun _ _ => can_mem _) ?_
  · intro s _
    have : facet n f i (canon (s.trans p)) = facet n f i s := by
      unfold canon; split
      · exact he _
      · rw [facet_sw f h, he]
    rw [this,CharTwo.add_self_eq_zero]
  · intro s _ _
    unfold canon; split
    · intro e
      have t := Equiv.congr_fun e (s.symm a)
      simp [p] at t
      exact hab t.symm
    · intro e
      have z (j : J) (u : flip j ≠ j) : j = flip j ∨ s (flip j) = a ∨ s (flip j) = b := by
        have t := Equiv.congr_fun e j
        simp only [sw,Equiv.trans_apply,p,Equiv.swap_apply_def] at t
        split_ifs at t <;> grind [Equiv.injective]
      have t0 := z 0 (by decide)
      have t1 := z 1 (by decide)
      have t2 := z 2 (by decide)
      simp only [flip0,flip2',show flip 1 = 3 by decide] at t0 t1 t2
      have := s.injective
      grind
  · intro s hs
    rw [can_trans, Equiv.trans_assoc]
    have : p.trans p = Equiv.refl _ := by ext; simp [p]
    rw [this,Equiv.trans_refl,can_id hs]

def rot : Perm := Equiv.subRight 1
lemma rot_key (j k : Fin 6) :
    (if j.val < k.val+1 then 1 else 0 : ℕ) =
    (if j = 0 then 1 else 0) + (if (rot j).val < k.val then 1 else 0) := by
  revert j k; decide

lemma ends (f : (J → V) → F) (h : Inv (n+1) f) (s : Perm) :
    facet n f 0 s = facet n f 6 (s.trans rot) := by
  let a : Base n := fun j => if s j = 0 then 1 else 0
  let e := Equiv.addRight a
  apply Fintype.sum_equiv e
  intro b
  apply h.2
  intro j
  rw [Fin.succAbove_zero,show (6 : K) = Fin.last 6 by rfl, Fin.succAbove_last]
  by_cases hz : s j = 0
  · by_cases hf : b j = Fin.last n
    · right
      intro k
      have hrot : ¬ (rot 0).val < k.val := by change ¬ 5 < k.val; have := k.isLt; omega
      simp [path,a,e,hz,hrot,hf,Fin.val_add_one]
    · left
      intro k
      have hrot : ¬ (rot 0).val < k.val := by change ¬ 5 < k.val; have := k.isLt; omega
      simp [path,a,e,hz,hrot,hf,Fin.val_add_one]
  · left
    intro k
    simp [path,a,e,hz]; simpa [hz] using rot_key (s j) k

def topSum (n : ℕ) (f : (K → V) → F) := ∑ s ∈ reps, ∑ b : Base n, f (path b s)
lemma cancel (f : (J → V) → F) (h : Inv (n+1) f) :
    topSum n (fun x => ∑ i : K, f (x ∘ i.succAbove)) = 0 := by
  let t (i : K) := ∑ s ∈ reps, facet n f i s
  have z : topSum n (fun x => ∑ i : K, f (x ∘ i.succAbove)) = ∑ i : K, t i := by
    unfold topSum t facet; rw [sum_comm (s:=univ) (t:=reps)]
    exact sum_congr rfl fun _ _ => sum_comm
  have he : t 0 = t 6 := rerep rot _ _ (facet_sw f h _) (ends f h)
  have hz (i : K) (hi : i ≠ 0) (hj : i ≠ 6) : t i = 0 := mid_zero f h i hi hj
  rw [z]
  change (∑ i : Fin 7, t i) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change t 0 + (t 1 + (t 2 + (t 3 + (t 4 + (t 5 + t 6))))) = 0
  rw [he, hz 1 (by decide) (by decide), hz 2 (by decide) (by decide),
    hz 3 (by decide) (by decide), hz 4 (by decide) (by decide), hz 5 (by decide) (by decide)]
  simp [CharTwo.add_self_eq_zero]

lemma cancel_sort (f : (J → V) → F) (l : V → ℝ) (h : Inv (n+1) f)
    (hm : ∀ x, l (mirror x) = l x) (hb : ∀ x y, bord (n+1) x y → l x = l y) :
    topSum n (fun x => ∑ i : K, f (sortV l x ∘ i.succAbove)) = 0 := by
  have i : Inv (n+1) (fun x => f (sortV l x)) := by
    constructor
    · intro x
      have he : l ∘ (mirror ∘ x) = l ∘ x := funext fun j => hm _
      dsimp only [sortV]; rw [he]; exact h.1 (sortV l x)
    · intro x y hy
      have he : l ∘ x = l ∘ y := funext fun j => hb _ _ (hy.bord' j)
      dsimp only [sortV]; rw [he]
      apply h.2
      intro j
      exact (hy j).imp (fun e i => e _) (fun e i => e _)
  have e (x : K → V) : (∑ j : K, f (sortV l x ∘ j.succAbove)) =
      ∑ j : K, f (sortV l (x ∘ j.succAbove)) :=
    Fintype.sum_equiv (Tuple.sort (l ∘ x)) _ _ fun j => congrArg f (delsort l x j)
  exact (congrArg (topSum n) (funext e)).trans (cancel (fun x => f (sortV l x)) i)

end
end W
end P


namespace P.W
noncomputable section
open Classical Finset
set_option maxHeartbeats 1200000
abbrev Edge := V → V → F
def tr (a : Edge) (x y z : V) := a y z - a x z + a x y
def cube (a : Edge) (x : K → V) :=
  tr a (x 0) (x 1) (x 2) * tr a (x 2) (x 3) (x 4) * tr a (x 4) (x 5) (x 6)
def hom (a b : Edge) (x : J → V) :=
  (a (x 0) (x 1) - b (x 0) (x 1)) * tr a (x 1) (x 2) (x 3) * tr a (x 3) (x 4) (x 5) +
  tr b (x 0) (x 1) (x 2) * (a (x 2) (x 3) - b (x 2) (x 3)) * tr a (x 3) (x 4) (x 5) +
  tr b (x 0) (x 1) (x 2) * tr b (x 2) (x 3) (x 4) * (a (x 4) (x 5) - b (x 4) (x 5))
lemma seven (f : K → F) : (∑ i, f i) =
    f 0 - f 1 + f 2 - f 3 + f 4 - f 5 + f 6 := by
  change (∑ i : Fin 7, f i) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
  simp [sub_eq_add_neg,CharTwo.neg_eq,add_assoc]

lemma hom_eq (a b : Edge) (x : K → V) :
    ∑ i : K, hom a b (x ∘ i.succAbove) = cube a x - cube b x := by
  rw [seven]
  change hom a b ![x 1,x 2,x 3,x 4,x 5,x 6] -
    hom a b ![x 0,x 2,x 3,x 4,x 5,x 6] + hom a b ![x 0,x 1,x 3,x 4,x 5,x 6] -
    hom a b ![x 0,x 1,x 2,x 4,x 5,x 6] + hom a b ![x 0,x 1,x 2,x 3,x 5,x 6] -
    hom a b ![x 0,x 1,x 2,x 3,x 4,x 6] + hom a b ![x 0,x 1,x 2,x 3,x 4,x 5] = _
  simp [hom,cube,tr]
  ring

def refPart (u v : J) (x y : V) : F :=
  if x v = 0 ∧ y v = 0 ∧ ¬(x u = 0 ↔ y u = 0) then 1 else 0
def refE : Edge := fun x y =>
  refPart 0 1 x y + refPart 2 3 x y + refPart 4 5 x y

lemma tr_add (a b : Edge) (x y z : V) :
    tr (a+b) x y z = tr a x y z + tr b x y z := by simp [tr]; ring
lemma tr_ref (x y z : V) :
    tr refE x y z = tr (refPart 0 1) x y z + tr (refPart 2 3) x y z +
      tr (refPart 4 5) x y z := by simp [refE,tr]; ring

variable {n : ℕ}
lemma ref_off (b : Base n) (s : Perm) (u v : J) (i j k : K)
    (h : b u ≠ 0 ∨ b v ≠ 0) :
    tr (refPart u v) (path b s i) (path b s j) (path b s k) = 0 := by
  rcases h with h|h <;> simp [tr,refPart,path,Nat.add_eq_zero_iff,Fin.val_eq_zero_iff,h]
def lit (s : Perm) (i : J) := ∃ u : J, (u = 0 ∨ u = 2 ∨ u = 4) ∧
    s u = i ∧ (s (u+1)).val = i.val+1
instance (s : Perm) (i : J) : Decidable (lit s i) := by unfold lit; infer_instance

lemma lit_pair (s : Perm) (i : J) : lit s i ↔
    (s 0 = i ∧ (s 1).val = i.val+1) ∨ (s 2 = i ∧ (s 3).val = i.val+1) ∨
      (s 4 = i ∧ (s 5).val = i.val+1) := by
  constructor
  · rintro ⟨u, rfl | rfl | rfl,h,e⟩
    · exact .inl ⟨h,e⟩
    · exact .inr (.inl ⟨h,e⟩)
    · exact .inr (.inr ⟨h,e⟩)
  · rintro (⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨0,.inl rfl,h,e⟩
    · exact ⟨2,.inr (.inl rfl),h,e⟩
    · exact ⟨4,.inr (.inr rfl),h,e⟩

lemma tr_path (b : Base n) (s : Perm) (i j k : K) (a : J)
    (q : i.val = a.val) (r : j.val = a.val+1) (u : k.val = a.val+2) :
    tr refE (path b s i) (path b s j) (path b s k) =
    if ∃ t : J, (t = 0 ∨ t = 2 ∨ t = 4) ∧ s t = a ∧ (s (t+1)).val = a.val+1 ∧
        b t = 0 ∧ b (t+1) = 0 then 1 else 0 := by
  have part (p z : J) : tr (refPart p z) (path b s i) (path b s j) (path b s k) =
      if s p = a ∧ (s z).val = a.val+1 ∧ b p = 0 ∧ b z = 0 then 1 else 0 := by
    by_cases h : b p = 0 ∧ b z = 0
    · simp only [tr,refPart,path,h.1,h.2,Fin.val_zero,zero_add,and_true,q,r,u]
      have d : ((s p).val = a.val ↔ s p = a) := Fin.ext_iff.symm
      have eq (m y : ℕ) : (if m < y then 1 else 0 : ℕ) = 0 ↔ y ≤ m := by split <;> omega
      simp only [eq,← d]
      generalize (s p).val = m
      generalize (s z).val = l
      generalize a.val = w
      split_ifs <;> first | decide | omega
    · rw [ref_off b s p z i j k (not_and_or.mp h)]
      simp [h]
  rw [tr_ref, part, part, part]
  have splitE (f : J → Prop) : (∃ t, (t = 0 ∨ t = 2 ∨ t = 4) ∧ f t) ↔ f 0 ∨ f 2 ∨ f 4 := by
    simp [or_and_right,exists_or]
  simp only [splitE]
  have h₁ := s.injective.ne (by decide : (0:J) ≠ 2)
  have h₂ := s.injective.ne (by decide : (0:J) ≠ 4)
  have h₃ := s.injective.ne (by decide : (2:J) ≠ 4)
  rw [show (0:J)+1=1 by decide,show (2:J)+1=3 by decide,show (4:J)+1=5 by decide]
  split_ifs <;> first | decide | grind


end
end P.W


namespace P.W
noncomputable section
open Classical Finset
set_option maxHeartbeats 900000
def pa : Perm := Equiv.refl _
def pb : Perm := (Equiv.swap 2 4).trans (Equiv.swap 3 5)
def pc : Perm := (Equiv.addRight 2)

def hit (s : Perm) (i : J) : Prop := ∃ t : J, (t = 0 ∨ t = 2 ∨ t = 4) ∧ s t = i ∧ (s (t+1)).val = i.val+1
def full (s : Perm) := hit s 0 ∧ hit s 2 ∧ hit s 4
lemma full_iff (s : Perm) (g : good s) : full s ↔ s = pa ∨ s = pb ∨ s = pc := by
  constructor
  · rintro ⟨a,b,c⟩
    have w (i : J) (h : hit s i) := (lit_pair s i).mp h
    have e0 : s 0 = 0 ∧ s 1 = 1 ∨ s 2 = 0 ∧ s 3 = 1 ∨ s 4 = 0 ∧ s 5 = 1 := by
      simp only [Fin.ext_iff]; have tmp := w _ a; simp only [Fin.ext_iff] at tmp; exact tmp
    have e2 : s 0 = 2 ∧ s 1 = 3 ∨ s 2 = 2 ∧ s 3 = 3 ∨ s 4 = 2 ∧ s 5 = 3 := by
      simp only [Fin.ext_iff]; have tmp := w _ b; simp only [Fin.ext_iff] at tmp; exact tmp
    have e4 : s 0 = 4 ∧ s 1 = 5 ∨ s 2 = 4 ∧ s 3 = 5 ∨ s 4 = 4 ∧ s 5 = 5 := by
      simp only [Fin.ext_iff]; have tmp := w _ c; simp only [Fin.ext_iff] at tmp; exact tmp
    have ea : (s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 3 ∧ s 4 = 4 ∧ s 5 = 5) → s = pa := by
      rintro ⟨h0,h1,h2,h3,h4,h5⟩
      ext1 i; unfold J at i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    have eb : (s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 4 ∧ s 3 = 5 ∧ s 4 = 2 ∧ s 5 = 3) → s = pb := by
      rintro ⟨h0,h1,h2,h3,h4,h5⟩
      ext1 i; unfold J at i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    have ec : (s 0 = 2 ∧ s 1 = 3 ∧ s 2 = 4 ∧ s 3 = 5 ∧ s 4 = 0 ∧ s 5 = 1) → s = pc := by
      rintro ⟨h0,h1,h2,h3,h4,h5⟩
      ext1 i; unfold J at i; fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    unfold good at g
    rcases e0 with a|a|a <;> rcases e2 with b|b|b <;> rcases e4 with c|c|c <;>
      simp_all
  · rintro (rfl|rfl|rfl) <;> unfold full hit <;> decide

def win {n : ℕ} (b : Base n) (s : Perm) (a : J) :=
  ∃ t : J, (t = 0 ∨ t = 2 ∨ t = 4) ∧ s t = a ∧ (s (t+1)).val = a.val+1 ∧
    b t = 0 ∧ b (t+1) = 0
instance {n : ℕ} (b : Base n) (s : Perm) (a : J) : Decidable (win b s a) := by
  unfold win; infer_instance
lemma win_all {n : ℕ} (b : Base n) (s : Perm) :
    win b s 0 ∧ win b s 2 ∧ win b s 4 ↔ b = 0 ∧ full s := by
  constructor
  · rintro ⟨⟨u,hu,a,c,d,e⟩,⟨v,hv,f,g,h,i⟩,⟨w,hw,k,l,m,o⟩⟩
    refine ⟨?_,⟨u,hu,a,c⟩,⟨v,hv,f,g⟩,⟨w,hw,k,l⟩⟩
    have p : u ≠ v := by rintro rfl; rw [a] at f; contradiction
    have q : v ≠ w := by rintro rfl; rw [f] at k; contradiction
    have r : u ≠ w := by rintro rfl; rw [a] at k; contradiction
    have cover : ∀ j : J, j = u ∨ j = u+1 ∨ j = v ∨ j = v+1 ∨ j = w ∨ j = w+1 := by
      rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
        rcases hw with rfl|rfl|rfl <;> first | contradiction | decide
    funext j
    rcases cover j with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · rintro ⟨rfl,x,y,z⟩
    have key (i : J) (t : hit s i) : win (0 : Base n) s i := by
      obtain ⟨a,b,c,d⟩ := t
      exact ⟨a,b,c,d,rfl,rfl⟩
    exact ⟨key _ x,key _ y,key _ z⟩
lemma ref_sum (n : ℕ) : topSum n (cube refE) = 1 := by
  have e (s : Perm) (b : Base n) : cube refE (path b s) =
      if b = 0 ∧ full s then 1 else 0 := by
    unfold cube
    rw [tr_path b s 0 1 2 0 rfl rfl rfl,tr_path b s 2 3 4 2 rfl rfl rfl,
      tr_path b s 4 5 6 4 rfl rfl rfl]
    simp only [← win_all]
    unfold win
    have t (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
        (if A then 1 else 0 : F) * (if B then 1 else 0) * (if C then 1 else 0) =
        if A ∧ B ∧ C then 1 else 0 := by by_cases h : A <;> by_cases g : B <;> by_cases f : C <;> simp [*]
    exact t _ _ _
  have f (s : Perm) (hs : s ∈ reps) : (∑ b : Base n, cube refE (path b s)) =
      if s ∈ ({pa,pb,pc} : Finset Perm) then 1 else 0 := by
    simp_rw [e,full_iff s (mem_reps s |>.mp hs)]
    simp [ite_and]
  unfold topSum
  rw [sum_congr rfl f, ← sum_filter]
  have eq : reps.filter (· ∈ ({pa,pb,pc} : Finset Perm)) = {pa,pb,pc} := by
    ext s; simp only [mem_filter,mem_reps]
    refine and_iff_right_of_imp fun h => ?_
    simp at h
    rcases h with rfl|rfl|rfl <;> decide
  rw [eq,sum_const,card_insert_of_notMem (by simp; exact ⟨by decide, by decide⟩),
    card_insert_of_notMem (by simp; decide), card_singleton]
  decide
end
end P.W


namespace P.W
noncomputable section
open Classical Finset
set_option maxHeartbeats 2000000

abbrev H := Fin 8
abbrev Tagged := V × Bool

lemma eight (f : H → F) : (∑ i, f i) =
    f 0 - f 1 + f 2 - f 3 + f 4 - f 5 + f 6 - f 7 := by
  change (∑ i : Fin 8, f i) = _
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) = _
  simp [sub_eq_add_neg,CharTwo.neg_eq,add_assoc]

lemma cubeClosed (a : Edge) (x : H → V) : (∑ i : H, cube a (x ∘ i.succAbove)) = 0 := by
  rw [eight]
  change cube a ![(x 1),(x 2),(x 3),(x 4),(x 5),(x 6),(x 7)] -
    cube a ![(x 0),(x 2),(x 3),(x 4),(x 5),(x 6),(x 7)] +
    cube a ![(x 0),(x 1),(x 3),(x 4),(x 5),(x 6),(x 7)] -
    cube a ![(x 0),(x 1),(x 2),(x 4),(x 5),(x 6),(x 7)] +
    cube a ![(x 0),(x 1),(x 2),(x 3),(x 5),(x 6),(x 7)] -
    cube a ![(x 0),(x 1),(x 2),(x 3),(x 4),(x 6),(x 7)] +
    cube a ![(x 0),(x 1),(x 2),(x 3),(x 4),(x 5),(x 7)] -
    cube a ![(x 0),(x 1),(x 2),(x 3),(x 4),(x 5),(x 6)] = 0
  simp [cube,tr]
  ring

def tagL (l : V → ℝ) (t : Tagged) : ℝ := if t.2 then l t.1 else 0
def tagged (l : V → ℝ) (a : Edge) (x : K → Tagged) : F :=
  cube a (Prod.fst ∘ sortV (tagL l) x)

lemma tagClosed (l : V → ℝ) (a : Edge) (x : H → Tagged) :
    (∑ i : H, tagged l a (x ∘ i.succAbove)) = 0 := by
  refine Eq.trans ?_ (cubeClosed a (Prod.fst ∘ sortV (tagL l) x))
  symm
  refine Fintype.sum_equiv (Tuple.sort (tagL l ∘ x)) _ _ fun i => ?_
  unfold tagged
  rw [Function.comp_assoc, delsort]

def pr (x : J → V) (i : J) (k : K) : Tagged :=
  if h : k.val ≤ i.val then (x ⟨k.val,lt_of_le_of_lt h i.isLt⟩, false)
  else (x ⟨k.val-1, by have := k.isLt; omega⟩, true)

def prism (q : (K → Tagged) → F) (x : J → V) : F := ∑ i : J, q (pr x i)

lemma eta7 {A : Type} (x : K → A) : x = ![(x 0),(x 1),(x 2),(x 3),(x 4),(x 5),(x 6)] := by
  funext i; unfold K at i; fin_cases i <;> rfl

lemma prism_id (q : (K → Tagged) → F) (c : ∀ x : H → Tagged, (∑ i : H, q (x ∘ i.succAbove)) = 0)
    (x : K → V) : (∑ i : K, prism q (x ∘ i.succAbove)) =
      q (fun i => (x i,true)) - q (fun i => (x i,false)) := by
  let f (y : K → Tagged) := q ![(y 0),(y 1),(y 2),(y 3),(y 4),(y 5),(y 6)]
  have e (y : K → Tagged) : q y = f y := congrArg q (eta7 y)
  have z (y : H → Tagged) := c y
  simp_rw [e] at z
  simp only [eight] at z
  unfold prism
  simp_rw [e]
  rw [seven]
  have six (u : J → F) : (∑ i, u i) = u 0 - u 1 + u 2 - u 3 + u 4 - u 5 := by
    change (∑ i : Fin 6, u i) = _
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change u 0 + (u 1 + (u 2 + (u 3 + (u 4 + u 5)))) = _
    simp [sub_eq_add_neg,CharTwo.neg_eq,add_assoc]
  simp only [six]
  have e0 := z ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)]
  have e1 := z ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)]
  have e2 := z ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)]
  have e3 := z ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)]
  have e4 := z ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)]
  have e5 := z ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)]
  have e6 := z ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)]
  change q ![(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 0,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 0,true),(x 1,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true)] = 0 at e0
  change q ![(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true)] = 0 at e1
  change q ![(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true)] = 0 at e2
  change q ![(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true)] = 0 at e3
  change q ![(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true)] = 0 at e4
  change q ![(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true)] = 0 at e5
  change q ![(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 5,false),(x 6,false),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 6,false),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false)] = 0 at e6
  change (q ![(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)]) -
    (q ![(x 0,false),(x 0,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)]) +
    (q ![(x 0,false),(x 0,true),(x 1,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)]) -
    (q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 4,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 4,false),(x 4,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 4,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 4,false),(x 5,false),(x 6,false),(x 6,true)]) +
    (q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 5,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 5,false),(x 5,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 5,false),(x 6,false),(x 6,true)]) -
    (q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 6,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 6,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 6,false),(x 6,true)]) +
    (q ![(x 0,false),(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true)] -
    q ![(x 0,false),(x 1,false),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 2,true),(x 3,true),(x 4,true),(x 5,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 3,true),(x 4,true),(x 5,true)] +
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 4,true),(x 5,true)] -
    q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 5,true)]) = q ![(x 0,true),(x 1,true),(x 2,true),(x 3,true),(x 4,true),(x 5,true),(x 6,true)] - q ![(x 0,false),(x 1,false),(x 2,false),(x 3,false),(x 4,false),(x 5,false),(x 6,false)]
  linear_combination - e0 + e1 - e2 + e3 - e4 + e5 - e6

end
end P.W


namespace P.W
noncomputable section
open Classical Finset
set_option maxHeartbeats 900000

abbrev Mat (m : ℕ) := Fin m → Fin m → F
def mat {m : ℕ} (a : Edge) (x : Fin m → V) : Mat m := fun i j => a (x i) (x j)
def delta {m : ℕ} (a : Mat m) (i j k : Fin m) := a j k - a i k + a i j
abbrev Tri (m : ℕ) := Fin m → Fin m → Fin m → F
def restr {m : ℕ} (t : Tri (m+1)) (i : Fin (m+1)) : Tri m :=
  fun a b c => t (i.succAbove a) (i.succAbove b) (i.succAbove c)
def support (g : (J → ℝ) → Tri 6 → F) (z : K → ℝ) (t : Tri 7) :=
  t 0 1 2 * t 2 3 4 * t 4 5 6 + ∑ i : K, g (z ∘ i.succAbove) (restr t i)
def Compatible (a : Edge) (l : V → ℝ) {m : ℕ} (x y : Fin m → V) : Prop :=
  (∀ i, l (x i) = l (y i)) ∧
  (∀ i j, a (x i) (x j) - refE (x i) (x j) = a (y i) (y j) - refE (y i) (y j)) ∧
  ∀ i j k, tr refE (x i) (x j) (x k) = tr refE (y i) (y j) (y k)
variable {n m : ℕ} {a : Edge} {l : V → ℝ} {x y : Fin m → V}
lemma Compatible.tri (h : Compatible a l x y) (i j k : Fin m) :
    tr a (x i) (x j) (x k) = tr a (y i) (y j) (y k) := by
  unfold tr
  have u := h.2.2 i j k
  unfold tr at u
  linear_combination h.2.1 j k - h.2.1 i k + h.2.1 i j + u
lemma Compatible.nat (h : Compatible a l x y) {r : ℕ} (p : Fin r → Fin m) :
    Compatible a l (x ∘ p) (y ∘ p) :=
  ⟨fun _ => h.1 _,fun _ _ => h.2.1 _ _,fun _ _ _ => h.2.2 _ _ _⟩
lemma Compatible.sorted (h : Compatible a l x y) :
    Compatible a l (sortV l x) (sortV l y) := by
  have e : l ∘ x = l ∘ y := funext h.1
  unfold sortV; rw [e]; exact h.nat _
lemma Compatible.hom {x y : J → V} (h : Compatible a l x y) :
    W.hom a refE x = W.hom a refE y := by
  unfold W.hom
  simp only [h.tri,h.2.1,h.2.2]

def visit (g : (J → ℝ) → Tri 6 → F) (a : Edge) (l : V → ℝ) (x : J → V) : F :=
  g (l ∘ x) (delta (mat a x))
lemma Compatible.visit {x y : J → V} (h : Compatible a l x y) (g : (J → ℝ) → Tri 6 → F) :
    W.visit g a l x = W.visit g a l y := by
  exact congrArg₂ g (funext h.1) (funext fun i => funext fun j => funext fun k => h.tri i j k)

def prIdx (i : J) (k : K) : J :=
  if h : k.val ≤ i.val then ⟨k.val,lt_of_le_of_lt h i.isLt⟩
  else ⟨k.val-1,by have := k.isLt; omega⟩
lemma prFst (x : J → V) (i : J) : Prod.fst ∘ pr x i = x ∘ prIdx i := by
  funext k
  simp only [Function.comp_apply,pr,prIdx]
  split <;> rfl
lemma Compatible.prism {x y : J → V} (h : Compatible a l x y) :
    W.prism (tagged l refE) x = W.prism (tagged l refE) y := by
  refine sum_congr rfl fun i _ => ?_
  have hl : tagL l ∘ pr x i = tagL l ∘ pr y i := by
    funext k; simp only [Function.comp_apply,pr,tagL]; split <;> simp [h.1]
  unfold tagged sortV
  rw [hl,← Function.comp_assoc, ← Function.comp_assoc (f:=Prod.fst) (g:=pr y i), prFst,prFst]
  let p := Tuple.sort (tagL l ∘ pr y i)
  have H := ((h.nat (prIdx i)).nat p).2.2
  unfold cube
  rw [H,H,H]

lemma prism_eq (l : V → ℝ) (x : K → V) :
    (∑ i : K, prism (tagged l refE) (x ∘ i.succAbove)) =
      cube refE (sortV l x) - cube refE x := by
  rw [prism_id _ (tagClosed l refE)]
  have hb : Tuple.sort (tagL l ∘ (fun i => (x i,false))) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.mpr fun _ _ _ => le_rfl
  unfold tagged sortV
  rw [hb]
  rfl

lemma order_eq (l : V → ℝ) (hv : Inv (n+1) (prism (tagged l refE))) :
    topSum n (fun x => cube refE (sortV l x)) = 1 := by
  have e := cancel _ hv
  simp_rw [prism_eq] at e
  have e' : topSum n (fun x => cube refE (sortV l x)) - topSum n (cube refE) = 0 := by
    simpa only [topSum,sum_sub_distrib] using e
  exact (sub_eq_zero.mp e').trans (ref_sum n)

lemma winding (g : (J → ℝ) → Tri 6 → F) (n : ℕ) (l : V → ℝ) (a : Edge)
    (hm : ∀ x, Compatible a l (mirror ∘ x) (x : J → V))
    (hb : ∀ x y : J → V, wrap (n+1) x y → Compatible a l x y) :
    ∃ b : Base n, ∃ s : Perm, let x := sortV l (path b s)
      support g (l ∘ x) (delta (mat a x)) ≠ 0 := by
  have p : Inv (n+1) (prism (tagged l refE)) :=
    ⟨fun x => (hm x).prism,fun x y h => (hb _ _ h).prism⟩
  have v : Inv (n+1) (visit g a l) :=
    ⟨fun x => (hm x).visit g, fun x y h => (hb _ _ h).visit g⟩
  have t : Inv (n+1) (hom a refE) :=
    ⟨fun x => (hm x).hom, fun x y h => (hb _ _ h).hom⟩
  have ml (x : V) : l (mirror x) = l x := (hm (fun _ => x)).1 0
  have bl (x y : V) (h : bord (n+1) x y) : l x = l y := by
    refine (hb (fun _ => x) (fun _ => y) ?_).1 0
    intro j; exact (h j).imp (fun e _ => e) (fun e _ => e)
  have H := cancel_sort _ l t ml bl
  have G := cancel_sort _ l v ml bl
  have Q := order_eq _ p
  simp_rw [hom_eq] at H
  have H' : topSum n (fun x => cube a (sortV l x)) = 1 := by
    rw [← Q, ← sub_eq_zero]
    simpa only [topSum,sum_sub_distrib] using H
  by_contra! he
  have he' : topSum n (fun x => cube a (sortV l x)) +
      topSum n (fun x => ∑ i : K, visit g a l (sortV l x ∘ i.succAbove)) = 0 := by
    unfold topSum
    rw [← sum_add_distrib]
    refine sum_eq_zero fun s _ => ?_
    rw [← sum_add_distrib]
    exact sum_eq_zero fun b _ => not_ne_iff.mp (he b s)
  rw [G,H',add_zero] at he'
  exact one_ne_zero he'
end
end P.W


namespace P
namespace Side
noncomputable section
open Classical Set Filter Topology
abbrev D := Bool × ℝ
def val (d : D) (p : Plane) := p 0 + d.2 * p 1
def sees (d : D) (p x : Plane) : Prop := if d.1 then val d p < val d x else val d x < val d p
lemma sees_open (d : D) (x : Plane) : IsOpen {p | sees d p x} := by
  have h : Continuous (val d) := by unfold val; fun_prop
  by_cases e : d.1 = true <;> simp only [sees, e, ite_true] <;> exact isOpen_lt (by first | exact h | exact continuous_const)
    (by first | exact h | exact continuous_const)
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

lemma sep (p : Plane) (S : Finset Plane) (hp : p ∉ convexHull ℝ (S : Set Plane)) :
    ∃ d : D, ∀ x ∈ S, sees d p x := by
  obtain ⟨f,u,hq,hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (S : Set Plane)) (S.finite_toSet.isCompact_convexHull ℝ).isClosed hp
  let a := f !₂[1,0]
  let b := f !₂[0,1]
  let g := fun (x : Plane) (t : ℝ) => t*x 0 + b*x 1
  have hg : ∀ x, Continuous (g x) := by intro x; unfold g; fun_prop
  have hs : ∀ᶠ t in 𝓝 a, ∀ x ∈ S, g p t < g x t := by
    apply S.eventually_all.mpr
    intro x hx
    have h := hq.trans (hf x (subset_convexHull ℝ (S : Set Plane) hx))
    rw [linear_coords,linear_coords f x] at h
    exact (hg p).continuousAt.eventually_lt (hg x).continuousAt h
  obtain ⟨k,hk,h⟩ := perturb hs
  let v := fun (x : Plane) (r : ℝ) => k * (x 0 + r*x 1)
  have he (x : Plane) : v x (b/k) = g x k := by unfold v g; field_simp
  rcases hk.lt_or_gt with h0|h0
  · refine ⟨(false,b/k), fun x hx => ?_⟩
    change x 0 + b/k*x 1 < p 0 + b/k*p 1
    have e := h x hx
    rw [← he,← he] at e
    by_contra! w; exact e.not_ge (mul_le_mul_of_nonpos_left w h0.le)
  · refine ⟨(true,b/k), fun x hx => ?_⟩
    change p 0 + b/k*p 1 < x 0 + b/k*x 1
    have e := h x hx
    rw [← he,← he] at e
    exact (mul_lt_mul_iff_right₀ h0).mp e

def ch (a b : D) : ZMod 2 :=
  if (a.1 = true ∧ b.1 = false ∧ b.2 < a.2) ∨ (b.1 = true ∧ a.1 = false ∧ a.2 < b.2)
  then 1 else 0

lemma ch_symm (a b : D) : ch a b = ch b a := by simp only [ch, or_comm]
lemma ch_rfl (a : D) : ch a a = 0 := by simp [ch]
def phase (d : D) (p x : Plane) : ZMod 2 := if d.1 = true ∧ p 1 < x 1 then 1 else 0
lemma slope {s t : ℝ} {p x : Plane}
    (u : sees (true,s) p x) (v : sees (false,t) p x) : t < s ↔ p 1 < x 1 := by
  change p 0 + s*p 1 < x 0 + s*x 1 at u
  change x 0 + t*x 1 < p 0 + t*p 1 at v
  have e : 0 < (s-t)*(x 1-p 1) := by nlinarith
  rcases mul_pos_iff.mp e with h|h
  · exact iff_of_true (sub_pos.mp h.1) (sub_pos.mp h.2)
  · exact iff_of_false (not_lt.mpr (sub_neg.mp h.1).le) (not_lt.mpr (sub_neg.mp h.2).le)

lemma ch_eq {a b : D} {p x : Plane} (u : sees a p x) (v : sees b p x) :
    ch a b = phase a p x - phase b p x := by
  rcases a with ⟨_|_,s⟩ <;> rcases b with ⟨_|_,t⟩
  · simp [ch,phase]
  · simp [ch,phase,slope v u,CharTwo.neg_eq]
  · simp [ch,phase,slope u v]
  · simp [ch,phase]

end
end Side
end P


namespace P.W
noncomputable section
open Classical Finset Side
set_option maxHeartbeats 1100000
abbrev Pt := ℕ × ℕ
def outside (n : ℕ) (p : Pt) := p.1 = 0 ∨ p.2 = 0 ∨ p.1 = n ∨ p.2 = n
def cl (n : ℕ) (p : Pt) : Pt := if outside n p then (0,0) else p
def wall (n : ℕ) (p : Pt) : D :=
  if p.1 = 0 then (true,0) else if p.2 = 0 then (false,-6)
  else if p.1 = n then (false,0) else (true,-6)
def field {ι : Type} (n : ℕ) (d : ι → Pt → D) (i : ι) (p : Pt) :=
  if outside n p then wall n p else d i p
def rc (p q : Pt) : F :=
  if p.2 = 0 ∧ q.2 = 0 ∧ ¬(p.1 = 0 ↔ q.1 = 0) then 1 else 0

variable {ι : Type} {n : ℕ}
def prj (u v : J) (x : V) : Pt := (x u,x v)
def es (n : ℕ) (d : ι → Pt → D) (l : V → ι) (u v : J) : Edge :=
  fun x y => ch (field n d (l x) (prj u v x)) (field n d (l y) (prj u v y))
def total (n : ℕ) (d : ι → Pt → D) (l : V → ι) : Edge :=
  es n d l 0 1 + es n d l 2 3 + es n d l 4 5

lemma sameX {d : ι → Pt → D} {p q : Pt} {i j : ι} (h : p.1 = q.1)
    (u : p.1 = 0 ∨ p.1 = n) :
    ch (field n d i p) (field n d j q) = rc p q := by
  have ho : outside n p := by unfold outside; tauto
  have ho' : outside n q := by unfold outside; rw [← h]; tauto
  simp only [field,ho,ho',ite_true,wall,← h,rc]
  rcases u with e|e <;> by_cases a : p.2 = 0 <;> by_cases b : q.2 = 0 <;>
    by_cases k : p.1 = 0 <;> simp [e,a,b,k,ch] <;> split_ifs <;> norm_num [ch]

lemma sameY {d : ι → Pt → D} {p q : Pt} {i j : ι} (h : p.2 = q.2)
    (u : p.2 = 0 ∨ p.2 = n) :
    ch (field n d i p) (field n d j q) = rc p q := by
  have ho : outside n p := by unfold outside; tauto
  have ho' : outside n q := by unfold outside; rw [← h]; tauto
  simp only [field,ho,ho',ite_true,wall,← h,rc]
  split_ifs <;> norm_num [ch] <;> tauto

lemma refConstant {x : J → V} (u v : J)
    (h : (∀ i, x i u = x 0 u) ∨ (∀ i, x i v = x 0 v)) (i j k : J) :
    tr (refPart u v) (x i) (x j) (x k) = 0 := by
  rcases h with h|h
  · simp [tr,refPart,h i,h j,h k]
  · simp only [tr,refPart,h i,h j,h k]
    by_cases d : x 0 v = 0 <;> by_cases a : x i u = 0 <;> by_cases b : x j u = 0 <;>
      by_cases c : x k u = 0 <;> simp [d,a,b,c] <;> decide

lemma esWrap (d : ι → Pt → D) (l : V → ι) {x y : J → V} (h : wrap n x y)
    (hl : ∀ i, l (x i) = l (y i)) (u v i j k : J) :
    es n d l u v (x i) (x j) - refPart u v (x i) (x j) =
      es n d l u v (y i) (y j) - refPart u v (y i) (y j) ∧
    tr (refPart u v) (x i) (x j) (x k) = tr (refPart u v) (y i) (y j) (y k) := by
  rcases h u with a|a
  · rcases h v with b|b
    · simp [tr,refPart,es,prj,a,b,hl]
    · have z := sameY (d:=d) (n:=n) (p:=prj u v (x i)) (q:=prj u v (x j))
        (i:=l (x i)) (j:=l (x j)) ((b i).1.trans (b j).1.symm) (.inr (b i).1)
      have z' := sameY (d:=d) (n:=n) (p:=prj u v (y i)) (q:=prj u v (y j))
        (i:=l (y i)) (j:=l (y j)) ((b i).2.trans (b j).2.symm) (.inl (b i).2)
      refine ⟨by unfold es; rw [z,z']; simp [rc,refPart,prj]; exact (sub_self _).trans (sub_self _).symm, ?_⟩
      rw [refConstant u v (.inr (fun t => (b t).1.trans (b 0).1.symm)),
          refConstant u v (.inr (fun t => (b t).2.trans (b 0).2.symm))]
  · have z := sameX (d:=d) (n:=n) (p:=prj u v (x i)) (q:=prj u v (x j))
        (i:=l (x i)) (j:=l (x j)) ((a i).1.trans (a j).1.symm) (.inr (a i).1)
    have z' := sameX (d:=d) (n:=n) (p:=prj u v (y i)) (q:=prj u v (y j))
        (i:=l (y i)) (j:=l (y j)) ((a i).2.trans (a j).2.symm) (.inl (a i).2)
    refine ⟨by unfold es; rw [z,z']; simp [rc,refPart,prj]; exact (sub_self _).trans (sub_self _).symm, ?_⟩
    rw [refConstant u v (.inl (fun t => (a t).1.trans (a 0).1.symm)),
        refConstant u v (.inl (fun t => (a t).2.trans (a 0).2.symm))]

lemma totalWrap (d : ι → Pt → D) (l : V → ι) (z : ι → ℝ) {x y : J → V} (h : wrap n x y)
    (hl : ∀ i, l (x i) = l (y i)) :
    Compatible (total n d l) (z ∘ l) x y := by
  refine ⟨fun i => congrArg z (hl i),?_,?_⟩
  · intro i j
    simp only [total, Pi.add_apply, refE]
    linear_combination (esWrap d l h hl 0 1 i j 0).1 + (esWrap d l h hl 2 3 i j 0).1 +
      (esWrap d l h hl 4 5 i j 0).1
  · intro i j k
    rw [tr_ref,tr_ref,(esWrap d l h hl 0 1 i j k).2,(esWrap d l h hl 2 3 i j k).2,
      (esWrap d l h hl 4 5 i j k).2]

lemma totalMir (n : ℕ) (d : ι → Pt → D) (l : V → ι) (z : ι → ℝ) (x : J → V)
    (hl : ∀ x, l (mirror x) = l x) : Compatible (total n d l) (z ∘ l) (mirror ∘ x) x := by
  have ea (x y : V) : total n d l (mirror x) (mirror y) = total n d l x y := by
    simp only [total,Pi.add_apply,es,hl]
    have a (x : V) : prj 0 1 (mirror x) = prj 2 3 x := rfl
    have b (x : V) : prj 2 3 (mirror x) = prj 0 1 x := rfl
    have c (x : V) : prj 4 5 (mirror x) = prj 4 5 x := rfl
    rw [a,a,b,b,c,c,add_comm (ch _ _)]
  have er (x y : V) : refE (mirror x) (mirror y) = refE x y := by
    change refPart 2 3 x y + refPart 0 1 x y + refPart 4 5 x y = _
    rw [add_comm (refPart 2 3 _ _)]; rfl
  exact ⟨fun i => congrArg z (hl _),fun i j => by simp only [Function.comp_apply,ea,er],
    fun i j k => by simp only [Function.comp_apply,tr,er]⟩

def near (p q : Pt) :=
  (p.1 = q.1 ∨ p.1+1 = q.1) ∧ (p.2 = q.2 ∨ p.2+1 = q.2)
def point (M h : ℝ) (p : Pt) : Plane := !₂[h * p.1 - M, h * p.2 - M]
lemma nearPath {b : Base n} {s : Perm} (u v : J) (i : K) :
    near ((b u).val,(b v).val) (prj u v (path b s i)) := by
  simp only [near,prj,path]
  split_ifs <;> simp
lemma prjBound {b : Base n} {s : Perm} (u v : J) (i : K) :
    (prj u v (path b s i)).1 ≤ n+1 ∧ (prj u v (path b s i)).2 ≤ n+1 := by
  have k := (b u).isLt
  have m := (b v).isLt
  simp only [prj,path]
  split_ifs <;> omega

def WorksAt (A : ι → Finset Plane) (M h : ℝ) (n : ℕ) (d : ι → Pt → D) (l : V → ι) :=
  ∀ (b : Base n) (s : Perm) (i : K) (u v : J), (u=0 ∧ v=1 ∨ u=2 ∧ v=3 ∨ u=4 ∧ v=5) →
    let y := path b s i
    ∀ x ∈ A (l y), sees (field (n+1) d (l y) (prj u v y)) (point M h ((b u).val,(b v).val)) x


lemma sees_hull {S : Finset Plane} {p : Plane} {d : D} {x : Plane}
    (h : ∀ z ∈ S, sees d p z) (hx : x ∈ convexHull ℝ (S : Set Plane)) : sees d p x := by
  refine convexHull_min (s := (S : Set Plane)) (t := {x | sees d p x}) h ?_ hx
  intro y hy z hz a b ha hb hab
  have eq : Side.val d (a • y + b • z) = a * Side.val d y + b * Side.val d z := by
    simp [Side.val]; ring
  change sees d p y at hy
  change sees d p z at hz
  change sees d p _
  unfold sees at *
  rw [eq]
  split_ifs at * with e
  · rcases ha.eq_or_lt with rfl|a0
    · have := show b = 1 by linarith
      simpa [this] using hz
    · nlinarith [mul_lt_mul_of_pos_left hy a0,mul_le_mul_of_nonneg_left hz.le hb,
        congrArg (fun u => u * Side.val d p) hab]
  · rcases ha.eq_or_lt with rfl|a0
    · have := show b = 1 by linarith
      simpa [this] using hz
    · nlinarith [mul_lt_mul_of_pos_left hy a0,mul_le_mul_of_nonneg_left hz.le hb,
        congrArg (fun u => u * Side.val d p) hab]

lemma common {A : ι → Finset Plane} {M h : ℝ} {d : ι → Pt → D} {l : V → ι}
    (H : WorksAt A M h n d l) (b : Base n) (s : Perm) (i j k : K)
    (x : Plane) (xi : x ∈ convexHull ℝ (A (l (path b s i)) : Set Plane)) (xj : x ∈ convexHull ℝ (A (l (path b s j)) : Set Plane))
    (xk : x ∈ convexHull ℝ (A (l (path b s k)) : Set Plane)) :
    tr (total (n+1) d l) (path b s i) (path b s j) (path b s k) = 0 := by
  have e (u v : J) (huv : u=0 ∧ v=1 ∨ u=2 ∧ v=3 ∨ u=4 ∧ v=5) :
      tr (es (n+1) d l u v) (path b s i) (path b s j) (path b s k) = 0 := by
    have a := sees_hull (H b s i u v huv) xi
    have b' := sees_hull (H b s j u v huv) xj
    have c := sees_hull (H b s k u v huv) xk
    unfold tr es
    rw [ch_eq b' c,ch_eq a c,ch_eq a b']
    ring
  unfold total
  rw [tr_add,tr_add,e 0 1 (by decide),e 2 3 (by decide),e 4 5 (by decide)]
  simp

lemma marked {A : ι → Finset Plane} {M h : ℝ} {d : ι → Pt → D} {l : V → ι}
    (H : WorksAt A M h n d l) (lm : ∀ x, l (mirror x) = l x)
    (lb : ∀ x y, bord (n+1) x y → l x = l y)
    (z : ι → ℝ) (g : (J → ℝ) → Tri 6 → F) :
    ∃ w : K → ι, Monotone (z ∘ w) ∧ ∃ m : Mat 7, (∀ i, m i i = 0) ∧ (∀ i j, m i j = m j i) ∧
      (∀ i j k, ∀ x ∈ convexHull ℝ (A (w i) : Set Plane), x ∈ convexHull ℝ (A (w j) : Set Plane) → x ∈ convexHull ℝ (A (w k) : Set Plane) → delta m i j k = 0) ∧
      support g (z ∘ w) (delta m) ≠ 0 := by
  obtain ⟨b,s,e⟩ := winding g n (z ∘ l) (total (n+1) d l)
    (fun x => totalMir _ _ _ _ x lm)
    (fun x y hw => totalWrap _ _ _ hw (fun i => lb _ _ (hw.bord' i)))
  let v := sortV (z ∘ l) (path b s)
  refine ⟨l ∘ v,Tuple.monotone_sort ((z ∘ l) ∘ path b s), mat (total (n+1) d l) v,?_,?_,?_,e⟩
  · intro i; simp [mat,total,es,ch_rfl]
  · intro i j; simp only [mat,total,Pi.add_apply,es,ch_symm]
  · intro i j k x a b' c
    let p := Tuple.sort ((z ∘ l) ∘ path b s)
    exact common H b s (p i) (p j) (p k) x a b' c

end
end P.W


namespace P.W
noncomputable section
open Classical Finset Side Metric
set_option maxHeartbeats 900000
variable {ι : Type} {n : ℕ} {M h δ : ℝ}
theorem pt_dist {p q : Plane} {h δ : ℝ} (h0 : 0 < h) (hd : 2 * h < δ)
    (a : |p 0 - q 0| ≤ h) (b : |p 1 - q 1| ≤ h) : dist p q < δ := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' (by linarith), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  nlinarith [sq_nonneg h]

theorem pt_norm {p : Plane} {M : ℝ} (hM : 0 < M) (a : |p 0| ≤ M) (b : |p 1| ≤ M) : ‖p‖ ≤ 2 * M := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  nlinarith [sq_nonneg M]


def allSee (S : Finset Plane) (d : D) := {p | ∀ x ∈ S, sees d p x}
lemma allOpen (S : Finset Plane) (d : D) : IsOpen (allSee S d) := by
  have e : allSee S d = ⋂ x ∈ S, {p | sees d p x} := by ext; simp [allSee]
  rw [e]; exact isOpen_biInter_finset fun a _ => sees_open _ _

lemma cover (A : ι → Finset Plane) (m : 0 < M)
    (no : ∀ p q r : Plane, ∃ i, p ∉ convexHull ℝ (A i : Set Plane) ∧
      q ∉ convexHull ℝ (A i : Set Plane) ∧ r ∉ convexHull ℝ (A i : Set Plane)) :
    ∃ δ > 0, ∀ p q r : Plane, ‖p‖ ≤ 2*M → ‖q‖ ≤ 2*M → ‖r‖ ≤ 2*M → ∃ i,
      (∃ d, ball p δ ⊆ allSee (A i) d) ∧ (∃ d, ball q δ ⊆ allSee (A i) d) ∧
      ∃ d, ball r δ ⊆ allSee (A i) d := by
  let C (j : ι × D × D × D) :=
    (allSee (A j.1) j.2.1) ×ˢ (allSee (A j.1) j.2.2.1) ×ˢ (allSee (A j.1) j.2.2.2)
  have op (j) : IsOpen (C j) := (allOpen _ _).prod ((allOpen _ _).prod (allOpen _ _))
  obtain ⟨δ,hδ,t⟩ := lebesgue_number_lemma_of_metric
    (isCompact_closedBall (0 : Plane × Plane × Plane) (2*M)) op (by
      rintro ⟨p,q,r⟩ _
      obtain ⟨i,a,b,c⟩ := no p q r
      obtain ⟨d,u⟩ := sep _ _ a
      obtain ⟨e,v⟩ := sep _ _ b
      obtain ⟨f,w⟩ := sep _ _ c
      exact Set.mem_iUnion.mpr ⟨(i,d,e,f),u,v,w⟩)
  refine ⟨δ,hδ,?_⟩
  intro p q r a b c
  obtain ⟨⟨i,d,e,f⟩,sub⟩ := t (p,q,r) (by
    simpa [mem_closedBall,Prod.dist_eq,max_le_iff] using And.intro a (And.intro b c))
  refine ⟨i,⟨d,?_⟩,⟨e,?_⟩,⟨f,?_⟩⟩
  · intro u hu
    exact (sub (show (u,q,r) ∈ ball (p,q,r) δ by
      simp [mem_ball,Prod.dist_eq,max_lt_iff,hδ,mem_ball.mp hu])).1
  · intro u hu
    exact (sub (show (p,u,r) ∈ ball (p,q,r) δ by
      simp [mem_ball,Prod.dist_eq,max_lt_iff,hδ,mem_ball.mp hu])).2.1
  · intro u hu
    exact (sub (show (p,q,u) ∈ ball (p,q,r) δ by
      simp [mem_ball,Prod.dist_eq,max_lt_iff,hδ,mem_ball.mp hu])).2.2

lemma near_d {p q : Pt} (a : near p q) (h0 : 0 < h) (hd : 2*h < δ) :
    point M h p ∈ ball (point M h q) δ := by
  apply mem_ball.mpr
  apply pt_dist h0 hd
  · simp [point,abs_le]
    rcases a.1 with t|t <;> rw [← t] <;> push_cast <;> constructor <;> linarith
  · simp [point,abs_le]
    rcases a.2 with t|t <;> rw [← t] <;> push_cast <;> constructor <;> linarith

lemma norm_pt {p : Pt} (m : 0 < M) (h0 : 0 < h) (hN : h * ↑(n+1 : ℕ) = 2*M)
    (a : p.1 ≤ n+1 ∧ p.2 ≤ n+1) : ‖point M h p‖ ≤ 2*M := by
  apply pt_norm m <;> simp [point,abs_le]
  · have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr a.1) h0.le
    have : 0 ≤ h * (p.1 : ℝ) := by positivity
    constructor <;> linarith
  · have e := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr a.2) h0.le
    have : 0 ≤ h * (p.2 : ℝ) := by positivity
    constructor <;> linarith

lemma wallSee {x : Plane} {p q : Pt}
    (m : 0 < M) (hx : ∀ i, |x i| ≤ M/4) (h0 : 0 < h) (hm : 4*h < M)
    (hN : h * ↑(n+1 : ℕ) = 2*M) (a : near p q) (b : p.1 ≤ n ∧ p.2 ≤ n)
    (e : outside (n+1) q) : sees (wall (n+1) q) (point M h p) x := by
  have r (i : ℕ) (l : i ≤ n) : 0 ≤ h * i ∧ h*i ≤ 2*M :=
    ⟨by positivity,(mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ_of_le l) h0.le).trans hN.le⟩
  have el (i : ℕ) (l : i ≤ n) (f : i = n+1 ∨ i+1 = n+1) : h * i = 2*M-h := by
    have : i = n := by omega
    rw [this]; push_cast at hN; linarith
  have hp := r _ b.1
  have hq := r _ b.2
  have hx0 := abs_le.mp (hx 0)
  have hx1 := abs_le.mp (hx 1)
  unfold wall
  split
  · next t =>
    have t' : p.1 = 0 := by have := a.1; omega
    simp [sees,Side.val,point,t']; linarith
  · split
    · next t =>
      have t' : p.2 = 0 := by have := a.2; omega
      simp [sees,Side.val,point,t']; linarith
    · split
      · next t =>
        have t' := el _ b.1 (t ▸ a.1)
        simp [sees,Side.val,point]; linarith
      · have t : q.2 = n+1 := by unfold outside at e; tauto
        have t' := el _ b.2 (t ▸ a.2)
        simp [sees,Side.val,point]; linarith

def eligible (A : ι → Finset Plane) (M h δ : ℝ) (n : ℕ) (i : ι) (q : Pt) :=
  ∃ d : D, ball (point M h (cl n q)) δ ⊆ allSee (A i) d

def asks (A : ι → Finset Plane) (M h δ : ℝ) (n : ℕ) (x : V) (i : ι) :=
  eligible A M h δ n i (prj 0 1 x) ∧ eligible A M h δ n i (prj 2 3 x) ∧
    eligible A M h δ n i (prj 4 5 x)

lemma clBord {x y : V} (e : bord n x y) (u v : J) :
    cl n (prj u v x) = cl n (prj u v y) := by
  unfold cl outside prj
  rcases e u with a|⟨a,b⟩ <;> rcases e v with c|⟨c,d⟩ <;> simp_all

lemma grid (A : ι → Finset Plane)
    (no : ∀ p q r : Plane, ∃ i, p ∉ convexHull ℝ (A i : Set Plane) ∧
      q ∉ convexHull ℝ (A i : Set Plane) ∧ r ∉ convexHull ℝ (A i : Set Plane))
    (m : 0 < M) (bd : ∀ i, ∀ x ∈ A i, ∀ j, |x j| ≤ M/4) :
    ∃ (n : ℕ) (h : ℝ) (d : ι → Pt → D) (l : V → ι), WorksAt A M h n d l ∧
      (∀ x, l (mirror x) = l x) ∧ ∀ x y, bord (n+1) x y → l x = l y := by
  have : Nonempty ι := ⟨(no 0 0 0).choose⟩
  obtain ⟨δ,hδ,U⟩ := cover A m no
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M / min (M/4) (δ/2))
  let h := 2*M / ↑(n+1 : ℕ)
  have h0 : 0 < h := by unfold h; positivity
  have he : h*↑(n+1 : ℕ) = 2*M := div_mul_cancel₀ _ (by positivity)
  have t : h < min (M/4) (δ/2) :=
    (div_lt_iff₀ (by positivity : (0:ℝ) < ↑(n+1 : ℕ))).mpr (by
      have := (div_lt_iff₀ (by positivity : (0:ℝ) < min (M/4) (δ/2))).mp hn
      push_cast; nlinarith [show (0:ℝ) < min (M/4) (δ/2) by positivity])
  obtain ⟨t1,t2⟩ := lt_min_iff.mp t
  let l (x : V) := Classical.epsilon (asks A M h δ (n+1) x)
  let d (i : ι) (p : Pt) := Classical.epsilon (fun r => ball (point M h p) δ ⊆ allSee (A i) r)
  refine ⟨n,h,d,l,?_,?_,?_⟩
  · intro b s i u v huv; dsimp only; intro y hy
    let x := path b s i
    have np (p q : J) : ‖point M h (cl (n+1) (prj p q x))‖ ≤ 2*M := by
      apply norm_pt m h0 he
      unfold cl; split
      · simp
      · exact prjBound _ _ _
    have a : asks A M h δ (n+1) x (l x) :=
      Classical.epsilon_spec (U _ _ _ (np 0 1) (np 2 3) (np 4 5))
    have e : eligible A M h δ (n+1) (l x) (prj u v x) := by
      rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a.1
      · exact a.2.1
      · exact a.2.2
    change sees (field (n+1) d (l x) (prj u v x)) (point M h ((b u).val,(b v).val)) y
    have nr : near ((b u).val,(b v).val) (prj u v x) := nearPath u v i
    unfold field
    split
    · next o =>
      exact wallSee m (bd _ _ hy) h0 (by linarith) he nr
        ⟨Nat.le_of_lt_succ (b u).isLt,Nat.le_of_lt_succ (b v).isLt⟩ o
    · next o =>
      unfold eligible at e
      rw [cl,ite_eq_right o] at e
      have hh : ball (point M h (prj u v x)) δ ⊆ allSee (A (l x)) (d (l x) (prj u v x)) :=
        Classical.epsilon_spec e
      exact hh (near_d nr h0 (by linarith)) y hy
  · intro x
    refine congrArg Classical.epsilon (funext fun i => propext ?_)
    change (eligible A M h δ (n+1) i (prj 2 3 x) ∧ eligible A M h δ (n+1) i (prj 0 1 x) ∧
      eligible A M h δ (n+1) i (prj 4 5 x)) ↔ _
    exact and_left_comm
  · intro x y e
    refine congrArg Classical.epsilon (funext fun i => propext ?_)
    simp only [asks,eligible,clBord e]

lemma lemmaW (A : ι → Finset Plane)
    (no : ∀ p q r : Plane, ∃ i, p ∉ convexHull ℝ (A i : Set Plane) ∧
      q ∉ convexHull ℝ (A i : Set Plane) ∧ r ∉ convexHull ℝ (A i : Set Plane))
    (m : 0 < M) (bd : ∀ i, ∀ x ∈ A i, ∀ j, |x j| ≤ M/4)
    (z : ι → ℝ) (g : (J → ℝ) → Tri 6 → F) :
    ∃ w : K → ι, Monotone (z ∘ w) ∧ ∃ m : Mat 7, (∀ i, m i i = 0) ∧ (∀ i j, m i j = m j i) ∧
      (∀ i j k, ∀ x ∈ convexHull ℝ (A (w i) : Set Plane), x ∈ convexHull ℝ (A (w j) : Set Plane) → x ∈ convexHull ℝ (A (w k) : Set Plane) → delta m i j k = 0) ∧
      support g (z ∘ w) (delta m) ≠ 0 := by
  obtain ⟨n,h,d,l,H,lm,lb⟩ := grid A no m bd
  exact marked H lm lb z g
end
end P.W



namespace P.Cert
set_option maxHeartbeats 1000000
open Finset

/- Packed ternary tables. Each of seven positions can be outside, in the cap
only, or in the label. Arithmetic takes place in 12-bit fields. -/

def Lane (k z v : ℕ) : Prop :=
  ∃ l h : ℕ, 4095*l < 4096^k ∧ z = l + 4096^k * (v + 4096*h)

def tile (n a b c : ℕ) : ℕ :=
  a + ((b + (c <<< (12*n))) <<< (12*n))

lemma tile_eq (n a b c : ℕ) : tile n a b c = a + 4096^n * (b + 4096^n * c) := by
  unfold tile
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_mul]
  change a + (b + c * 4096^n) * 4096^n = _
  ring

variable {k n a b c v : ℕ}
lemma tile_bd (ha : 4095*a < 4096^n) (hb : 4095*b < 4096^n) (hc : 4095*c < 4096^n) :
    4095 * tile n a b c < 4096^(n*3) := by
  rw [tile_eq,pow_mul]
  have p : 4095*(b+4096^n*c) < (4096^n)^2 := by
    nlinarith only [hb,Nat.mul_le_mul_left (4096^n) hc]
  nlinarith only [ha,Nat.mul_le_mul_left (4096^n) p]

lemma left_tile (hk : k < n) (ha : Lane k a v) (b c : ℕ) :
    Lane k (tile n a b c) v := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨l,h,e,f⟩ := ha
  exact ⟨l,h+4096^d*(b+4096^n*c),e,by
    rw [tile_eq,f,hd,pow_add,pow_succ]; ring⟩
lemma mid_tile (ha : 4095*a < 4096^n) (hb : Lane k b v) (c : ℕ) (hk : k < n) :
    Lane (n+k) (tile n a b c) v := by
  have e := left_tile hk hb c 0
  rw [tile_eq,mul_zero,add_zero] at e
  obtain ⟨l,h,q,f⟩ := e
  refine ⟨a+4096^n*l,h,?_,?_⟩
  · rw [pow_add]; nlinarith only [ha,Nat.mul_le_mul_left (4096^n) q]
  · rw [tile_eq,f,pow_add]; ring
lemma last_tile (ha : 4095*a < 4096^n) (hb : 4095*b < 4096^n) (hc : Lane k c v) :
    Lane (n+(n+k)) (tile n a b c) v := by
  obtain ⟨l,h,q,f⟩ := hc
  refine ⟨a+4096^n*(b+4096^n*l),h,?_,?_⟩
  · rw [pow_add,pow_add]
    have p : 4095*(b+4096^n*l) < 4096^n*4096^k := by
      nlinarith only [hb,Nat.mul_le_mul_left (4096^n) q]
    nlinarith only [ha,Nat.mul_le_mul_left (4096^n) p]
  · rw [tile_eq,f,pow_add,pow_add]; ring

def plate (i : ℕ) (x y z : Bool) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let t := plate i x y z n
    if n == i then tile (3^n) (if x then t else 0) (if y then t else 0) (if z then t else 0)
    else tile (3^n) t t t
lemma plate_bd (i : ℕ) (x y z : Bool) (n : ℕ) :
    4095 * plate i x y z n < 4096^(3^n) := by
  induction n with
  | zero => norm_num [plate]
  | succ n ih =>
    rw [plate,pow_succ]
    dsimp only
    split
    · apply tile_bd <;> split <;> first | exact ih | simpa using (show 0 < 4096^(3^n) by positivity)
    · exact tile_bd ih ih ih
lemma Lane.zero (k : ℕ) : Lane k 0 0 := ⟨0,0,by simp,by simp⟩

lemma plates (c x : ℕ → Bool) (sub : ∀ j, x j = true → c j = true) (n : ℕ) :
    ∃ k < 3^n, ∀ (i : ℕ) (r s t : Bool),
      Lane k (plate i r s t n)
        (if i < n then (if x i then t else if c i then s else r).toNat else 1) := by
  induction n with
  | zero =>
    refine ⟨0,by decide,fun i r s t => ?_⟩
    simp only [plate,Nat.not_lt_zero,ite_false]
    exact ⟨0,0,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨k,hk,p⟩ := ih
    have bnd (i : ℕ) (r s t y : Bool) :
        4095 * (if y then plate i r s t n else 0) < 4096^(3^n) := by
      split
      · exact plate_bd _ _ _ _ _
      · simp
    have old (i : ℕ) (r s t y : Bool) (e : n = i) :
        Lane k (if y then plate i r s t n else 0) y.toNat := by
      subst i
      cases y
      · exact Lane.zero k
      · simpa using p n r s t
    rw [pow_succ]
    by_cases a : x n = true
    · refine ⟨3^n+(3^n+k),by omega,fun i r s t => ?_⟩
      rw [plate]; dsimp only
      by_cases e : n = i
      · subst i
        simp only [beq_self_eq_true,ite_true,Nat.lt_succ_self,a]
        exact last_tile (bnd _ _ _ _ _) (bnd _ _ _ _ _) (old _ _ _ _ _ rfl)
      · rw [if_neg (by simpa using e)]; simp only [show i < n+1 ↔ i < n by omega]
        exact last_tile (plate_bd _ _ _ _ _) (plate_bd _ _ _ _ _) (p i r s t)
    by_cases b : c n = true
    · refine ⟨3^n+k,by omega,fun i r s t => ?_⟩
      rw [plate]; dsimp only
      by_cases e : n = i
      · subst i
        simp only [beq_self_eq_true,ite_true,Nat.lt_succ_self,a,b,ite_false]
        exact mid_tile (bnd _ _ _ _ _) (old _ _ _ _ _ rfl) _ hk
      · rw [if_neg (by simpa using e)]; simp only [show i < n+1 ↔ i < n by omega]
        exact mid_tile (plate_bd _ _ _ _ _) (p i r s t) _ hk
    refine ⟨k,by omega,fun i r s t => ?_⟩
    rw [plate]; dsimp only
    by_cases e : n = i
    · subst i
      simp only [beq_self_eq_true,ite_true,Nat.lt_succ_self,a,b,ite_false]
      exact left_tile hk (old _ _ _ _ _ rfl) _ _
    · rw [if_neg (by simpa using e)]; simp only [show i < n+1 ↔ i < n by omega]
      exact left_tile hk (p i r s t) _ _
end P.Cert


namespace P.Cert
set_option maxHeartbeats 1500000
open W Finset
abbrev H := Fin 5

lemma lane_low {k z v : ℕ} (h : Lane k z v) (b : v ≤ 1) :
    z.testBit (12*k) = decide (v=1) := by
  obtain ⟨l,u,q,rfl⟩ := h
  have e : l < 4096^k := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq,pow_mul]
  change decide ((l+4096^k*(v+4096*u))/4096^k%2=1) = _
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt e]
  simp only [decide_eq_decide]; omega

def Blend (k x v m : ℕ) : Prop := ∃ l h : ℕ,
  4095*l ≤ (4096^k-1)*m ∧ x = l + 4096^k * (v + 4096*h) ∧ v ≤ m
variable {k x y u v m n : ℕ}
lemma Lane.mul (q : Lane k x v) (b : v ≤ 1) (w : ℕ) : Blend k (w*x) (w*v) w := by
  obtain ⟨l,h,p,rfl⟩ := q
  refine ⟨w*l,w*h,?_,by ring,by simpa using Nat.mul_le_mul_left w b⟩
  rw [mul_left_comm,mul_comm _ w]
  exact Nat.mul_le_mul_left w (by omega)
lemma Blend.add (a : Blend k x u m) (b : Blend k y v n) : Blend k (x+y) (u+v) (m+n) := by
  obtain ⟨l,h,p,rfl,s⟩ := a
  obtain ⟨l',h',p',rfl,s'⟩ := b
  exact ⟨l+l',h+h',by rw [mul_add,mul_add]; exact Nat.add_le_add p p',by ring,by omega⟩
lemma Blend.bit (a : Blend k x u m) (b : m ≤ 4095) :
    (x >>> 11).testBit (12*k) = decide (2048 ≤ u) := by
  obtain ⟨l,h,p,rfl,s⟩ := a
  have e : l < 4096^k := by
    have := p.trans (Nat.mul_le_mul_left (4096^k-1) b)
    have : 0 < (4096:ℕ)^k := by positivity
    omega
  rw [Nat.testBit_shiftRight,Nat.testBit_add,pow_mul]
  change ((l+4096^k*(u+4096*h))/4096^k).testBit 11 = _
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt e,Nat.testBit_eq_decide_div_mod_eq]
  change decide ((0+(u+4096*h))/2048%2=1) = _
  simp only [decide_eq_decide]; omega

def s7 (f : K → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6
def s5 (f : H → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4
lemma s7_eq (f : K → ℕ) : s7 f = ∑ j, f j := by
  simp [s7,Fin.sum_univ_succ,add_assoc,K]
lemma s5_eq (f : H → ℕ) : s5 f = ∑ j, f j := by
  simp [s5,Fin.sum_univ_succ,add_assoc,H]
lemma blend7 (x v m : K → ℕ) (a : ∀ j, Blend k (x j) (v j) (m j)) :
    Blend k (s7 x) (s7 v) (s7 m) :=
  ((((((a 0).add (a 1)).add (a 2)).add (a 3)).add (a 4)).add (a 5)).add (a 6)

def ones := plate 7 true true true 7
def memCol (i : K) := plate i.val false false true 7
def outCol (i : K) := plate i.val true false false 7

structure Site (k : ℕ) (c x : K → Bool) : Prop where
  one : Lane k ones 1
  label : ∀ j, Lane k (memCol j) (x j).toNat
  out : ∀ j, Lane k (outCol j) (!c j).toNat

lemma site_ex (c x : K → Bool) (h : ∀ i, x i = true → c i = true) : ∃ k, Site k c x := by
  let C (j : ℕ) := if e : j < 7 then c ⟨j,e⟩ else false
  let X (j : ℕ) := if e : j < 7 then x ⟨j,e⟩ else false
  obtain ⟨k,_,p⟩ := plates C X (by
    intro j; unfold X C; split
    · exact h _
    · exact id) 7
  refine ⟨k,?_⟩
  · exact ⟨by simpa [ones] using p 7 true true true,by
             intro j; simpa [memCol,X,j.isLt] using p j.val false false true,by
             intro j; have e := p j.val true false false
             simp only [X,C,dif_pos j.isLt,ite_true,j.isLt] at e
             have := h j
             cases hx : x j <;> cases hc : c j <;> simp_all [outCol]⟩

def rd (w i : ℕ) := (w >>> (7*i)) % 128
lemma rd_bound (w i : ℕ) : rd w i ≤ 127 := by unfold rd; omega
def wt (w : ℕ) (j : K) := rd w j.val
def cp (w : ℕ) (j : K) := rd w (7+j.val)
def an (w : ℕ) (j : H) := rd w (14+j.val)
def ct (w : ℕ) := rd w 19
def aw (w a : ℕ) := s5 fun i => an w i * (a.testBit i.val).toNat
def center (w a : ℕ) := 2111 - (s7 (cp w) + aw w a + ct w)
def excess (w a : ℕ) :=
  (s7 (fun j => wt w j * memCol j) + s7 (fun j => cp w j * outCol j) +
    center w a * ones) >>> 11

lemma caps_small (w : ℕ) : s7 (cp w) ≤ 889 ∧ s7 (wt w) ≤ 889 := by
  have t (j : K) : cp w j ≤ 127 ∧ wt w j ≤ 127 := ⟨rd_bound ..,rd_bound ..⟩
  unfold s7; constructor <;> linarith [t 0,t 1,t 2,t 3,t 4,t 5,t 6]
lemma aw_small (w a : ℕ) : aw w a + ct w ≤ 762 := by
  have t (j : H) : an w j * (a.testBit j.val).toNat ≤ 127 :=
    (Nat.mul_le_mul (rd_bound ..) (Bool.toNat_le _)).trans (by decide)
  have := show ct w ≤ 127 from rd_bound ..
  unfold aw s5; linarith [t 0,t 1,t 2,t 3,t 4]

lemma Site.live {c x : K → Bool} (p : Site k c x) : ones.testBit (12*k) = true :=
  (lane_low p.one le_rfl)
lemma Site.isIn {c x : K → Bool} (p : Site k c x) (j : K) :
    (memCol j).testBit (12*k) = x j := by
  rw [lane_low (p.label j) (Bool.toNat_le _)]; cases x j <;> decide
lemma Site.isOut {c x : K → Bool} (p : Site k c x) (j : K) :
    (outCol j).testBit (12*k) = !c j := by
  rw [lane_low (p.out j) (Bool.toNat_le _)]; cases c j <;> decide
lemma excess_ok {c x : K → Bool} (p : Site k c x) (w a : ℕ)
    (q : (excess w a).testBit (12*k) = false) :
    s7 (fun j => wt w j * (x j).toNat) + 64 ≤
    s7 (fun j => cp w j * (c j).toNat) + aw w a + ct w := by
  have b := blend7 (fun j => wt w j * memCol j) (fun j => wt w j * (x j).toNat) (wt w)
    (fun j => (p.label j).mul (Bool.toNat_le _) _)
  have d := blend7 (fun j => cp w j * outCol j) (fun j => cp w j * (!c j).toNat) (cp w)
    (fun j => (p.out j).mul (Bool.toNat_le _) _)
  have l := caps_small w
  have r := ((b.add d).add (p.one.mul le_rfl (center w a))).bit (by unfold center; omega)
  unfold excess at q
  rw [q,eq_comm,decide_eq_false_iff_not] at r
  have y : s7 (fun j => cp w j * (!c j).toNat) + s7 (fun j => cp w j * (c j).toNat) = s7 (cp w) := by
    rw [s7_eq,s7_eq,s7_eq,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases c j <;> simp
  unfold center at r
  have := aw_small w a
  omega
end P.Cert


namespace P.Cert
open W Finset
set_option maxHeartbeats 1800000

/- A second bit table, indexed by the 15 free bits of a two-graph. -/
def column (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    if i == n then (2^(2^n)-1) <<< (2^n)
    else column i n ||| (column i n <<< (2^n))

lemma col_lt (i n : ℕ) : column i n < 2^(2^n) := by
  induction n with
  | zero => simp [column]
  | succ n ih =>
    rw [column,pow_succ,mul_two,pow_add]
    split
    · rw [Nat.shiftLeft_eq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) (by decide)) (by positivity)
    · apply lt_of_le_of_lt Nat.or_le_add
      rw [Nat.shiftLeft_eq]
      nlinarith only [ih,Nat.mul_le_mul_right (2^(2^n)) ih]
lemma columns (b : ℕ → Bool) (n : ℕ) :
    ∃ j < 2^n, ∀ i < n, (column i n).testBit j = b i := by
  induction n with
  | zero => exact ⟨0,by decide,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨j,hj,q⟩ := ih
    rw [pow_succ]
    cases h : b n
    · refine ⟨j,by omega,fun i hi => ?_⟩
      rw [column]
      by_cases e : i = n
      · subst i; simp [Nat.testBit_shiftLeft,not_le.mpr hj,h]
      · simp [e,Nat.testBit_or,Nat.testBit_shiftLeft,not_le.mpr hj,q i (by omega)]
    · refine ⟨2^n+j,by omega,fun i hi => ?_⟩
      rw [column]
      by_cases e : i = n
      · subst i; simp [Nat.testBit_shiftLeft,h,Nat.testBit_two_pow_sub_one,hj]
      · have w : (column i n).testBit (2^n+j) = false :=
          Nat.testBit_lt_two_pow ((col_lt i n).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [e,Nat.testBit_or,Nat.testBit_shiftLeft,q i (by omega),w]

def flag (a : F) := decide (a ≠ 0)
lemma flag_add : ∀ a b : F, flag (a+b) = (flag a ^^ flag b) := by decide
lemma flag_mul : ∀ a b : F, flag (a*b) = (flag a && flag b) := by decide
lemma flag_sub : ∀ a b : F, flag (a-b) = (flag a ^^ flag b) := by decide
def edgeNo (i j : K) := (i.val-1)*(12-i.val)/2 + (j.val-i.val-1)
lemma edgeNo_ok : ∀ i j : K, 0 < i → i < j → edgeNo i j < 15 := by decide +kernel
lemma edgeNo_inj : ∀ i j k l : K, 0 < i → i < j → 0 < k → k < l →
    edgeNo i j = edgeNo k l → i = k ∧ j = l := by decide +kernel
def edgeCol (i j : K) : ℕ := if i.val == 0 then 0 else column (edgeNo i j) 15
def triangle (i j k : K) := edgeCol j k ^^^ edgeCol i k ^^^ edgeCol i j
def allGraphs : ℕ := 2^32768-1

structure Graph (n : ℕ) (t : Tri 7) : Prop where
  ok : allGraphs.testBit n = true
  get : ∀ i j k : K, i < j → j < k → (triangle i j k).testBit n = flag (t i j k)

lemma graph_ex (m : Mat 7) (d : ∀ i, m i i = 0) : ∃ n, Graph n (delta m) := by
  classical
  let b (v : ℕ) := decide (∃ i j : K, 0 < i ∧ i < j ∧ edgeNo i j = v ∧ delta m 0 i j ≠ 0)
  obtain ⟨n,hn,h⟩ := columns b 15
  have e (i j : K) (a : i < j) : (edgeCol i j).testBit n = flag (delta m 0 i j) := by
    rcases eq_or_lt_of_le (Fin.zero_le i) with r|r
    · subst i; simp [edgeCol,delta,d,flag]
    have l : i.val ≠ 0 := by omega
    simp only [edgeCol,show (i.val == 0) = false from beq_eq_false_iff_ne.mpr l,
      Bool.false_eq_true,ite_false,h _ (edgeNo_ok i j r a),b,flag,decide_eq_decide]
    constructor
    · rintro ⟨i',j',r',a',t,v⟩
      obtain ⟨rfl,rfl⟩ := edgeNo_inj _ _ _ _ r' a' r a t
      exact v
    · exact fun v => ⟨i,j,r,a,rfl,v⟩
  refine ⟨n,⟨?_,?_⟩⟩
  · rw [allGraphs,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact hn
  intro i j k a c
  have eq : delta m 0 j k - delta m 0 i k + delta m 0 i j = delta m i j k := by
    unfold delta; ring
  rw [triangle,Nat.testBit_xor,Nat.testBit_xor,e _ _ a,e _ _ c,e _ _ (a.trans c),
    ← flag_sub,← flag_add,eq]

def triples : List (K × K × K) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,2,3),(0,2,4),(0,2,5),(0,2,6),(0,3,4),(0,3,5),(0,3,6),(0,4,5),(0,4,6),(0,5,6),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,3,4),(1,3,5),(1,3,6),(1,4,5),(1,4,6),(1,5,6),(2,3,4),(2,3,5),(2,3,6),(2,4,5),(2,4,6),(2,5,6),(3,4,5),(3,4,6),(3,5,6),(4,5,6)]
lemma triples_ok : ∀ p ∈ triples, p.1 < p.2.1 ∧ p.2.1 < p.2.2 := by decide +kernel
def anyCol {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun a b => f a ||| b) 0
def eachCol {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  l.foldr (fun a b => f a &&& b) allGraphs
lemma any_iff {α : Type} (l : List α) (f : α → ℕ) (n : ℕ) :
    (anyCol l f).testBit n = true ↔ ∃ a ∈ l, (f a).testBit n = true := by
  induction l <;> simp_all [anyCol,Nat.testBit_or]
lemma each_iff {α : Type} (l : List α) (f : α → ℕ) {n : ℕ} (h : allGraphs.testBit n = true) :
    (eachCol l f).testBit n = true ↔ ∀ a ∈ l, (f a).testBit n = true := by
  induction l <;> simp_all [eachCol,Nat.testBit_and]

def oddIn (u : ℕ) : ℕ := anyCol triples fun p =>
  if u.testBit p.1.val && u.testBit p.2.1.val && u.testBit p.2.2.val then
    triangle p.1 p.2.1 p.2.2 else 0
lemma oddIn_ok {n : ℕ} {t : Tri 7} (p : Graph n t) {u : ℕ}
    (h : (oddIn u).testBit n = true) :
    ∃ i j k : K, u.testBit i.val ∧ u.testBit j.val ∧ u.testBit k.val ∧ t i j k ≠ 0 := by
  obtain ⟨⟨i,j,k⟩,a,b⟩ := (any_iff ..).mp h
  obtain ⟨e,f⟩ := triples_ok _ a
  dsimp only at *
  split at b
  · next v =>
    simp only [Bool.and_eq_true] at v
    rw [p.get _ _ _ e f] at b
    exact ⟨i,j,k,v.1.1,v.1.2,v.2,of_decide_eq_true b⟩
  · simp at b
end P.Cert


namespace P.Cert
open W
set_option maxHeartbeats 1000000

def pairs6 : List (J × J) := [(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
lemma pairs6_ok : ∀ p ∈ pairs6, 0 < p.1 ∧ p.1 < p.2 := by decide +kernel
def edge6 (p : J × J) := (p.1.val-1)*(10-p.1.val)/2 + (p.2.val-p.1.val-1)
def faceKeys (s : J → ℕ) : List ℕ :=
  let y := s 0*100000 + s 1*10000 + s 2*1000 + s 3*100 + s 4*10 + s 5
  if y == 1233 then [849,707,803,689,705,801]
  else if y == 1133 then [803,707] else []
def faceMatches (t : Tri 6) (v : ℕ) : Bool :=
  pairs6.all fun p => flag (t 0 p.1 p.2) == v.testBit (edge6 p)
def adjust (r : ℕ) (z : ℝ → ℕ) (y : J → ℝ) (t : Tri 6) : F :=
  if r == 7 && (faceKeys (z ∘ y)).any (faceMatches t) then 1 else 0
def faceCols (s : K → ℕ) (i : K) : ℕ :=
  anyCol (faceKeys (s ∘ i.succAbove)) fun v =>
    eachCol pairs6 fun p =>
      let a := triangle (i.succAbove 0) (i.succAbove p.1) (i.succAbove p.2)
      if v.testBit (edge6 p) then a else a ^^^ allGraphs
def cubeCols : ℕ := triangle 0 1 2 &&& triangle 2 3 4 &&& triangle 4 5 6
def targetCols (r : ℕ) (s : K → ℕ) : ℕ :=
  if r == 7 then cubeCols ^^^ (faceCols s 0 ^^^ faceCols s 1 ^^^ faceCols s 2 ^^^
    faceCols s 3 ^^^ faceCols s 4 ^^^ faceCols s 5 ^^^ faceCols s 6)
  else cubeCols

variable {n : ℕ} {t : Tri 7}
lemma faceCols_ok (b : Graph n t) (z : ℝ → ℕ) (y : K → ℝ) (i : K) :
    (faceCols (z ∘ y) i).testBit n = flag (adjust 7 z (y ∘ i.succAbove) (restr t i)) := by
  have h (p : J × J) (hp : p ∈ pairs6) :
      (triangle (i.succAbove 0) (i.succAbove p.1) (i.succAbove p.2)).testBit n =
        flag (restr t i 0 p.1 p.2) :=
    b.get _ _ _ (Fin.strictMono_succAbove _ (pairs6_ok p hp).1)
      (Fin.strictMono_succAbove _ (pairs6_ok p hp).2)
  apply Bool.eq_iff_iff.mpr
  rw [faceCols,any_iff]
  have aux (w : Bool) : flag (if w then 1 else 0) = w := by cases w <;> decide
  simp only [adjust,beq_self_eq_true,Bool.true_and,aux]
  simp only [List.any_eq_true,faceMatches,List.all_eq_true]
  apply exists_congr; intro v
  apply and_congr_right; intro _
  rw [each_iff _ _ b.ok]
  apply forall_congr'; intro p
  apply forall_congr'; intro hp
  cases hv : v.testBit (edge6 p) <;> simp [Nat.testBit_xor,h p hp,b.ok]
lemma cubeCols_ok (b : Graph n t) :
    cubeCols.testBit n = flag (t 0 1 2 * t 2 3 4 * t 4 5 6) := by
  rw [cubeCols,Nat.testBit_and,Nat.testBit_and,
    b.get 0 1 2 (by decide) (by decide), b.get 2 3 4 (by decide) (by decide),
    b.get 4 5 6 (by decide) (by decide),flag_mul,flag_mul]
lemma support_ok (b : Graph n t) (z : ℝ → ℕ) (y : K → ℝ) (r : ℕ)
    (h : support (adjust r z) y t ≠ 0) : (targetCols r (z ∘ y)).testBit n = true := by
  have h : flag (support (adjust r z) y t) = true := decide_eq_true h
  by_cases e : r = 7
  · subst r
    simp only [targetCols,beq_self_eq_true,ite_true,Nat.testBit_xor,faceCols_ok b,cubeCols_ok b]
    simpa only [support,seven,flag_add,flag_mul,flag_sub] using h
  · rw [targetCols,ite_eq_right (by simpa using e),cubeCols_ok b]
    simpa [support,adjust,e] using h
end P.Cert


namespace P.Cert
open W
set_option maxHeartbeats 1400000

def ids : List K := [0,1,2,3,4,5,6]
lemma ids_all : ∀ i : K, i ∈ ids := by decide
def anchors : List ℕ := [3,6,12,24,17,7,14,28,25,19]

def cut (r : ℕ) := if r == 1 then 3 else 1
abbrev Word := K → ℕ
def nextAt (r : ℕ) (s : Word) (j : K) := (cut r + s j + 3) % 5
def leftBit (r : ℕ) (s : Word) (a : ℕ) (j : K) := a.testBit ((cut r + s j) % 5)
def rightBit (r : ℕ) (s : Word) (a : ℕ) (j : K) := a.testBit ((cut r + s j + 1) % 5)

def capCol (j : K) (b : Bool) := if b then ones ^^^ outCol j else outCol j
def prev (j : K) : K := ⟨j.val-1,by omega⟩
def common (r : ℕ) (s : Word) (a : ℕ) (j : K) : ℕ :=
  let l := leftBit r s a j
  if l == rightBit r s a j then capCol j l
  else if s (prev j) == s j then capCol (prev j) l ||| capCol j (!l)
  else ones

abbrev Space := ℕ → ℕ
def initial (r : ℕ) (s : Word) : Space := fun a =>
  ids.foldr (fun j b => common r s a j &&& b) ones
def narrow (r : ℕ) (s : Word) (i j : K) (h : Bool) (D : Space) : Space := fun a =>
  if leftBit r s a i != rightBit r s a i && leftBit r s a j != rightBit r s a j then
    let b := rightBit r s a i != h
    D a &&& (capCol i b ||| capCol j b)
  else D a
def incMask (u : ℕ) : ℕ := ids.foldr (fun j b => if u.testBit j.val then memCol j &&& b else b) ones
def passSites (D : Space) (w : ℕ) (us : List ℕ) : Bool :=
  let live := ones ^^^ anyCol us incMask
  anchors.all fun a => (excess w a &&& D a &&& live) == 0

def sc (r : ℕ) (s : Word) (w i : ℕ) := s7 fun j => if nextAt r s j == i then cp w j else 0
def pp (r : ℕ) := if r == 1 then 4 else 0
def pm (r : ℕ) := if r == 1 then 0 else if r == 2 then 4 else 2
def pq (r : ℕ) := if r == 2 then 2 else 0
def qp (r : ℕ) := if r == 6 then 2 else 0
def qm (r : ℕ) := if r == 7 then 2 else 0
def bp (r : ℕ) := if r == 1 then 3 else 0
def bm (r : ℕ) := if r == 1 then 0 else if r == 2 then 3 else 5
def dp (r : ℕ) := if r == 2 then 5 else if r == 6 then 3 else 0
def dm (r : ℕ) := if r == 7 then 3 else 0

def checkMass (r : ℕ) (s : Word) (w : ℕ) : Bool :=
  let i := rd w 20
  let j := rd w 21
  let k := rd w 22
  let l := rd w 23
  let m := rd w 24
  0 < s7 (wt w) &&
  s5 (an w) ≤ s7 (cp w) + 3*i+j+2*k &&
  an w 1 + pm r*l ≤ sc r s w 1 + j + pp r*l + pq r*m &&
  an w 3 + qm r*m ≤ sc r s w 3 + k + qp r*m &&
  40*s7 (cp w) + 25*s5 (an w) + 65*ct w + 5*(i+j+k) + bp r*l + dp r*m ≤
    30*s7 (wt w) + 65*64 + bm r*l + dm r*m

inductive Ticket where
  | stop
  | useD (w : ℕ) (us : List ℕ) (tail : Ticket)
  | fork (i j : K) (l r : Ticket)

def coverCols (r : ℕ) (s : Word) : Ticket → Space → ℕ
  | .stop, _ => 0
  | .useD w us rest, D =>
      (if checkMass r s w && passSites D w us then eachCol us oddIn else 0) ||| coverCols r s rest D
  | .fork i j l t, D =>
      if s i < s j then
        coverCols r s l (narrow r s i j false D) &&& coverCols r s t (narrow r s i j true D)
      else 0

def inspect (r : ℕ) (s : Word) (p : Ticket) : Bool :=
  let t := targetCols r s
  (t &&& coverCols r s p (initial r s)) == t

end P.Cert


namespace P.Cert
open W
set_option maxHeartbeats 1400000

variable {r a k n : ℕ} {s : Word} {c x : K → Bool} {t : Tri 7}
lemma Site.isCap (p : Site k c x) (j : K) (b : Bool) :
    (capCol j b).testBit (12*k) = true ↔ c j = b := by
  cases b <;> simp [capCol,Nat.testBit_xor,p.live,p.isOut]

def Smooth (r : ℕ) (s : Word) (a : ℕ) (c : K → Bool) :=
  (∀ j, leftBit r s a j = rightBit r s a j → c j = leftBit r s a j) ∧
  ∀ j, s (prev j) = s j → c j = leftBit r s a j → c (prev j) = leftBit r s a j

lemma Site.common (p : Site k c x) (h : Smooth r s a c) (j : K) :
    (Cert.common r s a j).testBit (12*k) = true := by
    simp only [Cert.common]
    split
    · next e => exact (p.isCap j _).mpr (h.1 j (beq_iff_eq.mp e))
    split
    · next e =>
      rw [Nat.testBit_or,Bool.or_eq_true]
      by_cases q : c j = leftBit r s a j
      · exact .inl ((p.isCap _ _).mpr (h.2 j (beq_iff_eq.mp e) q))
      · exact .inr ((p.isCap _ _).mpr ((by decide : ∀ u v : Bool, u ≠ v → u = !v) _ _ q))
    · exact p.live

lemma fold_ids (f : K → ℕ) (b i : ℕ) (h : b.testBit i = true)
    (g : ∀ j, (f j).testBit i = true) (l : List K) :
    (l.foldr (fun j a => f j &&& a) b).testBit i = true := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    rw [List.foldr_cons,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨g j,ih⟩

lemma Site.initial (p : Site k c x) (h : Smooth r s a c) :
    (Cert.initial r s a).testBit (12*k) = true :=
  fold_ids (Cert.common r s a) ones (12*k) p.live (p.common h) ids

def Consistent (r : ℕ) (s : Word) (i j : K) (h : Bool) (a : ℕ) (c : K → Bool) :=
  leftBit r s a i ≠ rightBit r s a i → leftBit r s a j ≠ rightBit r s a j →
  c i = (rightBit r s a i != h) ∨ c j = (rightBit r s a i != h)
lemma Site.narrow {i j : K} {h : Bool} (p : Site k c x) (b : Consistent r s i j h a c)
    {D : Space} (d : (D a).testBit (12*k) = true) :
    (narrow r s i j h D a).testBit (12*k) = true := by
  unfold Cert.narrow
  split
  · next e =>
    rw [Nat.testBit_and,d,Bool.true_and,Nat.testBit_or,Bool.or_eq_true,p.isCap,p.isCap]
    simp only [Bool.and_eq_true,bne_iff_ne] at e
    exact b e.1 e.2
  · exact d

def Compatible (x : K → Bool) (t : Tri 7) : Prop :=
  ∀ i j k : K, x i → x j → x k → t i j k = 0

lemma bit_vanish {a b c d i : ℕ} (q : a &&& b &&& (c ^^^ d) = 0)
    (e : b.testBit i = true) (f : c.testBit i = true) (g : d.testBit i = false) :
    a.testBit i = false := by
  have h := congrArg (fun v : ℕ => v.testBit i) q
  simpa only [Nat.testBit_and,Nat.testBit_xor,e,f,g,Bool.and_true,
    Bool.true_xor,Bool.not_false,Nat.zero_testBit] using h

lemma required (u : ℕ) (f : K → ℕ) (b z : ℕ) (L : List K) :
    (L.foldr (fun j b => if u.testBit j.val then f j &&& b else b) b).testBit z = true →
    ∀ j ∈ L, u.testBit j.val → (f j).testBit z = true := by
  induction L with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons]
    split
    · next e =>
      rw [Nat.testBit_and,Bool.and_eq_true]
      rintro ⟨a,b⟩ i hi
      rcases List.mem_cons.mp hi with rfl|w
      · exact fun _ => a
      · exact ih b _ w
    · next e =>
      intro a i hi
      rcases List.mem_cons.mp hi with rfl|w
      · exact fun z => (e z).elim
      · exact ih a _ w

lemma Site.req (p : Site k c x) (u : ℕ) (z : (incMask u).testBit (12*k) = true)
    (i : K) (b : u.testBit i.val) : x i := by
  rw [← p.isIn i]
  exact required u memCol ones (12*k) ids z i (ids_all i) b

lemma Site.bound (p : Site k c x) (g : Graph n t) (h : Compatible x t)
    {D : Space} {w : ℕ} {us : List ℕ}
    (ha : a ∈ anchors) (d : (D a).testBit (12*k) = true)
    (b : passSites D w us = true) (q : (eachCol us oddIn).testBit n = true) :
    s7 (fun j => wt w j * (x j).toNat) + 64 ≤
    s7 (fun j => cp w j * (c j).toNat) + aw w a + ct w := by
  have e (u : ℕ) (hu : u ∈ us) : (incMask u).testBit (12*k) = false := by
    obtain ⟨i,j,l,b1,b2,b3,b4⟩ := oddIn_ok g ((each_iff _ _ g.ok).mp q u hu)
    apply Bool.eq_false_iff.mpr
    intro z
    exact b4 (h _ _ _ (p.req u z i b1) (p.req u z j b2) (p.req u z l b3))
  have y : (anyCol us incMask).testBit (12*k) = false := by
    apply Bool.eq_false_iff.mpr
    intro y
    obtain ⟨u,hu,b⟩ := (any_iff ..).mp y
    simp [e u hu] at b
  have ok := beq_iff_eq.mp (List.all_eq_true.mp b a ha)
  exact excess_ok p w a (bit_vanish (a:=excess w a) (d:=anyCol us incMask) ok d p.live y)
end P.Cert


namespace P.Cert
open W Finset
noncomputable section
set_option maxHeartbeats 2000000

def extra (p q : ℝ) (i : ℕ) : ℝ := if i = 1 then p else if i = 3 then q else 0
structure Region (r : ℕ) (u p q : ℝ) : Prop where
  u0 : 0 ≤ u
  p0 : 0 ≤ p
  q0 : 0 ≤ q
  u1 : 3*u ≤ 5
  p1 : u+p ≤ 5
  q1 : 2*u+q ≤ 5
  e1 : pp r * p + bm r ≤ pm r * p + bp r
  e2 : pq r * p + qp r * q + dm r ≤ qm r * q + dp r

lemma select_region {u p q : ℝ} (u0 : 0 ≤ u) (p0 : 0 ≤ p) (q0 : 0 ≤ q)
    (u1 : 3*u ≤ 5) (p1 : u+p ≤ 5) (q1 : 2*u+q ≤ 5) :
    ∃ r ∈ [1,2,6,7], Region r u p q := by
  rcases le_total (4*p) 3 with h|h
  · refine ⟨1,by decide,u0,p0,q0,u1,p1,q1,?_,?_⟩ <;> norm_num [pp,pm,pq,qp,qm,bp,bm,dp,dm] <;> linarith
  rcases le_total (2*p) 5 with h'|h'
  · refine ⟨2,by decide,u0,p0,q0,u1,p1,q1,?_,?_⟩ <;> norm_num [pp,pm,pq,qp,qm,bp,bm,dp,dm] <;> linarith
  rcases le_total (2*q) 3 with h''|h''
  · refine ⟨6,by decide,u0,p0,q0,u1,p1,q1,?_,?_⟩ <;> norm_num [pp,pm,pq,qp,qm,bp,bm,dp,dm] <;> linarith
  · refine ⟨7,by decide,u0,p0,q0,u1,p1,q1,?_,?_⟩ <;> norm_num [pp,pm,pq,qp,qm,bp,bm,dp,dm] <;> linarith

lemma total7 (f : K → ℕ) : (s7 f : ℝ) = ∑ j, (f j : ℝ) := by rw [s7_eq]; push_cast; rfl
lemma total5 (f : H → ℕ) : (s5 f : ℝ) = ∑ j, (f j : ℝ) := by rw [s5_eq]; push_cast; rfl

def limit (r : ℕ) (s : Word) (u p q : ℝ) (j : K) := 40 - u - extra p q (nextAt r s j)
def alen (u p q : ℝ) (j : H) := 25 + u + extra p q j.val

lemma price_caps (r : ℕ) (s : Word) (u p q : ℝ) (w : ℕ) :
    ∑ j, (cp w j : ℝ) * limit r s u p q j =
    (s7 (cp w) : ℝ)*(40-u) - sc r s w 1*p - sc r s w 3*q := by
  rw [sc,sc,total7,total7,total7,sum_mul,sum_mul,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold limit extra
  by_cases a : nextAt r s j = 1
  · simp [a]; ring
  by_cases b : nextAt r s j = 3
  · simp [b]; ring
  simp [a,b]

lemma price_anchors (u p q : ℝ) (w : ℕ) :
    ∑ j, (an w j : ℝ) * alen u p q j =
    (s5 (an w) : ℝ)*(25+u) + an w 1*p + an w 3*q := by
  simp [alen,extra,H,Fin.sum_univ_succ,s5]
  ring

lemma Region.cost {r w : ℕ} {s : Word} {u p q : ℝ}
    (R : Region r u p q) (h : checkMass r s w = true) :
    0 < (s7 (wt w) : ℝ) ∧
    (∑ j, (cp w j : ℝ) * limit r s u p q j) + (∑ i, (an w i : ℝ) * alen u p q i) +
    65*((ct w : ℝ)-64) ≤ 30*s7 (wt w) := by
  let i := rd w 20
  let j := rd w 21
  let k := rd w 22
  let l := rd w 23
  let m := rd w 24
  simp only [checkMass,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := h
  refine ⟨by exact_mod_cast h0,?_⟩
  have hu : (s5 (an w) : ℝ) ≤ s7 (cp w) + 3*(i:ℝ)+j+2*(k:ℝ) := by exact_mod_cast h1
  have hp : (an w 1 : ℝ) + (pm r:ℝ)*l ≤ sc r s w 1 + (j:ℝ) + (pp r:ℝ)*l + (pq r:ℝ)*m := by
    exact_mod_cast h2
  have hq : (an w 3 : ℝ) + (qm r:ℝ)*m ≤ sc r s w 3 + (k:ℝ) + (qp r:ℝ)*m := by
    exact_mod_cast h3
  have H : 40*(s7 (cp w):ℝ) + 25*(s5 (an w):ℝ) + 65*(ct w:ℝ) +
      5*((i:ℝ)+j+k) + (bp r:ℝ)*l + (dp r:ℝ)*m ≤
      30*(s7 (wt w):ℝ) + 65*64 + (bm r:ℝ)*l + (dm r:ℝ)*m := by exact_mod_cast h4
  rw [price_caps,price_anchors]
  linarith only [H,mul_le_mul_of_nonneg_right hu R.u0,mul_le_mul_of_nonneg_right hp R.p0,
    mul_le_mul_of_nonneg_right hq R.q0,mul_le_mul_of_nonneg_right R.u1 (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_right R.p1 (Nat.cast_nonneg (α:=ℝ) j),
    mul_le_mul_of_nonneg_right R.q1 (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right R.e1 (Nat.cast_nonneg (α:=ℝ) l),
    mul_le_mul_of_nonneg_right R.e2 (Nat.cast_nonneg (α:=ℝ) m)]

end
end P.Cert


namespace P.Cert
open W
set_option maxHeartbeats 1400000

def encode (s : Word) := s 0*1000000 + s 1*100000 + s 2*10000 + s 3*1000 + s 4*100 + s 5*10 + s 6
def decode (e : ℕ) : Word := fun j => e / 10^(6-j.val) % 10
lemma decode_encode (s : Word) (h : ∀ j, s j < 5) : decode (encode s) = s := by
  have a := h 0; have b := h 1; have c := h 2; have d := h 3
  have e := h 4; have f := h 5; have g := h 6
  funext j
  fin_cases j <;> norm_num [decode,encode] <;> omega

def toFive (i : ℕ) : List ℕ := List.range' i (5-i)
def words : List ℕ :=
  (toFive 0).flatMap fun a =>
  (toFive a).flatMap fun b =>
  (toFive b).flatMap fun c =>
  (toFive c).flatMap fun d =>
  (toFive d).flatMap fun e =>
  (toFive e).flatMap fun f =>
  (toFive f).map fun g =>
    a*1000000 + b*100000 + c*10000 + d*1000 + e*100 + f*10 + g
lemma enc_in (s : Word) (h : ∀ j, s j < 5) (m : Monotone s) : encode s ∈ words := by
  have ok {i j : ℕ} (e : i ≤ j) (b : j < 5) : j ∈ toFive i := by
    rw [toFive,List.mem_range']; exact ⟨j-i,by omega,by omega⟩
  simp only [words,List.mem_flatMap,List.mem_map]
  exact ⟨s 0,ok (Nat.zero_le _) (h _),s 1,ok (m (by decide)) (h _),
    s 2,ok (m (by decide)) (h _),s 3,ok (m (by decide)) (h _),
    s 4,ok (m (by decide)) (h _),s 5,ok (m (by decide)) (h _),s 6,ok (m (by decide)) (h _),rfl⟩

abbrev Batch := List (ℕ × Ticket)
def checkBatch (r : ℕ) (l : Batch) := l.all fun p => inspect r (decode p.1) p.2
def Complete (r : ℕ) := ∀ s : Word, (∀ j, s j < 5) → Monotone s → ∃ p, inspect r s p = true

lemma by_batches (r : ℕ) (l : List Batch)
    (keys : (l.flatMap (List.map Prod.fst) == words) = true)
    (success : ∀ b ∈ l, checkBatch r b = true) : Complete r := by
  intro s h m
  have w := enc_in s h m
  rw [← beq_iff_eq.mp keys,List.mem_flatMap] at w
  obtain ⟨b,hb,k⟩ := w
  obtain ⟨⟨i,t⟩,e,hi⟩ := List.mem_map.mp k
  change i = _ at hi; subst i
  have z := List.all_eq_true.mp (success b hb) _ e
  exact ⟨t,by simpa only [decode_encode s h] using z⟩

end P.Cert


namespace P.Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def batch1_0 : Batch := [
  (0,(.useD 22836649178287469050792671480110281562116882561 [7,29,30,60,92,112] .stop)),
  (1,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (2,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (3,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (4,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (11,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (12,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (13,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (14,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (22,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (23,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (24,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (33,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (34,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (44,(.useD 22836649178287469050773177551268991234000060545 [7,28] .stop)),
  (111,(.useD 22836660067318018223964815174926744299186962561 [7,112] .stop)),
  (112,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (113,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (114,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (122,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (123,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (124,(.useD 68509947534862407152319529084361995438390296963 [7] .stop))]
lemma batch1_0_ok : checkBatch 1 batch1_0 = true := by decide +kernel
def batch1_22 : Batch := [
  (133,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (134,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (144,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (222,(.useD 3462884182010720546812854042938648364597377 [7,112] .stop)),
  (223,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (224,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (233,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (234,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (244,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (333,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (334,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (344,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (444,(.useD 22836660067323210203910699945497924421340381313 [7,112] .stop)),
  (1111,(.useD 22836660067318018223945623477540362026680860801 [7,88] (.useD 22836660067318018223945623477540357662994088065 [7,56] (.useD 22836660067318018223964815174926744298920624257 [7,104] .stop)))),
  (1112,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1113,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1114,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1122,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1123,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1124,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1133,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1134,(.useD 68509947534862407152319529084361995438390296963 [7] .stop))]
lemma batch1_22_ok : checkBatch 1 batch1_22 = true := by decide +kernel
def batch1_44 : Batch := [
  (1144,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1222,(.useD 3462884182010720546812854042938648364597377 [7,112] .stop)),
  (1223,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1224,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1233,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1234,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1244,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1333,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1334,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1344,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (1444,(.useD 22836660067323210203910699945497924421340381313 [7,112] .stop)),
  (2222,(.useD 3462884182010720527621156656556375858495617 [7,88] (.useD 3462884182010720527621156656552012171722881 [7,56] (.useD 3462884182010720546812854042938648098259073 [7,104] .stop)))),
  (2223,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2224,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2233,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2234,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2244,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2333,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2334,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2344,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (2444,(.useD 22836660067323210203910699945497924421340381313 [7,112] .stop)),
  (3333,(.useD 137019197916225706726420112836985754623942902147 [7,88] (.useD 137019197916225706726420112836985741532882583939 [7,56] (.useD 137019197916225706726477687929144901440662192515 [7,104] .stop))))]
lemma batch1_44_ok : checkBatch 1 batch1_44 = true := by decide +kernel
def batch1_66 : Batch := [
  (3334,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (3344,(.useD 68509947534862407152319529084361995438390296963 [7] .stop)),
  (3444,(.useD 22836660067323210203910699945497924421340381313 [7,112] .stop)),
  (4444,(.useD 696983363238111542203763311025157719474305 [7,81,86] (.useD 696983363238109085666497854094311029751937 [7,49,54] (.useD 22836660067323210203891508248111542148834279553 [7,88] (.useD 22836660067323210203891508248111537785147506817 [7,56] (.useD 45674017118009658516868380762406102203111604353 [7,61,62,93,94,101,102,104,112] (.useD 696983363238109085666497782604064725417985 [45,69,104] (.useD 696983363238109085666497854094310763413633 [7,41,46] (.useD 696983363238109085666497782604064991756289 [53,69,112] (.useD 45672623321434750355397914858657447172353589507 [7,91,93,99,101,104,112] (.useD 696983363238111542203763311025157453136001 [7,73,78] (.useD 2090865013930300125163173646263991905812609 [27,43,51,57,58,67,89,90,105,106,113,114,120] .stop)))))))))))),
  (11111,(.useD 3014347780680072743436463522245086655845563957248 [28,112] .stop)),
  (11112,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11113,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11114,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11122,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11123,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11124,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11133,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11134,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11144,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (11222,(.useD 2923009503530553256900382302509317346886886096896 [112] .stop)),
  (11223,(.useD 696898957301575368824307050318453998141697 [7,14,28,52,112] (.useD 696898957301575368824306978823809913634946 [7,13,28,52,112] (.useD 6272339814562414971531253763561423194079616 [14,60,92,108,112] (.useD 6272341808282714249311592222057748378992643 [13,60,92,108,112] (.useD 697239245024327521502622995888448041206401 [7,14,28,56,112] (.useD 697239245024327521502622709909871703179397 [7,13,28,56,112] (.useD 696898957301258456175421289159166340923521 [7,28,52,59,112] (.useD 696898957301258456176592657407846899531905 [7,27,28,56,112] (.useD 696898957260693656159806111321472863584385 [7,27,28,107,108,112] .stop)))))))))),
  (11224,(.useD 2090779938187154744527027530503433553461376 [52,70,112] (.useD 2090779938187154744527027459008789468954625 [52,69,112] (.useD 3473858947765621846333772424853185617756417 [15,23,28,52,67,78,112] (.useD 91344549659501235094458559842083091608101897603 [7,14,28,44,70,112] (.useD 91344549662159528826828933626479936109428261259 [7,13,28,44,69,112] (.useD 2091207295454156776678320216490175103075072 [14,28,56,70,112] (.useD 6239929912954238580338444642881283291136387 [22,52,67,112] (.useD 2091207295454156776678320002006242849554438 [13,28,56,69,112] (.useD 137017837299159839415298889414687955587017410054 [7,14,28,44,67,112] (.useD 8769024394540106023333989292879845081830576455680 [28,56,76,112] (.useD 8906040173554289406284347188760769947251813483270 [15,27,28,55,56,67,112] (.useD 137022018688884563899710287098051009486333821321 [13,23,28,44,67,112] (.useD 8906040173554289406284347188760769947251800998662 [15,23,28,52,59,67,112] (.useD 2090865673393199784402011763301367454662787 [13,28,51,56,67,112] (.useD 9180068943475126275269558155099018487417836602892 [15,23,27,28,39,43,44,67,112] (.useD 2090952083678966072373833944489744404628227 [15,27,28,55,56,71,75,78,112] (.useD 45674017032928723708454509911999879501234356354 [13,28,44,55,71,78,112] (.useD 45674017032928723708454509911999879501234356481 [14,28,44,55,71,77,112] (.useD 68514129179799151174515608620073429285178753414 [15,30,46,54,58,60,67,77,112] (.useD 2090952083678966072373833730005812151107974 [15,27,28,55,56,71,75,77,112] (.useD 7633983693603182784306369628388278864594435 [14,28,55,56,67,112] (.useD 45672623151283223497360899178219200615154745730 [7,27,28,43,44,75,78,112] (.useD 45672623151283223497360899178147705971070238979 [7,27,28,43,44,75,77,112] (.useD 3484748658588080756666473403835347856622339 [14,28,55,56,71,75,77,112] (.useD 3484748658588080756666473189351415603102086 [13,28,55,56,71,75,78,112] .stop)))))))))))))))))))))))))),
  (11233,(.useD 3484748642888544985489881221174080011551104 [14,28] (.useD 3484748642888544985489881221174080011550723 [13,28] (.useD 22836659982922465967052394925059172023975051522 [7,27,28,112] .stop)))),
  (11234,(.useD 3484748642888544985489881221174080011551104 [14,28] (.useD 3484748642888544985489881221174080011550723 [13,28] (.useD 68509980201954176366294038995461261083470250371 [15,23,27,28] .stop)))),
  (11244,(.useD 3484748642888544985489881221174080011551104 [14,28] (.useD 3484748642888544985489881221174080011550723 [13,28] (.useD 9317079147303010027465838688233635026309155686674 [7,27,28,35,67,112] (.useD 9317084658686428656844984093563985665285236853796 [7,27,28,67,97,112] (.useD 3105697208882818536688293641050097772440944968708 [15,23,27,28,35,71,98,112] (.useD 3105697208882818536698119790111925495827703858180 [15,23,27,28,67,98,112] (.useD 9317084658686428656786027199193019324964683516964 [7,27,28,35,97,112] (.useD 68508586320319020501010940679734532850814337413 [7,27,28,43,45,75,77,112] (.useD 68508586320319020501010940679877522138983350915 [7,27,28,43,46,75,78,112] (.useD 3105697208542536169767277806334267828604556608004 [15,23,27,28,39,71,99,101,102,112] (.useD 91344571182350434654165778422881856866027094403 [15,23,27,28,39,71,107,108,112] .stop)))))))))))),
  (11333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (11334,(.useD 3105691633015933401003197190883266273364276216320 [14,28,70,112] (.useD 3105691633015933401003197190883266273364276215812 [13,28,69,112] (.useD 9591105041331390106666764049624539323229687647248 [7,14,28,52,67,112] (.useD 9317084786292253457797353836537926900139476321804 [7,51,52,83,99,112] (.useD 45672612262247481710417568228166128347551645825 [7,52,97,112] (.useD 9591110639486801101756974771623340092905035598872 [7,11,28,67,112] (.useD 68509979946757978066165795880815910295844209024 [52,70,112] (.useD 3105691676572055597695886370162335419775645188608 [14,28,108,112] (.useD 68509979946757978066165795880815910295850451328 [56,74,112] (.useD 3105691676572055597695886370162335419775645188100 [13,28,108,112] (.useD 68509979946757978066165795880601426363596931075 [56,73,112] (.useD 68509979946757978066165795880601426363590688771 [52,69,112] (.useD 91344538430172619147663969006743082344407663107 [7,11,28,44,78,112] (.useD 91344538430172619147663969006671587700323156356 [7,11,28,44,77,112] (.useD 3242707521260756731052645413906419495399166575892 [7,13,21,27,28,52,67,81,112] .stop))))))))))))))))]
lemma batch1_66_ok : checkBatch 1 batch1_66 = true := by decide +kernel
def batch1_88 : Batch := [
  (11344,(.useD 3105691633015933401003197190883266273364276216320 [14,28,70,112] (.useD 3105691633015933401003197190883266273364276215812 [13,28,69,112] (.useD 205524332497274806293701928300692669889096303876 [7,14,28,67,102,112] (.useD 3151363581302207195053886068524131084852678165254 [7,11,28,51,67,112] (.useD 205525726293849714455172394195004031900699427209 [7,13,28,83,99,101,112] (.useD 137019230838529129436698423527538095043800777094 [15,28,51,71,75,77,83,99,112] (.useD 205524332752502157426719616024558806076347171595 [7,11,28,67,97,112] (.useD 205527120345651973742290633804589005900513068166 [7,11,28,35,102,112] (.useD 3105691676572055597695886370162335419775645188608 [14,28,108,112] (.useD 205527120345651973749660245600959811531642553478 [7,11,28,67,102,112] (.useD 205527120345651973742290633804374521968259547913 [7,11,28,35,101,112] (.useD 45672612347318114322422575964909325111699456386 [14,28,51,67,112] (.useD 3105691676572055597695886370162335419775645188100 [13,28,108,112] (.useD 91344582156461960785134401691195118139580940936 [7,11,28,45,49] (.useD 45672634040318964969867608904257840222117593603 [7,11,28,78,81] (.useD 9591116214673100738245190389366660593114878970904 [7,28,67,109,110,112] (.useD 45672634040318964969867608904186345578033086852 [7,11,28,77,81] (.useD 68509969227863338612529012199203370960745939202 [7,11,28,99,101,102,105,106,112] (.useD 45672634040318964967411071638800905011741098499 [7,11,28,46,49] (.useD 137017836786742446082048229947829582879634014595 [15,28,71,75,77,78,112] .stop))))))))))))))))))))),
  (11444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (12222,(.useD 2923009503530553256900305535719771817796861689856 [88] (.useD 2923009503530553256900305535719771800342114598912 [56] (.useD 2923003971900375819669635507075321895450474250240 [28,108,112] .stop)))),
  (12223,(.useD 696898957301577844704385549025807804973185 [7,28,52,88,112] (.useD 2923009503530553256900305535719771800342114598912 [56] (.useD 3484748674164971389853131782138370862498179 [7,28,108,112] .stop)))),
  (12224,(.useD 2090779938187154744527027530503433553461376 [52,70,112] (.useD 2923009503530553256900305535719771800342114598912 [56] (.useD 2090779938187154744527027530503433287123072 [44,70,104] (.useD 2090779938187154744527027459008789468954625 [52,69,112] (.useD 2090779938187154744527027459008789202616321 [44,69,104] (.useD 2923009525481413994064863291361773260426319069442 [7,28,44,67,112] (.useD 2090779938187154744527027459008755111313409 [28,69,88] (.useD 2923009525481413994064863591232044922649322815746 [7,28,52,67,112] (.useD 2090779938187154744527027530503399195820160 [28,70,88] .stop)))))))))),
  (12233,(.useD 2090696887482574905696250046235430267011459 [7,28,88,112] (.useD 2090696887482567536084453675429799137526147 [7,28,56,112] (.useD 3484750667885270667633470240634696047411587 [7,28,108,112] .stop)))),
  (12234,(.useD 8769021671256367026758737643515031672415557189632 [28,56] (.useD 8769038398872910862201143594782347973552857548300 [7,28,44,99,112] (.useD 8769038398872910862201145394003977946890880026124 [7,28,52,99,112] (.useD 707873063634458721473351424724004228874497 [7,28,44,70,112] (.useD 707873063634458721623286560555115730747649 [7,28,52,70,112] (.useD 707873063634458721623286489060471646240898 [7,28,52,69,112] (.useD 707873063634458721473351353229360144367746 [7,28,44,69,112] .stop)))))))),
  (12244,(.useD 6239929912954238522763352483734465772831107 [14,28,67,88] (.useD 6239929912954238522763352483721374712512899 [14,28,35,56] (.useD 9043064380678180158733839593415461085291831559692 [15,23,27,28,35,56] (.useD 2968689771554565619374170779523079671206807437830 [15,28,67,88,97,112] (.useD 26581133688809169238202161087938190845458624154684 [7,13,28,35,56,69,97,112] (.useD 2091207295453206095846379702000408613454214 [7,28,35,97,108,112] (.useD 8769032823678635857767696900763569316001728366080 [28,98,108,112] (.useD 3105697208885476992679786101617237026451723846664 [7,28,35,67,112] (.useD 2091207295453213465458176072792948682621318 [7,28,67,97,108,112] (.useD 2090779938187154744527027459004391424540673 [28,37,56] (.useD 2090779938187154744527027530499035509047424 [28,38,56] (.useD 2090779938187154744527027459008755111313409 [28,69,88] (.useD 2090779938187154744527027530503399195820160 [28,70,88] (.useD 707873063634458721472170905160880853401985 [7,28,38,70,108,112] (.useD 707873063634458721472170762171592684388483 [7,28,37,69,108,112] (.useD 2923009547089354677504347490808756457379547119616 [28,100,112] (.useD 2968689793332637021184594026572371725151060984580 [15,28,59,67,88,98,112] (.useD 8769021803966490125954681068931343812172936776704 [22,28,50,56,70,82,98,112] .stop))))))))))))))))))),
  (12333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (12334,(.useD 45672612262247481710417568228166128347551645825 [7,52,97,112] (.useD 9317079212126800925904617770144578043869514630668 [15,28,67,88,112] (.useD 68511373998544661420815989460738906289191567747 [15,28,71,81,88] (.useD 9317079212126800925904848070513214631136391792140 [15,28,67,104,112] (.useD 45672623066212631450213632074582462477545521281 [7,51,52,112] (.useD 696984692506986621784905525241566369710337 [7,28,70,108,112] (.useD 696984692506986621784905453746922285203586 [7,28,69,108,112] (.useD 8769021671264342390930495352124185347230365908992 [56,112] .stop))))))))),
  (12344,(.useD 3379723234430353954060491730404387624961221821456 [7,13,28,67,88,97,112] (.useD 3014353399762818478080744223075217008434050302468 [15,28,51,71,83,99,113,114,120] (.useD 9043053229284733792659685548923567000393875652620 [13,28,69,113,120] (.useD 137016476167729465557289067012412339759215592205 [7,11,28,56,67,97,112] (.useD 68508586405394763331935765084969050498293317892 [7,11,28,67,88,97,112] (.useD 9043053229284733792659685548923567000393875654144 [14,28,70,114,120] (.useD 22838053863903351546428095302802859642148896897 [15,28,39,71,99,101,102,113,120] (.useD 68511373998544661420815989460738906289191567747 [15,28,71,81,88] (.useD 707873728207891833408430099769496365465858 [7,27,28,51,112] (.useD 718762099335368884854671957540395089428738 [7,27,28,56,83,89,107,113,118] (.useD 22838053948973943276682053981760345601245987073 [15,28,39,51,71,99,102,113,114,120] (.useD 707873728248139720622863341494941981376769 [7,28,102,108,112] (.useD 707873728248139720622863270000297896870018 [7,28,101,108,112] (.useD 22838053948973943279138591247217276447935709441 [15,28,71,83,99,102,113,114,120] (.useD 22838053948973943276682053981688850957161480322 [15,28,39,51,71,99,101,113,120] (.useD 696983363278995749941202209056714473357442 [7,14,28,56,83,99,101,112] (.useD 68508619072501947813509928245267822097436066437 [7,14,22,27,28,67,88] (.fork 0 4 (.useD 68511373998544661420815989460738893198131249539 [15,28,39,56] (.useD 68511373998544661420815989460738906289191567747 [15,28,71,88] .stop)) (.useD 718762099335368884854671957540395089428738 [7,28,56,83,89,107,113,118] (.useD 707873728207891833408430099769496365465858 [7,28,51,112] .stop))))))))))))))))))))),
  (12444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (13333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 9043047522409158161600714804668025762205979901952 [104] .stop)))),
  (13334,(.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 3060019728626074554530979787914584018312927150338 [7,28,67,88,112] (.useD 3060019728626074554531018171309356782857406677250 [7,28,67,104,112] (.useD 68509979946757978066165795880815910295045194112 [44,70,104] (.useD 68509979946757978066165795880815910295844209024 [52,70,112] (.useD 68509979946757978066165795880601426363590688771 [52,69,112] (.useD 68509979946757978066165795880601426362791673859 [44,69,104] (.useD 68509979946757978066165795880601426260517765123 [28,69,88] (.useD 68509979946757978066165795880815910192771285376 [28,70,88] .stop)))))))))),
  (13344,(.useD 45672612262247481710417418293030297201958469761 [7,28,81,88] (.useD 45672612262247481710417418293030292838271697025 [7,28,49,56] (.useD 3379723169096139748644077269672595820594400986128 [7,28,67,88,97,112] (.useD 3334051242758068236380588603248261587363262726926 [7,28,51,56,97,112] (.useD 114180501599213607497434597525824960759288873347 [7,28,97,102,104,112] (.useD 205527120345651973742290633804374535162399080841 [7,28,51,97,104,112] (.useD 205527120090440320246044404575521917834214032515 [7,28,59,98,104,112] (.useD 45672623066212631450213632074582462443187880065 [7,27,28,88] (.useD 205524332752502157426719313811550646526585946763 [7,28,67,97,104,112] (.useD 45672612262252714893978912270792822511110226178 [7,28,56,97,102] (.useD 45672623066212631450213632074582458079501107329 [7,27,28,56] (.useD 9591110637445107386979233603005462099339279271436 [7,28,88,99,101,102,112] (.useD 205527120090440320253414016371892710374283199619 [7,28,91,98,104,112] (.useD 3197041061218658587326870599331672253390366245896 [7,28,43,51,75,83,99,104,112] (.useD 205527120090440320245986829482933803152987701641 [7,28,59,91,97,112] (.useD 9317079341774382718978986621859519787358008575500 [7,27,28,107,108,115,116,120] (.useD 9043044865994829635710380711305010454240178569216 [28,100,104,112] (.useD 9317079080437525414279261084070830358914161378828 [7,28,57,89,105,113,120] (.fork 0 3 (.useD 9317079211105954308116447139564625399421501376012 [7,28,108,113,116,120] .stop) (.useD 22836670871283208214143467461924792726001303681 [7,28,89,105,108,113,116,120] (.useD 22836670871283208211686930196467861879311581313 [7,28,57,105,108,113,116,120] .stop)))))))))))))))))))))),
  (13444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (14444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (22222,(.useD 8769015966422485597225631621242252546513255464960 [28,112] .stop)),
  (22223,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (22224,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (22233,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (22234,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop))]
lemma batch1_88_ok : checkBatch 1 batch1_88 = true := by decide +kernel
def batch1_110 : Batch := [
  (22244,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (22333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (22334,(.useD 8769021671264342390930495338067766363063662608384 [52,112] (.useD 8769021671264342390930495352124185347230365908992 [56,112] (.useD 2923009546749072311851059627573611251444482113536 [60,92,108,112] .stop)))),
  (22344,(.useD 9043114036755194564039737299169247707682493636132 [7,14,28,67,81,88,98,112] (.useD 6239674716755938394070432645347888420929923 [7,28,35,49] (.useD 27129196929393484276248201231546706239355481556516 [7,13,28,67,88,97,112] (.useD 8769032691989422170759476305940256952784391438348 [13,28,56,97] (.useD 2923009547086696222780505625821267080561039572996 [13,28,49] (.useD 8769032691989422170759476305940256952784391439872 [14,28,56,98] (.useD 6272341823858654028941006368957963608048003 [7,27,28,67] (.useD 2923009547086696222780505625821267080561039573504 [14,28,50] (.useD 2923009547086696222790331774883094803947798462468 [13,28,81] (.useD 137019230842563664839442995019942755126520939270 [7,28,97,98,112] (.useD 6272341823858654028941006368944872547729795 [7,27,28,35] (.useD 2923009547086696222790331774883094803947798462976 [14,28,82] (.useD 2090780602760587817778841161117760160284801 [7,19,28] (.useD 2923009503533211712891952138977491443877100453888 [28,108,112] (.useD 27129197060053937805913861706134452133986294105636 [7,13,28,35,97,110,116,120] (.fork 0 2 (.useD 2923004147829142595249867798910974310809378359828 [7,27,28,49,50] (.useD 2923004147829142595338303140467423838744955456020 [7,27,28,81,82] .stop)) (.useD 2923009503533211712901778288039319149671673298948 [28,81] (.useD 2923009503533211712891952138977491426284914409476 [28,49] .stop))))))))))))))))))),
  (22444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (23333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 696898292646695763701869587360348685484032 [28,108,112] .stop)))),
  (23334,(.useD 8769021671264342390930495338067766363063662608384 [52,112] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 9043047653077587059240852675013608455815586578432 [60,92,108,112] .stop)))),
  (23344,(.useD 8769021671264342390930495338067766362651370913792 [28,88] (.useD 8769021671264342390930495338067766310287129640960 [28,56] (.useD 274035009342351391262350646241379726523587773190 [7,28,97,98,108,112] (.useD 45674006143903366198315449796451555999788056706 [7,28,35,97,108,116,120] (.useD 45674006058832815032900040053500683557059707137 [7,28,35,57,98,105,108,113,116,120] (.useD 137019230838575860115794855856117088606270620041 [7,28,67,97,108,112] (.useD 137019230583364206619548626627478955210339091587 [7,28,67,89,98,105,108,112] (.useD 9043042078571831389991898623413245147751737655812 [7,28,89,90,105,106,108,112] (.useD 3105697208542536169767277806334267828604556608004 [7,28,51,83,99,108,113,114,116,120] (.useD 9043042078571831389972246325289589700978219876868 [7,28,57,58,105,106,108,112] (.useD 3105691720128219332129618535031867842579117736452 [7,27,28,107,108,113,114,116,120] .stop)))))))))))),
  (23444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (24444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (33333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (33334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (33344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (33444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (34444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (44444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (111111,(.useD 3014347780680072743436463522245086655845563957248 [28,112] .stop)),
  (111112,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111113,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111114,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111122,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111123,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop))]
lemma batch1_110_ok : checkBatch 1 batch1_110 = true := by decide +kernel
def batch1_132 : Batch := [
  (111124,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111133,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111134,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111144,(.useD 9043047523429942954800995677536340605167072378880 [28] .stop)),
  (111222,(.useD 2923009503530553256900382302509317346886886096896 [112] .stop)),
  (111223,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 697069098525920046095718241871827549896963 [7,13,22,52,92,112] (.useD 2090696871904726106472865812411990725935878 [7,11,30,51,54,58,60,92,112] (.useD 2090780607953518540298237764340272909549698 [7,13,30,54,60,86,92,102,108,112] (.useD 696984033126484194136935113230428477112579 [7,13,28,54,58,112] (.useD 8769016097098889862840480800213987504428331238924 [7,27,29,30,57,58,60,90,92,112] (.useD 8769016097098889862840480786157568520261627938316 [7,29,30,53,54,59,60,86,92,112] (.useD 696984022660129508120922825145790236737665 [7,27,29,30,46,54,58,60,112] (.useD 696898957260693656159806111321472863584385 [7,27,29,30,60,92,107,108,112] .stop)))))))))),
  (111224,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 2090779938187154744527027459008789468954625 [52,69,112] (.useD 2090952083678966072373833730005812144816902 [7,27,30,51,54,58,60,67,112] (.useD 3485005864083570795873043112812283567423881 [7,13,30,44,54,69,112] (.useD 8769021802953556085574331894535614699639128065548 [15,23,29,30,53,54,59,60,71,77,78,86,92,112] (.useD 2091207295454156776671291792514159491564294 [7,22,52,67,112] (.useD 2091207295454156776678320002006242849554438 [13,28,56,69,112] (.useD 8769024394540106023333989285851635589747212223232 [22,52,70,112] (.useD 8769024394540106023333989292879845081830576455680 [28,56,76,112] (.useD 8906029088005481039411553724842028132997691278860 [7,27,28,57,58,112] (.useD 2123619175204791189211502620723129394233731 [15,23,29,30,46,54,60,71,77,78,86,92,102,108,112] (.useD 3485005864083570795869529008066241891549961 [7,29,30,38,60,67,77,112] (.useD 8769032824707458330308407528388999064918629420056 [7,27,29,30,46,54,58,60,112] (.useD 696983363278990798332170018355082600398978 [15,30,54,56,67,77,112] (.useD 45672623323423401000517514281651559123084411525 [7,11,29,30,42,60,67,112] (.useD 45672623323423401000517514281651559123084460293 [7,13,27,28,44,69,112] (.useD 45672623323423401000517511938915061761965113989 [7,27,29,30,38,60,67,112] (.useD 7666648806984648461025039340190027040785161 [7,30,46,54,58,60,75,77,112] (.useD 3014347867792358675196632193153909245171535578116 [7,30,46,54,59,60,70,92,108,112] (.useD 182688401996005697223763935927464413773537870732 [7,13,27,28,43,44,75,112] (.useD 3014347867792358675196632193153909245171543901188 [15,27,30,43,46,55,58,60,71,75,78,90,92,106,108,112] (.useD 8769021802953556085574331894425798926325325696012 [15,23,27,30,51,54,58,60,71,75,78,86,90,92,112] (.useD 3014347867792358675196632193153909245171543966212 [15,28,44,55,59,71,76,112] (.useD 182688401996005697223763935927464413773537854476 [7,11,28,44,58,77,112] (.useD 182688401996005697223763935927464413773535773708 [7,27,28,43,44,54,75,77,112] (.useD 2123617181484491911884483459982248137245059 [15,30,54,58,60,71,75,77,78,86,90,92,112] .stop))))))))))))))))))))))))))),
  (111233,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 696984027852740803726789027484038170968194 [7,13,22,28,112] (.useD 696985362273350379323827561883933436051843 [7,11,26,28,112] (.useD 696985362273350379323827561883933436068099 [7,13,27,28,112] (.useD 696985362273350379323827561883933433971075 [7,22,27,28,112] .stop)))))),
  (111234,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 3484748642888544985489881221174080011550723 [13,28] (.useD 9043047654098371852441365647472189858966065579532 [7,27,29,30] .stop)))),
  (111244,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 3484748642888544985489881221174080011550723 [13,28] (.useD 9043047654098371852441365647472189858966065579532 [7,27,29,30] .stop)))),
  (111333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (111334,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 3105691633015933401003197190883266273364276215812 [13,28,69,112] (.useD 3105691676231793999962304674757307828438155985412 [7,51,52,112] (.useD 3105691633015933401003120419371642491918180483588 [7,52,97,112] (.useD 3105691633015933401003120424093720744411682308612 [11,58,67,97,112] (.useD 9317079211105953825141568466775458186658060633612 [15,30,46,54,58,60,71,112] (.useD 3105691676231793999962304674757307828438164308484 [11,51,56,112] (.useD 68509979946757978066165795880601426363596931075 [56,73,112] (.useD 68509979946757978066165795880601426363590688771 [52,69,112] (.useD 3105691676572055597695886370162335419775645123076 [11,26,106,112] (.useD 3105691676572055597695886370162335419775645188100 [13,28,108,112] (.useD 3105691676572055597695886370162335419775636800004 [7,22,102,112] .stop))))))))))))),
  (111344,(.useD 9043047523429942954800995663479921620997172823552 [14] (.useD 68508575346212646419013635453992318088484257923 [7,13,28,97,112] (.useD 68508575346212646419013635444841003645667393795 [7,11,28,97,112] (.useD 9043047654098371852441597747062456419570990188044 [11,26,49] (.useD 9043047654098371852441597747062456419570965218828 [7,22,49] (.useD 9043047654098371852441597747062456419570990383116 [13,28,49] (.useD 9043047654098371852471076194247939589731267051532 [13,28,81] (.useD 9043047654098371852471076194247939589731266856460 [11,26,81] (.useD 9043047654098371852471076194247939589731241887244 [7,22,81] .stop)))))))))),
  (111444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (112222,(.useD 2923009503530553256900305535719771817796861689856 [88] (.useD 2923009503530553256900305535719771800342114598912 [56] (.useD 2923003971900375819669635507075321895450474250240 [28,108,112] .stop)))),
  (112223,(.useD 697154163925355898056825804381702104105347 [7,22,52,112] (.useD 2923009503530553256900305535719771800342114598912 [56] (.useD 697155493072222082793912845541872557441411 [7,14,29,54,60,112] (.useD 9043047653085562434851178131786616242126583106584 [7,27,29,30,51,53,54,60,88,112] (.useD 3484748674043276990256119110061953386643843 [7,29,30,54,60,86,92,102,108,112] (.useD 696898292687260563566359886994720384106625 [7,30,46,54,58,60,92,108,112] (.useD 8769016097098889862840477173657889589418879682060 [7,29,30,45,46,60,78,92,108,112] (.useD 696984022660129508120922825145790236737665 [7,27,29,30,46,54,58,60,112] (.useD 696898957260693656159806111321472863584385 [7,27,29,30,60,92,107,108,112] .stop)))))))))),
  (112224,(.useD 8769024394540106023333988386240820603078200984320 [30,46,54,60,70,112] (.useD 2923009503530553256900305535719771800342114598912 [56] (.useD 2091209289174456053552019650507747918758662 [7,14,29,54,60,67,112] (.useD 8769021672293164863470973851826879020581356178456 [7,27,28,51,52,112] (.useD 8769024394540106023333988386240820602872055137024 [14,28,70,88] (.useD 2091207295454156776671291792514159491564294 [7,22,52,67,112] (.useD 8769024394540106023333989285851635589747212223232 [22,52,70,112] (.useD 8769024394540106023333988386240820603076602954496 [14,44,70,104] (.useD 2091207295454156775771680977527489681310470 [7,14,44,67,104] (.useD 6272856235093973645390953007707548196996233 [7,22,29,38,60,67,112] (.useD 2091207295454156775771680977527387407401734 [7,14,28,67,88] (.useD 8769021672293164863470972052605249047243333700632 [7,27,28,43,44,112] (.useD 8769032824699483449111296407034307143888875686936 [7,30,46,54,58,60,112] (.useD 2090779938187154744527027459008789468954625 [52,69,112] (.useD 2090779938187154744527027459008789202616321 [44,69,104] (.useD 2090779938187154744527027459008755111313409 [28,69,88] .stop))))))))))))))))),
  (112233,(.useD 696984027852743279606867597686036062306433 [7,22,28,88,112] (.useD 696984027852740823069602140755189372584065 [7,22,28,56,112] (.useD 697154163925355897607020396888298883203459 [7,14,28,88] (.useD 696898957261013044839876875267906388115585 [7,27,28,88,112] (.useD 697154163925350984532489483026605503758723 [7,14,28,56] (.useD 696898957261010588302611418337059698393217 [7,27,28,56,112] (.useD 696984027852423890926796833739602537775233 [7,22,28,110,112] (.useD 696984027852423890776861697908491035902081 [7,14,28,108,112] (.useD 696898957260693656159806111321472863584385 [7,27,28,107,108,112] .stop)))))))))),
  (112234,(.useD 3484748642888544985489881221174080005259651 [7,22] (.useD 3484748642888544985040075813680745499640195 [7,14] (.useD 2923009547089333909584563951726471719161308447236 [7,27,29,30] .stop)))),
  (112244,(.useD 3484748642888544985489881221174080005259651 [7,22] (.useD 3484748642888544985040075813680745499640195 [7,14] (.useD 2923009547089333909584563951726471719161308447236 [7,27,29,30] .stop)))),
  (112333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (112334,(.useD 2090952083678966071920514217766332890448646 [7,14,28,67,81,88] (.useD 8906040238374092622637244717479783254147981313542 [7,14,28,70,81,88] (.useD 3105691633015933401003120419371642491918180483588 [7,52,97,112] (.useD 3105691676231793999962304674757307828438155985412 [7,51,52,112] (.useD 8906040238374092622637244717479783254352529131014 [7,14,44,70,97,104] (.useD 2123619175326485588808487624372285360669446 [7,14,44,76,97,102,104] (.useD 2090952083678966071920514217766435164357382 [7,14,44,67,97,104] (.useD 3014353399425194567151298224827561161725306798596 [7,30,46,54,58,60,112] (.useD 9043047653587979455856080484425907303075876537094 [15,30,54,56,71,112] (.useD 2123619175326485588808487624372183086760710 [7,14,28,76,81,86,88] (.useD 9317084786292253948378136124863576725891538357272 [7,14,54,60,113,120] (.useD 2923004015118915645085378458523019467193669714436 [15,27,28,55,56,71,112] (.useD 3105691676572055597695886370162335419775636800004 [7,22,102,112] (.useD 707787328469295413603310696280258051604738 [7,14,28,44,75,77,112] (.useD 707787993042728486855124398393661147087106 [7,14,28,44,59,113,118,120] (.useD 707788657616161560106938100507064242569474 [7,27,28,43,44,112] (.useD 696984022701011239978283295964602908573954 [7,14,28,56,113,118] (.useD 68509979946757978066165795880601426363590688771 [52,69,112] .stop)))))))))))))))))))]
lemma batch1_132_ok : checkBatch 1 batch1_132 = true := by decide +kernel
def batch1_154 : Batch := [
  (112344,(.useD 3014353399422536111159728388359387047142914850820 [13,28,37,49,56] (.useD 3014353399422536111159728388359387047142914785796 [11,26,35,49,56] (.useD 9043053229284733792659685548923567000393875652620 [13,28,69,113,120] (.useD 9043053229284733792659685548923567000393875457548 [11,26,67,113,120] (.useD 9317079211106016132703870870651446259575788275224 [7,13,28,97,120] (.useD 9317079211106016132703870870541630486261985905688 [7,11,28,97,120] (.useD 2101668973888059956150552105031363551313921 [25,28,37,41,49,56] (.useD 9043053359953100382737520987170507879023057765900 [15,23,30,71,78,81,86,88] (.useD 2101668973888059956150552105035727238086657 [25,28,69,73,81,88] (.useD 3484748642888544985040075813680745499640195 [7,14] (.useD 20461023796158766295104133078207189684474104646680 [7,26,28,49,54,110,112] (.useD 2101668973888059956150552105035727238070401 [25,26,67,73,81,88] (.useD 9043047654098371852471076194247939589731241887244 [7,22,81] (.useD 2923004015461835697532975869853708711825460232708 [7,26,28,106,108,112] (.useD 9043047654098371852441597747062456419570965218828 [7,22,49] (.useD 20461023839712250805051643459421931661616036056088 [7,26,28,56,81,86,110,112] (.useD 2101668973888059956150552105031363551297665 [25,26,35,41,49,56] (.fork 1 5 (.useD 8769032822657788760807833311058133645419975214604 [7,30,49,54] (.useD 3014353399422536112437282508901899508430997094916 [7,30,56,113,118] .stop)) (.useD 20461023796158766295104133078207189684474104646680 [7,26,28,49,54,112] (.useD 20461023839712250805051643459421931661616036056088 [7,26,28,56,81,86,112] .stop))))))))))))))))))))),
  (112444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (113333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 9043047522409158161600714804668025762205979901952 [104] .stop)))),
  (113334,(.useD 3105691633015933401003119819631099167335807779332 [7,28,81,88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 3105691633015933401003120419371642491918180483588 [7,52,97,112] (.useD 9317079211105953825141568466775458186658060633612 [7,30,46,54,58,60,113,120] (.useD 3105691676231793999962304674757307828437090632196 [7,43,44,104] (.useD 3105691676231793999962304674757307828438155985412 [7,51,52,112] (.useD 3105691633015933401003119819631099167472172990980 [7,44,97,104] (.useD 3105691676231793999962304674757307828300725420548 [7,27,28,88] (.useD 3105691676572055597695886370162335419775636800004 [7,22,102,112] (.useD 3105691676572055597695886370162335419774571446788 [7,14,102,104] (.useD 68509979946757978066165795880601426363590688771 [52,69,112] (.useD 68509979946757978066165795880601426362791673859 [44,69,104] (.useD 68509979946757978066165795880601426260517765123 [28,69,88] (.useD 3105691676572055597695809603372789890685612392964 [7,14,86,88] .stop))))))))))))))),
  (113344,(.useD 3105691633015933401003119819631099167335807779332 [7,28,81,88] (.useD 3105691633015933401003119819631099149881060688388 [7,28,49,56] (.useD 3105691676231793999962304674757307810845978329604 [7,27,28,56] (.useD 3105691676231793999962304674757307828300725420548 [7,27,28,88] (.useD 9728134713904556927677185786129459136005226662174 [7,22,28,35,56,97,112] (.useD 9317084786292253457797353836537926900139476321804 [7,22,99,101,102,112] (.useD 205525726293865290387582411785326209544627470729 [7,28,97,104,112] (.useD 3105691633015933401003197186197793278642041717252 [7,22,67,112] (.useD 9043047654098371852471076194247939589731241887244 [7,22,81] (.useD 9043047654098371852471076194247939589728045827596 [7,14,73] (.useD 9043047654098371852441597747062456419567769159180 [7,14,41] (.useD 9043047654098371852441597747062456419570965218828 [7,22,49] (.useD 3014347813177043975732206758468541850369336033409 [7,26,28,57,104,112] (.useD 3014347813177043975734663295733998781216025755777 [7,26,28,89,104,112] (.useD 205527152502320193525537366710469265073429905801 [7,22,28,69,88,99,110,112] .stop)))))))))))))))),
  (113444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (114444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (122222,(.useD 8769015966422485597225631621242252546513255464960 [28,112] .stop)),
  (122223,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (122224,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (122233,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (122234,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (122244,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (122333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (122334,(.useD 8769021671264342390930495338067766363063662608384 [52,112] (.useD 8769021671264342390930495352124185347230365908992 [56,112] (.useD 2923009546749072311851059627573611251444482113536 [60,92,108,112] .stop)))),
  (122344,(.useD 8769021671256367026758737643405215898689438156288 [14,28] (.useD 2923009547086696222780505625821267080561039572996 [13,28,49] (.useD 2923009547086696222790331774883094803947798462468 [13,28,81] (.useD 8769038397852126069000630622323766517216724583948 [7,26,28,99,112] (.useD 8769038397852126069000630608267347533050021283340 [7,22,28,99,112] (.useD 8769010609024824235173749453083569013336842601738 [7,26,28,49,110,112] (.useD 8769010609024824235173749441369886526531256517898 [7,22,28,49,110,112] (.useD 8769032953326217658448203280993982951586456077836 [15,26,28,81,88] (.useD 8769032953326217658448203280993982951586431108620 [7,22,28,81,84] (.useD 8769010609024824235198314825738138321803739825418 [7,26,28,81,110,112] (.useD 8769010609024824235198314814024455834998153741578 [7,22,28,81,110,112] (.useD 8769032953326217658448203280993982899222214805004 [15,26,28,49,56] (.useD 8769032953326217658448203280993982899222189835788 [7,22,28,49,52] (.fork 1 5 (.useD 8769032822657788760807833311058133645419975214604 [7,30,49,60] (.useD 9043053229284733792689163996109050118189910853132 [11,26,56,113] (.useD 9043053229284733792689163996109050118189885883916 [7,22,52,113] .stop))) (.useD 8769010609024824235173749453083569013336842601738 [7,26,28,49,112] (.useD 8769010609024824235173749441369886526531256517898 [7,22,28,49,112] (.useD 8769010609024824235198314825738138321803739825418 [7,26,28,81,112] (.useD 8769010609024824235198314814024455834998153741578 [7,22,28,81,112] .stop))))))))))))))))))),
  (122444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (123333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 696898292646695763701869587360348685484032 [28,108,112] .stop)))),
  (123334,(.useD 8769021671264342390930495338067766363063662608384 [52,112] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 9043047653077587059240852675013608455815586578432 [60,92,108,112] .stop)))),
  (123344,(.useD 8769021671264342390930495338067766362651370913792 [28,88] (.useD 8769021671264342390930495338067766310287129640960 [28,56] (.useD 68511373998560116616933975575160643567870853123 [28,97,108,116,120] (.useD 3014347834870050059875193520459578695453084024961 [7,28,89,105,108,112] (.useD 3014347834870050059872736983194121764606394302593 [7,28,57,105,108,112] .stop)))))),
  (123444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (124444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop))))]
lemma batch1_154_ok : checkBatch 1 batch1_154 = true := by decide +kernel
def batch1_176 : Batch := [
  (133333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (133334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (133344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (133444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (134444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (144444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (222222,(.useD 8769015966422485597225631621242252546513255464960 [28,112] .stop)),
  (222223,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (222224,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (222233,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (222234,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (222244,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (222333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (222334,(.useD 2923009503530553256900304931293755481036433719808 [14] (.useD 8769038267175721807188504757056812546104427216908 [13,28,49,56] (.useD 8769038267175721807188504757056812546104427021836 [11,26,49,56] (.useD 8769016097098952170432493750975541081837329253900 [7,22,52,97,112] (.useD 8769038267175721807188504743000393561937698752012 [7,22,49,52] (.useD 8769016097106927534574540912699129252573184460300 [7,30,54,56,92,97,112] (.useD 8769021672293164863471205965693196164757121795596 [7,30,54,60,86,92,97,102,108,112] (.useD 8769016097098952170432493779088379050170760824332 [11,26,56,97,112] (.useD 8769016097098952170432493779088379050170761019404 [13,28,56,97,112] (.useD 8769021672289208329461819412099200900021763638796 [7,30,50,52,92,97,112] (.useD 707787328388165775341000188411529341714561 [7,27,29,30,49,54,58,60] (.useD 2923009547086696222790331774883094803947798462468 [13,28,81] (.useD 2923009547086696222790331774883094803947798397444 [11,26,81] (.useD 2923009547086696222790331774883094803947790074372 [7,22,81] (.useD 8769032822657913379765100522826535727439437761548 [7,30,46,54,58,60,112] (.useD 8769021672293164863471205979749615148923825096204 [7,30,58,60,90,92,97,106,108,112] (.useD 707787328388165775191065052580417839841409 [7,27,29,30,43,45,46,49,58,60] (.useD 707787328388165775189893684331737281233025 [7,29,30,45,46,49,54,60] .stop))))))))))))))))))),
  (222344,(.useD 2923009503530553256900304931293755481036433719808 [14] (.useD 2923009547086696222780505625821267080561039572996 [13,28,49] (.useD 2923009547086696222780505625821267080561039507972 [11,26,49] (.useD 2923009547086696222790331774883094803947798397444 [11,26,81] (.useD 2923009547086696222790331774883094803947798462468 [13,28,81] (.useD 2923015078722211341181749471434945819474581848580 [7,26,28,97,112] (.useD 2923009547086696222780505625821267080561031184900 [7,22,49] (.useD 2923015078722211341181749466749472824752347415044 [7,22,28,97,112] (.useD 2923009547086696222790331774883094803947790074372 [7,22,81] .stop)))))))))),
  (222444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (223333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 696898292646695763701869587360348685484032 [28,108,112] .stop)))),
  (223334,(.useD 2923009547086696222790331774883094803947790074372 [7,22,81] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 8769016097098952170432490152532281134752188663308 [7,28,46,54,81,112] (.useD 8769016096588466308670973843472783363566030915078 [7,26,54,60,81,88,112] (.useD 8769016097098952170432493750975541081837329253900 [7,22,52,97,112] (.useD 8769038267175721807188504743000393561937698752012 [7,22,49,52] (.useD 3014347824238894934495590816650251649094816760324 [7,30,54,60,86,92,97,102,108,112] (.useD 8769038267175721807188502943778763588599676274188 [7,30,46,49,54,60] (.useD 8769016096588466308670974743083598350439589971462 [7,30,50,60,89,92,97,112] (.useD 2923003971900396590144450515767612997248246481412 [7,14,54,60,89,97,120] (.useD 9043047654106471839343863921459631114572452660748 [7,28,46,78,108,112] (.useD 8951698226243987636219479759211545196240228713992 [7,26,28,81,88,108,112] (.useD 8769024459363959231266254555230418966612969457158 [7,30,46,54,58,60,89,105,112] (.useD 8951698226243987636219557725482177374494998529544 [7,30,50,60,92,97,108,112] (.useD 8951698226243987636219556526001090725601918191112 [7,30,42,60,92,97,104,112] (.useD 707787328388165775191065052580417839841409 [7,27,29,30,43,45,46,49,58,60] (.useD 707787328388165775341000188411529341714561 [7,27,29,30,49,54,58,60] (.useD 27037780988905152322561507217895424906093882771472 [7,30,58,60,88,97,106,108,112] (.useD 27037780988905152322561891051843152550993217194000 [7,26,28,46,89,104,112] (.useD 27037780988905152322561891051843152550994282547216 [7,26,28,54,89,105,106,108,112] .stop))))))))))))))))))))),
  (223344,(.useD 2923009547086696222790331774883094803947790074372 [7,22,81] (.useD 2923009547086696222780505625821267080561031184900 [7,22,49] (.useD 8769016097098952170432490152532281134339896968716 [7,14,28,81,88] (.useD 5937351098900706124201309929431302886473160786436 [7,26,28,81,88,112] (.useD 8769016097098952170403011705346797911815379027468 [7,14,28,49,56] (.useD 5937351098900706124191483780369475145631654806020 [7,26,28,49,56,112] (.useD 8769032691989422170759476305830441179470564099596 [7,22,52,97] (.useD 8906040172533504614985426166495006105682703483654 [7,22,28,57,97,116,120] (.useD 9043069824183303779888705763082031915882575693324 [7,22,28,97,110,116,120] (.useD 9043069824183303779888705763082031915879379633676 [7,14,28,97,108,118,120] (.useD 9043044800664665423730361906317576954115187114764 [7,26,28,56,97,112] (.useD 8769038267175721807188502943778763588187384579596 [7,14,25,28] (.useD 26855115453975359800597460307769741475363476932108 [7,26,28,88,97,116] (.useD 2923006759324734450363929769195314182094470578434 [7,14,28,88,97,102] (.useD 8860354438729238651912558076026380020664244503560 [7,26,28,57,88,113,116] (.useD 8769016097098889862870419834080324864543367235084 [7,14,28,89,105,108,113,118,120] (.useD 8860354438729238651912558076026380011936870958088 [7,26,28,56,89,113,116] (.useD 8769016097098889862840941386894841694383090566668 [7,14,28,57,105,108,113,118,120] (.useD 8906037384936335960918621115260200625661395698438 [7,30,46,54,58,60,89,97,120] (.useD 9591127364024977517859129509036577954131689539096 [7,26,28,97,106,108,114,116,120] (.useD 26307057915154595474726091965427713900458277406220 [7,14,28,56,97,118] (.useD 3014347824066084909816047462168626083092144095490 [7,26,28,57,105,106,108,112] (.useD 8769016096584447472789320613487512071371218944774 [7,14,28,56,89,105,113,118] (.useD 3014347824066084909820960536699539944785523540226 [7,26,28,89,105,106,108,112] (.useD 8769016096584447472804059837080253656451357278982 [7,14,28,57,88,105,113,118] .stop)))))))))))))))))))))))))),
  (223444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (224444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (233333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop))]
lemma batch1_176_ok : checkBatch 1 batch1_176 = true := by decide +kernel
def batch1_198 : Batch := [
  (233334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (233344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (233444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (234444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (244444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (333333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (333334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (333344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (333444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (334444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (344444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (444444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (1111111,(.useD 3014347780680072743436463522282268374369134838276 [7,29,30,60,92,112] .stop)),
  (1111112,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111113,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111114,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111122,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111123,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111124,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111133,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111134,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop)),
  (1111144,(.useD 3014347780680072743436385546566903213056667550212 [7,28] .stop))]
lemma batch1_198_ok : checkBatch 1 batch1_198 = true := by decide +kernel
def batch1_220 : Batch := [
  (1111222,(.useD 8769016097090852187303697345691595254928809068044 [7,112] .stop)),
  (1111223,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111224,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111233,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111234,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111244,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (1111334,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111344,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1111444,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112222,(.useD 8769016097090852187303467045322958667658735846924 [7,88] (.useD 8769016097090852187303467045322958615294494574092 [7,56] (.useD 8769010521904552553380261366293057662356671432204 [7,29,30,60,92,104,112] .stop)))),
  (1112223,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112224,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112233,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112234,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112244,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (1112334,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112344,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1112444,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1113333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 9043047522409158161600714804668025762205979901952 [104] .stop)))),
  (1113334,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop))]
lemma batch1_220_ok : checkBatch 1 batch1_220 = true := by decide +kernel
def batch1_242 : Batch := [
  (1113344,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1113444,(.useD 9043047523429942954800995663370105847683345483276 [7] .stop)),
  (1114444,(.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (1122222,(.useD 8769015966422485597225631621242252546513255464960 [28,112] .stop)),
  (1122223,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1122224,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1122233,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1122234,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1122244,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1122333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (1122334,(.useD 2923003971731574248798591187165610253966750351874 [7,14,28,52,112] (.useD 2923003971731574248798591187165467264678581338372 [7,13,28,52,112] (.useD 2923003971731563864204912500886679213376142377474 [7,14,28,108,112] (.useD 2923003971731563864204912500886536224087973363972 [7,13,28,108,112] (.useD 8769010520886426216190894370784854757583926461440 [14,28,56,112] (.useD 8769010520886426216190894370784282800431250407432 [13,28,56,112] (.useD 2923003971903055044848562711379279821128402600452 [7,28,52,59,112] (.useD 2923003971903055044848562716064752815850637033988 [7,27,28,56,112] (.useD 2923003971903034275661205338821417739947186651652 [7,27,28,107,108,112] .stop)))))))))),
  (1122344,(.useD 8769021671256367026758737643405215898689438156288 [14,28] (.useD 8769021671256367026758737643404357962960424075276 [13,28] (.useD 2923009547086696222780428254569099974532571136516 [15,23,27,28] .stop)))),
  (1122444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (1123333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 696898292646695763701869587360348685484032 [28,108,112] .stop)))),
  (1123334,(.useD 2923003971731574248803542947322607668674364014850 [7,28,52,88,112] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 2968675897899494193622104942273561003088603611394 [7,28,108,112] .stop)))),
  (1123344,(.useD 8769021671264342390930495338067766362651370913792 [28,88] (.useD 8769021671264342390930495338067766310287129640960 [28,56] (.useD 2968675897899494193622143625538605429787371602178 [7,28,108,112] .stop)))),
  (1123444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (1124444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (1133333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (1133334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (1133344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (1133444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop))]
lemma batch1_242_ok : checkBatch 1 batch1_242 = true := by decide +kernel
def batch1_264 : Batch := [
  (1134444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (1144444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (1222222,(.useD 8769015966422485597225631621242252546513255464960 [28,112] .stop)),
  (1222223,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1222224,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1222233,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1222234,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1222244,(.useD 2923009503530553256900304935979228475759733571584 [28] .stop)),
  (1222333,(.useD 9043047522409158161600714804668025762209175961600 [112] .stop)),
  (1222334,(.useD 2923009503530553256900304931293755481036433719808 [14] (.useD 8769010520886426216190894356727863816264530330632 [7,22,52,112] (.useD 8769016097094871021269020301611938054477896156684 [7,27,29,30,51,53,54,60,92,112] (.useD 8769016096078011606395150709421666994424209670918 [7,30,54,60,86,92,102,108,112] (.useD 8769010520891743125618925793191449602032866034696 [7,30,54,56,92,112] (.useD 8769016097098889862840480800213987504428331238924 [7,27,29,30,57,58,60,90,92,112] (.useD 2923003971560114223213607932212520769232551608836 [7,30,46,54,58,60,112] (.useD 2923003971903034275661205338821417739947186651652 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (1222344,(.useD 2923009503530553256900304931293755481036433719808 [14] (.useD 2923003971561433065971985941155532596483297706244 [7,13,22,28,112] (.useD 2923009547086696222780428259291178227026064638468 [7,27,29,30] .stop)))),
  (1222444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (1223333,(.useD 9043047522409158161600484504299389174939102740480 [88] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 696898292646695763701869587360348685484032 [28,108,112] .stop)))),
  (1223334,(.useD 8769010520886426216190894356727863816264530330632 [7,22,52,112] (.useD 9043047522409158161600484504299389122574861467648 [56] (.useD 8769010520886426216190893157246777167372515345416 [7,30,46,52,112] (.useD 8769016096753249041768483063619392771580764488712 [7,27,29,30,51,53,54,60,88,112] (.useD 2968675897729353010161635708180547468649723658498 [7,30,54,60,86,92,102,108,112] (.useD 2923003971562772677927623643416104170033367810564 [7,30,46,54,58,60,92,108,112] (.useD 8769016097098889862840477173657889589418879682060 [7,29,30,45,46,60,78,92,108,112] (.useD 2923003971903034275661205338821417739947186651652 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (1223344,(.useD 2923003971561433065976937701312673000479080382722 [7,22,28,88,112] (.useD 2923003971561433065972024626781759138785700937986 [7,22,28,56,112] (.useD 8769010521225358586567389628140725429927634339082 [7,14,28,54,88,112] (.useD 8769021671770747103543397076568097524372274774790 [7,27,29,30,88] (.useD 8769010520886426216171240859123121702731958780936 [7,14,28,56] (.useD 8769021671770747103543397076568097498190154138374 [7,27,29,30,56] (.useD 2923003971562772679195351614933394165569593410052 [7,22,28,110,112] (.useD 2923003971903034276928855943808618882084810916356 [7,14,28,108,112] (.useD 2923003971903034275661205338821417739947186651652 [7,27,28,107,108,112] .stop)))))))))),
  (1223444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (1224444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043047523430005258560578394373461380011174920192 [104] .stop)))),
  (1233333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (1233334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (1233344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (1233444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (1234444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop))))]
lemma batch1_264_ok : checkBatch 1 batch1_264 = true := by decide +kernel
def batch1_286 : Batch := [
  (1244444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (1333333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (1333334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (1333344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (1333444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (1334444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (1344444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (1444444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (2222222,(.useD 2923003928344253624244558842157532781228838715908 [7,29,30,60,91,92,112] (.useD 2923003928344253624244558842157532772501465170436 [7,29,30,59,60,92,112] (.useD 8769021541608785229881415191783091286656648675328 [28,108,112] .stop)))),
  (2222223,(.useD 8769015966422485597225397694207702218146566243852 [7,28] .stop)),
  (2222224,(.useD 8769015966422485597225397694207702218146566243852 [7,28] .stop)),
  (2222233,(.useD 8769015966422485597225397694207702218146566243852 [7,28] .stop)),
  (2222234,(.useD 8769015966422485597225397694207702218146566243852 [7,28] .stop)),
  (2222244,(.useD 8769015966422485597225397694207702218146566243852 [7,28] .stop)),
  (2222333,(.useD 8769016096070067394103184373233013798589455074828 [7,112] .stop)),
  (2222334,(.useD 2923009503530553256900304931257150223265157939716 [7] .stop)),
  (2222344,(.useD 2923009503530553256900304931257150223265157939716 [7] .stop)),
  (2222444,(.useD 2923009503531882484262303232642022891387950760194 [7,112] .stop)),
  (2223333,(.useD 8769016096070067394102954072864377211319381853708 [7,88] (.useD 8769016096070067394102954072864377158955140580876 [7,56] (.useD 8769021671256429338124456089645994366430137943564 [7,29,30,101,102,104,112] (.useD 696898292646695744359056545579477613166721 [7,43,44] (.useD 696898292646695744508991681410589115039873 [7,51,52] (.useD 696898292646695744508991681414952801812609 [7,83,84] (.useD 696898292646695744359056545583841299939457 [7,75,76] (.useD 696898297839309554230747978700436073889921 [7,25,26,28,105,106,108,112] .stop))))))))),
  (2223334,(.useD 2923009503530553256900304931257150223265157939716 [7] .stop)),
  (2223344,(.useD 2923009503530553256900304931257150223265157939716 [7] .stop)),
  (2223444,(.useD 2923009503531882484262303232642022891387950760194 [7,112] .stop))]
lemma batch1_286_ok : checkBatch 1 batch1_286 = true := by decide +kernel
def batch1_308 : Batch := [
  (2224444,(.useD 2923009503531882484262264849247250126842938556674 [7,88] (.useD 2923009503531882484262264849247250118115565011202 [7,56] (.useD 2923009503531882484262303232642022891387418083586 [7,104] .stop)))),
  (2233333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (2233334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (2233344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (2233444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (2234444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (2244444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (2333333,(.useD 3014347780339811145702959198092226170399112626176 [28,112] .stop)),
  (2333334,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (2333344,(.useD 9043047522409158161600482705077759148827718385664 [28] .stop)),
  (2333444,(.useD 9043047523430005258560578394373461380014370979840 [112] .stop)),
  (2334444,(.useD 9043047523430005258560348094004824792744297758720 [88] (.useD 9043047523430005258560348094004824740380056485888 [56] (.useD 9043041991459545455676543735704320722640763420672 [28,104,112] .stop)))),
  (2344444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (2444444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (3333333,(.useD 3014347780339811145702959198129407888922683507204 [7,29,30,60,92,112] .stop)),
  (3333334,(.useD 3014347780339811145702881222414042727610216219140 [7,28] .stop)),
  (3333344,(.useD 3014347780339811145702881222414042727610216219140 [7,28] .stop)),
  (3333444,(.useD 3014347823895954110315431311990958460359577502212 [7,112] .stop)),
  (3334444,(.useD 3014347823895954110315354545201412931269553095172 [7,88] (.useD 3014347823895954110315354545201412913814806004228 [7,56] (.useD 3014347823895954110315431311990958460358512148996 [7,104] .stop)))),
  (3344444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (3444444,(.useD 3014347780680093511356247061327371376334177632256 [28,112] .stop)),
  (4444444,(.useD 3014347780680093511356247061364553094857748513284 [7,29,30,60,92,112] .stop))]
lemma batch1_308_ok : checkBatch 1 batch1_308 = true := by decide +kernel
lemma complete1 : Complete 1 := by
  apply by_batches 1 [batch1_0,batch1_22,batch1_44,batch1_66,batch1_88,batch1_110,batch1_132,batch1_154,batch1_176,batch1_198,batch1_220,batch1_242,batch1_264,batch1_286,batch1_308]
  · decide +kernel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨batch1_0_ok,batch1_22_ok,batch1_44_ok,batch1_66_ok,batch1_88_ok,batch1_110_ok,batch1_132_ok,batch1_154_ok,batch1_176_ok,batch1_198_ok,batch1_220_ok,batch1_242_ok,batch1_264_ok,batch1_286_ok,batch1_308_ok⟩
end P.Cert


namespace P.Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def batch2_0 : Batch := [
  (0,(.useD 374190091757999293441832098528212471966854788743426 [7,29,30,60,92,112] .stop)),
  (1,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (2,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (3,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (4,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (11,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (12,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (13,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (14,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (22,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (23,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (24,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (33,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (34,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (44,(.useD 374190091757999293441832059540354789386198555099394 [7,28] .stop)),
  (111,(.useD 374190091779777364924138334585143247252573235740930 [7,112] .stop)),
  (112,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (113,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (114,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (122,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (123,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (124,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop))]
lemma batch2_0_ok : checkBatch 2 batch2_0 = true := by decide +kernel
def batch2_22 : Batch := [
  (133,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (134,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (144,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (222,(.useD 9043047523430004775585699707418059409770449731584 [112] .stop)),
  (223,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (224,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (233,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (234,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (244,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (333,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (334,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (344,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (444,(.useD 1122433260954624909849911475801068614946213771444998 [7,112] .stop)),
  (1111,(.useD 374190091779777364924138296201748474488028223537410 [7,88] (.useD 374190091779777364924138296201748474479300849991938 [7,56] (.useD 374190091779777364924138334585143247252572703064322 [7,104] .stop)))),
  (1112,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1113,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1114,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1122,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1123,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1124,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1133,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1134,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop))]
lemma batch2_22_ok : checkBatch 2 batch2_22 = true := by decide +kernel
def batch2_44 : Batch := [
  (1144,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1222,(.useD 9043047523430004775585699707418059409770449731584 [112] .stop)),
  (1223,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1224,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1233,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1234,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1244,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1333,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1334,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1344,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (1444,(.useD 1122433260954624909849911475801068614946213771444998 [7,112] .stop)),
  (2222,(.useD 9043047523430004775585469407049422822500376510464 [88] (.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 9043047523430004775585699707418059409767253671936 [104] .stop)))),
  (2223,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2224,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2233,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2234,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2244,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2333,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2334,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2344,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (2444,(.useD 1122433260954624909849911475801068614946213771444998 [7,112] .stop)),
  (3333,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop))]
lemma batch2_44_ok : checkBatch 2 batch2_44 = true := by decide +kernel
def batch2_66 : Batch := [
  (3334,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (3344,(.useD 1122570276667794455233660124959907870242591039652614 [7] .stop)),
  (3444,(.useD 1122433260954624909849911475801068614946213771444998 [7,112] .stop)),
  (4444,(.useD 1122433260954624909849911360650884296652578734834438 [7,88] (.useD 1122433260954624909849911360650884296626396614198022 [7,56] (.useD 1122433260954624909849911475801068614946212173415174 [7,104] .stop)))),
  (11111,(.useD 374190091758169434624658742459811453710560535805952 [28,112] .stop)),
  (11112,(.useD 374190091758339586192712890380164808552228145135616 [28,112] .stop)),
  (11113,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11114,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11122,(.useD 22836660152398994230984661302694908378788954112 [28,112] .stop)),
  (11123,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11124,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11133,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11134,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11144,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (11222,(.useD 9043047523430004775585699707418059409770449731584 [112] .stop)),
  (11223,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 45672623321434831485017290064343319118067335426 [7,28,52,59,112] (.useD 45672623321434831485017290064343319118071496962 [15,27,28,55,56,112] (.useD 22836659982247467058549407793015561053160882305 [7,27,28,107,108,112] .stop)))))),
  (11224,(.useD 68509980201969631562412021568324322186162651520 [52,70,112] (.useD 68509980201969631562412021568109838253909131267 [52,69,112] (.useD 374235763684511535684431998312127008703888755034120 [7,14,28,52,67,112] (.useD 374281435643342543691046737421803225770162020008832 [14,28,44,70,112] (.useD 374281435643002261486385153158805310165555207061511 [13,28,44,69,112] (.useD 3060019750574339226292395819362097462997919368448 [14,28,56,70,112] (.useD 68511341331453013901357129898789202699636228483 [22,52,67,112] (.useD 3060019750574339226292395819361811484421581340682 [13,28,56,69,112] (.useD 374190091768974739468439543180557887080032697942787 [7,14,28,44,67,112] (.useD 22838043059938201806632032636906088635798929408 [28,56,76,112] (.useD 1122570287819187964150685729693686199958699868521222 [15,27,28,55,56,67,112] (.useD 1122638784589968669847179749705020612047695994044809 [13,23,28,44,67,112] (.useD 1122570287819187964150685729693686199958699856036614 [15,23,28,52,59,67,112] (.useD 22836660067328443382481901625881769058653732994 [15,28,51,56,67,77,112] (.useD 1122661617809015607310806552665109136506213640618503 [13,23,28,44,71,78,112] (.useD 1122661617809100677861971948730858597533704322728836 [14,28,44,55,71,77,112] (.useD 68508575516359022176341553128965239818114072708 [13,28,46,54,56,67,73,112] (.useD 22836660067323251085623366789101924119507648642 [15,27,28,55,56,71,75,77,112] (.useD 22836660067323251085623366789173418763592155393 [15,27,28,55,56,71,75,78,112] (.useD 45672612347328498599188613358222191270148751745 [14,28,55,56,67,112] (.useD 374167255816778470351793759599525831467465321775362 [7,27,28,43,44,112] (.useD 374281435632623649296247191208952375566931079627270 [15,28,45,53,56,69,78,112] (.useD 374281435632623649296247191208952375566931079627524 [15,28,46,54,56,70,77,112] (.useD 45672655988542055892633903650326501566156177666 [15,28,55,56,71,77,78,88,108,112] (.useD 374372779571731513601050522984659697660672977634312 [15,28,51,56,71,75,77,78,83,99,112] .stop)))))))))))))))))))))))))),
  (11233,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 1122615945872213853056625571366792635795648052069384 [7,27,28,112] .stop)))),
  (11234,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 1122433269317918801685158330851992476815538394333958 [15,23,27,28,67] (.useD 748380182873800679526578548886050825496404158382724 [7,27,28,75,78,112] (.useD 748380182873800679526578548886050754001760073875973 [7,27,28,75,77,112] .stop)))))),
  (11244,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 2244866529542978301279672310113256515487756739298441 [7,27,28,35,67,112] (.useD 374144422630484375237497363515714220759890744344835 [7,27,28,67,97,112] (.useD 1122433267891197898360396013839488386094222909948675 [15,23,27,28,35,71,98,112] (.useD 1122433267891197898360403383451284756886762979115779 [15,23,27,28,67,98,112] (.useD 374144422630484375237492450441183306898197364900099 [7,27,28,35,97,112] (.useD 1122570273945875791847845813348966199136237178159882 [7,27,28,43,45,75,77,112] (.useD 1122570273945875791847845813348966485114813516186886 [7,27,28,43,46,75,78,112] (.useD 1122433267891453110136544825252595450928497571234566 [7,27,28,97,102,112] (.useD 1122501767483002518279791371287519681853694285021958 [15,23,27,28,39,71,107,108,112] .stop)))))))))))),
  (11333,(.useD 1122570276668304847630260497503015411656193308884992 [112] .stop)),
  (11334,(.useD 374144422641374065207737744432348104530679274963200 [14,28,82] (.useD 374144422641374065207737744432348104530679274962946 [13,28,81] (.useD 1122501768844131970386654649536534793643713103970688 [14,54,58,60,70,112] (.useD 1122501768844131970386654649536534793643713103970307 [13,53,57,60,69,112] (.useD 1122433260933019627620571911682105081489492459750148 [7,14,28,67,112] (.useD 1122501768811464878739135133101880899277238283846016 [14,60,70,98,112] (.useD 1496691857161195974714669358527950505534108687515909 [13,23,28,71,78,108,112] (.useD 1496691857161195974714669358527950505534108687516290 [14,23,28,71,77,108,112] (.useD 1122501768811464878739135133101880899277238283845635 [13,60,69,97,112] (.useD 374144422641374065207737744432348104530747457568770 [13,44,97] (.useD 3367299792555634938372644510677046647125107028362764 [7,11,28,67,112] (.useD 1122501768844131970386654649532993234954342977552771 [7,51,52,112] (.useD 1122501768844131970386654649532993234954342983795075 [11,51,56,112] (.useD 1122501768811464878739135133098339340587868163670403 [11,56,97,112] (.useD 374144419853610774208583208111015650629162276782340 [15,55,56,67,77,97,112] (.useD 1122501768811464878739135133098339340587868157428099 [7,52,97,112] (.useD 374144419875473911090639732902583832406475348689540 [7,11,44,78,97,102] (.useD 374144419875473911090639732902583760911831264182789 [7,11,44,77,97] (.useD 1122570273956424534837484276447613357506004992983428 [13,23,27,28,53,56,71,75,78,99,112] (.useD 1122570273956424534837484276447613357506004992983555 [14,23,27,28,54,56,71,75,77,99,112] (.useD 374144419875473911090639732902583760911728990274053 [7,11,28,77,81] (.useD 374144419875473911090639732902583832406373074780804 [7,11,28,78,81,86] (.useD 1122570275339332079196475050044239129013677398737670 [7,11,35,44] (.useD 1122570275339332079196475050044239129013575124828934 [7,11,19,28] (.useD 374190091801555426022484679177143965067213747028226 [15,23,27,28,71,75,77,78,108,112] (.useD 1122570276733383865879829700237818837539036510339462 [15,51,60,71,75,77,83,99,112] (.useD 374190091801555426022801572484396987835971859939458 [13,21,25,28,39,43,46,51,54,56,71,75,78,112] (.useD 374190091801555426022801572484396987835971859939585 [14,22,26,28,39,43,45,51,53,56,71,75,77,112] (.fork 0 4 (.useD 1122570275306920183747255661399352913828481316471558 [7,11,28] .stop) (.useD 374167255827582430308919803970055219965185428046082 [7,11,28,108,112] .stop)))))))))))))))))))))))))))))))]
lemma batch2_66_ok : checkBatch 2 batch2_66 = true := by decide +kernel
def batch2_88 : Batch := [
  (11344,(.useD 1122433263709808142481172285642404266738451545637248 [14,28,70,112] (.useD 1122433263709808142481172285642404266738451545636867 [13,28,69,112] (.useD 3367299784192855457771781041235761729952408483957772 [7,14,28,67,102,112] (.useD 5612166315859191725375300478664276601262088143440146 [7,11,28,51,67,112] (.useD 748288841787111111209058031211762384080998416564485 [7,13,28,67,97,112] (.useD 1122501771599060037974347336343688310633774952006022 [15,28,51,71,75,77,83,99,112] (.useD 1122433263709808173636877137643980180783807592448780 [7,11,28,67,97,112] (.useD 1122433263742475249704631640181175282138626532622720 [14,28,108,112] (.useD 2244866526755129924113186780729840770325434805094281 [7,11,28,67,102,112] (.useD 3367299795343224100508758289868218111912503853286930 [7,11,28,35,101,112] (.useD 1122433263710065363675247300493191825199932790326406 [14,28,51,67,112] (.useD 1122433263742475249704631640181175282138626532622339 [13,28,108,112] (.useD 1122433258188983939613516384012932789407147085628426 [7,11,28,49,77,112] (.useD 1122433258188983939613526210161994760119822013531400 [7,11,28,78,81,112] (.useD 3367299795343228088190873763212530432536217628378636 [7,28,67,109,110,112] (.useD 1122433258188983939613526210161994617130533844517898 [7,11,28,77,81,112] (.useD 2244866530936776838878923163327799786008290038744588 [7,11,28,97,102,106,112] (.useD 1122433258188983939613516384012932932396435254641928 [7,11,28,49,78,112] (.useD 374167257199686674132485586913068546508739405955201 [15,28,71,75,77,78,112] .stop)))))))))))))))))))),
  (11444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (12222,(.useD 9043047523430004775585469407049422822500376510464 [88] (.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 2923003971730244858543567827798117342715471495168 [28,108,112] .stop)))),
  (12223,(.useD 22836660067323210206367237210882793310305402880 [52,112] (.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 9043047654098433673225837577763642103376860348416 [60,92,108,112] .stop)))),
  (12224,(.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 68509980201969631562412021568324322186162651520 [52,70,112] (.useD 68509980201969631562412021568324322185363636608 [44,70,104] (.useD 68514129179830304004928874525889023855944679811 [7,28,44,67,112] (.useD 68514129179830304004929324331296517190450299267 [7,28,52,67,112] (.useD 68509980201969631562412021568109838253909131267 [52,69,112] (.useD 68509980201969631562412021568109838253110116355 [44,69,104] (.useD 68509980201969631562412021568109838150836207619 [28,69,88] (.useD 68509980201969631562412021568324322083089727872 [28,70,88] .stop)))))))))),
  (12233,(.useD 22836660067323210206367237210882793275947761664 [28,88] (.useD 22836660067323210203910699945425862429258039296 [28,56] (.useD 68509980201969631562470050007449651604441055232 [28,108,116,120] .stop)))),
  (12234,(.useD 22836660067323210203910699945425862429258039296 [28,56] (.useD 68509980201969631562412021568109838150836207619 [28,69,88] (.useD 22838053863903392111247304967254891377438261377 [7,28,44,99,112] (.useD 22838053863903392111247454902390722488940134529 [7,28,52,99,112] (.useD 68509980201969631562412021568324322083089727872 [28,70,88] (.useD 68509947534862528846777154536159401274943521155 [7,27,28] (.useD 68511406665651885830908485486259909212944564227 [21,28,52,69,112] (.useD 68511406665651885830908485486259909212145549315 [13,28,44,69,120] (.useD 68511406665651885830908485486259909212145549696 [14,28,44,70,120] (.useD 68511406665651885830908485486259909212944564608 [22,28,52,70,112] (.fork 0 3 (.fork 0 4 (.fork 0 5 (.useD 3060019750574308072511243099239339992106930439428 [7,28,44,70,112] (.useD 3060019750574308072511243698979883316552937932036 [7,28,52,70,112] (.useD 3060019750574308072511243698979597337976599904778 [7,28,52,69,112] (.useD 3060019750574308072511243099239054013530592412170 [7,28,44,69,112] .stop)))) (.fork 1 5 (.useD 3197035660256951265395682823460069409723664107028 [7,22,28,52,69,83,112] (.useD 3197035660256951265395682823460069409720468047380 [7,14,28,44,69,75,104] (.useD 68511373998544661420815993002297595762390909312 [30,60,70,112] (.useD 2923004015456539554737116202908242491550415847940 [7,22,28,52,84,101,102,108,112] (.useD 2923004015456539554737115603167699167104408355332 [7,14,28,44,76,101,102,112] .stop))))) (.fork 2 5 (.fork 2 6 (.useD 3197035616020181744889210657097006441979613282820 [7,28,44,112] (.useD 3197035616020181744889211256837549766425620775428 [7,28,52,112] .stop)) (.useD 5846007300922315570921863189176671866197005959425 [7,28,44,70,91,112] (.useD 5846007300922315570921863339111807697308507832577 [7,28,52,70,91,112] (.useD 5846007300922315570921863339111807697308507832450 [7,28,52,69,91,112] (.useD 5846007300922315570921863189176671866197005959298 [7,28,44,69,91,112] (.fork 4 6 (.useD 5846007300922315570921863189176671866197005959425 [7,28,44,70,112] (.useD 5846007300922315570921863339111807697308507832577 [7,28,52,70,112] (.useD 5846007300922315570921863339111807697308507832450 [7,28,52,69,112] (.useD 5846007300922315570921863189176671866197005959298 [7,28,44,69,112] .stop)))) (.useD 68509979946757978066165799422374599562891411840 [28,70] (.useD 68509979946757978066165799422374599562891411459 [28,69] .stop)))))))) (.useD 3060019880732313419770205373979694989195654464772 [7,22,28,70,108,112] (.useD 3060019880732313419770205373979694989195121788164 [7,14,28,70,108,112] (.useD 3060019880732313419770205373979694989195121787402 [7,13,28,69,108,112] (.useD 3060019880732313419770205373979694989195654464010 [7,21,28,69,108,112] .stop))))))) (.useD 68509947534862528846777154536159401274943521155 [7,28] .stop)) (.useD 68509947534862528846777154536159401274943521155 [7,28] .stop))))))))))))),
  (12244,(.useD 68511341331453013901299554806630055882117923203 [14,28,67,88] (.useD 1122570285096418573835626546924930547887577403327238 [15,23,27,28,67,88] (.useD 6239674716755945822160473548963283548029312 [14,28,56,98] (.useD 1122570285096418573835626546924930547861395282690822 [15,23,27,28,35,56] (.useD 15931431031607192199999180840018350417577490 [7,28,67,88,97,112] (.useD 1122433302444933846181535467928445933269869782632746 [7,13,28,35,56,69,97,112] (.useD 6272339830138354809189107035791159774461955 [28,97,108,112] (.useD 6272339830138354809189107035791159774462336 [28,98,108,112] (.useD 374144422630399969340889746697888266403182865891715 [7,28,35,67,112] (.useD 68509980201969631562412021568109825059775889411 [28,37,56] (.useD 68509980201969631562412021568324308992029409664 [28,38,56] (.useD 68509980201969631562412021568109838150836207619 [28,69,88] (.useD 68509980201969631562412021568324322083089727872 [28,70,88] (.useD 5846007301010055167715127462031887463470808123009 [7,28,38,70,90,108,112] (.useD 5846007301010055167715127462031244011674047561869 [7,28,37,69,89,108,112] (.useD 2090779938187154744528208050066556928933888 [28,100,112] (.useD 2123617197183076944664613166142953533571846 [7,27,28,108,112] (.useD 3517415781266743714406686496241577382477830 [21,28,49,56,69,81,97,112] (.useD 15996254822505630977288953699356402541332748 [7,28,51,67,82,88,98,112] (.useD 3517415781266743714406686496241577382478592 [22,28,50,56,70,82,98,112] (.fork 4 6 (.useD 8769010565120454202668601312543954719735531372552 [28,37,69,108,112] (.useD 8769010565120454202668601312544526676888207426560 [28,38,70,108,112] .stop)) (.useD 68509947534862528846777154535944930536829534211 [28,69] (.useD 68509947534862528846777154536159414469083054464 [28,70] .stop)))))))))))))))))))))))),
  (12333,(.useD 1122570276668304847630260497503015411656193308884992 [112] .stop)),
  (12334,(.useD 1122570279521232243049189610332035640888277826896646 [15,44,71,97,104] (.useD 1122433269317918801687059922809213503948778658431750 [15,28,67,113,114,120] (.useD 1122501768811464878739135133098339340587868157428099 [7,52,97,112] (.useD 1122570279521232243049189610332035640888073279079174 [15,28,71,81,88] (.useD 2101668973888059956150552105035727238086784 [14,28,70,74,76,82] (.useD 2101668973888059956150552105035727238086657 [13,28,69,73,76,81] (.useD 1122570279586566426344228644108037361986636731219974 [13,53,57,60,69,113,116,120] (.useD 1122570279586566426344228644108037361986636731220736 [14,54,58,60,70,114,116,120] (.useD 707787323236116842555116301822783303729281 [7,27,28,108,112] (.useD 68509979946757978066165799422374586471025787267 [7,35,44] (.useD 2101668973888059956150552105035761329389696 [14,44,70,74,76,98] (.useD 2101668973888059956150552105035761329389569 [13,44,69,73,76,97] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 374212927764894597770720926665547056211032654544900 [28,52,69,108,112] (.useD 374212927764894597770720926665547342189608992571904 [28,52,70,108,112] (.useD 374190091801725567206578954366176725295239851458946 [7,28,49,52,70,112] (.useD 374190091801725567206578954366176653800595766952195 [7,28,49,52,69,112] (.fork 0 4 (.useD 68509947534862528846777154536159401274943521155 [7,28] .stop) (.useD 707787323236116842555116301822783303729281 [7,28,108,112] .stop)))))))))))))))))))),
  (12344,(.useD 748288841797999482336527693855691075743614022762756 [7,13,28,67,88,97,112] (.useD 1122433272105511951503372960220706863440136778121990 [15,28,51,71,83,99,113,114,120] (.useD 1122433269317918770533263916319776308176113614553094 [13,28,69,113,120] (.useD 1122433260955139383395689942247089131037698992310558 [7,14,28,67,97,104,112] (.useD 1122433269317918832844673620322928136266825708176920 [7,11,28,67,97,120] (.useD 1122433269317918770533263916319776308176113614553856 [14,28,70,114,120] (.useD 2123619190903376222441409851466079424053638 [15,28,39,49,56,71,101,108,112] (.useD 374190094567540655925194308423441720370697424896258 [15,28,39,71,99,101,102,113,120] (.useD 2123619190903376222441410065950011677573891 [15,28,39,49,54,56,71,102,108,112] (.useD 2123619190903376222441409851479170484371846 [15,28,55,69,81,88,108,112] (.useD 2123619190903376222441410065963102737892099 [15,28,55,70,81,88,108,112] (.useD 718677028784198556371578540879101957275906 [7,27,28,51,57,107,113,118,120] (.useD 2156031086352602980698092651927542475883270 [7,27,28,75,81,86,88] (.useD 718677028784203469446109454736431649947906 [7,27,28,56,83,89,107,113,118] (.useD 1122433272105511951505274436121049639888152218928646 [15,28,39,51,71,99,102,113,114,120] (.useD 718761434761930879186694890855355048296705 [15,28,55,71,78,102,107,108,112] (.useD 718761434761930879186694819360710963789954 [15,28,55,71,77,101,107,108,112] (.useD 1122433272105511951505289175344642381473232357262854 [15,28,71,83,99,102,113,114,120] (.useD 1122433272105511951505274436121049210920287711888140 [15,28,39,51,71,99,101,113,120] (.useD 696984027852428823191835320112350110957698 [7,14,28,56,83,99,101,112] (.useD 374144419908054623890756779357734859738998410134149 [7,27,28,108,112] (.useD 707787993002166143526718893137724593684738 [7,14,22,26,28,67,88] (.fork 0 4 (.useD 1122570279521232243049189610332035640861891158442758 [15,28,39,56] (.useD 1122570279521232243049189610332035640888073279079174 [15,28,71,88] .stop)) (.useD 718677028784203469446109454736431649947906 [7,28,56,83,89,107,113,118] (.useD 718677028784198556371578540879101957275906 [7,28,51,57,91,107,113,118,120] .stop)))))))))))))))))))))))))),
  (12444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (13333,(.useD 1122570276668304847630260382352831093362558272274432 [88] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 1122570276668304847630260497503015411656191710855168 [104] .stop)))),
  (13334,(.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 1122433263720781589392359537231965924846415990784258 [7,28,67,88,112] (.useD 1122433263720781589392359575615360697610960470311170 [7,28,67,104,112] (.useD 1122570276733639062079080566431105085624254663328512 [44,70,104] (.useD 1122570276733639062079080566431105085624256261358336 [52,70,112] (.useD 1122570276733639062079080566431104656656391754317830 [52,69,112] (.useD 1122570276733639062079080566431104656656390156288006 [44,69,104] (.useD 1122570276733639062079080566431104656656185608470534 [28,69,88] (.useD 1122570276733639062079080566431105085624050115511040 [28,70,88] .stop)))))))))),
  (13344,(.useD 1122501768811464878739135132648533933094431377899907 [7,28,81,88] (.useD 1122501768811464878739135132648533933081340317581699 [7,28,49,56] (.useD 3367299792556141343087143917885343831055314570019596 [7,28,83,88,99,101,112] (.useD 3367299784193361893638145617549429788320585167766290 [7,28,51,56,97,112] (.useD 748311677750278807352902408151502479138337580941698 [7,28,97,98,104,112] (.useD 2244866526755383142046361640339800064424777110094607 [7,28,51,97,104,112] (.useD 3367299792556141343085227702761408741990083497919238 [7,28,59,83,88,99,112] (.useD 1122433260976744561772719381963845723095132820013572 [7,27,28,57,88,113,116] (.useD 1122433263709808173636869710003744470191008057967372 [7,28,67,97,104,112] (.useD 1122433263710065348099322260090912407515849400877830 [7,28,56,97,102] (.useD 1122433260976744561772719381963845723086405446468100 [7,27,28,56,89,113,116] (.useD 374144422630484359660604312028791652656662903275649 [7,28,89,99,101,102,105,113,120] (.useD 3367299795343224100508773029091811282491836777728262 [7,28,83,98,104,112] (.useD 3367299792556141343085227702761408741963901377282822 [7,28,51,56,91,99,112] (.useD 1122501771599313240331604467134725861492905878799107 [7,28,57,89,99,102,105,113,120] (.useD 1122433260955136641857838535432754834555646769168898 [7,28,70,89,104,112] (.useD 1122433266508374749593910020231311485381617295327748 [7,28,43,51,75,83,99,104,112] (.useD 1122433260955136641857838535432754691566358600155396 [7,28,69,89,104,112] (.useD 1122433260955136641857833622358223777704665220710660 [7,28,57,69,104,112] (.useD 1122433267891453094559654249641028802817620910850441 [7,28,59,91,97,120] (.useD 1122433260955136641857833622358223920693953389724162 [7,28,57,70,104,112] (.useD 1122433269317918770533263916319776308176113614553856 [28,58,70,90,106,114,120] (.useD 1122433269317918770533263916319776308176113614553094 [28,57,69,89,105,113,120] .stop)))))))))))))))))))))))),
  (13444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (14444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop)))),
  (22222,(.useD 8860354330003705023179360163207369464876600721408 [28,112] .stop)),
  (22223,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (22224,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (22233,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (22234,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop))]
lemma batch2_88_ok : checkBatch 2 batch2_88 = true := by decide +kernel
def batch2_110 : Batch := [
  (22244,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (22333,(.useD 374235763684422414777252599205294874338082250833920 [28,112] .stop)),
  (22334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 68509980201954176366294042537019963750809124864 [60,92,108,112] .stop)))),
  (22344,(.useD 2090780602760590293657739140261990593740928 [14,28,82] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760587837120473683331143904018560 [14,28,50] (.useD 2090780602760587837120473683331143904018433 [13,28,49] (.useD 68518245494540165317644629306521171394033763846 [7,14,28,67,81,98,112] (.useD 6239674701180005984052842323183541711585664 [14,28,56,98] (.useD 4856681426766699733727608799506188166267011 [7,13,28,67,97,120] (.useD 6239674701180005984052842323183541711585283 [13,28,56,97] (.useD 1122570285096418542683746871616307120807050641244928 [14,28,98,108,116,120] (.useD 2090696871904733534116642867223422266556806 [7,27,28,67,97,112] (.useD 68511373743332887180850095575938678116952621443 [7,27,28,35] (.useD 2090696871904733534116643081707354520077059 [7,27,28,67,98,112] (.useD 1122433272040688161097431182170750558379627019175436 [7,28,97,98,112] (.useD 2923004015459198011996568148899099940000427540996 [7,27,28,49,50,112] (.useD 2923004015459198012016220447022755386773945319940 [7,27,28,81,82,112] (.useD 68509979946757978066165799422374586368751878531 [7,19,28] (.useD 8769016227759342909531258932956906063115770530840 [7,14,28,35,37,38,49] (.useD 3484577182902249743045975839753757945528450 [7,13,28,35,97,110] .stop))))))))))))))))))),
  (22444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (23333,(.useD 1122570276668304847630260382352831093362558272274432 [88] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (23334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888552412676769751113539879223296 [44,104] .stop))))),
  (23344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 3367299792556141343090946868793502115311282798396940 [7,28,97,98,108,112] (.useD 1122501772992854619042419023191306124426007107649926 [7,28,35,97,108,116,120] (.useD 1122501772992854619042419023191306338909939361170179 [7,28,35,98,108,113,116,120] (.useD 1122433266486599346954739188573555898717331387417100 [7,28,67,97,108,112] (.useD 1122501771599060037977206919813082177974102548120707 [7,28,67,98,108,112] (.useD 1122433263742731131287394707172879930746448149315842 [7,28,89,90,105,106,108,112] (.useD 1122501772992854619041468285241134950685931640766851 [7,28,51,83,99,108,113,114,116,120] (.useD 1122433263742731131287384881023818103023061390426370 [7,28,57,58,105,106,108,112] (.useD 374144421258380785643330842885270510960283152842881 [7,27,28,107,108,113,114,116,120] .stop)))))))))))),
  (23444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (24444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop)))),
  (33333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (33334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (33344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (33444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (34444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (44444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (111111,(.useD 374190091758169434624658742459811453710560535805952 [28,112] .stop)),
  (111112,(.useD 374190091758339586192712890380164808552228145135616 [28,112] .stop)),
  (111113,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (111114,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (111122,(.useD 22836660152398994230984661302694908378788954112 [28,112] .stop)),
  (111123,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop))]
lemma batch2_110_ok : checkBatch 2 batch2_110 = true := by decide +kernel
def batch2_132 : Batch := [
  (111124,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (111133,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (111134,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (111144,(.useD 1122570276668304878782140056761843705430235500609536 [28] .stop)),
  (111222,(.useD 9043047523430004775585699707418059409770449731584 [112] .stop)),
  (111223,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 2945839934984356398695016959195999122090532880513 [7,22,52,112] (.useD 374327107558791569319669955847741193132858568475656 [7,27,29,30,51,53,54,60,112] (.useD 3288379381584080052740756705279539529567235736068 [7,29,30,54,60,86,92,102,108,112] (.useD 374327107558791569319669955847741193132858580960264 [7,11,29,30,51,57,58,60,112] (.useD 2945839934984356398695016960367367370771099828225 [13,28,56,112] (.useD 68508586575556756232697459433553031162098696835 [7,30,46,54,58,60,112] (.useD 3014347824236236478503944222800371483015345406468 [7,27,29,30,57,58,60,90,92,112] (.useD 22836659982247467058549407793015561053160882305 [7,27,29,30,60,92,107,108,112] .stop)))))))))),
  (111224,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 3288379381924383187581325160079017340444181070356 [7,13,22,28,52,69,112] (.useD 374190091779947506189362229150562285544973619233284 [7,27,28,51,52,112] (.useD 374235763705945305801042384913518721849246848516358 [7,13,28,44,54,69,112] (.useD 3060019750574339226292395807648128997615982609674 [7,22,52,67,112] (.useD 3060019750574339226292395819361811484421581340682 [13,28,56,69,112] (.useD 22838043059938201806632031465537839955238224000 [22,52,70,112] (.useD 3014347824236257247691378357425412610278436241924 [15,28,54,56,71,77,78,112] (.useD 1122570276734149548180413192715996748872615423313420 [7,27,28,57,58,112] (.useD 707872398979579097155702470637619093995648 [30,46,54,60,70,92,108,112] (.useD 374235763705945305801042384908833248854524614017798 [7,22,29,38,60,67,112] (.useD 3197035529588522367755313453301654716716152848912 [15,30,54,56,67,73,112] (.useD 374167255816778470351793759599525831467465321775362 [7,27,28,43,44,112] (.useD 68511374253787590392671506454558640906117939974 [7,30,46,54,58,60,112] (.useD 374281435632623649296247191208915484330583465820682 [7,28,45,52,57,69,112] .stop)))))))))))))))),
  (111233,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 1122615945872213853056625571371514714048141545571336 [7,27,28,112] .stop)))),
  (111234,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 1122570276733639093230960241746811630057134997209862 [7,27,29,30] .stop)))),
  (111244,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 696898962534120153412661619386576258777218 [7,13,22,28,69,112] (.useD 1122433259561085524981090539100483260138050784690950 [7,27,28,112] (.useD 707787993042411593697824669402364093956225 [15,22,28,71,77,78,112] (.useD 696898962534120153411490251137895700152578 [7,22,28,67,112] .stop)))))),
  (111333,(.useD 1122570276668304847630260497503015411656193308884992 [112] .stop)),
  (111334,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 374144422641374065207737744432348104530679274962946 [13,28,81] (.useD 1122501768844131970386654649536534793643713103970307 [13,53,57,60,69,112] (.useD 374144422641374065207737744432348104530679274930434 [11,26,81] (.useD 1122501768844131970386654649536534793643713103921539 [11,51,57,58,67,112] (.useD 1122501768811464878739135133098339340587868157428099 [7,52,97,112] (.useD 1122501768844131970386654649532993234954342977552771 [7,51,52,112] (.useD 1122501768811464878739135133101880899277238283845635 [13,60,69,97,112] (.useD 1122501768811464878739135133101880899277238283796867 [11,58,67,97,112] (.useD 374167257210575045259957705944327487772082426626177 [15,30,46,54,58,60,71,112] (.useD 1496691857161195974714669358527950505534108687515909 [13,23,28,71,78,108,112] (.useD 1122501768844131970386654649532993234954342983795075 [11,51,56,112] (.useD 374144422641374065207737744432348104530679270768898 [7,22,81] (.useD 1122501768844131970386654649533020688897671434387459 [13,53,56,112] (.useD 1122501768844131985962594487640651914677413270782339 [11,58,90,97,106,112] (.useD 374144422641374065207737744432348104530747453374722 [7,38,97] (.useD 1122524604807130870151296044370191465405674703356420 [7,22,38,51,53,67,112] (.useD 1496691857161195974714669358527932059915934884725383 [11,23,26,28,71,77,106,108,112] (.useD 374167255827667506092946897271864276051562900504578 [13,28,56,73,88,97,104,112] (.useD 1496691857161195974714669358527932059915934884774151 [13,23,27,28,71,75,108,112] (.useD 1496691857161195974714669358527932202905223047496581 [7,22,27,28,75,78,102,108,112] (.useD 1496691857161195974714669358527932059915934878483079 [7,22,27,28,75,77,102,108,112] (.useD 1496691857161195974714669358527932202905223053738885 [11,23,26,28,71,78,106,108,112] .stop)))))))))))))))))))))))),
  (111344,(.useD 1122570276668304878782140056754815495938150550831872 [14] (.useD 1122433263709808142481172285642404266738451545636867 [13,28,69,112] (.useD 1122433263709808142481172285642404266738451545588099 [11,26,67,112] (.useD 1122433263709808142481172285638890161992409869762947 [7,22,67,112] (.useD 374167257210575045259957705943146968208959051153665 [7,22,99,102,112] (.useD 374167257210575045259957705943146968208959053234433 [11,26,99,106,112] (.useD 374144422641374065207732831357817190668985895485698 [11,26,49] (.useD 374144422641374065207732831357817190668985891324162 [7,22,49] (.useD 374144422641374065207732831357817190668985895518210 [13,28,49] (.useD 374144422641374065207737744432348104530679274962946 [13,28,81] (.useD 374144422641374065207737744432348104530679274930434 [11,26,81] (.useD 374144422641374065207737744432348104530679270768898 [7,22,81] (.useD 374144419875388835306290814026121581222849499136258 [15,23,27,28,71,75,77,78,108,112] (.useD 1122524603424138255200891948354409941400619763974405 [7,13,21,27,28,97,110,112] (.useD 1122501766099926156773675374906315263391649484587786 [7,11,28,45,77,97,108,112] (.useD 748334512352148223856582460879481745300016425124099 [13,23,27,28,39,51,71,83,99,101,110,112] (.fork 1 5 (.useD 3367436819354859727993448102781761790161485264158726 [13,28,97,112] (.useD 3367436819354859727993448102781761790161485264061190 [11,26,97,112] (.useD 3367436819354859727993448102781761790161485251576582 [7,22,97,112] .stop))) (.useD 9353610479898669237668131759085497868643750107648596 [7,13,27,28,51,67,97,112] (.useD 374167257210575045259957705943146896714314968727682 [11,26,99,105,112] (.useD 374167257210575045259957705943146896714314966646914 [7,22,99,101,112] (.useD 14591632387161636265204689788544064359415689637826400 [7,13,21,25,28,67,97,112] .stop)))))))))))))))))))))),
  (111444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (112222,(.useD 9043047523430004775585469407049422822500376510464 [88] (.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 2923003971730244858543567827798117342715471495168 [28,108,112] .stop)))),
  (112223,(.useD 2945839934899285847529601251943815713569007288449 [7,22,28,52,112] (.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 2945839934899285847529601102008679882457505415297 [7,28,46,54,112] (.useD 91344549489354856804305622811696398309380915716 [7,27,29,30,51,53,54,60,112] (.useD 3014347824236236397374304596943580419307610439938 [7,29,30,45,46,60,78,92,108,112] (.useD 3014347823895933342395647777631040222740617429508 [7,27,29,30,60,92,107,108,112] .stop))))))),
  (112224,(.useD 22838043059938201806631881530402008843736350848 [30,46,54,60,70,112] (.useD 9043047523430004775585469407049422770136135237632 [56] (.useD 22836660067323291650442574092514266658092646658 [7,27,28,51,52,112] (.useD 22838043059938201806631881530402008809378709632 [14,28,70,88] (.useD 3014347824066105679637229535081613922333177807110 [7,28,44,54,69,112] (.useD 22838043059938201806632031465537839955238224000 [22,52,70,112] (.useD 22838043059938201806631881530402008843470012544 [14,44,70,104] (.useD 3014347824066105679637229834951885584556181553414 [7,28,46,52,69,112] (.useD 3060019750574339226292394308296770686499365848330 [7,14,44,67,104] (.useD 3060019750574339226292395807648128997615982609674 [7,22,52,67,112] (.useD 45672623066223097490520453227995921433590038915 [7,22,29,38,60,67,112] (.useD 3060019750574339226292394308296770686294818030858 [7,14,28,67,88] (.useD 45672623066223097490520453227995921433323700611 [7,14,29,38,60,67,104,112] (.useD 22836660067323291650442424157378435546590773506 [7,27,28,43,44,112] (.useD 8906031875594705235925478836215619379486534075916 [7,30,46,54,58,60,112] (.useD 3014347824236246781968022266320936312472380506374 [7,22,28,52,69,112] (.useD 3014347824236246781968021666580392988025840337158 [7,14,28,44,69,104,112] (.useD 3014347824236246781968021666580392987957657731334 [7,14,28,44,69,88,112] .stop))))))))))))))))))),
  (112233,(.useD 22836659982252659038476099685536676193308262529 [7,22] (.useD 2945839934984356398695016359455455797507893837953 [7,14,28,88] (.useD 137016475742350625905256579020016816022655943301 [7,27,28,54,58,88,112] (.useD 2945839934984356398692559822189998866661204115585 [7,14,28,56] (.useD 137016475742340241940413049321877045503141692037 [7,27,28,56,112] (.useD 22836659982247467058549407793015561053160882305 [7,27,28,107,108,112] (.useD 3197035529248240163093883337790823660888321688068 [7,14,28,108,112] .stop)))))))),
  (112234,(.useD 22836659982252659038476099685536676193308262529 [7,22] (.useD 68509980201969752306131696848733490820050633091 [7,27,29,30] (.useD 22836659982252659038475949750400845081806389377 [7,14] .stop)))),
  (112244,(.useD 22838043059938201806631881530402008809378709632 [14,28,70,88] (.useD 22838043059938201806631881530402004445691936896 [14,28,38,56] (.useD 2123619190903383592053206436742448667525894 [7,27,28,81,88] (.useD 2123619190903376222441410065936817538040582 [7,27,28,49,56] (.useD 2123619190903376222441410065949908598358790 [7,27,28,57,89,113,120] (.useD 68511373998560238311392047318260796593375641987 [15,22,28,71,88] (.useD 2079976642884274537857307177132491813191938 [7,27,28,97,112] (.useD 3060019750574339226292394308296770660112697394442 [7,14,28,35,56] (.useD 3060019750574339226292394308296770686294818030858 [7,14,28,67,88] (.useD 68511373998560238311392047318260783502315323779 [15,22,28,39,56] (.useD 2923004015118936575254536515466809391732983268360 [7,22,28,110,112] (.useD 2923004015118936575254535315985722742840968283144 [7,14,28,108,112] (.useD 2123617197183076944664613166142953533571846 [7,27,28,108,112] (.useD 3014347824406387884298852481344216462826691232006 [7,14,28,37,56] (.useD 3014347824406387884298852481344216480281438322950 [7,14,28,69,88] .stop)))))))))))))))),
  (112333,(.useD 1122570276668304847630260497503015411656193308884992 [112] .stop)),
  (112334,(.useD 1122570279499624302364482475532341837430498997142274 [7,14,28,54,70,81,88,112] (.useD 374281435632623649296247190602128428884962327037194 [7,14,28,67,81,88] (.useD 374190093173744075823782784935273497463036644966529 [15,30,49,54,56,71,112] (.useD 1122501768811464878739135133098339340587868157428099 [7,52,97,112] (.useD 2090952083678973558042508565941327176450051 [13,28,56,69,97,112] (.useD 1122501768844131970386654649532993234954342977552771 [7,51,52,112] (.useD 1122433261020473535531213803515673325758499210232582 [15,30,54,56,71,97,102,112] (.useD 374190094589318727407500544784983436430394162970882 [15,30,46,54,58,60,71,113,120] (.useD 374144422641374065207737744432348104530747453374722 [7,38,97] (.useD 697069757865860111073623172465987374039169 [7,14,28,56,112] (.useD 707873058442164358159054225493528036786305 [15,27,28,55,56,71,112] (.useD 374144422641374065207737744432348104530679270768898 [7,22,81] (.useD 707872399020143935705818997377174431891713 [7,14,28,108,113,118,120] (.useD 374190093184548040973522561807422527414893862224002 [7,13,30,46,53,54,59,60,69,113,120] (.useD 707872399060708774257106748254654923030657 [7,26,28,106,108,112] (.useD 374167255838556541834416947294389721366261714157826 [7,22,27,28,102,108,112] (.useD 3367573810370671314628938139943016093942538693904658 [7,22,29,38,45,51,53,60,67,112] (.useD 748357346943383831970873858942742476558828136645251 [7,22,28,70,108,112] .stop)))))))))))))))))))]
lemma batch2_132_ok : checkBatch 2 batch2_132 = true := by decide +kernel
def batch2_154 : Batch := [
  (112344,(.useD 374235766493878727436804319491609837677286055281154 [7,14,28,38,49,56] (.useD 1122433263709808142481172285638890161992409869762947 [7,22,67,112] (.useD 1122433269317918770533263916319776308176113614553094 [13,28,69,113,120] (.useD 374144422641288330002957879428647705695563263541379 [7,13,28,97,120] (.useD 374144422641288330002957879428638554381120446677251 [7,11,28,97,120] (.useD 374281435632623649296247190602128428858780206400778 [7,14,28,35,49,56] (.useD 707873063634458760156616469150737354490114 [7,27,28,49,118,120] (.useD 1122433263742475249704631640181175282138626526331267 [7,22,102,112] (.useD 707873063634141828163746226471617670709506 [7,14,28,108,113,118,120] (.useD 707873063634463673231147383008067047162114 [7,27,28,56,81,118] (.useD 2090695537401721736785184857609274986086530 [7,14,97] (.useD 1122570279521232243049189610332035640888073279079174 [15,28,71,81,88] (.useD 2923004081136373889404429986563483597635523413774 [7,14,28,57,75,77,81,86,105,120] (.useD 707872399060708774257106748254654923030657 [7,26,28,106,108,112] (.useD 374144422641374065207737744432348104530679270768898 [7,22,81] (.useD 2923004081136373889389690762970742012555385079566 [7,14,28,49,54,75,77,89,105,120] .stop))))))))))))))))),
  (112444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (113333,(.useD 1122570276668304847630260382352831093362558272274432 [88] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 1122570276668304847630260497503015411656191710855168 [104] .stop)))),
  (113334,(.useD 374144422641374065207737744432348104530679270768898 [7,22,81] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 1122501768811464878739135132648533933094431377899907 [7,28,81,88] (.useD 1122501768811464878739135133098339340587868157428099 [7,52,97,112] (.useD 374144422641374065207737744432348104530747453374722 [7,38,97] (.useD 374167257210575045259957705944327487772082426626177 [7,30,46,54,58,60,113,120] (.useD 374167257199771080110217929070997938257067207835777 [7,28,57,89,105,113,120] (.useD 1122501768811464878739135132648533933094533651808643 [7,44,97,104] (.useD 748311674995437824967170407341860184858569258090883 [7,27,28,57,88,113,116] (.useD 374144422641374065207737744432348104530678738092290 [7,14,73] (.useD 1122501768844131970386654649532993234954342178537859 [7,43,44,104] (.useD 1122501768844131970386654649532993234954342977552771 [7,51,52,112] (.useD 1122433260976744561772724295038376636956894382064132 [7,27,28,88,105,108,113,116] .stop)))))))))))))),
  (113344,(.useD 374144422641374065207737744432348104530679270768898 [7,22,81] (.useD 374144422641374065207732831357817190668985891324162 [7,22,49] (.useD 1122501768811464878739135132648533933094431377899907 [7,28,81,88] (.useD 1122501768844131970386654649532993234941148844310915 [7,27,28,56] (.useD 1122433263709808142481172285638890161992409869762947 [7,22,67,112] (.useD 1122433260933188429192066801312534458146013965222150 [7,28,56,97,112] (.useD 1122501771631725135779873117829440688454095039676803 [7,22,99,101,102,112] (.useD 2244935029069446697334215385416560050187212427461391 [7,28,97,104,112] (.useD 1122501768844131970386654649532993234954239904629123 [7,27,28,88] (.useD 1122501768811464878739135132648533933081340317581699 [7,28,49,56] (.useD 374144422641374065207737744432348104530678738092290 [7,14,73] (.useD 374144422641374065207732831357817190668985358647554 [7,14,41] (.useD 2244866515714409942591681646952939659779572693615753 [7,26,28,57,104,112] (.useD 2244866515714409942591703755788328772157192901117065 [7,26,28,89,104,112] (.useD 374144419875557647262389285258699564801185525301252 [28,69,84,88,97,108,112] .stop)))))))))))))))),
  (113444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (114444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop)))),
  (122222,(.useD 8860354330003705023179360163207369464876600721408 [28,112] .stop)),
  (122223,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (122224,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (122233,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (122234,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (122244,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (122333,(.useD 374235763684422414777252599205294874338082250833920 [28,112] .stop)),
  (122334,(.useD 2123874402677623615979071920976421317608195 [7,14,28,81,108,112] (.useD 2123874402677623615979071920976523591516931 [7,14,44,92,97,112] (.useD 45672634210454956131002426910265411685922685313 [7,14,28,44,49,112] (.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 3014347867792379606643420537689213853373663740420 [7,28,46,54,108,112] (.useD 3014347867792379606643420542374686848095898173956 [7,28,46,58,108,112] .stop)))))))),
  (122344,(.useD 3517928198779862520057638449985570644051075 [7,14,28,81,112] (.useD 3517928198779855150445842079193030574883971 [7,14,28,49,112] (.useD 22838053863898200131301420196683711255553261697 [7,26,28,99,112] (.useD 22838053863898200131301419025315462574994653313 [7,22,28,99,112] (.useD 2923003993509645651242916810396386573019311571202 [7,26,28,49,112] (.useD 2923003993509645651242916808053650075658194354434 [7,22,28,49,112] (.useD 2923003993509645651247829884927300434712691015938 [7,26,28,81,112] (.useD 2923003993509645651247829882584563937351573799170 [7,22,28,81,112] (.useD 2101669638502060324488567127699841536245889 [15,30,60,93,99,109,110,113] .stop)))))))))),
  (122444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (123333,(.useD 1122570276668304847630260382352831093362558272274432 [88] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (123334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888552412676769751113539879223296 [44,104] .stop))))),
  (123344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 374167258604371625401617155332564187268213733621890 [7,22,28,97,108,112] (.useD 374167258604371625401617155332564187268213467283586 [7,14,28,97,104,116] (.useD 1122433260987804418887912029501508819999099103314307 [7,28,89,105,108,112] (.useD 1122433260987804418887904659889712449206559034147203 [7,28,57,105,108,112] (.useD 748311679154879352603103009247274427322533031198851 [7,26,28,97,104,112] .stop)))))))),
  (123444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (124444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop))))]
lemma batch2_154_ok : checkBatch 2 batch2_154 = true := by decide +kernel
def batch2_176 : Batch := [
  (133333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (133334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (133344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (133444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (134444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (144444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (222222,(.useD 8860354330003705023179360163207369464876600721408 [28,112] .stop)),
  (222223,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (222224,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (222233,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (222234,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (222244,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (222333,(.useD 374235763684422414777252599205294874338082250833920 [28,112] .stop)),
  (222334,(.useD 9043047523430004775585467593771373812219092600320 [14] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 137017836786742446081990658397229112341980823555 [13,28,49,56] (.useD 2090780602760590293657739140261990593724545 [11,26,81] (.useD 137017836786742446081990658397229112341980774787 [11,26,49,56] (.useD 8769016097098889866673143133728686920371488228876 [7,22,52,97,112] (.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 137017836786742446081990654883124366300298707331 [7,22,49,52] (.useD 8769016097098889866673143161841524888704919994380 [13,28,56,97,112] (.useD 8769016097098889862870419834080324864955658929676 [7,30,46,54,60,97,102,108,112] (.useD 8769016097098889866673143161841524888704919799308 [11,26,56,97,112] (.useD 6272601023319755847713771864512917034599174 [7,30,50,52,91,93,97,112] (.useD 6272601023319755847713771864512917040841478 [11,30,50,56,87,93,97,112] (.useD 3745098774612252525529448241911755595494591893020 [7,11,29,30,49,50,60] (.useD 3745098774612252525529448241911755595494592023068 [7,13,27,30,49,52,58] (.useD 8906031875092194506400224429439562126181963859462 [7,30,46,54,58,60,91,93,107,109,112] (.useD 137019230583317354245936551032438797377822835075 [7,30,46,49,54,58,60] (.useD 8769016097098889862870419848136743849122362230284 [7,30,46,58,60,97,106,108,112] (.useD 6097202873152869265073930544078489981908244579465 [7,11,26,29,42,45,49,60] (.useD 6097202873152869265073930538221648738505443214473 [7,22,29,38,45,49,60] (.useD 6097202873152869265073930544078489981908244644489 [7,13,27,28,43,44,49,58] .stop)))))))))))))))))))))),
  (222344,(.useD 9043047523430004775585467593771373812219092600320 [14] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760587837120473683331143904018433 [13,28,49] (.useD 2090780602760590293657739140261990593724545 [11,26,81] (.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 137019230583317476891132580002590623017788817795 [7,26,28,97,112] (.useD 137019230583317476891132576488485876976112992643 [7,22,28,97,112] (.useD 2090780602760587837120473683331143904002177 [11,26,49] (.useD 2090780602760587837120473683331143901921409 [7,22,49] .stop)))))))))),
  (222444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (223333,(.useD 1122570276668304847630260382352831093362558272274432 [88] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (223334,(.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 8769016097098889866673139535285426973286347638284 [7,28,46,54,81,112] (.useD 3485005864083592963190191077229643306156803 [7,26,54,60,81,88,112] (.useD 8769016097098889866673143133728686920371488228876 [7,22,52,97,112] (.useD 2923004015459177080559529181987209789281505772036 [7,29,30,53,54,57,60,89,113,120] (.useD 2090952083678973557589189053701950988714371 [7,30,46,54,60,97,102,108,112] (.useD 68511374000538505323396910931700738479639069443 [7,30,46,54,58,60,92,108,112] (.useD 22836660067987865402904206115788484104801009793 [7,30,44,78,92,97,112] (.useD 3485005864083592963639996484723080085684995 [7,30,50,60,89,97,112] (.useD 2923003971903054883876743518300057219790796882436 [7,14,54,60,89,97,120] (.useD 22836660067987865402904206115788484070709706881 [7,28,46,78,81,108,112] (.useD 1122433260955139321084295093538520479971275677205254 [7,26,28,81,110,112] (.useD 1122433260955139321084295094438131294958149236261638 [7,30,54,58,60,97,110,112] (.useD 1122433260955139321084295093538520479971480225022726 [7,30,46,58,60,97,106,108,112] (.useD 91344549404273800615890091736219865335623401730 [7,14,29,41,44,92,113,118,120] (.useD 91344549404273800615890391606491527559159824642 [7,22,29,49,52,92,110,112] (.useD 91344549404273800615890091736219865267440795906 [7,14,25,28,45,108,113,118,120] (.useD 374190091801725567206578973711350806197993453158658 [7,27,29,30,43,45,46,57,58,60,105,106,108,113,118,120] (.useD 374190091801725567206578935327956033433448973631746 [7,27,29,30,57,58,60,89,90,92,110,113,118,120] (.useD 22836670956353800258814853315406344487451000961 [7,29,30,45,46,53,54,57,60,102,105,108,113,116,120] (.useD 374190091801725567206578973711350806197993985835266 [7,27,29,30,49,54,58,60,110,112] .stop))))))))))))))))))))))),
  (223344,(.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 2090780602760587837120473683331143901921409 [7,22,49] (.useD 8769016097098889866673139535285426972874055943692 [7,14,28,81,88] (.useD 1122433260955649744634691357413797781458779421901574 [7,26,28,81,88,112] (.useD 8769016097098889866643661088099943750349538002444 [7,14,28,49,56] (.useD 1122433260955645757194063323405935381295968775406342 [7,26,28,49,56,112] (.useD 6239674701180005984052814869240213254750595 [7,22,52,97] (.useD 3473773877174211000096935633174900179501185 [7,22,28,57,97,120] (.useD 374235766471930504468207360545781315413347137552642 [7,22,28,97,110,116,120] (.useD 374235766471930504468207360545781315413346604876034 [7,14,28,97,108,118,120] (.useD 1122433269253605403432413386013748148692311926211340 [7,26,28,56,97,112] (.useD 2123619175326485646836954418128965947457923 [7,27,28,57,89,110,113,118,120] (.useD 1122433277616388840322024981133931849978589715989254 [7,26,28,88,97] (.useD 2090865673393204736162168903705363237339265 [7,14,28,88,97,102] (.useD 374144419930684725367267963100830561816558954480648 [7,26,28,54,57,88,113,116] (.useD 2090952083678973557589189053701847915790723 [7,14,28,89,105,108,113,118,120] (.useD 374144419930683396220396864839407342295012471866376 [7,26,28,56,89,113,116] (.useD 2090952083678966187977392682909307846623619 [7,14,28,57,105,108,113,118,120] (.useD 374144425407360613953854431970646875778328574329090 [7,30,46,54,58,60,89,97,120] (.useD 1122524607572945958871179068375201795521985732706564 [7,26,28,97,106,108,114,116,120] (.useD 7633983693603182957938367492137467542389123 [7,14,28,56,97,118] (.useD 374144421247576820493591066013121481008425667149953 [7,26,28,57,105,106,108,112] (.useD 3485003870362320838620778013398738778816899 [7,14,28,56,89,105,113,118] (.useD 374144421247576820493593522550386937939272356872321 [7,26,28,89,105,106,108,112] (.useD 3485003870362328208232574384191278847984003 [7,14,28,57,88,105,113,118] .stop)))))))))))))))))))))))))),
  (223444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (224444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop)))),
  (233333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop))]
lemma batch2_176_ok : checkBatch 2 batch2_176 = true := by decide +kernel
def batch2_198 : Batch := [
  (233334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (233344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (233444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (234444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (244444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (333333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (333334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (333344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (333444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (334444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (344444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (444444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (1111111,(.useD 374190091758169434624658742459830044569822321246466 [7,29,30,60,92,112] .stop)),
  (1111112,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111113,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111114,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111122,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111123,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111124,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111133,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111134,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop)),
  (1111144,(.useD 374190091758169434624658703471972361989166087602434 [7,28] .stop))]
lemma batch2_198_ok : checkBatch 2 batch2_198 = true := by decide +kernel
def batch2_220 : Batch := [
  (1111222,(.useD 3014347824236236314977092946240681445837183680770 [7,112] .stop)),
  (1111223,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 374235763684507506137536365140368852830100398375428 [7,60,92,108,112] (.useD 22836660152398994230984509006519946622221189378 [7,59,60] .stop)))),
  (1111224,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 374190091758339586192712889773359450469130888643076 [7,44] (.useD 22836660152398994230984509006519946622221189378 [7,59,60] .stop)))),
  (1111233,(.useD 374190091758339586192712889773359450469062706037252 [7,28] .stop)),
  (1111234,(.useD 374190091758339586192712889773359450469062706037252 [7,28] .stop)),
  (1111244,(.useD 374190091758339586192712889773359450469062706037252 [7,28] .stop)),
  (1111333,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1111334,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1111344,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1111444,(.useD 374144422619595329111111770545468779468087422369921 [7,112] .stop)),
  (1112222,(.useD 3014347824236236314977016179451135916747159273730 [7,88] (.useD 3014347824236236314977016179451135899292412182786 [7,56] (.useD 2923003971730244858543567827798117342715471495168 [28,108,112] .stop)))),
  (1112223,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 45672623236358966642722191339852878426151108866 [7,60,92,108,116,120] (.useD 3014347824236236314977016179451135899292412182786 [7,56] .stop)))),
  (1112224,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 22836660152398994230984507835151697941396242690 [7,44] (.useD 3014347824236236314977016179451135899292412182786 [7,56] .stop)))),
  (1112233,(.useD 22836660152398994230984507835151697907304939778 [7,28] .stop)),
  (1112234,(.useD 22836660152398994230984507835151697907304939778 [7,28] .stop)),
  (1112244,(.useD 22836660152398994230984507835151697907304939778 [7,28] .stop)),
  (1112333,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1112334,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1112344,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1112444,(.useD 374144422619595329111111770545468779468087422369921 [7,112] .stop)),
  (1113333,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1113334,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop))]
lemma batch2_220_ok : checkBatch 2 batch2_220 = true := by decide +kernel
def batch2_242 : Batch := [
  (1113344,(.useD 1122570276668304878782140056754760588051493637161734 [7] .stop)),
  (1113444,(.useD 374144422619595329111111770545468779468087422369921 [7,112] .stop)),
  (1114444,(.useD 374144422619595329111111751353771393085814916268161 [7,88] (.useD 374144422619595329111111751353771393081451229495425 [7,56] (.useD 374144422619595329111111770545468779468087156031617 [7,104] .stop)))),
  (1122222,(.useD 8860354330003705023179360163207369464876600721408 [28,112] .stop)),
  (1122223,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1122224,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1122233,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1122234,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1122244,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1122333,(.useD 374235763684422414777252599205294874338082250833920 [28,112] .stop)),
  (1122334,(.useD 2923003972243337250787778461449725228184563287044 [7,14,28,52,112] (.useD 2923003972243337250787778461449439249608225260040 [7,13,28,52,112] (.useD 697068433870404139489676334028092415705345 [7,14,28,108,112] (.useD 697068433870404139489676262533448331198594 [7,13,28,108,112] (.useD 2923003972074504526774437071236868604603026964992 [14,28,56,112] (.useD 2923003972074504526774437071236582626026688937988 [13,28,56,112] (.useD 2923003971903054883866840002671535385098869408260 [7,28,52,59,112] (.useD 2923003971903054883866840002671535385098877731332 [15,27,28,55,56,112] (.useD 696983363278673904874981786567320992235649 [7,27,28,107,108,112] .stop)))))))))),
  (1122344,(.useD 2091462522805287376201613139052903979435139 [7,14,28,112] (.useD 2091462522805287376201612924568971725914505 [7,13,28,112] (.useD 3485001892218912078423539194772575939035910 [7,27,28,112] .stop)))),
  (1122444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (1123333,(.useD 1122570276668304847630260382352831093362558272274432 [88] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (1123334,(.useD 2923003972243337250797681981763720057599790612996 [7,28,52,88,112] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 697154174309313332989231361146926621868290 [7,28,88,108,112] (.useD 697154174309313352180928747529199127970050 [7,28,52,108,112] (.useD 697154174309313352180928747529198861631746 [7,28,44,104,112] .stop)))))),
  (1123344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 374144419854291370338956528880212329237562846839558 [7,28,108,112] .stop)))),
  (1123444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (1124444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop)))),
  (1133333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (1133334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (1133344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (1133444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop))]
lemma batch2_242_ok : checkBatch 2 batch2_242 = true := by decide +kernel
def batch2_264 : Batch := [
  (1134444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (1144444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (1222222,(.useD 8860354330003705023179360163207369464876600721408 [28,112] .stop)),
  (1222223,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1222224,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1222233,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1222234,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1222244,(.useD 9043047523430004775585467607827792796388992155648 [28] .stop)),
  (1222333,(.useD 374235763684422414777252599205294874338082250833920 [28,112] .stop)),
  (1222334,(.useD 9043047523430004775585467593771373812219092600320 [14] (.useD 2923003972074504526774437066551109631304441954820 [7,22,52,112] (.useD 8769016097094901690188672203750955382701457344012 [7,27,29,30,51,53,54,60,112] (.useD 22836660152393883063803074420880045727987826817 [7,29,30,54,60,86,92,102,108,112] (.useD 2923003972074504526774437071236582626026688937988 [13,28,56,112] (.useD 2923003971903034114679405258897825477221553340932 [7,30,46,54,58,60,112] (.useD 2923003971731574087178091422908687848582766690562 [7,27,29,30,57,58,60,112] (.useD 2923003971900396588857069646386124247811942842884 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (1222344,(.useD 9043047523430004775585467593771373812219092600320 [14] (.useD 697069098484402032249844097283042263990402 [7,13,22,28,112] (.useD 8769016097090914492964292670384891642826176267788 [7,27,28,112] .stop)))),
  (1222444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (1223333,(.useD 374235763684422414777252522288570192977880722456704 [14,88] (.useD 22836660152393802253533997062625085836182438017 [7,27,29,30,88,112] (.useD 374235763684422414777252522288570192960425975365760 [14,56] (.useD 22836660152393802251077459797168154989492715649 [7,27,29,30,56,112] (.useD 374235763684422414777252541630202715191264730431616 [30,86,88,112] (.useD 374235763684422414777252541630202715178173670113408 [30,54,56,112] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))))))),
  (1223334,(.useD 2923003972074514910734329138323705769237420343812 [7,22,28,52,88,112] (.useD 2923003972074525294694258993750531347269403443716 [7,28,46,54,88,112] (.useD 2923009547769940019561839968430283460959833031688 [7,27,29,30,51,53,54,60,88,112] (.useD 1122570276668304847630260382352831093336376151638016 [56] (.useD 2091207295453213581511512979246450439455107 [7,29,30,46,54,60,102,104,112] (.useD 696984022660129488778109711874673394860161 [7,30,46,54,58,60,112] (.useD 3014347824407706890598974221824186186167790830084 [7,29,30,44,78,92,104,112] (.useD 3014347824407706890598974821564729510614330999300 [7,29,30,52,86,92,110,112] (.useD 3014347824407706890598974221824186186099608224260 [7,28,45,46,78,88,108,112] (.useD 696983363278673904874981786567320992235649 [7,27,29,30,60,92,107,108,112] .stop))))))))))),
  (1223344,(.useD 697069098484404508129922667485040155328641 [7,22,28,88,112] (.useD 697069098484402051592657210554193465606273 [7,22,28,56,112] (.useD 2923003972073850337298779106829841276151514956421 [7,14,28,54,88,112] (.useD 6272597020056961584820814951741545607381379 [7,27,29,30,88] (.useD 2923003972073850337286496420502556626281753117317 [7,14,28,56,112] (.useD 6272595026336654937428680122452680353300867 [7,27,29,30,56] (.useD 696984027892671797334107981406011362672769 [7,14,28,108,112] (.useD 696984027892671797484043117237122864545921 [7,22,28,110,112] (.useD 696983363278673904874981786567320992235649 [7,27,28,107,108,112] .stop)))))))))),
  (1223444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (1224444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144422619594664497430810080402426695836357361664 [104] .stop)))),
  (1233333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (1233334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (1233344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (1233444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (1234444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop))))]
lemma batch2_264_ok : checkBatch 2 batch2_264 = true := by decide +kernel
def batch2_286 : Batch := [
  (1244444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (1333333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (1333334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (1333344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (1333444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (1334444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (1344444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (1444444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (2222222,(.useD 14706360879327316695994099494109683262023901774340 [7,29,30,60,92,112] .stop)),
  (2222223,(.useD 8860354330003705023179282187529186022087704314372 [7,28] .stop)),
  (2222224,(.useD 8860354330003705023179282187529186022087704314372 [7,28] .stop)),
  (2222233,(.useD 8860354330003705023179282187529186022087704314372 [7,28] .stop)),
  (2222234,(.useD 8860354330003705023179282187529186022087704314372 [7,28] .stop)),
  (2222244,(.useD 8860354330003705023179282187529186022087704314372 [7,28] .stop)),
  (2222333,(.useD 3014347824236215547057232035906229610592191185412 [7,112] .stop)),
  (2222334,(.useD 9043047523430004775585467593661558038905265260044 [7] .stop)),
  (2222344,(.useD 9043047523430004775585467593661558038905265260044 [7] .stop)),
  (2222444,(.useD 3462884182010720546812854042938648364597377 [7,112] .stop)),
  (2223333,(.useD 3014347824236215547057232035906229610592191185412 [7,112] .stop)),
  (2223334,(.useD 9043047523430004775585467593661558038905265260044 [7] .stop)),
  (2223344,(.useD 9043047523430004775585467593661558038905265260044 [7] .stop)),
  (2223444,(.useD 3462884182010720546812854042938648364597377 [7,112] .stop))]
lemma batch2_286_ok : checkBatch 2 batch2_286 = true := by decide +kernel
def batch2_308 : Batch := [
  (2224444,(.useD 3462884182010720527621156656556375858495617 [7,88] (.useD 3462884182010720527621156656552012171722881 [7,56] (.useD 3462884182010720546812854042938648098259073 [7,104] .stop)))),
  (2233333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (2233334,(.useD 374235763684422414777252521687658281387163035713665 [7,28] .stop)),
  (2233344,(.useD 374235763684422414777252521687658281387163035713665 [7,28] .stop)),
  (2233444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (2234444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (2244444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (2333333,(.useD 374190091758169424240698850690270311350316228968448 [28,112] .stop)),
  (2333334,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (2333344,(.useD 1122570276668304847630260381453220278349502580097024 [28] .stop)),
  (2333444,(.useD 374144422619594664497430810080402426695836890038272 [112] .stop)),
  (2334444,(.useD 374144422619594664497430771697007653931291877834752 [88] (.useD 374144422619594664497430771697007653922564504289280 [56] (.useD 374144419853779575778815436682685428970118684114944 [28,108,112] .stop)))),
  (2344444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (2444444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (3333333,(.useD 374190091758169424240698850690288902209578014408962 [7,29,30,60,92,112] .stop)),
  (3333334,(.useD 374190091758169424240698811702431219628921780764930 [7,28] .stop)),
  (3333344,(.useD 374190091758169424240698811702431219628921780764930 [7,28] .stop)),
  (3333444,(.useD 1122433260955135302246511732287297905674383448441606 [7,112] .stop)),
  (3334444,(.useD 1122433260955135302246511617137113587380748411831046 [7,88] (.useD 1122433260955135302246511617137113587354566291194630 [7,56] (.useD 1122433258167542152429550014297598636878097379623686 [7,29,30,60,92,104,112] .stop)))),
  (3344444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (3444444,(.useD 1122433260889801118951472699425073234320175671640064 [28,112] .stop)),
  (4444444,(.useD 374144419832001514681102898350226534413007866347778 [7,29,30,60,91,92,112] (.useD 374144419832001514681102898350226534408644179575042 [7,29,30,59,60,92,112] (.useD 1122433263677394268767800591210343653690247368245248 [28,108,112] .stop))))]
lemma batch2_308_ok : checkBatch 2 batch2_308 = true := by decide +kernel
lemma complete2 : Complete 2 := by
  apply by_batches 2 [batch2_0,batch2_22,batch2_44,batch2_66,batch2_88,batch2_110,batch2_132,batch2_154,batch2_176,batch2_198,batch2_220,batch2_242,batch2_264,batch2_286,batch2_308]
  · decide +kernel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨batch2_0_ok,batch2_22_ok,batch2_44_ok,batch2_66_ok,batch2_88_ok,batch2_110_ok,batch2_132_ok,batch2_154_ok,batch2_176_ok,batch2_198_ok,batch2_220_ok,batch2_242_ok,batch2_264_ok,batch2_286_ok,batch2_308_ok⟩
end P.Cert


namespace P.Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def batch6_0 : Batch := [
  (0,(.useD 374144776643755879215608497948682450496274636538114 [7,29,30,60,92,112] .stop)),
  (1,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (2,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (3,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (4,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (11,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (12,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (13,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (14,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (22,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (23,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (24,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (33,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (34,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (44,(.useD 374144776643755879215608458960824767915618402894082 [7,28] .stop)),
  (111,(.useD 374144776665533950697914734005613225781993083535618 [7,112] .stop)),
  (112,(.useD 374144419853610774207949382508670224005248703332610 [7,52,112] (.useD 1122434331390908881706070591210159992054012069479942 [7,14,60,92,108,112] (.useD 1122434331390908881706070591210159563086147562439436 [7,13,60,92,108,112] (.useD 374144419853610774207949382511012960502609820549378 [7,59,60,112] .stop))))),
  (113,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (114,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (122,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (123,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (124,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop))]
lemma batch6_0_ok : checkBatch 6 batch6_0 = true := by decide +kernel
def batch6_22 : Batch := [
  (133,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (134,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (144,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (222,(.useD 377067425894257799480704326247101214846420030324736 [112] .stop)),
  (223,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (224,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (233,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (234,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (244,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (333,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (334,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (344,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (444,(.useD 179102859880932245715193738589832011860426881 [7,112] .stop)),
  (1111,(.useD 374144776665533950697914695622218453017448071332098 [7,88] (.useD 374144776665533950697914695622218453008720697786626 [7,56] (.useD 374144776665533950697914734005613225781992550859010 [7,104] .stop)))),
  (1112,(.useD 374144419853610774207949382508670224005248703332610 [7,52,112] (.useD 374144776665533950697914695622218453008720697786626 [7,56] (.useD 374144419853610774207949382508670224005179988050178 [7,28,88] (.useD 374144419853610774207949382508670224005248170656002 [7,44,104] .stop))))),
  (1113,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1114,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1122,(.useD 374144419853610774207949382508670224005179988050178 [7,28,88] (.useD 374144419853610774207944469434139310143486608605442 [7,28,56] (.useD 1122433260955139321082378762343595384408518351323910 [7,28,108,116,120] .stop)))),
  (1123,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1124,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1133,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1134,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop))]
lemma batch6_22_ok : checkBatch 6 batch6_22 = true := by decide +kernel
def batch6_44 : Batch := [
  (1144,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1222,(.useD 377067425894257799480704326247101214846420030324736 [112] .stop)),
  (1223,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1224,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1233,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1234,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1244,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1333,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1334,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1344,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (1444,(.useD 179102859880932245715193738589832011860426881 [7,112] .stop)),
  (2222,(.useD 377067425894257799480704287863706442081875018121216 [88] (.useD 377067425894257799480704287863706442073147644575744 [56] (.useD 377067425894257799480704326247101214846419497648128 [104] .stop)))),
  (2223,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2224,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2233,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2234,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2244,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2333,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2334,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2344,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (2444,(.useD 179102859880932245715193738589832011860426881 [7,112] .stop)),
  (3333,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop))]
lemma batch6_44_ok : checkBatch 6 batch6_44 = true := by decide +kernel
def batch6_66 : Batch := [
  (3334,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (3344,(.useD 1122434334112657362371317215913282589911895771284230 [7] .stop)),
  (3444,(.useD 179102859880932245715193738589832011860426881 [7,112] .stop)),
  (4444,(.useD 179102859880932245696002041203449739354325121 [7,88] (.useD 179102859880932245696002041203445375667552385 [7,56] (.useD 179102859880932245715193738589832011594088577 [7,104] .stop)))),
  (11111,(.useD 374144776643926020398435141880281432239980383600640 [28,112] .stop)),
  (11112,(.useD 374144419853780915310275261870230582121980567289856 [28,52,112] (.useD 696983363238109085667678373661832451735552 [28,108,112] (.useD 374144419853610774207949382813244271291079575240706 [29,53,57,60,92,112] (.useD 374144419853610774207949382813244271291079575240960 [30,54,58,60,92,112] (.useD 1122434328602805256416392705781621621308695649518084 [7,27,28,56] .stop)))))),
  (11113,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11114,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11122,(.useD 379990426403614981687252638088037015436274773917696 [28,112] .stop)),
  (11123,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11124,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11133,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11134,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11144,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (11222,(.useD 377067425894257799480704326247101214846420030324736 [112] .stop)),
  (11223,(.useD 8769013308987309483794534672108876024547358375936 [52] (.useD 1122433263742477243304187082232896639483554192998784 [14,60,92,108,112] (.useD 1122433263742222031650690894035648256401082146668547 [13,60,92,108,112] (.useD 1128279264716869782695491433571398220820404005569024 [14,28,56,112] (.useD 1128279264716869782695491433571397934841827667542020 [13,28,56,112] (.useD 374144419853780915391409852044976102709983539396866 [15,27,28,55,56,112] (.useD 374144419853610763823984577666940904289399507812610 [7,27,28,107,108,112] .stop)))))))),
  (11224,(.useD 374144422641374065127236979557698540129795816063232 [52,70,112] (.useD 374144422641374065127236979557698397140507647049730 [52,69,112] (.useD 374144419842810833331990702599972036628828022605575 [7,14,28,52,67,112] (.useD 1131202270779124769747283384219823003445611020355072 [14,28,56,70,112] (.useD 1122433269252584587238224882543774158109891801219846 [22,52,67,112] (.useD 1131202270779124769747283384219822574477746513313804 [13,28,56,69,112] (.useD 748288839032356538906580182324172964779420425503617 [7,14,28,44,70,112] (.useD 748288839032101327253083994126924367213016125653127 [7,13,28,44,69,112] (.useD 1122433800386825705869350813204823057309470539481472 [14,28,44,76,112] (.useD 374144598248771076650390121953905923386780827141381 [7,14,28,44,67,112] (.useD 1122433272040688160604934067787833232155262134091776 [28,56,76,112] (.useD 374144782219282482065502255664347770556175731425538 [15,27,28,55,56,67,112] (.useD 1122433800386825705869350813204823057309470539481091 [13,28,44,76,112] (.useD 1122433620532537293458320028996132388705258621174022 [13,28,44,67,112] (.useD 1122433260955139321084280123100781623087119198159628 [15,27,28,55,56,71,75,77,112] (.useD 374144782219282482065502255664347770556175727264002 [15,23,28,52,59,67,112] (.useD 1131202270779124769503894468062224618332801246266124 [15,28,51,56,67,77,112] (.useD 1122436488923187099125664576342161465521993771320844 [15,23,27,28,39,43,44,67,112] (.useD 1122433260955139321084280123100782052054983705200134 [15,27,28,55,56,71,75,78,112] (.useD 1496577677378193381942288196712544929491652540809991 [13,23,28,44,71,75,78,112] (.useD 1496577677378193381942288196712545000986296625316742 [14,23,28,44,71,75,77,112] (.useD 1122433263720954399254774851390234510184128756908296 [13,28,46,54,56,67,73,112] (.useD 3367299786980963049730938747687734641715064040885254 [14,28,55,56,67,112] (.useD 1122434329996857048292994952156788802778422180938886 [7,27,28,43,44,75,78,112] (.useD 1122434329996857048292994952156788588294489927418633 [7,27,28,43,44,75,77,112] (.useD 1122433260954884093609553647616216946590571942740739 [14,28,55,56,71,75,77,112] (.useD 1122433260954884093609553647616216732106639689220486 [13,28,55,56,71,75,78,112] .stop)))))))))))))))))))))))))))),
  (11233,(.useD 1122433263742222047348325132190125015680607202673408 [14,28] (.useD 1122433263742222047348325132190125015680607202672646 [13,28] (.useD 1122433614979129034237220443691274824967359576507142 [7,27,28,112] .stop)))),
  (11234,(.useD 1122433263742222047348325132190125015680607202673408 [14,28] (.useD 1122433263742222047348325132190125015680607202672646 [13,28] (.useD 1122434339753688300003174593977374712293065117238016 [22,52,70,98,112] (.useD 180496742196238120191035559233476899297575041 [15,23,27,28,67] (.useD 1122434339753688300003174593977374712293065117237254 [21,52,69,97,112] (.useD 1122434339753688300003174593977374712293065129722624 [26,56,74,98,112] (.useD 1122434339753688300003174593977374712293065129721862 [25,56,73,97,112] (.useD 374144598270461387810122789596586332664511741329667 [7,27,28,51,52,75,77,112] (.useD 374144598270461387810122789596586332664511743410435 [11,23,28,51,56,71,77,112] (.useD 374144776687482163364949051515850246465699694314244 [7,27,28,75,78,81] (.useD 374144776687482163364949051515850103476411525300742 [7,27,28,75,77,81] (.useD 374144598270461387810122789596586404159155827917186 [11,23,28,51,56,71,78,112] (.useD 374144598270461387810122789596586404159155825836418 [7,27,28,51,52,75,78,112] (.useD 374144776687397082387991274527853631633519577956738 [15,23,27,28,39,43,46,71,75,78,108,112] (.useD 374144776687397082387991274527853560138875493449987 [15,23,27,28,39,43,45,71,75,77,108,112] .stop)))))))))))))))),
  (11244,(.useD 1122433263742222047348325132190125015680607202673408 [14,28] (.useD 1122433263742222047348325132190125015680607202672646 [13,28] (.useD 717097620251044714051817350931805793715011971 [7,27,28,35,67,112] (.useD 1076675699489277481093697567214183700544717577 [7,27,28,67,97,112] (.useD 1078069240836833548963335895330038773815755523 [15,23,27,28,35,71,98,112] (.useD 1078069240836833556332947691700831313884922627 [15,23,27,28,67,98,112] (.useD 1076675699489277466354473974472598620406383369 [7,27,28,35,97,112] (.useD 374144776687482163364949051515850103467684151755270 [7,27,28,43,45,49] (.useD 374144776687482163364949051515850246465699694314244 [7,27,28,75,78,81] (.useD 374144776687482163364949051515850103476411525300742 [7,27,28,75,77,81] (.useD 2090950089836972395000024372606371864035715 [15,23,27,28,39,71,97,102,112] (.useD 374144776687482163364949051515850246456972320768772 [7,27,28,43,46,49] .stop))))))))))))),
  (11333,(.useD 1122434334113167754767917588456390131325498040516608 [112] .stop)),
  (11334,(.useD 538702633423321142104810230030758163716817280 [14,28,82] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 1122434334178502000368617448749981483006742191244032 [14,28,50] (.useD 1122434334178502000368617448749981483006742191243270 [13,28,49] (.useD 357498018838488353465682692865883278879523202 [7,14,28,67,112] (.useD 1122435404548937315634998333480552266148070908068608 [14,60,70,98,112] (.useD 374145852633276609055961318951476754190589296181766 [7,28,52,67,77,97,112] (.useD 1122435404548937315634998333480552266148070908067846 [13,60,69,97,112] (.useD 374144776687312016988557937132450651383978702979201 [15,23,28,71,76,112] (.useD 2144323622651241263427187225780690082917876873 [7,11,28,67,112] (.useD 374145136265220418269436824215522711821956251943170 [7,51,52,99,112] (.useD 538702633423321142104810230030758265990725635 [13,44,97] (.useD 374145136265220418269436824215522711821956256104706 [11,51,56,99,112] (.useD 374144776676508046646838175689895743885534239424771 [7,27,28,49,52,75,77,112] (.useD 374144776676508046646838175689895743885534241505539 [11,23,28,49,56,71,77,112] (.useD 374145490333449518429685264498162218591937743717636 [7,28,52,59,70,81,112] (.useD 374145490333449518429685264498162218591937756202244 [15,27,28,55,56,71,74,81,86,112] (.useD 374145490333449518429685264498161789624073249161738 [15,27,28,55,56,71,73,81,112] (.useD 374145490333449518429685264498161789624073236677130 [7,28,52,59,69,81,86,112] (.useD 1122434334177991576820137401804944446930798981939206 [56,73,97,112] (.useD 374144776676508046646838175689895815380178326012290 [11,23,28,49,56,71,78,112] (.useD 374144779453297241698336882543797584199368384217346 [15,44,71,75,77,78,97] (.useD 1122434334177991576820137401804944446930798969454598 [52,69,97,112] (.useD 374144776676508046646838175689895815380178323931522 [7,27,28,49,52,75,78,112] (.useD 1122434334177991576820137401804944446930798969455360 [52,70,98,112] (.useD 1122434334177991576820137401804944446930798981939968 [56,74,98,112] (.useD 1122434328624583317515372875366783064791916811977734 [7,11,28,44,51,78,112] (.useD 748289731094577035164687999682646284971715560817674 [7,11,19,28,77,81] (.useD 1122434328624583317515372875366782921802628642964232 [7,11,28,44,51,77,112] (.useD 2244868662149743173396105386917142216484623229322761 [14,28,39,43,44,51,71,75,77,99,102,106,112] (.fork 0 4 (.useD 3367302989990315917525952839057489278964544349342738 [7,11,28,44,78,97,112] (.useD 3367302989990315917525952839057488849996679842302232 [7,11,28,44,77,97,112] (.useD 1122434330029524155517405044645730991918467281683596 [7,11,28,77,81] (.useD 1122434330029524155517405044645731206402399535203849 [7,11,28,78,81] .stop)))) (.useD 1122434328624583317515372875366783064791916811977734 [7,11,28,44,78,112] (.useD 1122434328624583317515372875366782921802628642964232 [7,11,28,44,77,112] .stop))))))))))))))))))))))))))))))))))]
lemma batch6_66_ok : checkBatch 6 batch6_66 = true := by decide +kernel
def batch6_88 : Batch := [
  (11344,(.useD 538702633423321142104810230030758163716817280 [14,28,82] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 538702631429480091737749897909666107602551168 [14,28,38,50] (.useD 538702631429480091737749897909666107602550787 [13,28,37,49] (.useD 1072494056515466011076969810644371540893861382 [7,14,28,67,102,112] (.useD 2683723152352597573599659651258502551984768137 [7,11,28,51,67,112] (.useD 2678148225236848163462849862472933449029422089 [7,14,28,51,99,102,112] (.useD 357498018848873902853270978980341724416606599 [7,28,67,77,97,112] (.useD 1073887851080954325235138811210683002451443715 [13,28,69,112] (.useD 1076708111353571953795924201067806937220956547 [15,28,51,99,108,112] (.useD 1122435410124127634105422739964167088861144244388620 [15,28,51,71,75,77,83,99,112] (.useD 1072526723607113530593857811719391560733967494 [7,14,28,99,101,102,113] (.useD 1073887851112110030087140387124728358498255628 [7,11,28,67,97,112] (.useD 1613287125601691149555765215284367141187404934 [7,11,28,35,102,112] (.useD 740454435612258955031139997674130072715393 [15,23,28,39,44,49,50,52,56] (.useD 2147111215801059492679722654658214536616707977 [7,11,28,67,102,112] (.useD 1072526723607113530593857811719391560733967113 [7,13,28,97,102] (.useD 1613287125601691149555765215069883208933884681 [7,11,28,35,101,112] (.useD 1073888108302148400249989598769144483696133254 [14,28,51,67,112] (.useD 1076675446240189537438833965802706278279070083 [15,28,51,71,75,77,78,99,112] (.useD 179135527652770336787494111098013095022346369 [15,23,28,44,51,52,56,77,78,103,112] (.useD 2151292862715825229062320613673897391850358284 [7,11,28,97,102,106,112] (.useD 357530600869928414619957082198343263878955139 [7,13,21,25,28,49] (.useD 357530600869928414619957082198343263878955393 [7,14,22,26,28,50] (.useD 748289731094577035164685543145380971021429666563336 [7,11,19,28,46,49] (.useD 748289731094577035164687999682646284971715560817674 [7,11,19,28,77,81] (.useD 374144779453297241698336882543797584190572828066050 [15,28,39,43,45,46,49] (.useD 1249604305252266806752770852179809759247123331 [14,23,27,28,39,44,50,52,56,70,83,85,101,112] (.useD 748289731094577035164687999682646427961003729831176 [7,11,19,28,78,81] (.useD 748289731094577035164685543145380828032141497549834 [7,11,19,28,45,49] (.useD 374145136286828348568916377959820771725671227490562 [15,23,27,28,103,107,108,112] (.useD 5612171671086470888686163712922733448586316489296920 [15,19,28,39,43,45,46,71,75,77,78,112] (.fork 0 4 (.useD 1122434330029524155517405044645730991905376221365388 [7,11,28,45,49] (.useD 1122434330029524155517405044645731206402399535203849 [7,11,28,78,81] (.useD 1122434330029524155517405044645730991918467281683596 [7,11,28,77,81] (.useD 1122434330029524155517405044645731206389308474885641 [7,11,28,46,49] .stop)))) (.useD 179113749576095099867297618415345684071858434 [7,11,28,49] (.useD 179113749576095102323834883872276530761580802 [7,11,28,81] .stop)))))))))))))))))))))))))))))))))))),
  (11444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (12222,(.useD 377067425894257799480704287863706442081875018121216 [88] (.useD 377067425894257799480704287863706442073147644575744 [56] (.useD 2923003971645169074516455333110939701144316821504 [28,108,112] .stop)))),
  (12223,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12224,(.useD 374144422641203924024906149042804845310269439639554 [13,28,69,88] (.useD 377067425894257799480704287863706442073147644575744 [56] (.useD 374144422641374065127236979557698540129795816063232 [52,70,112] (.useD 374144422641374065127236979557698540129795283386624 [44,70,104] (.useD 374144422641203924024906187426199618074814451843074 [21,52,69,112] (.useD 374144422641203924024906187426199618074813919166466 [13,44,69,104] (.useD 391682439567596419482336049661235684855932514435080 [28,52,69,84,108,112] (.useD 391682439567596419482336048761624869869262970519560 [28,44,69,76,104,112] (.useD 1131202281864163185960944950698989552650126815855366 [7,28,44,67,112] (.useD 1131202281864163185960944951598600367636795827094278 [7,28,52,67,112] (.useD 379990426424882598466663926546242132058053028151300 [28,52,69,89,108,112] (.useD 379990426424882598466663926546242132058052495474692 [28,44,69,89,104,112] (.useD 1131202270844458952798933500931532836033409235223308 [7,25,28,69,81,88] (.useD 379990426424882598466663888162847359293508015947780 [28,69,88,108,112] (.useD 379990426424882598466663888162847645272084353974784 [28,70,88,108,112] .stop)))))))))))))))),
  (12233,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12234,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12244,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12333,(.useD 1122434334113167754767917588456390131325498040516608 [112] .stop)),
  (12334,(.useD 1122434339753688300003174593977374712292858971390720 [14,28,70,82,88] (.useD 1122435410189457829716474302935671844501784419730182 [7,51,52,83,99,112] (.useD 3367306234684433080572341704228713308110195953895698 [7,28,52,67,88,112] (.useD 1122434339753688300003174593977374712293063519208192 [14,44,70,98,104] (.useD 374144779453297241698336882543797584199368384217346 [15,44,71,97,104] (.useD 707872404253008108672012947550099097026689 [7,28,67,108,112] (.useD 1122434334177991576820137401804944446930798969455360 [52,70,98,112] (.useD 1122434334177991576820137401804944446930798969454598 [52,69,97,112] (.useD 374144779453297241698336882543797584199300201611522 [15,28,71,81,88] (.useD 2101668973888059956150552105035727238086784 [14,28,70,74,76,82] (.useD 2101668973888059956150552105035727238086657 [13,28,69,73,76,81] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 374144419875388835388054239059938660549310990582276 [7,27,28,43,44,112] (.useD 2630702948001593354371783907112098096660229810162702 [7,28,44,54,59,70,112] (.useD 2101668973888059956150552105035761329389696 [14,44,70,74,76,98] (.useD 2101668973888059956150552105035761329389569 [13,44,69,73,76,97] (.useD 2630702948001593354371783907112097381713788965095192 [7,28,44,53,59,69,112] (.useD 374144419897337047892195531805016534552634982465540 [28,52,69,108,112] (.useD 374144419897337047892195531805016820531211320492544 [28,52,70,108,112] (.useD 374144419897337047892195531805016820522415227470338 [7,28,49,52,70,112] (.useD 374144419897337047892195531805016677533127058456836 [7,28,49,52,69,112] (.useD 374144776709090083279834927175989260408608067224066 [7,22,38,50,52,70,99,101,112] (.fork 0 4 (.useD 374144422619595993725426556313010430182521669976322 [7,28] .stop) (.useD 374144419875388835388054239059938660549310990582276 [7,28,44,112] .stop))))))))))))))))))))))))),
  (12344,(.useD 179102945616137976298804815566253233442685186 [7,14,28,67,81,88] (.useD 3484748689621140470671032181659786570416908 [7,28,67,97,112] (.useD 541490226588715303941445052501702474490495363 [15,28,51,71,83,99,113,114,120] (.useD 180496742191046137788613523205370328500944897 [13,28,69,113,120] (.useD 180496742191046137788613523205370328500945024 [14,28,70,114,120] (.useD 2123619190903376222441409851466079424053638 [15,28,39,49,56,71,101,108,112] (.useD 1122434339753688300005076069877717488740874412196614 [15,28,39,71,99,101,102,113,120] (.useD 360296500364625079228822324491770397328425219 [7,11,28,35,101,113,120] (.useD 2123619190903376222441410065950011677573891 [15,28,39,49,54,56,71,102,108,112] (.useD 2123619190903376222441409851479170484371846 [15,28,55,69,81,88,108,112] (.useD 1078101909938022612726026302358103762801886729 [7,11,28,67,81,88,102,112] (.useD 360296500364625081685359590020200286149165441 [15,28,71,83,98,104,112] (.useD 2123619190903376222441410065963102737892099 [15,28,55,70,81,88,108,112] (.useD 718677028784198556371578540879101957275906 [7,27,28,51,57,107,113,118,120] (.useD 374144422662981995426716571987622683586456306352384 [26,28,70,74,82,88] (.useD 718677028784203469446109454736431649947906 [7,27,28,56,83,89,107,113,118] (.useD 541490226588716254679395223889926482210898691 [15,28,39,51,71,99,102,113,114,120] (.useD 374144422641203924024906148742934573639250875547906 [7,19,28] (.useD 718761434761930879186694890855355048296705 [15,28,55,71,78,102,107,108,112] (.useD 718761434761930879186694819360710963789954 [15,28,55,71,77,101,107,108,112] (.useD 181890625181392443771431883720379568704504450 [7,28,56,83,99,102,112] (.useD 374144422662981995426716571987622683586456306352130 [25,28,69,73,81,88] (.useD 181890709587370166268097937956653789979132293 [7,14,28,51,99,101,112] (.useD 707787323236116842555116301822783303729281 [7,27,28,108,112] (.useD 707787993002166143526718964632368678191362 [7,27,28,67,73,81,88] (.fork 0 4 (.useD 374144422619595993725426556313010430182521669976322 [7,28] .stop) (.useD 718677028784203469446109454736431649947906 [7,28,56,83,89,107,113,118] (.useD 718677028784198556371578540879101957275906 [7,28,51,57,91,107,113,118,120] .stop))))))))))))))))))))))))))))),
  (12444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (13333,(.useD 1122434334113167754767917473306205813031863003906048 [88] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 1122434334113167754767917588456390131325496442486784 [104] .stop)))),
  (13334,(.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 537297861407659797229950682032405614096826497 [7,28,67,88,112] (.useD 537297861407659797249142379418787886336589953 [7,28,67,104,112] (.useD 1122434334178501969216737657384479805293559394960128 [44,70,104] (.useD 1122434334178501969216737657384479805293560992989952 [52,70,112] (.useD 1122434334178501969216737657384479376325696485949446 [52,69,112] (.useD 1122434334178501969216737657384479376325694887919622 [44,69,104] (.useD 1122434334178501969216737657384479376325490340102150 [28,69,88] (.useD 1122434334178501969216737657384479805293354847142656 [28,70,88] .stop)))))))))),
  (13344,(.useD 1122434334177991576820137400905333631943925410398976 [28,70,82,88] (.useD 1122434334177991576820137400905333631943925410398214 [28,69,81,88] (.useD 1122434334177991576820137400905333631917743289762560 [28,38,50,56] (.useD 1122434334177991576820137400905333631917743289761798 [28,37,49,56] (.useD 1611893584222980342369773778143938546545771267 [7,28,83,88,99,102,112] (.useD 2144324133043637841459680798523368464866968707 [7,28,51,56,99,102,112] (.useD 357498103254851637671308986942292050109825414 [7,28,67,89,97,112] (.useD 1072494309733399200792313560871909052588802441 [7,28,51,56,97,112] (.useD 1122437550996173129404120522486654446231676449392908 [7,28,97,98,104,112] (.useD 2147111469018992667539332613952313878921708303 [7,28,51,97,104,112] (.useD 1613287125601691149555765215284380335326938243 [7,28,51,98,104,112] (.useD 1611893584222979384262211810384921998756200835 [7,28,59,83,88,99,112] (.useD 1073887851112110022659500151414135558963774220 [7,28,67,97,104,112] (.useD 1073888108286572475209587319351460400306684678 [7,28,56,97,102] (.useD 740454430420279009297475930578163666551040 [14,22,26,28,38,70,114,116,120] (.useD 1076675699442546801939236799509874017021510019 [7,28,89,99,101,102,105,113,120] (.useD 1611893584222979384262211810384908907695882627 [7,28,51,56,91,99,112] (.useD 1613287125601691156925377011655172875396105347 [7,28,83,98,104,112] (.useD 180507630562173609907643601627066150101729409 [7,27,28,43,51,57,58] (.useD 374145668728179140534168840115337674442236567306885 [7,27,28,76,81,84,88] (.useD 180507630562173609907643601627070513788502145 [7,27,28,75,83,89,90] (.useD 1122435410124634038819937001546242190579406097974790 [7,28,57,89,99,102,105,113,120] (.useD 357519881310756726573772989036953807538389248 [28,70,90,104,112] (.useD 538691657987760572471450354812673214749098242 [7,28,43,51,75,83,99,104,112] (.useD 357519881310756726573772988965459163453882370 [28,69,89,104,112] (.useD 374145668728179140534168840115337674420418133443205 [7,27,28,44,49,52,56] (.useD 357519881310756724117235723508528316764160002 [28,57,69,104,112] (.useD 1078069496033032807199137435746762171816657289 [7,28,59,91,97,120] (.useD 357519881310756724117235723580022960848666880 [28,58,70,104,112] (.useD 357530769676691899319853650831191007561810178 [7,25,28,113,116,120] (.useD 180496742191046137788613523205370328500945024 [28,58,70,90,106,114,120] (.useD 179124637952415185757514942562057419287986305 [7,27,28,51,53,54,83,85,86,101,102,108,113,114,116,120] (.useD 180496742191046137788613523205370328500944897 [28,57,69,89,105,113,120] .stop)))))))))))))))))))))))))))))))))),
  (13444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (14444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop)))),
  (22222,(.useD 1148740290361761358919737465917764995007796283015168 [28,112] .stop)),
  (22223,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (22224,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (22233,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (22234,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop))]
lemma batch6_88_ok : checkBatch 6 batch6_88 = true := by decide +kernel
def batch6_110 : Batch := [
  (22244,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (22333,(.useD 751211842285070116459765510063961369741805284802560 [28,112] .stop)),
  (22334,(.useD 2090780602760590293657739140261990593740928 [14,28,82] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760590293657739140262024685043840 [14,44,98] (.useD 2090780602760590293657739140262024685043713 [13,44,97] (.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 2090696871903782853741563852630163518964099 [7,27,28,67,108,112] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 8769013341403177163721490366785884336512018039171 [7,44,59,92,97,98,112] (.useD 754134848358214113086832403173259813835539296108673 [7,28,44,49,50,112] (.useD 8769013341403177163721490366785884336307470221699 [7,28,59,81,82,108,112] (.useD 1131202270843948529491941124544119616215480596103942 [7,28,44,51,99,112] (.useD 1131202270843948529491941124544119616215276048286470 [7,27,28,51,83,108,112] .stop))))))))))))),
  (22344,(.useD 2090780602760590293657739140261990593740928 [14,28,82] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760587837120473683331143904018560 [14,28,50] (.useD 2090780602760587837120473683331143904018433 [13,28,49] (.useD 374144428151569112149740467962857338029267730138116 [7,14,28,67,81,98,112] (.useD 6239674701180005984052842323183541711585664 [14,28,56,98] (.useD 4856681426766699733727608799506188166267011 [7,13,28,67,97,120] (.useD 6239674701180005984052842323183541711585283 [13,28,56,97] (.useD 1122434342541281449821403962569681840476355372876544 [14,28,98,108,116,120] (.useD 2090696871904733534116642867223422266556806 [7,27,28,67,97,112] (.useD 1122433269317408346984783868475128457060726434005766 [7,27,28,35] (.useD 2090696871904733534116643081707354520077059 [7,27,28,67,98,112] (.useD 6239929928655690625127814312994022608700166 [7,28,97,98,112] (.useD 26307035809897472068472063268801559022423608001286 [7,27,28,81,82,112] (.useD 26307035809897472068442584821616075852263331332870 [7,27,28,49,50,112] (.useD 8769013373811100627523702210002757934598542476038 [7,19,28,112] (.useD 8769013374321523936417670551122900100656331425292 [7,14,28,35,37,38,49] (.useD 3484577182902249743045975839753757945528450 [7,13,28,35,97,110] .stop))))))))))))))))))),
  (22444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (23333,(.useD 374144419853780904926320360544093178974257008377856 [28,88,112] (.useD 374144419853780904926315447469562265112563628933120 [28,56,112] (.useD 374144419853610763742854939252334078478422426812416 [28,108,112] .stop)))),
  (23334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888552412676769751113539879223296 [44,104] .stop))))),
  (23344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 1611893584222982243845227857071582598406439686 [7,28,97,98,108,112] (.useD 1122435412911716796241566113659402716445608555676428 [7,28,35,97,108,116,120] (.useD 1122435412911716796241566113659403145413473062716934 [7,28,35,98,108,113,116,120] (.useD 538680770286440987055621477019341071795142918 [7,28,67,97,108,112] (.useD 1122435410124127634111141906902954823541799436617990 [7,28,67,98,108,112] (.useD 537308836178607314814921139035355630176092289 [7,28,89,90,105,106,108,112] (.useD 2090696871903775426101355810451430549062019 [7,28,51,67,108,113,114,116,120] (.useD 537308836178607309901846608121493936796647553 [7,28,57,58,105,106,108,112] (.useD 1072559388720494981531806236084784877770211715 [7,27,28,107,108,113,114,116,120] .stop)))))))))))),
  (23444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (24444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop)))),
  (33333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (33334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (33344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (33444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (34444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (44444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (111111,(.useD 374144776643926020398435141880281432239980383600640 [28,112] .stop)),
  (111112,(.useD 696983363238109085667678373661832451735552 [28,108,112] (.useD 374144419853780915310275261870230582121980567289856 [28,52,112] (.useD 374144419853780915310275261872573318619341684506624 [28,56,112] .stop)))),
  (111113,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (111114,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (111122,(.useD 379990426403614981687252638088037015436274773917696 [28,112] .stop)),
  (111123,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop))]
lemma batch6_110_ok : checkBatch 6 batch6_110 = true := by decide +kernel
def batch6_132 : Batch := [
  (111124,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (111133,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (111134,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (111144,(.useD 1122434334113167785919797147715218425099540232241152 [28] .stop)),
  (111222,(.useD 377067425894257799480704326247101214846420030324736 [112] .stop)),
  (111223,(.useD 1128279264716699641593155651291661769612871430472198 [7,13,22,28,52,112] (.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 1122433259561087518700446390960271210180533391770374 [7,11,30,51,54,58,60,112] (.useD 1125356264229290682438225625259873688039805251813636 [7,13,30,54,60,86,92,102,108,112] (.useD 1122433259561087518700446390960271210180533391819142 [7,13,28,52,59,112] (.useD 1131202270779124738593502233010856799917068804784902 [7,27,29,30,57,58,60,90,92,112] (.useD 1131202270779124738593502233003828590424985453134598 [7,29,30,53,54,59,60,86,92,112] (.useD 1128279264716869782695491433571397934841827667542020 [13,28,56,112] (.useD 374144419853780915310280213328137823121248530497794 [7,30,46,54,58,60,112] (.useD 374144419853610763823984577666940904289399507812610 [7,27,29,30,60,92,107,108,112] .stop))))))))))),
  (111224,(.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 1139971280603620610563497985653383533580980779778828 [7,22,52,69,112] (.useD 1122433260955139321084280123100781623087119185577484 [7,27,30,51,54,58,60,67,112] (.useD 1122433260954628897532948092602085168624625583800713 [7,13,30,44,54,69,112] (.useD 1122433260955139321084280123100781623087119185675020 [7,28,52,59,69,112] (.useD 1131202270779124769747283384205766155493579797333516 [7,22,52,67,112] (.useD 1131202270779124769747283384219822574477746513313804 [13,28,56,69,112] (.useD 1122433272040688160604934067780805022663178769859328 [22,52,70,112] (.useD 1131202273566717919563611276904759145689008629285638 [15,28,54,56,71,77,78,112] (.useD 1122433263742732502297778083166393251874827868931596 [7,11,26,29,57,60,67,112] (.useD 707872398979579097155702470637619093995648 [30,46,54,60,70,92,108,112] (.useD 1122433260954628897532948092598571063878583907926793 [7,29,30,38,60,67,77,112] (.useD 1122433260955139321084280123100781623087119198159628 [15,27,28,55,56,71,75,77,112] (.useD 377067423128442721147316456833416081872405775024388 [15,30,54,56,67,77,112] (.useD 374144776665533950779678197725056388661400093884932 [7,11,29,30,46,58,60,67,112] (.useD 374144776665533950779678197725056388661400093917444 [7,13,27,28,44,69,112] (.useD 374144776665533950779678197722713652164038976668164 [7,27,29,30,46,54,60,67,112] (.useD 1122433265136529061263017341714241100628971768349449 [7,30,46,54,58,60,75,77,112] (.useD 374144422663322288258727040942187703636518127075586 [15,27,28,55,57,58,71,77,78,90,112] (.useD 374144422663322288258727040942187703636518127043074 [15,26,29,55,57,60,71,75,78,92,112] (.useD 2923003993508316341483591106059319453872876978432 [30,54,58,60,70,90,92,112] (.useD 1122434329996857048292994952156788588294489927418633 [7,27,28,43,44,75,77,112] (.useD 707872398979579097156873838886299652604032 [30,46,58,60,70,90,92,106,108,112] .stop)))))))))))))))))))))))),
  (111233,(.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 751211842284985056333124767095390114549349421744388 [7,13,22,28,112] (.useD 1122433258167035726947749640643088272865271889330950 [7,11,26,28,112] (.useD 1122433258167035726947749640643088272865271889363462 [7,13,27,28,112] (.useD 1122433258167035726947749640643088272865271885169414 [7,22,27,28,112] .stop)))))),
  (111234,(.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 1122433263742222047348325132190125015680607202672646 [13,28] (.useD 1122433263742222047348325132190125015680607202575110 [11,26] (.useD 1122433263742222047348325132190125015680607190090502 [7,22] .stop))))),
  (111244,(.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 1122433260954632916615056253569619044469528542348050 [7,13,22,28,69,112] (.useD 374144419897169596561272739303807428978983953302794 [7,11,26,28,81] (.useD 374144419897169596561272739303807428978983953400330 [7,13,27,28,81] (.useD 374144419897166938106538916556697934189575800947978 [7,11,26,28,35,49] (.useD 707787993042411593697824669402364093956225 [15,22,28,71,77,78,112] (.useD 374144419897166938106538916556697934189575801045514 [7,13,27,28,37,49] (.useD 374144419897169596561272739303807428978983940818186 [7,22,27,28,81] (.useD 374144419897169596561262913154745601255597181928714 [7,22,27,28,49] (.useD 1122433260954632916615056253562590834977445190600210 [7,22,28,67,77,112] (.useD 537276169756888096467993448229317672125432582 [7,22,27,28,67,97,112] (.useD 537276424968541592713769302661808968039449350 [7,26,28,67,97,112] (.useD 537276424968541592713769302661808968039498118 [7,27,28,69,97,112] (.useD 374144776687482163364949051515850103467684151755270 [7,27,28,43,45,49] (.useD 718761434721049127986521306756595083935873 [15,23,27,28,39,44,49,52,56] (.useD 718761434721049127986521306756595083919617 [15,23,26,28,39,43,46,49,54,56] (.useD 374144779453297241697703057243683325374567681097986 [11,19,25,26] (.useD 374144779453297241697703057243683325374567681130498 [13,21,25,28] (.useD 1122434342541281480973283637878305267557088280806150 [22,39,71,97,102,112] (.useD 3484746680322026916954031208927753572237699 [15,26,28,39,71,97,102,112] .stop))))))))))))))))))))),
  (111333,(.useD 1122434334113167754767917588456390131325498040516608 [112] .stop)),
  (111334,(.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 1122434334178502000368617448749981483006742191243270 [13,28,49] (.useD 538702633423321142104810230030758163716768131 [11,26,81] (.useD 1122434334178501969216737657384479805267172726407942 [11,49,56] (.useD 1122435404548937315634998333473469148769330655232774 [7,52,97,112] (.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 1122434334178501969216737657384479805267172713923334 [7,49,52] (.useD 1122435404548937315634998333480552266148070908067846 [13,60,69,97,112] (.useD 1122435404548937315634998333480552266148070907970310 [11,58,67,97,112] (.useD 538702633423321142104810230030758265990725635 [13,44,97] (.useD 1122434334177991576820137401804944446930798981939206 [56,73,97,112] (.useD 374144776676508051838818140917488579655614100193409 [15,28,55,71,76,112] (.useD 374145490333449539197605126008237213742899780388100 [11,26,56,74,97,112] (.useD 538702633423321142104810230030758265984434563 [7,38,97] (.useD 1122434869396131537874136645673883896486003273106182 [11,26,42,51,57,67,112] (.useD 1122434869396131537874136645670369791739961591038726 [7,22,38,51,53,67,112] (.useD 1122434334178246773017486791191193771679079355958022 [7,11,30,46,49,54,58,60] (.useD 374146203957123082315749195257967122304354364687110 [11,50,56,88,97,104,112] (.useD 538702633423321142104810230030758265990676867 [11,42,97] (.useD 374144776676508051838818140917479356842129152295171 [11,23,26,28,49,71,77,110,112] (.useD 374144776676508051838818140917479428336773234721154 [7,22,27,28,49,75,78,112] (.useD 374144776676508051838818140917479356842129150214403 [7,22,27,28,49,75,77,110,112] (.useD 374144776676508051838818140917479428336773236801922 [11,23,26,28,49,71,78,112] (.useD 1122436472393116338876529229701056859067463529235980 [7,11,30,50,53,57,60,82,92,97,102,106,112] .stop)))))))))))))))))))))))))),
  (111344,(.useD 1122434334113167785919797147708190215607455282463488 [14] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 538702633423321142104810230030758163716768131 [11,26,81] (.useD 1073887851080954325235135297105936960775569795 [7,22,67,112] (.useD 1073887851080954325235138811210683002451443715 [13,28,69,112] (.useD 1073887851080954325235138811210683002451394947 [11,26,67,112] (.useD 374145136265220418269436785529896628268942017724930 [7,22,99,102,112] (.useD 538702633423321134735198433659965623647601027 [11,26,49] (.useD 538702633423321134735198433659965623641358723 [7,22,49] (.useD 538702633423321134735198433659965623647649795 [13,28,49] (.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 1122435410189457829716474302935671844501784432214790 [11,26,99,105,106,112] (.useD 748290801541323324476794064805285840366406314738575 [7,13,21,27,28,97,110,112] (.useD 374144776687312011796894865212101831755148262670596 [15,23,27,28,39,43,45,71,75,77,97,108,112] (.useD 374147274501786967516148090528159692755484186806034 [7,13,27,28,51,83,97,102,112] (.useD 179113749576095099867297618343292488080441473 [15,23,27,28,71,75,77,78,108,112] (.fork 1 5 (.useD 1122435421242088353502223188715900105831220907131273 [15,26,28,71,73,97,112] (.useD 1122435421242088353502223188715900105831220900888969 [15,22,28,69,75,97,112] .stop)) (.useD 1122436112706321562675175945966525435496488071529494 [7,13,27,28,51,67,97,112] (.useD 374145136265220418269436785529896485279653852872964 [11,26,99,105,112] (.useD 374145136265220418269436785529896485279653848711428 [7,22,99,101,112] (.useD 4819215007316978280634668467975231074933753776 [7,13,21,25,28,67,97,112] .stop)))))))))))))))))))))),
  (111444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (112222,(.useD 377067425894257799480704287863706442081875018121216 [88] (.useD 377067425894257799480704287863706442073147644575744 [56] (.useD 2923003971645169074516455333110939701144316821504 [28,108,112] .stop)))),
  (112223,(.useD 379990426402934385881393034369711050961559360700674 [7,29,30,54,60,86,92,110,112] (.useD 1128279264716699641593160603051818910016867213148676 [7,22,28,52,88,112] (.useD 377067425894257799480704287863706442073147644575744 [56] (.useD 1128279264716359359388494066129053396494816024625926 [7,14,29,54,60,112] (.useD 754134845559731938034062470518652103650082023342596 [7,27,29,30,51,53,54,58,60,112] (.useD 379990426402934385881393034069840779299336356954370 [7,29,30,46,60,78,92,108,112] (.useD 377067423128272580044356790862071610094867200377090 [7,27,29,30,46,54,58,60,112] (.useD 377067423128272569660391947332373470328711372898562 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (112224,(.useD 403374452688532169096197787915046574188921243436544 [30,46,54,60,70,92,112] (.useD 1139971280603110187256505493209092063103598744339212 [7,22,28,52,69,112] (.useD 377067425894257799480704287863706442073147644575744 [56] (.useD 1131202270779124738593502232097079321205054780835340 [7,27,30,51,54,58,60,67,112] (.useD 403374452688532169096197786415695215877737509422592 [14,28,70,88,108,112] (.useD 1131202270779124738593502232097079321205054780932876 [7,28,52,59,69,112] (.useD 1131202270779124769747283384205766155493579797333516 [7,22,52,67,112] (.useD 403374452688532169096197788214916845851144247182848 [22,52,70,92,112] (.useD 403374452688532169096197786415695215877805692028416 [14,44,70,92,104,112] (.useD 1139971280603110187256505492309481248116929733100300 [7,28,46,54,69,112] (.useD 1131202270779124769747283382406544525520240176825868 [7,14,44,67,104] (.useD 1131202270778614346440291122061843321603464639055372 [7,29,30,38,60,67,112] (.useD 1131202270779124769747283382406544525520035629008396 [7,14,28,67,88] (.useD 1131202270779124738593502231197468506218385769596428 [7,27,30,43,46,58,60,67,112] (.useD 1131202270779124738593502231197468506218385769693964 [7,28,44,59,69,112] (.useD 1139971288966400091409651729289481093222175955158540 [7,30,46,54,58,60,112] (.useD 1139971280603110187256505491409870433130260721861388 [7,14,28,44,69,112] (.useD 2923003982534204815986466822306404925611517689984 [30,46,58,60,70,90,92,106,108,112] (.useD 2923003982534204815986466972241540756723019563136 [30,54,58,60,70,90,92,112] .stop)))))))))))))))))))),
  (112233,(.useD 382913429677766343285854590641123199510672962584834 [7,22,28,112] (.useD 1128279264716699641593155650392050954626064984474374 [7,14,28,88] (.useD 1128279264716699641593145824242989126902678225584902 [7,14,28,56] (.useD 1505346687147903751626374892912261323884307117376520 [7,27,28,112] (.useD 377067423128272580044985664404408213260024491868418 [7,14,28,108,112] .stop)))))),
  (112234,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (112244,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (112333,(.useD 1122434334113167754767917588456390131325498040516608 [112] .stop)),
  (112334,(.useD 1122434339753688300003174593977374712292858971389958 [13,28,69,81,88] (.useD 1122433260955139321084280122194142598608160676840972 [7,14,28,67,81,88] (.useD 1122434339753688300003174593977374712292858971292422 [11,26,67,81,88] (.useD 1122434335572298559700841499413212820017892072407427 [15,30,49,54,56,71,112] (.useD 1122435404548937315634998333473469148769330655232774 [7,52,97,112] (.useD 374144419897337047892195531805016820513619134448132 [7,27,28,49,52] (.useD 2090952083678973558042508565941327176450051 [13,28,56,69,97,112] (.useD 1122434331522087703002212925680424409801878648686092 [7,22,28,49,52,112] (.useD 1122433260955139321084280122194142598608365224658444 [7,14,44,67,97,104] (.useD 179113834651879129436479506041634059433558145 [15,30,54,56,71,97,102,112] (.useD 1122434339819022514451994778962342636919964626420486 [15,30,46,54,58,60,71,113,120] (.useD 538702633423321142104810230030758265984434563 [7,38,97] (.useD 697069757865860111073623172465987374039169 [7,14,28,56,112] (.useD 707873058442164358159054225493528036786305 [15,27,28,55,56,71,112] (.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 379990426446830831984015316612794425289046954771722 [7,14,28,67,77,81] (.useD 379990426446833490438749139364589393055722586146058 [7,14,28,81,86] (.useD 374144419875558976490385069874702484041702953779716 [7,14,28,44,59,113,118,120] (.useD 379990426446833490438749139364589393055858951357706 [7,14,44,97,102] (.useD 379990426446830831984015316612794425289183319983370 [7,14,44,67,77,97] (.useD 1122434335604710455150060830029659909873463724179846 [7,13,30,46,53,54,59,60,69,113,120] (.useD 374144422662981995426716571987622683586456306352130 [25,28,69,73,81,88] (.useD 374144422662981995426716571987622683586456306319618 [25,26,67,73,81,88] (.useD 707872399060708774257106748254654923030657 [7,26,28,106,108,112] (.useD 1122435413042895617532003788307799615147266659156742 [15,30,54,58,60,71,81,86,88,110,112] (.useD 374144419897337047892195531805016677533127058456836 [7,28,49,52,69,112] (.useD 374144956487155250774635856201854742887834258047363 [7,22,29,38,45,51,53,60,67,112] (.useD 374144419886362946832104850660061353496856066327042 [7,28,46,54,59,70,108,112] (.useD 374144419897166917173824592759793996400910149943812 [7,14,27,28,57,89,105,108,113,118,120] (.useD 374144419875388835388054239059938660549310990582276 [7,27,28,43,44,112] (.useD 374144776709260224462661570805375379233748960739844 [7,14,51,53,54,60,83,85,86,92,99,101,102,108,113,116,120] .stop))))))))))))))))))))))))))))))))]
lemma batch6_132_ok : checkBatch 6 batch6_132 = true := by decide +kernel
def batch6_154 : Batch := [
  (112344,(.useD 1122434339753688300003174593977374712266676850753542 [13,28,37,49,56] (.useD 1122434339753688300003174593977374712266676850656006 [11,26,35,49,56] (.useD 1073887851080954325235135297105936960775569795 [7,22,67,112] (.useD 1122435410189457829716474302935671844501784419730182 [7,22,99,101,102,112] (.useD 180496742191046137788613523205370328500944897 [13,28,69,113,120] (.useD 180496742191046137788613523205370328500928641 [11,26,67,113,120] (.useD 374144955136919476324869858630489327484546559640592 [7,22,27,28,56,89,97,112] (.useD 5846007290290490761578461113615229179279867757447 [7,26,28,49,54,112] (.useD 374144422662981995426716571987622683577728932806658 [25,28,37,41,49,56] (.useD 2156286298126842946595519010831993774637830 [7,27,28,78,81,86,88] (.useD 718762099335051972203434308569269140488450 [7,22,27,28,81] (.useD 5846007290290490761603026486269798474655704662919 [7,26,28,56,81,86,112] (.useD 3549829654982024312382839272121865575907721 [7,25,26,28,56,97] (.useD 1122433263742222047348325131290514200693938178851590 [7,14] (.useD 374145133586517636662487887401505830602944320570906 [7,27,28,97,104,112] (.useD 374144422662981995426716571987622683586456306352130 [25,28,69,73,81,88] (.useD 374144422662981995426716571987622683586456306319618 [25,26,67,73,81,88] (.useD 718762099335049515666168851642820497277185 [7,22,28,70,81,112] (.useD 707872399060708774257106748254654923030657 [7,26,28,106,108,112] (.useD 718762099335047059128903394707575761043714 [7,22,27,28,49] (.useD 718762099335047059128903394711973807554817 [7,22,28,49,70,112] (.useD 374144422662981995426716571987622683577728932774146 [25,26,35,41,49,56] (.useD 1122433272236180349494423929983470523619184996451852 [7,26,28,97,102,112] (.useD 374144955213138074217157496080180080900703070061584 [7,22,27,28,43,45,57,75,77,89,97,108,112] (.useD 892803273770017413025860978682444507800306966 [7,22,27,28,46,52,56,97,108,112] (.fork 1 5 (.useD 1122433269317408346984783868475128457087114712974086 [26,67,97,112] (.useD 1122433269317408346984783868475128457087114713071622 [28,69,97,112] .stop)) (.useD 740540176173494013452325389707815937950214 [7,26,28,51,67,97,112] (.useD 374144785072379987760035018722140768683139677618956 [7,11,26,28,97,112] (.useD 1072624467723168618324523421734560149677376268 [7,19,21,22,52,99,101,112] .stop)))))))))))))))))))))))))))))),
  (112444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (113333,(.useD 1122434334113167754767917473306205813031863003906048 [88] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 1122434334113167754767917588456390131325496442486784 [104] .stop)))),
  (113334,(.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 1122435404548937315634998332573858333782457096176390 [7,28,81,88] (.useD 1122435404548937315634998333473469148769330655232774 [7,52,97,112] (.useD 538702633423321142104810230030758265984434563 [7,38,97] (.useD 374145136265220418269436785532257667395188768669954 [7,30,46,54,58,60,113,120] (.useD 374145133499575470734915784032916848766642018124290 [7,28,44,57,70,104,113,116] (.useD 374145133499575470734915784032916848766642550800898 [7,28,52,57,70,105,108,112] (.useD 374145136243612487969957231785598568365158331089154 [7,28,57,89,105,113,120] (.useD 1122435404548937315634998332573858333782661643993862 [7,44,97,104] (.useD 374145133499575470734915707266127303228756966048260 [7,25,28,113,118,120] (.useD 538702633423321142104810230030758162911510915 [7,14,73] (.useD 374145133499575470734915784032916705777353849110788 [7,28,44,57,69,104,113,116] (.useD 374145133499575470734915784032916705777354381787396 [7,28,52,57,69,105,108,112] (.useD 1122436472328802971530373682364124494534557422618124 [7,14,28,41,44,104,113,118] (.useD 1122436472328802971530373682364124494534560618677772 [7,22,28,49,52,105,110,112] (.useD 374145847167318259594510523604050284900693410120454 [7,26,28,43,46,57,67,104,113,114,116] (.useD 374145311905281852437254938877540565239076053123588 [7,11,13,14,38,67,104] (.useD 374145847167318259594510523604050284900693942797062 [7,26,28,51,54,57,67,105,106,108,112] (.useD 357519881305564429657360837794931422657528066 [7,27,30,58,60,67,88,105,110,113,118] (.useD 374145311905281852437254938877540565239076852138500 [7,19,21,22,38,67,112] (.useD 357519881305564429657360837794931422657544322 [7,28,59,69,88,105,108,113,116] (.useD 357519881305564429676552535181313694897307778 [7,28,44,59,69,89,104,113,116] (.useD 357519881305564429676552535181313695163646082 [7,28,52,59,69,89,105,108,112] (.useD 357519881305564429676552535181313695163629826 [7,27,30,51,54,58,60,67,89,105,110,112] (.useD 357519881305564429676552535181313694897291522 [7,27,30,43,46,58,60,67,89,104,113,118] (.useD 357519881305564432133089800709734787625025794 [7,27,28,43,44,73,78,113,118,120] (.useD 357519881305564432133089800709734787891364098 [7,27,28,51,52,81,86,105,110,120] (.useD 1122436472393116307724649552579155383029225882945036 [7,29,30,37,38,43,51,60,67,78,86,104,112] .stop)))))))))))))))))))))))))))))),
  (113344,(.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 538702633423321134735198433659965623641358723 [7,22,49] (.useD 1122435404548937315634998332573858333782457096176390 [7,28,81,88] (.useD 1073887851080954325235135297105936960775569795 [7,22,67,112] (.useD 357530769676691899319853650831191007561810178 [7,25,28,113,116,120] (.useD 1784713814070944402751502129872573832972321293 [7,22,28,56,69,97,112] (.useD 1122435410189457829716474302935671844501784419730182 [7,22,99,101,102,112] (.useD 2678148219255325034470504171787824836693345432 [7,28,97,104,112] (.useD 892716245209748576457016145744016382296637831 [7,26,28,56,97,112] (.useD 1073953697697220546202737133540920257994081420 [7,26,28,67,88,97] (.useD 1076708366549770261293779112083963562128621955 [7,30,89,99,101,102,105,113,120] (.useD 1073953697697220546202737133540920257994178956 [7,27,28,69,88,97] (.useD 1122435404548937315634998332573858333756274975539974 [7,28,49,56] (.useD 180496742191046137788613523205370328500944897 [28,57,69,89,105,113,120] (.useD 180496742191046137788613523205370328500928641 [26,57,67,89,105,113,120] (.useD 538702633423321142104810230030758162911510915 [7,14,73] (.useD 538702633423321134735198433659965622842343811 [7,14,41] (.useD 892748910328322331642299377748396408492294531 [7,26,28,57,67,104,112] (.useD 535925927305019689498236645364398106987217025 [7,26,28,57,102,104,112] (.useD 892748910328322331642299377748396408492310787 [7,26,28,57,69,104,112] (.useD 1428021495478469542370209867344093936504406791 [7,27,28,45,53,56,89,101,102,105,108,113,116] (.useD 2147209982711325707126798431845835512339334665 [7,26,28,43,51,56,89,99,102,105,106,113,114] (.useD 892748910328322339011911174119188948561477891 [7,26,28,69,89,104,112] (.useD 892748910328322339011911174119188948561461635 [7,26,28,67,89,104,112] (.useD 535925927305019691954773910821328953676939393 [7,26,28,89,102,104,112] (.useD 374146917647155685055875221152737485376219448049946 [7,22,28,69,84,88,97,108,112] (.useD 1613320303101310258428840044202284570002899331 [7,26,28,57,88,105,110,113,118] (.useD 1613320303101310265798451840573050927951430019 [7,26,28,46,54,56,89,105,113] .stop))))))))))))))))))))))))))))),
  (113444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (114444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop)))),
  (122222,(.useD 1148740290361761358919737465917764995007796283015168 [28,112] .stop)),
  (122223,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (122224,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (122233,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (122234,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (122244,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (122333,(.useD 751211842285070116459765510063961369741805284802560 [28,112] .stop)),
  (122334,(.useD 374144422641374054823772900905011003890838913712128 [60,92,108,112] (.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 3484748642888552412676769751113540684480512 [56,112] .stop)))),
  (122344,(.useD 8769013308987309483794533765469851545588849541888 [14] (.useD 1122433272105511920594882084113191897890980660085510 [7,26,28,99,112] (.useD 1122433272105511920594882084106163688398897308435206 [7,22,28,99,112] (.useD 2923003982534869470866129824410074316296236859521 [7,26,28,49,112] (.useD 2923003982534869470866129823238706067615678251137 [7,22,28,49,112] (.useD 2923003982534869470868586361675531247142926581889 [7,26,28,81,112] (.useD 2923003982534869470868586360504162998462367973505 [7,22,28,81,112] .stop)))))))),
  (122444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (123333,(.useD 374144419853780904926320360544093178974257008377856 [28,88,112] (.useD 374144419853780904926315447469562265112563628933120 [28,56,112] (.useD 374144419853610763742854939252334078478422426812416 [28,108,112] .stop)))),
  (123334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888552412676769751113539879223296 [44,104] .stop))))),
  (123344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 374145139052813578552755684308731066387451382661380 [7,22,28,97,108,112] (.useD 1122434339753688300003174593977374712266675240141574 [7,14,35,41,44] (.useD 374145139052813578552755684308731066387450849984772 [7,14,28,97,104,116] (.useD 1122434339753688300003174593977374712266676838171398 [7,22,35,49,52] (.useD 1122434339753688300003174593977374712292858958807814 [7,22,67,81,84] (.useD 1122434339753688300003174593977374712292857360777990 [7,14,67,73,76] (.useD 179113919057897426617036445383988954787774593 [7,22,28,89,102,105,108,112] (.useD 179113919057897426617036445383988954521436289 [7,14,28,89,102,104,113,116] (.useD 179113834651879446368322441076991787217747969 [28,69,89,105,108,112] (.useD 179113834651879443911785175620060940528025601 [28,57,69,105,108,112] (.useD 1122437559423776400905324129061286135336849150935826 [7,26,28,97,104,112] (.useD 179113919057897424160499179927058107831713921 [7,14,28,57,102,104,113,116] (.useD 179113919057897424160499179927058108098052225 [7,22,28,57,102,105,108,112] (.useD 357530770341305580357538853695683813686935681 [7,27,28,57,58,105,106,108,113,114,116,120] (.useD 357530770341305582814076119152614660376658049 [7,27,28,89,90,105,106,108,113,114,116,120] .stop)))))))))))))))))),
  (123444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (124444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop))))]
lemma batch6_154_ok : checkBatch 6 batch6_154 = true := by decide +kernel
def batch6_176 : Batch := [
  (133333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (133334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (133344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (133444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (134444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (144444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (222222,(.useD 1148740290361761358919737465917764995007796283015168 [28,112] .stop)),
  (222223,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (222224,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (222233,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (222234,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (222244,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (222333,(.useD 751211842285070116459765510063961369741805284802560 [28,112] .stop)),
  (222334,(.useD 377067425894257799480704287561493433913494804136192 [14] (.useD 8769011914939494909452994352700810172749504987523 [7,22,28,52,81,112] (.useD 2648240967627786117420510234757070745345841732879628 [7,13,28,49,54,56] (.useD 8769013308991297413087251001684609501371727807238 [7,22,28,81,110,112] (.useD 2648240967627786117420510234768784427832647318930956 [7,11,26,29,49,56] (.useD 8769013308991297414988612651508790529284190274310 [7,22,52,97,112] (.useD 2648240967627786117420510234768784427832647318963468 [7,13,27,28,49,56] (.useD 8769011914939494909452994356214914918791180812675 [7,28,54,58,81,112] (.useD 2648240967627786117420510234754728008848480611468812 [7,22,29,49,52] (.useD 8769013308991297414988612665565209513450906157062 [13,28,56,97,112] (.useD 8769013308991297413087251001684609501576275624710 [7,30,46,54,60,97,102,108,112] (.useD 8769013308991297414988612665565209513450906059526 [11,26,56,97,112] (.useD 8769013308995284855601907442751750686259028264454 [7,30,50,60,91,97,112] (.useD 377067423150050641062202332196027846620095604359426 [7,27,29,30,49,54,58,60] (.useD 8769013308991297413087251008712818993455079457542 [7,26,28,81,110,112] (.useD 8769011914939494909452994356214914918791187054979 [15,26,28,56,81,112] (.useD 1139971288965897580680126474882705035968871384942086 [7,30,46,54,58,60,91,93,107,109,112] (.useD 8769013308991297413087251008712818993659627275014 [7,30,46,58,60,97,106,108,112] (.useD 379990426424712446898609701561590140997184465699074 [7,27,29,30,43,45,46,49,58,60] (.useD 379990426424712446898609701559247404499823348482306 [7,29,30,45,46,49,54,60] .stop))))))))))))))))))))),
  (222344,(.useD 377067425894257799480704287561493433913494804136192 [14] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760587837120473683331143904018433 [13,28,49] (.useD 2090780602760590293657739140261990593724545 [11,26,81] (.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 1131202281864167111097798778809134106381374428644102 [7,26,28,97] (.useD 1131202281864167111097798778802105896889291076993798 [7,22,28,97] (.useD 2090780602760587837120473683331143904002177 [11,26,49] (.useD 2090780602760587837120473683331143901921409 [7,22,49] .stop)))))))))),
  (222444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (223333,(.useD 751211842285070116459765490869921246862171659354496 [22,88,112] (.useD 751211842285070116459765490869921246857807972581760 [22,56,112] (.useD 751211842285070116459765432845023680222019635429760 [14,88] (.useD 374144419853780904926320360544093178974257008345344 [26,88,112] (.useD 751211842285070116459765432845023680204564888338816 [14,56] (.useD 374144419853780904926315447469562265112563628900608 [26,56,112] (.useD 374144419853610763742854939252334078478422426812416 [28,108,112] .stop)))))))),
  (223334,(.useD 8769011914939494909452994349186705426707829113603 [7,22,52,81,112] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 8769013308991297414988610852287160555741619979014 [7,28,46,54,81,112] (.useD 3485005864083592963190191077229643306156803 [7,26,54,60,81,88,112] (.useD 8769013308991297414988612651508790529284190274310 [7,22,52,97,112] (.useD 2923003993509635185524436010205485924427333959938 [7,29,30,53,54,57,60,89,113,120] (.useD 2090952083678973557589189053701950988714371 [7,30,46,54,60,97,102,108,112] (.useD 8769013308991297414988610852287160555944569766662 [7,14,44,97,104] (.useD 3485005864083592963639996484723080085684995 [7,30,50,60,89,97,112] (.useD 2923003971731574087183043178361909639681979515138 [7,14,54,60,89,97,120] (.useD 8769013308991297414988610852287160555535474131718 [7,14,28,81,88] (.useD 179102945616137976318149980567336188844720257 [7,26,28,81,110,112] (.useD 2090952083678973557589189053701847915790723 [7,14,28,89,105,108,113,118,120] (.useD 179102945616137976318299915703167334437896321 [7,30,54,58,60,97,110,112] (.useD 179102945616137976318149980567336222936023169 [7,30,46,58,60,97,106,108,112] (.useD 374144421258381445024783931566696638156018999672961 [7,29,30,44,57,78,92,105,113,118,120] (.useD 374144421258381445024783931716631773987130767884417 [7,29,30,49,52,86,92,110,112] (.useD 374144421258381445024783931566696638155984908370049 [7,28,45,46,57,78,89,108,113,118,120] (.useD 374144419875388835225794962230725008918560735527170 [7,27,29,30,43,45,46,49,58,60] (.useD 377067423150050641062202331893814838460511483396354 [7,29,30,45,46,49,54,60] (.useD 374144419875388835225794962530595280580783739273474 [7,27,29,30,49,54,58,60] .stop)))))))))))))))))))))),
  (223344,(.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 2090780602760587837120473683331143901921409 [7,22,49] (.useD 8769013308991297414988610852287160555535474131718 [7,14,28,81,88] (.useD 719018645572063256215437832520889834471940 [7,26,28,54,81,88,112] (.useD 8769013308991297414973871628694418944273215161094 [7,14,28,49,56] (.useD 719016651851746782674241175513001508274692 [7,26,28,49,56,112] (.useD 6239674701180005984052814869240213254750595 [7,22,52,97] (.useD 3473773877174211000096935633174900179501185 [7,22,28,57,97,120] (.useD 374144601036361541928171538927776671615813976883329 [7,22,28,97,110,116,120] (.useD 374144601036361541928171538927776671615813710545025 [7,14,28,97,108,118,120] (.useD 360318534296920322243753491318498285420839170 [7,25,26,28,88,113,118] (.useD 3473944018398555715751723437853220750262530 [7,26,28,56,97] (.useD 2123619175326485646836954418128965947457923 [7,27,28,57,89,110,113,118,120] (.useD 360318532967773451145492068098972375251452162 [7,25,26,28,56,113,116] (.useD 181879820536010931299415882462337407851184257 [7,26,28,88,97] (.useD 2090865673393204736162168903705363237339265 [7,14,28,88,97,102] (.useD 752025365478469750672928943135310078903046 [7,26,28,54,57,88,105,113,116] (.useD 179113833987265448437180058989036408492015745 [7,26,28,81,99,101,102,112] (.useD 2090952083678973557589189053701847915790723 [7,14,28,89,105,108,113,118,120] (.useD 752024036331598652411505723613763596288774 [7,26,28,56,89,105,113,116] (.useD 2090952083678966187977392682909307846623619 [7,14,28,57,105,108,113,118,120] (.useD 3473859617572243394154103883173355621236994 [7,14,28,54,58,73,88,97] (.useD 1122434873544854170953961181677885286914428135063942 [7,26,28,97,106,108,114,116,120] (.useD 7633983693603182957938367492137467542389123 [7,14,28,56,97,118] (.useD 1072526976825045762201189788994929305313132931 [7,26,28,57,105,106,108,112] (.useD 3485003870362320838620778013398738778816899 [7,14,28,56,89,105,113,118] (.useD 1072526976825045769570801585365721845382300035 [7,26,28,89,105,106,108,112] (.useD 374144779453297231313743165474142183023119467282688 [26,74,82,88] (.useD 374144779453297231313743165474142183023119467315200 [28,76,84,88] (.useD 3485003870362328208232574384191278847984003 [7,14,28,57,88,105,113,118] .stop))))))))))))))))))))))))))))))),
  (223444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (224444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop)))),
  (233333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop))]
lemma batch6_176_ok : checkBatch 6 batch6_176 = true := by decide +kernel
def batch6_198 : Batch := [
  (233334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (233344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (233444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (234444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (244444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (333333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (333334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (333344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (333444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (334444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (344444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (444444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (1111111,(.useD 374144776643926020398435141880300023099242169041154 [7,29,30,60,92,112] .stop)),
  (1111112,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111113,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111114,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111122,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111123,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111124,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111133,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111134,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop)),
  (1111144,(.useD 374144776643926020398435102892442340518585935397122 [7,28] .stop))]
lemma batch6_198_ok : checkBatch 6 batch6_198 = true := by decide +kernel
def batch6_220 : Batch := [
  (1111222,(.useD 1131202270779124738348211956096017697206865789813510 [7,112] .stop)),
  (1111223,(.useD 379990426403614981687252560405164288897193997468680 [7,52] (.useD 1122433260955139320840891206950322550143300086727430 [7,60,92,108,112] (.useD 379990426403614981687252560412192498389277349118984 [7,59,60] .stop)))),
  (1111224,(.useD 379990426403614981687252560405164288897193997468680 [7,52] (.useD 374144419853780915310275261565638232198467435954690 [7,14,44] (.useD 374144419853780915310275261565638089209179266941188 [7,13,44] (.useD 379990426403614981687252560412192498389277349118984 [7,59,60] .stop))))),
  (1111233,(.useD 374144419853780915310275261565638232198399253348866 [7,14,28] (.useD 374144419853780915310275261565638089209111084335364 [7,13,28] (.useD 696983363238109066324865331880927288115329 [7,27,28] .stop)))),
  (1111234,(.useD 374144419853780915310275261565638232198399253348866 [7,14,28] (.useD 374144419853780915310275261565638089209111084335364 [7,13,28] (.useD 696983363238109066324865331880927288115329 [7,27,28] .stop)))),
  (1111244,(.useD 374144419853780915310275261565638232198399253348866 [7,14,28] (.useD 374144419853780915310275261565638089209111084335364 [7,13,28] (.useD 696983363238109066324865331880927288115329 [7,27,28] .stop)))),
  (1111333,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1111334,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1111344,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1111444,(.useD 1076643032350898324314786830890308290578792835 [7,112] .stop)),
  (1112222,(.useD 1131202270779124738348211840945833378913230753202950 [7,88] (.useD 1131202270779124738348211840945833378887048632566534 [7,56] (.useD 2923003971645169074516455333110939701144316821504 [28,108,112] .stop)))),
  (1112223,(.useD 379990426403614981687252559805423745572611624764424 [7,28,52] (.useD 1131202270779124738350113315946620248261235681985286 [7,60,92,108,112] (.useD 1131202270779124738348211840945833378887048632566534 [7,56] .stop)))),
  (1112224,(.useD 379990426403614981687252559805423745572611624764424 [7,28,52] (.useD 379990426403614981687252559805423745572747457299464 [7,44] (.useD 1131202270779124738348211840945833378887048632566534 [7,56] .stop)))),
  (1112233,(.useD 379990426403614981687252559805423745572542909481992 [7,28] .stop)),
  (1112234,(.useD 379990426403614981687252559805423745572542909481992 [7,28] .stop)),
  (1112244,(.useD 379990426403614981687252559805423745572542909481992 [7,28] .stop)),
  (1112333,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1112334,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1112344,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1112444,(.useD 1076643032350898324314786830890308290578792835 [7,112] .stop)),
  (1113333,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1113334,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop))]
lemma batch6_220_ok : checkBatch 6 batch6_220 = true := by decide +kernel
def batch6_242 : Batch := [
  (1113344,(.useD 1122434334113167785919797147708135307720798368793350 [7] .stop)),
  (1113444,(.useD 1076643032350898324314786830890308290578792835 [7,112] .stop)),
  (1114444,(.useD 1076643032350898324257211738731161473060487555 [7,88] (.useD 1076643032350898324257211738731148382000169347 [7,56] (.useD 1076643032350898324314786830890308289779777923 [7,104] .stop)))),
  (1122222,(.useD 1148740290361761358919737465917764995007796283015168 [28,112] .stop)),
  (1122223,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1122224,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1122233,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1122234,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1122244,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1122333,(.useD 751211842285070116459765510063961369741805284802560 [28,112] .stop)),
  (1122334,(.useD 2923003971901715270638560649936743643878862717442 [7,14,28,52,112] (.useD 2923003971901715270638560649936600654590693703940 [7,13,28,52,112] (.useD 697068433870404139489676334028092415705345 [7,14,28,108,112] (.useD 697068433870404139489676262533448331198594 [7,13,28,108,112] (.useD 2923003971817298908631889954830315332088094556416 [14,28,56,112] (.useD 2923003971817298908631889954830172342799925542914 [13,28,56,112] (.useD 2923003971731574087178091420547648722336015778050 [7,28,52,59,112] (.useD 2923003971731574087178091420547648722336019939586 [15,27,28,55,56,112] (.useD 696983363278673904874981786567320992235649 [7,27,28,107,108,112] .stop)))))))))),
  (1122344,(.useD 8769013308987309483794533765469851545588849541888 [14] (.useD 8769013308987309483794533765469851545588849541126 [13] (.useD 8769021672791656272297406736393795532992209520914 [7,27,28,112] .stop)))),
  (1122444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (1123333,(.useD 374144419853780904926320360544093178974257008377856 [28,88,112] (.useD 374144419853780904926315447469562265112563628933120 [28,56,112] (.useD 374144419853610763742854939252334078478422426812416 [28,108,112] .stop)))),
  (1123334,(.useD 2923003971901715270643512410093741058586476380418 [7,28,52,88,112] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 697154174309313332989231361146926621868290 [7,28,88,108,112] (.useD 697154174309313352180928747529199127970050 [7,28,52,108,112] (.useD 697154174309313352180928747529198861631746 [7,28,44,104,112] .stop)))))),
  (1123344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 179103115767786840793022663903380748204327170 [7,28,108,112] .stop)))),
  (1123444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (1124444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop)))),
  (1133333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (1133334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (1133344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (1133444,(.useD 538669964322255681703282311514005900139429888 [112] .stop))]
lemma batch6_242_ok : checkBatch 6 batch6_242 = true := by decide +kernel
def batch6_264 : Batch := [
  (1134444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (1144444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (1222222,(.useD 1148740290361761358919737465917764995007796283015168 [28,112] .stop)),
  (1222223,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1222224,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1222233,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1222234,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1222244,(.useD 377067425894257799480704287563836170410856454062080 [28] .stop)),
  (1222333,(.useD 751211842285070116459765510063961369741805284802560 [28,112] .stop)),
  (1222334,(.useD 377067425894257799480704287561493433913494804136192 [14] (.useD 2923003971817298908631889952487435845438802051330 [7,22,52,112] (.useD 8769013308989303326746377186519924760449174831878 [7,27,29,30,51,53,54,60,112] (.useD 385836432952941241593734486992772592126748413592326 [7,29,30,46,54,60,86,92,102,108,112] (.useD 2923003971817298908631889954830172342799925542914 [13,28,56,112] (.useD 2923003971731563702584374048660793768397357744386 [7,30,46,54,58,60,112] (.useD 2923003971645833688833717130666224954077964419201 [7,27,29,30,57,58,60,112] (.useD 2923003971730244939673206242404943153692552495362 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (1222344,(.useD 377067425894257799480704287561493433913494804136192 [14] (.useD 697069098484402032249844097283042263990402 [7,13,22,28,112] (.useD 17538025920823098127022853452680601642900266304649 [7,27,28,112] .stop)))),
  (1222444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (1223333,(.useD 751211842285070116459765432845023680222019635429760 [14,88] (.useD 1122433263743242894207615479574387546138464435143430 [7,27,29,30,88,112] (.useD 751211842285070116459765432845023680204564888338816 [14,56] (.useD 1122433263743242894207600740350794804553384296809222 [7,27,29,30,56,112] (.useD 751211842285070116459765490869921246862171659354496 [22,88,112] (.useD 751211842285070116459765490869921246857807972581760 [22,56,112] (.useD 374144419853610763742854939252334078478422426812416 [28,108,112] .stop)))))))),
  (1223334,(.useD 2923003971817304100611835988373733914405291245826 [7,22,28,52,88,112] (.useD 2923003971817309292591800916087146703421282795778 [7,28,46,54,88,112] (.useD 2923006759665016655025591403427022760266497589764 [7,27,29,30,51,53,54,60,88,112] (.useD 1122434334113167754767917473306205813005680883269632 [56] (.useD 2091207295453213581511512979246450439455107 [7,29,30,46,54,60,102,104,112] (.useD 696984022660129488778109711874673394860161 [7,30,46,54,58,60,112] (.useD 1131202270779124738593502231197578750959564079006470 [7,29,30,45,46,60,78,92,108,112] (.useD 1131202270779124738593502232097189565946233090245382 [7,29,30,53,54,60,86,92,110,112] (.useD 696983363278673904874981786567320992235649 [7,27,29,30,60,92,107,108,112] .stop)))))))))),
  (1223344,(.useD 697069098484404508129922667485040155328641 [7,22,28,88,112] (.useD 697069098484402051592657210554193465606273 [7,22,28,56,112] (.useD 5846007246735656173706148772262407315463380042373 [7,14,28,54,88,112] (.useD 6272597020056961584820814951741545607381379 [7,27,29,30,88] (.useD 5846007246735656173693866085935122665593618203269 [7,14,28,56,112] (.useD 6272595026336654937428680122452680353300867 [7,27,29,30,56] (.useD 696984027892671797334107981406011362672769 [7,14,28,108,112] (.useD 696984027892671797484043117237122864545921 [7,22,28,110,112] (.useD 696983363278673904874981786567320992235649 [7,27,28,107,108,112] .stop)))))))))),
  (1223444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (1224444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 538669964322255681703282311514005899340414976 [104] .stop)))),
  (1233333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (1233334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (1233344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (1233444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (1234444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop))))]
lemma batch6_264_ok : checkBatch 6 batch6_264 = true := by decide +kernel
def batch6_286 : Batch := [
  (1244444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (1333333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (1333334,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (1333344,(.useD 1122434334113167754767917472406594998018807311728640 [28] .stop)),
  (1333444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (1334444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (1344444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (1444444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (2222222,(.useD 385836432930650067173598523513223020681526601892098 [7,29,30,60,91,92,112] (.useD 385836432930650067173598523513223020677162915119362 [7,29,30,59,60,92,112] (.useD 1139971283325369091226843248706737716259932384362496 [28,108,112] .stop)))),
  (2222223,(.useD 1148740290361761358919737348954247719843612938404614 [7,28] .stop)),
  (2222224,(.useD 1148740290361761358919737348954247719843612938404614 [7,28] .stop)),
  (2222233,(.useD 1148740290361761358919737348954247719843612938404614 [7,28] .stop)),
  (2222234,(.useD 1148740290361761358919737348954247719843612938404614 [7,28] .stop)),
  (2222244,(.useD 1148740290361761358919737348954247719843612938404614 [7,28] .stop)),
  (2222333,(.useD 1131202270779124707196332280787394270126132869300998 [7,112] .stop)),
  (2222334,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop)),
  (2222344,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop)),
  (2222444,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop)),
  (2223333,(.useD 1131202270779124707196332165637209951832497832690438 [7,88] (.useD 1131202270779124707196332165637209951806315712054022 [7,56] (.useD 1894106122678095397956126544609458294868020428014858 [7,29,30,60,92,108,112] .stop)))),
  (2223334,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop)),
  (2223344,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop)),
  (2223444,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop))]
lemma batch6_286_ok : checkBatch 6 batch6_286 = true := by decide +kernel
def batch6_308 : Batch := [
  (2224444,(.useD 377067425894257799480704287561475131284609166246146 [7] .stop)),
  (2233333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (2233334,(.useD 751211842285070116459765432241750729505055197741443 [7,28] .stop)),
  (2233344,(.useD 751211842285070116459765432241750729505055197741443 [7,28] .stop)),
  (2233444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (2234444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (2244444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (2333333,(.useD 374144776643926010014475250110740289879736076763136 [28,112] .stop)),
  (2333334,(.useD 374144419853780904926315369800819168090648444207362 [7,14,28] (.useD 374144419853610763742854900566707994916612099571970 [7,27,28] (.useD 374144419853780904926315370100689439752871447953666 [7,22,28] .stop)))),
  (2333344,(.useD 374144419853780904926315370100689439752871447953666 [7,22,28] (.useD 696984022660127032240853477752879246770305 [7,29,30,46,54,60] (.useD 374144419853610763742854900566707994916612099571970 [7,27,28] (.useD 696984022660129488778118934683725936492673 [7,29,30,78,86,92] (.useD 535915038264086239463496149239135653603622912 [28,108,112] .stop)))))),
  (2333444,(.useD 538669964322255681703282311514005900139429888 [112] .stop)),
  (2334444,(.useD 538669964322255681645707219354859082621124608 [88] (.useD 538669964322255681645707219354845991560806400 [56] (.useD 535904149233537066329884594516280181667168256 [28,104,112] .stop)))),
  (2344444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (2444444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (3333333,(.useD 374144776643926010014475250110758880738997862203650 [7,29,30,60,92,112] .stop)),
  (3333334,(.useD 374144776643926010014475211122901198158341628559618 [7,28] .stop)),
  (3333344,(.useD 374144776643926010014475211122901198158341628559618 [7,28] .stop)),
  (3333444,(.useD 179102944946331679091274776804953373473259649 [7,112] .stop)),
  (3334444,(.useD 179102944946331679072083079418571100967157889 [7,88] (.useD 179102944946331679072083079418566737280385153 [7,56] (.useD 179102944946331679091274776804953373206921345 [7,104] .stop)))),
  (3344444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (3444444,(.useD 179092055915782505919131072693061005510459392 [28,112] .stop)),
  (4444444,(.useD 179092055915782505919131081988490636403179649 [7,29,30,60,92,112] .stop))]
lemma batch6_308_ok : checkBatch 6 batch6_308 = true := by decide +kernel
lemma complete6 : Complete 6 := by
  apply by_batches 6 [batch6_0,batch6_22,batch6_44,batch6_66,batch6_88,batch6_110,batch6_132,batch6_154,batch6_176,batch6_198,batch6_220,batch6_242,batch6_264,batch6_286,batch6_308]
  · decide +kernel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨batch6_0_ok,batch6_22_ok,batch6_44_ok,batch6_66_ok,batch6_88_ok,batch6_110_ok,batch6_132_ok,batch6_154_ok,batch6_176_ok,batch6_198_ok,batch6_220_ok,batch6_242_ok,batch6_264_ok,batch6_286_ok,batch6_308_ok⟩
end P.Cert


namespace P.Cert
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
def batch7_0 : Batch := [
  (0,(.useD 23015055054805162870509548663788664490725245057 [7,29,30,60,92,112] .stop)),
  (1,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (2,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (3,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (4,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (11,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (12,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (13,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (14,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (22,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (23,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (24,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (33,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (34,(.useD 23015055054805162870490054734947374162608423041 [7,28] .stop)),
  (44,(.useD 696898292646695744359056474089197483868161 [28,69,89] (.useD 696898292646695744359056474084833797095425 [28,37,57] (.useD 179102859886124859467038180640549881558122753 [15,23,28,39,71,102,123] (.useD 23015055054805162870490054725724002125753630849 [7,27,28] (.useD 179102859886124859467038189864484868366336259 [7,28,97] (.useD 696898292646695744357885105836153238470785 [22,35,53] (.useD 69046558961021552458043615953790785252413768451 [23,28,71,78,83,85,86,90] (.useD 69046558961021552458043615953790759070293132035 [23,28,39,46,51,53,54,58] (.useD 696898292646695744357885105840516925243521 [22,67,85] .stop)))))))))),
  (111,(.useD 23015065943840904023627577129176307349948743809 [7,112] .stop)),
  (112,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (113,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (114,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (122,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (123,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (124,(.useD 23015055054805162870490053545132381408071794817 [7] .stop))]
lemma batch7_0_ok : checkBatch 7 batch7_0 = true := by decide +kernel
def batch7_22 : Batch := [
  (133,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (134,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (144,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (222,(.useD 8906029022156854869444890938353476773983671025664 [112] .stop)),
  (223,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (224,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (233,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (234,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (244,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (333,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (334,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (344,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (444,(.useD 374144776665532621470552774389854436675681154793730 [7,112] .stop)),
  (1111,(.useD 23015065943840904023608385431789925077442642049 [7,88] (.useD 23015065943840904023608385431789920713755869313 [7,56] (.useD 23015065943835711726769043491362769607887716481 [7,29,30,60,92,108,112] .stop)))),
  (1112,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1113,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1114,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1122,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1123,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1124,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1133,(.useD 23015055054805162870490053545132381408071794817 [7] (.useD 23015076832871453196780530325644752605904126209 [15,23,27,30,67,78,86,88] (.useD 69043804120008011360308553233295196513173012609 [15,23,27,28,56,88,103,108,116] (.useD 69043804120008011360308553242446510955989844225 [15,23,26,29,56,88,99,110,118] (.useD 23015076832876645493639065143977849107653853313 [27,35,56] (.useD 46029467656496386080953133375761416577880178947 [15,23,27,29,43,51,57,62,67,77,85,88,97,110,118] (.useD 23015076832876645493639065143977849107653869696 [30,38,56] (.useD 23015076832876645493639065143977849107653869569 [29,37,56] (.useD 23015076832876645493639065143977853471340642432 [30,70,88] (.useD 23015076832876645493639065143977853471340642305 [29,69,88] (.useD 69043804120008011360308553242446510955989844098 [15,23,25,30,56,88,99,109,117] .stop)))))))))))),
  (1134,(.useD 23015055054805162870490053545132381408071794817 [7] .stop))]
lemma batch7_22_ok : checkBatch 7 batch7_22 = true := by decide +kernel
def batch7_44 : Batch := [
  (1144,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1222,(.useD 8906029022156854869444890938353476773983671025664 [112] .stop)),
  (1223,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1224,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1233,(.useD 23015055054805162870490053545132381408071794817 [7] (.useD 68509979946757978066166249227782079805537697795 [13,37,56] (.useD 68509979946757978066166249227782079805537649027 [11,35,56] (.useD 68509979946757978066166249227782079805537698176 [14,38,56] (.useD 68509979946757978066166249227782092896597967235 [11,67,88] (.useD 68509979946757978066166249227782092896598016003 [13,69,88] (.useD 68509979946757978066166249227782092896598016384 [14,70,88] (.useD 137554644470725435661888359632981403094015280265 [11,19,25,26,56,88,99,105,106,113,114] (.useD 137554644470725435661888359632981403094015426569 [13,21,25,28,56,88,101,105,108,113,116] (.useD 137554644470725435661888359632981403094015427712 [14,22,26,28,56,88,102,106,108,114,116] .stop))))))))))),
  (1234,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1244,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1333,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1334,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1344,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (1444,(.useD 374144776665532621470552774389854436675681154793730 [7,112] .stop)),
  (2222,(.useD 8906029022156854869444775788169158480348634415104 [88] (.useD 8906029022156854869444775788169158454166513778688 [56] (.useD 8906029022156854869444890938353476773982072995840 [104] .stop)))),
  (2223,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2224,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2233,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2234,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2244,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2333,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2334,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2344,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (2444,(.useD 374144776665532621470552774389854436675681154793730 [7,112] .stop)),
  (3333,(.useD 23015055054805162870490053545132381408071794817 [7] .stop))]
lemma batch7_44_ok : checkBatch 7 batch7_44 = true := by decide +kernel
def batch7_66 : Batch := [
  (3334,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (3344,(.useD 23015055054805162870490053545132381408071794817 [7] .stop)),
  (3444,(.useD 374144776665532621470552774389854436675681154793730 [7,112] .stop)),
  (4444,(.useD 374144419853609444899452871403755392597311960940802 [7,49,54] (.useD 374144776665532621470552736006459663911136142590210 [7,88] (.useD 374144776665532621470552736006459663902408769044738 [7,56] (.useD 374145136265048968628435616424062379709358059651588 [7,61,62,93,94,99,101,102,104,112] (.useD 374144419853609444899452871403755249616819352272898 [45,69,104] (.useD 374144419853609444899452871403755392597311428264194 [7,41,46] (.useD 374144419853609444899452871403755249616819884949506 [53,69,112] (.useD 1122433796172509674463179784648193074396987310260611 [7,91,93,94,107,109,110,115,117,118,120] .stop))))))))),
  (11111,(.useD 23015055139875754283831514463279536343598776320 [28,112] .stop)),
  (11112,(.useD 696983363238109085818794101113661367009280 [28,112] .stop)),
  (11113,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (11114,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (11122,(.useD 22836660152398994230984661302694908378788954112 [28,112] .stop)),
  (11123,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (11124,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (11133,(.useD 23015055139875754283812020534438246015481954304 [28] (.useD 23015087721907194666811361144480876014029783298 [15,23,27,39,43,51,60,71,75,83,92,97,108,116,120] (.useD 23015066028911495756318730260404828096857899009 [25,56,97] (.useD 23015066028911495756318730260404828096589480064 [14,44,98] (.useD 23015066028911495756318730260404828096855818241 [21,52,97] (.useD 23015066028911495756318730260404828096857899136 [26,56,98] (.useD 23015066028911495756318730260404828096855818368 [22,52,98] (.useD 23015066028911495756318730260404828096589479937 [13,44,97] .stop))))))))),
  (11134,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (11144,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (11222,(.useD 8906029022156854869444890938353476773983671025664 [112] .stop)),
  (11223,(.useD 8769013308987309483794534672108876024547358375936 [52] (.useD 45672623151283182615629040637085266440987099264 [14,60,92,108,112] (.useD 45672623066212631450232974887624238950304989185 [13,60,92,108,112] (.useD 5868843209646162235102386625800004904727049420928 [14,28,56,112] (.useD 5868843209646162235102386625799933410082964914177 [13,28,56,112] (.useD 2945839934899280655232742865861580079092138524801 [15,27,28,55,56,112] (.useD 22836659982247467058549407793015561053160882305 [7,27,28,107,108,112] .stop)))))))),
  (11224,(.useD 68509980201969631562412021568324322186162651520 [52,70,112] (.useD 68509980201969631562412021568109838253909131267 [52,69,112] (.useD 45672612263597600593065650541907727959032169219 [7,14,28,52,67,112] (.useD 22836671041434736017927992252747985078527770880 [28,44,70,112] (.useD 22836670871293633687135860753825930097163550722 [13,28,44,69,112] (.useD 2945839934814210063816945021154814637741625606400 [14,28,56,112] (.useD 68511341331453013901357129898789202699636228483 [22,52,67,112] (.useD 2945839934814210063816945021154743143097541099522 [13,28,56,112] (.useD 22836649178962508209697135328781160961401717122 [7,14,28,44,67,112] (.useD 69049347064595038960326181542169961756035694979 [15,27,28,55,56,67,112] (.useD 68686981307806123948930356077904500383046205571 [13,28,44,67,112] (.useD 69049347064595038960326181542169961756029452675 [15,23,28,52,59,67,112] (.useD 896897464159828757182754449883124193277575684 [7,27,28,43,44,67,112] (.useD 22836681930470518052797374386862112755182288899 [28,44,53,69,112] (.useD 22836660067323251085623366789101924119507648642 [15,27,28,55,56,71,75,77,112] (.useD 22836660067323251085623366789173418763592155393 [15,27,28,55,56,71,75,78,112] (.useD 23015066028911496070755502600147279900051538050 [7,28,44,59,69,112] .stop)))))))))))))))))),
  (11233,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 22836659982247467058549558908743012882076156033 [7,27,28,112] (.useD 68511406665651764136450860034462503376397582720 [14,60,92,98,108,116,120] (.useD 68511406665651764136450860034462503376397582339 [13,60,92,97,108,116,120] (.useD 707872393787284714500944261553229746159745 [7,27,28,97,102] (.useD 45851040001907209635611364514594739044120297729 [7,14,60,92,99,102,108,116] (.useD 2968675919591160542844792678433278797167886123267 [7,13,52,59,84,91,97,102,120] (.useD 22836692819506218962941412885128650338210972032 [14,26,44,56,92,98] (.useD 2968675919591160542844792678433278797167890284930 [11,14,55,56,87,88,97,106,116] (.useD 45851040001907209635611364514594739044120297602 [7,13,60,92,97,108,116] (.useD 2968675919591160542844792678433278797167886123394 [7,14,52,59,84,91,97,102,120] (.useD 2968675919591160542844792678433278797167890284803 [11,13,55,56,87,88,97,106,116] (.useD 22836692819506218962941412885128650338210971651 [13,25,44,56,92,97] (.useD 22836681845394693148904778945500491519717556354 [11,13,44,55,56,97,106] (.useD 45672666622355556767993628161762130831853240706 [11,14,51,56,83,90,92,99,105,106,108,113,114] (.useD 45672644929354706437422710769329911792230498691 [7,11,60,92,97,108,116,120] (.useD 718761434721054079746678376228930826813569 [15,27,29,30,43,44,55,56,97,98] (.useD 137554644470725435661888359632981403093990311049 [7,19,21,22,52,84,99,101,102,113,114] .stop)))))))))))))))))))),
  (11234,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 23015066028911495753842850181906120708691345537 [15,23,27,28] .stop)))),
  (11244,(.useD 22836659982252659038476099685536676193310359680 [14,28] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 717097620251044714051817350931805793715011971 [7,27,28,35,67,112] (.useD 1122435410124634132281310165748248591442895985378834 [7,27,28,67,97,112] (.useD 1078069240836833548963335895330038773815755523 [15,23,27,28,35,71,98,112] (.useD 1078069240836833556332947691700831313884922627 [15,23,27,28,67,98,112] (.useD 1122435410124634132281280687301063108272735708710418 [7,27,28,35,97,112] (.useD 707872398979896009806930968852820041695362 [7,27,28,37,49] (.useD 707872398979896009806931040351827812974849 [7,27,28,70,81,90] (.useD 179124723687620916360468823645113453192987012 [7,27,28,75,77,81] (.useD 374144419853779586082918253712379177004224770769154 [7,27,28,97,102,122] (.useD 707872398979896009806931040347464126202113 [7,27,28,38,49,58] (.useD 23015087721912387280582547209686315610132218114 [7,19,28,43,45,46,49] .stop)))))))))))))),
  (11333,(.useD 23015055139870562303885477396389283675116666880 [112] (.useD 23015066028906303773896965411334945018675724417 [11,97,104] (.useD 23015066028906303773896965411334945018673643649 [7,97,100] (.useD 23015066028906303773896965411334940620895568001 [7,49,52] (.useD 23015076832876645493639065143977849073294131329 [15,19,28] (.useD 23015066028906303773896965411334940620897648769 [11,49,56] (.useD 46029467656496386080953133375761412179565248899 [7,11,29,30,45,46,51,60,67,77,78,92,108,113,118,122] (.useD 23015066028906303773896965411334944984582340737 [7,81,84] (.useD 23015076832876645493639065143977849107385434241 [15,35,44] (.useD 23015066028906303773896965411334944984584421505 [11,81,88] .stop))))))))))),
  (11334,(.useD 538702633423321142104810230030758163716817280 [14,28,82] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 23015066028911495753862192994947897215808454784 [14,28,50] (.useD 23015066028911495753862192994947897215808454657 [13,28,49] (.useD 357498018838488353465682692865883278879523202 [7,14,28,67,112] (.useD 23193461101464040150676314756745087437261258880 [14,60,70,98,112] (.useD 70654968055785524648921112235645413376382829321 [7,28,52,67,77,97,112] (.useD 23193461101464040150676314756745087437261258753 [13,60,69,97,112] (.useD 740454435612258955031139997682925628866689 [15,39,44,71,76,97,98,100,104] (.useD 1122437545420480456208874832727565724455660731697426 [7,11,28,67,112] (.useD 69580415971499344862179008304581860426816471427 [7,51,52,99,112] (.useD 538702633423321142104810230030758265990725635 [13,44,97] (.useD 69580415971499344862179008304581860426822713731 [11,51,56,99,112] (.useD 179113834646687149471101987364903912965439745 [7,28,52,59,70,81,112] (.useD 179113834646687149471101987364903912967520513 [15,27,28,55,56,71,75,78,81,86,90,112] (.useD 179113834646687149471101987293409268883013762 [15,27,28,55,56,71,75,77,81,112] (.useD 179113834646687149471101987293409268880932994 [7,28,52,59,69,81,86,112] (.useD 23015065943840904340521035488775217891940237313 [56,73,97,112] (.useD 69045198086734488212266500716890426545014882691 [15,44,71,75,77,78,97] (.useD 23015065943840904340521035488775217891938156545 [52,69,97,112] (.useD 179113834651879129436479515265006096290447361 [13,28,56,76,97,112] (.useD 23015065943840904340521035488775217891938156672 [52,70,98,112] (.useD 23015065943840904340521035488775217891940237440 [56,74,98,112] (.useD 179113834651879129436479515265006096290447488 [14,28,56,76,98,112] (.useD 23015076832876645493639065143977849073294131329 [15,19,28] (.useD 230144485440198644103561475530876114709736752652 [7,11,28,44,51,77,78,81] (.useD 1122435404744433585420770226933105247109910072854802 [7,11,28,44,51,67,113,114] (.useD 23015076832876645493639065143977849107385434241 [15,35,44] (.useD 23015066028906303773896965411334940620895568001 [7,49,52] (.useD 92058216636639028382535499759052765422862533124 [15,23,27,28,71,75,77,78,83,108,112] (.useD 23015066028906303773896965411334940620897648769 [11,49,56] (.useD 46029445963495494868650207506987365862459080832 [14,28,44,54,58,76,86,90,102,106,112] (.fork 0 4 (.useD 46029435074459753715532026736129336014087930113 [15,55,59,60,71,75,78,99,112] (.useD 46029435074459753715532026736129336014087929986 [15,55,59,60,71,75,77,97,112] (.useD 357541574976261936711130716321369722657505926 [7,11,28,77,81,86] (.useD 179124723687620916360468823716608097277493763 [7,27,28,75,78,81,86] (.useD 535958426264902957061792609069120772571743239 [7,11,28,44,51,78,97,102] (.useD 535958426264902957061792608997626128487236488 [7,11,28,44,51,77,97,118] .stop)))))) (.useD 179113749576095102323834883872276564852883714 [7,11,44,97] (.useD 179113749576095102323834883872276530761580802 [7,11,28,81] .stop))))))))))))))))))))))))))))))))))))]
lemma batch7_66_ok : checkBatch 7 batch7_66 = true := by decide +kernel
def batch7_88 : Batch := [
  (11344,(.useD 538702633423321142104810230030758163716817280 [14,28,82] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 538702631429480091737749897909666107602551168 [14,28,38,50] (.useD 538702631429480091737749897909666107602550787 [13,28,37,49] (.useD 1072494056515466011076969810644371540893861382 [7,14,28,67,102,112] (.useD 1122438624219539858921495177672416680080598865479954 [7,11,28,51,67,112] (.useD 374145133466823973109985770055586503694119413564290 [7,14,28,51,70,99,112] (.useD 374144776654729995934046170446347433373643147608455 [7,28,67,77,97,112] (.useD 1073887851080954325235138811210683002451443715 [13,28,69,112] (.useD 1076708111353571953795924201067806937220956547 [15,28,51,99,108,112] (.useD 69581777102976447500285840095254578325857812870 [15,28,51,71,75,77,83,99,112] (.useD 1072526723607113530593857811719391560733967494 [7,14,28,99,101,102,113] (.useD 1122434331357984553290460038666492483824114691261196 [7,11,28,67,97,112] (.useD 1613287125601691149555765215284367141187404934 [7,11,28,35,102,112] (.useD 1122437550995666755845333337798423479504568129359634 [7,11,28,67,102,112] (.useD 1072526723607113530593857811719391560733967113 [7,13,28,97,102] (.useD 1613287125601691149555765215069883208933884681 [7,11,28,35,101,112] (.useD 1073888108302148400249989598769144483696133254 [14,28,51,67,112] (.useD 1076675446240189537438833965802706278279070083 [15,28,51,71,75,77,78,99,112] (.useD 179135527652770336787494111098013095022346369 [15,23,28,44,51,52,56,77,78,103,112] (.useD 1122434331390908850556122102362766417996495091500556 [7,11,28,97,102,106] (.useD 357530600869928414619957082198343263878955139 [7,13,21,25,28,49] (.useD 357530600869928414619957082198343263878955393 [7,14,22,26,28,50] (.useD 179113749576095102323834883872276530761580802 [7,11,19,28,81] (.useD 69045198086734488212266500716890413351680655747 [15,28,39,43,45,46,49] (.useD 374144776709258905619259541647144998156231029883136 [14,28,44,50,52,56,86,102,112] (.useD 179113749576095099867297618415345684071858434 [7,11,19,28,49] (.useD 69580448383394794081509624751671715999279792515 [15,23,27,28,103,107,108,112] (.useD 345217724634666408862489405442882991404328617484 [15,19,28,39,43,45,46,71,75,77,78,112] (.fork 0 4 (.useD 179124723687620913903931558188178242816491908 [7,27,28,43,45,49,54] (.useD 179124723687620916360468823716608097277493763 [7,27,28,75,78,81,86] (.useD 357541574976261936711130716321369722657505926 [7,11,28,77,81,86] (.useD 179124723687620913903931558259672886900998659 [7,27,28,43,46,49,54] .stop)))) (.useD 179113749576095099867297618415345684071858434 [7,11,28,49] (.useD 179113749576095102323834883872276530761580802 [7,11,28,81] .stop))))))))))))))))))))))))))))))))),
  (11444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (12222,(.useD 8906029022156854869444775788169158480348634415104 [88] (.useD 8906029022156854869444775788169158454166513778688 [56] (.useD 2923003971645169074516455333110939701144316821504 [28,108,112] .stop)))),
  (12223,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12224,(.useD 68509979946757978066166249227782092896598016003 [13,28,69,88] (.useD 8906029022156854869444775788169158454166513778688 [56] (.useD 68509980201969631562412021568324322186162651520 [52,70,112] (.useD 68509980201969631562412021568324322185363636608 [44,70,104] (.useD 68509979946757978066223824319941239714116321283 [21,52,69,112] (.useD 68509979946757978066223824319941239713317306371 [13,44,69,104] (.useD 2923003982534204815986466972241541319672973000705 [28,52,69,84,108,112] (.useD 2923003982534204815986466822306405488561471127553 [28,44,69,76,112] (.useD 2968678663713264068201585196001389655298528051458 [7,28,44,67,112] (.useD 2968678663713264068201585495871661317521531797762 [7,28,52,67,112] (.useD 2991511871956236301275885515839977297026599682052 [28,52,69,89,108,112] (.useD 2991511871956236301275885515839977297025800667140 [28,44,69,89,104,112] (.useD 22836670956358992555654046501433404717168361730 [7,25,28,81,88] (.useD 2991511871956236301275866324142590914685378297860 [28,69,88,108,112] (.useD 2991511871956236301275866324142876893261716324864 [28,70,88,108,112] .stop)))))))))))))))),
  (12233,(.useD 8769013308987309483794533772498061037673799319552 [28] (.useD 137017836786742446081990654855670436165188632963 [7,60,92,97,108,116,120] (.useD 8951698203947475293435464970245231425106412077314 [7,56,88,97,98,116] (.useD 8951698203947475293435464670374959762883408331010 [7,56,88,97,98,108] (.useD 137554644470725435661888359632981403090794251401 [7,11,13,14,44,76,99,101,102,105,106] (.useD 137554644470725435661888359632981403093191296137 [7,19,21,22,45,46,52,77,78,84,99,101,102,108,113,114] .stop))))))),
  (12234,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12244,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (12333,(.useD 23015055139870562303885477396389283675116666880 [112] (.useD 68509979946757978066165799422374586471025787267 [7,35,44] (.useD 68509979946757978066165799422374586368751878531 [7,19,28] (.useD 23015066028906303773896965411334945018673643649 [7,97,100] (.useD 23015066028906303773896965411334944984582340737 [7,81,84] (.useD 3379723255527819169215633536525335395835643560968 [7,57,60,83,88,97,102,108,114] (.useD 68509979946757978066165799422374599562086105475 [7,67,76] (.useD 114358918534892609426082024416474717037634044291 [7,28,49,54,56,81,108] (.useD 3379723255527819169215633536525335396040191378440 [7,57,60,89,92,97,98,104] (.useD 114358918534892609426082024416474721401320817027 [7,28,49,81,86,88,108] (.useD 3379723255527819169215633536525335369653522924552 [7,51,56,89,92,97,102,108,114] (.useD 137019263250424578656029043516401124021716959619 [7,51,60,83,92,99,108,113,114,120] (.useD 22836681845389501164026476830973677560752275714 [7,49,54,60,97,102,108,116] (.useD 45672655903460999072888141857206531412623163779 [7,28,49,52,81,86,108] .stop))))))))))))))),
  (12334,(.useD 208746790435731016455626515400588478097886741641 [7,28,52,67,88,112] (.useD 45851040086983034544455716562243203860084605187 [15,28,44,55,69,97,104,112] (.useD 45851040086983034544455716562314698504169111938 [15,28,44,55,70,97,104,112] (.useD 68509979946757978066165799422374586368751878531 [7,19,28] (.useD 374144419875557668112077561346403152111855627993346 [7,28,67,108,112] (.useD 23015065943840904340521035488775217891938156672 [52,70,98,112] (.useD 23015065943840904340521035488775217891938156545 [52,69,97,112] (.useD 2923004004312940954125541330575737869527809065476 [7,28,43,44,49,97,102] (.useD 2101668973888059956150552105035727238086784 [14,28,70,74,76,82] (.useD 2101668973888059956150552105035727238086657 [13,28,69,73,76,81] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 2923004004312940954125541330575737869459626459652 [7,27,28,44,49,81,86] (.useD 68509979946757978066165799422374586471025787267 [7,35,44] (.useD 22836692734425283198895858956079484481073889665 [15,23,28,52,59,70,108,112] (.useD 2101668973888059956150552105035761329389696 [14,44,70,74,76,98] (.useD 2101668973888059956150552105035761329389569 [13,44,69,73,76,97] (.useD 2923004015117565647263304974177217318924601885446 [7,27,28,43,44,97,102,112] (.useD 1131202270909789210717562337658318812666433254917644 [7,14,28,44,51,67,77,113,114] (.useD 1131202268100077707131869374014967108956772819436810 [7,27,28,44,51,67,77,78,113,114] (.useD 2923004015117565647263304974177217318856419279622 [7,27,28,43,44,81,86,112] (.useD 718761429569317108001810061422246418743297 [28,52,69,84,100,112] (.useD 718761429569317108001810132916890503250048 [28,52,70,84,100,112] (.useD 718762094143069550438585167191581501980802 [7,28,52,59,69,81,86,112] (.useD 377067425981368777035424598911136945529099730912006 [7,28,43,44,51,67,77,78,97,114] (.useD 22836681845389501164026476830973677561020711169 [7,28,49,52,70,112] (.useD 22836681845389501164026476830902182916936204418 [7,28,49,52,69,112] (.useD 69222242833774113684451140372965574457780404738 [7,22,38,50,52,70,99,101,112] (.useD 1139971277967620596834972226960811668874038331311370 [7,28,44,51,53,54,67,85,86,101,102,113,114,116] (.useD 137554644470725435661888359632981376704125797513 [7,11,13,14,28,44,51,53,54,57,58] (.useD 69045198086734488212266500716890426442740973955 [15,28,71,81,88] (.useD 45851040086983034544455716562314694106122600835 [7,28,44,49,97,104,118] (.fork 0 4 (.useD 68509947534862528846777154536159401274943521155 [7,28] .stop) (.useD 2923004015117565647263304974177217318856419279622 [7,28,44,81,86,112] (.useD 2923004015117565647263304974177217318924601885446 [7,28,44,97,102,112] (.useD 2923004004227200555781167191810113610692977279363 [7,28,44,49,54,97,102] (.useD 2923004004227200555781167191810113610658885976451 [7,28,44,49,54,81,86] .stop))))))))))))))))))))))))))))))))))))),
  (12344,(.useD 179102945616137976298804815566253233442685186 [7,14,28,67,81,88] (.useD 1122433260954882130801570422197137540755542763422476 [7,28,67,97,112] (.useD 541490226588715303941445052501702474490495363 [15,28,51,71,83,99,113,114,120] (.useD 180496742191046137788613523205370328500944897 [13,28,69,113,120] (.useD 180496742191046137788613523205370328500945024 [14,28,70,114,120] (.useD 2123619190903376222441409851466079424053638 [15,28,39,49,56,71,101,108,112] (.useD 69046591883309397326950796870454518190941716867 [15,28,39,71,99,101,102,113,120] (.useD 360296500364625079228822324491770397328425219 [7,11,28,35,101,113,120] (.useD 2123619190903376222441410065950011677573891 [15,28,39,49,54,56,71,102,108,112] (.useD 2123619190903376222441409851479170484371846 [15,28,55,69,81,88,108,112] (.useD 1078101909938022612726026302358103762801886729 [7,11,28,67,81,88,102,112] (.useD 360296500364625081685359590020200286149165441 [15,28,71,83,98,104,112] (.useD 2123619190903376222441410065963102737892099 [15,28,55,70,81,88,108,112] (.useD 374144419897166917174458456745534338769861348491780 [7,27,28,51,57,107,113,118,120] (.useD 2156031086352602980698092651927542475883270 [7,27,28,75,81,86,88] (.useD 374144419897166917174468282894596166484520733835780 [7,27,28,56,83,89,107,113,118] (.useD 541490226588716254679395223889926482210898691 [15,28,39,51,71,99,102,113,114,120] (.useD 374144419897335729129923102375767038722367530533378 [15,28,55,71,78,102,107,108,112] (.useD 374144419897335729129923102375766895733079361519876 [15,28,55,71,77,101,107,108,112] (.useD 374144782241063222390948886866144697770794842948868 [7,28,56,83,99,102,112] (.useD 374144782241232034346393880198253170319237392204554 [7,14,28,51,99,101,112] (.useD 374144419875387506078295029112609860657224041398530 [7,27,28,108,112] (.useD 707787993002166143526718964632368678191362 [7,27,28,67,73,81,88] (.fork 0 4 (.useD 68511406922873080864030901783350534156086035209 [7,28,53,56,89,101,112] (.useD 68511406922873080864030901783565018088339555462 [7,28,54,56,89,102,112] (.useD 68511406922873080856661289987194251730391024774 [7,28,57,70,88,112] (.useD 68511406922873080856661289986979767798137504521 [7,28,57,69,88,112] .stop)))) (.useD 374144419897166917174468282894596166484520733835780 [7,28,56,83,89,107,113,118] (.useD 374144419897166917174458456745534338769861348491780 [7,28,51,57,91,107,113,118,120] .stop))))))))))))))))))))))))))),
  (12444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (13333,(.useD 23015055139870562303866285699002901402610565120 [88] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 23015055139870562303885477396389283674850328576 [104] .stop)))),
  (13334,(.useD 23015055139870562303866285699002897038923792384 [56] (.useD 23015065943840904340520885553639386746344980608 [28,70,82,88] (.useD 23015065943840904340520885553639386746344980481 [28,69,81,88] (.useD 23015065943840904340521035488775217891938156672 [52,70,98,112] (.useD 23015065943840904340520885553639386780436283520 [44,70,98,104] (.useD 23015065943840904340521035488775217891938156545 [52,69,97,112] (.useD 23015065943840904340520885553639386780436283393 [44,69,97,104] (.useD 537297861407659797249142379418787886336589953 [7,28,67,104,112] (.useD 537297861407659797229950682032405614096826497 [7,28,67,88,112] (.useD 179113748911481101955498049369175574196535425 [7,27,28,76,81,84,88] (.useD 357519881310756726573772989036953807538389248 [28,70,90,104,112] (.useD 357519881310756726573772988965459163453882370 [28,69,89,104,112] (.useD 23015087806977786713997312693465998608650240002 [21,28,45,52,57,69,105,108,112] (.useD 23015087806977786713997312693465998608383901698 [13,28,44,53,57,69,104,113,116] (.useD 357519881310756726535389594192694653065658370 [28,69,88,97,108,112] (.useD 23015087806977786713997312693537493252468408576 [14,28,44,54,58,70,104,114,116] (.useD 23015087806977786713997312693537493252734746880 [22,28,46,52,58,70,106,108,112] (.useD 357519881310756726535389594264189297150165248 [28,70,88,98,108,112] (.useD 718676358937022054328576012186222849966208 [14,22,26,28,70,114,116,120] (.useD 179113833982072832209606663462492644797595777 [7,27,28,57,89,113,116,120] (.useD 179113833982072832228798360848879315083870336 [28,70,100,104,112] (.useD 179113833982072832228798360777384670999363585 [28,69,100,104,112] (.useD 69043826068220678394684240663985428965405819393 [7,28,46,52,57,58,70,89,90,106,109,113,114,120] (.useD 69043826068220678394684240663913934321321312388 [7,28,45,52,57,69,89,105,110,113,120] (.useD 93128664146564630495079277666575153374676812425 [7,28,44,57,69,73,78,88,113,116] (.useD 69581809768074253026067325847632398542872560003 [7,27,28,75,83,88] (.useD 93128664146564630495079277666789637306930332805 [7,28,44,57,70,75,77,88,105,106,113,116] (.useD 69043836872185828134480455626057157364366246401 [7,22,28,46,51,52,58,70,90,99,106,109,112] (.useD 374146917646812754614387303728844860415084341658890 [7,59,60,89,92,97,102,108,116,120] .stop)))))))))))))))))))))))))))))),
  (13344,(.useD 23015065943840904340520885553639386746344980608 [28,70,82,88] (.useD 23015065943840904340520885553639386746344980481 [28,69,81,88] (.useD 23015065943840904340520885553639382382658207872 [28,38,50,56] (.useD 23015065943840904340520885553639382382658207745 [28,37,49,56] (.useD 1611893584222980342369773778143938546545771267 [7,28,83,88,99,102,112] (.useD 1122437545421501241002030897714711209812424629881094 [7,28,51,56,99,102,112] (.useD 748289195811525548971924305659723848355887571829126 [7,28,67,89,97,112] (.useD 1122434329964443174579630743839666231004808781808009 [7,28,51,56,97,112] (.useD 70652213125724096849177101338933263591960315014 [7,28,97,98,104,112] (.useD 1122437550996173191711683057018342067703252739360286 [7,28,51,97,104,112] (.useD 1613287125601691149555765215284380335326938243 [7,28,51,98,104,112] (.useD 1611893584222979384262211810384921998756200835 [7,28,59,83,88,99,112] (.useD 1122433971769271522246157899679328947163760534029068 [7,28,67,97,104,112] (.useD 1122435404549451726871298397527752865996295509313036 [7,28,56,97,102] (.useD 740454430420279009297475930578163666551040 [14,22,26,28,38,70,114,116,120] (.useD 1076675699442546801939236799509874017021510019 [7,28,89,99,101,102,105,113,120] (.useD 1611893584222979384262211810384908907695882627 [7,28,51,56,91,99,112] (.useD 1613287125601691156925377011655172875396105347 [7,28,83,98,104,112] (.useD 180507630562173609907643601627066150101729409 [7,27,28,43,51,57,58] (.useD 179113748911481101955498049369175574196535425 [7,27,28,76,81,84,88] (.useD 180507630562173609907643601627070513788502145 [7,27,28,75,83,89,90] (.useD 69581777356178804757416631132805437456784605955 [7,28,57,89,99,102,105,113,120] (.useD 1122433971812997775239801125899092236983109972722176 [28,70,90,104,112] (.useD 538691657987760572471450354812673214749098242 [7,28,43,51,75,83,99,104,112] (.useD 1122433971812997775239801125899092093993821803708420 [28,69,89,104,112] (.useD 179113748911481101955498049369171210509762689 [7,27,28,44,49,52,56] (.useD 1122433971812997775239796212824561180132128424263684 [28,57,69,104,112] (.useD 1078069496033032807199137435746762171816657289 [7,28,59,91,97,120] (.useD 1122433971812997775239796212824561323121416593277440 [28,58,70,104,112] (.useD 357530769676691899319853650831191007561810178 [7,25,28,113,116,120] (.useD 180496742191046137788613523205370328500945024 [28,58,70,90,106,114,120] (.useD 179124637952415185757514942562057419287986305 [7,27,28,51,53,54,83,85,86,101,102,108,113,114,116,120] (.useD 180496742191046137788613523205370328500944897 [28,57,69,89,105,113,120] .stop)))))))))))))))))))))))))))))))))),
  (13444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (14444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (22222,(.useD 8814682425443704993241721166248131801536746520576 [28,112] .stop)),
  (22223,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (22224,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (22233,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (22234,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop))]
lemma batch7_88_ok : checkBatch 7 batch7_88 = true := by decide +kernel
def batch7_110 : Batch := [
  (22244,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (22333,(.useD 45672623151277990635721992608397153119976308736 [28,112] .stop)),
  (22334,(.useD 2090780602760590293657739140261990593740928 [14,28,82] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760590293657739140262024685043840 [14,44,98] (.useD 2090780602760590293657739140262024685043713 [13,44,97] (.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 2090696871903782853741563852630163518964099 [7,27,28,67,108,112] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 8769013341403177163721490366785884336512018039171 [7,44,59,92,97,98,112] (.useD 5937351109531850582605606432602891379385141641345 [7,28,44,49,50,112] (.useD 8769013341403177163721490366785884336307470221699 [7,28,59,81,82,108,112] (.useD 2968675919506095183976274041699672204098184216834 [7,28,44,51,99,112] (.useD 2968675919506095183976274041699672204030001611010 [7,27,28,51,83,108,112] .stop))))))))))))),
  (22344,(.useD 2090780602760590293657739140261990593740928 [14,28,82] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760587837120473683331143904018560 [14,28,50] (.useD 2090780602760587837120473683331143904018433 [13,28,49] (.useD 68518245494540165317644629306521171394033763846 [7,14,28,67,81,98,112] (.useD 6239674701180005984052842323183541711585664 [14,28,56,98] (.useD 1122433263677398287609401644378371362140448750666514 [7,28,67,97,112] (.useD 6239674701180005984052842323183541711585283 [13,28,56,97] (.useD 23016459825486404551614496278340808818005393409 [13,28,97,108,116,120] (.useD 23016459825486404551614496278340808818005393536 [14,28,98,108,116,120] (.useD 68511373743332887180850095575938678116952621443 [7,27,28,35] (.useD 2090696871904733534116643081707354520077059 [7,27,28,67,98,112] (.useD 751211845051139098191947760638373489667222529966596 [7,28,97,98,112] (.useD 751211842306931939771529589844398337063624256848130 [7,27,28,49,50,112] (.useD 751211842306931939771539415993460164787011015737602 [7,27,28,81,82,112] (.useD 382913429721151015922041922930639442979007131402756 [7,19,28,112] (.useD 8769013374321523936417670551122900100656331425292 [7,14,28,35,37,38,49] (.useD 2253635528249254223004169726295644438654291378537234 [7,28,35,37,97,102,112] .stop))))))))))))))))))),
  (22444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (23333,(.useD 23015055139870562303866285699002901402610565120 [88] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (23334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888552412676769751113539879223296 [44,104] .stop))))),
  (23344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 1611893584222982243845227857071582598406439686 [7,28,97,98,108,112] (.useD 23194854898044141245306344565153470360202526850 [7,28,35,97,108,116,120] (.useD 23194854898044141245306344565224965004287033601 [7,28,35,98,108,113,116,120] (.useD 1122434334113167817079312437186154084550827546084114 [7,28,67,97,108,112] (.useD 69581777102976450359869309489121918653453927555 [7,28,67,98,108,112] (.useD 1122434331390907510940977608195392233786755248128258 [7,28,89,90,105,106,108,112] (.useD 2090696871903775426101355810451430549062019 [7,28,51,67,108,113,114,116,120] (.useD 1122434331390907510940967782046330406063368489238786 [7,28,57,58,105,106,108,112] (.useD 1122435401892012594716311041965586332645250436367110 [7,27,28,107,108,113,114,116,120] .stop)))))))))))),
  (23444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (24444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (33333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (33334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (33344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (33444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (34444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (44444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (111111,(.useD 23015055139875754283831514463279536343598776320 [28,112] .stop)),
  (111112,(.useD 696983363238109085818794101113661367009280 [28,112] .stop)),
  (111113,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (111114,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (111122,(.useD 22836660152398994230984661302694908378788954112 [28,112] .stop)),
  (111123,(.useD 23015055139875754283812020534438246015481954304 [28] .stop))]
lemma batch7_110_ok : checkBatch 7 batch7_110 = true := by decide +kernel
def batch7_132 : Batch := [
  (111124,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (111133,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (111134,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (111144,(.useD 23015055139875754283812020534438246015481954304 [28] .stop)),
  (111222,(.useD 8906029022156854869444890938353476773983671025664 [112] .stop)),
  (111223,(.useD 5868843209646162235102386624628565161402397966465 [7,22,52,112] (.useD 23015055139875754283812019363069997334656991360 [14] (.useD 114180512658390612926224256758220462762919789189 [7,11,30,51,53,54,58,60,112] (.useD 3014347823895943645859726430336590860207001764098 [7,29,30,54,60,86,92,102,108,112] (.useD 114180512658390612926224256758220462762919805445 [7,13,30,51,52,112] (.useD 114180512658390612926224256758220462762926031493 [7,11,30,51,54,57,58,60,112] (.useD 5868843209646162235102386625799933410082964914177 [13,28,56,112] (.useD 68508586575556756232697459433553031162098696835 [7,30,46,54,58,60,112] (.useD 2968675897898164884496643530612066771294253777154 [7,27,29,30,57,58,60,90,92,112] (.useD 22836659982247467058549407793015561053160882305 [7,27,29,30,60,92,107,108,112] .stop))))))))))),
  (111224,(.useD 23015055139875754283812019363069997334656991360 [14] (.useD 45672623236364321515790003950230271887249834500 [7,27,28,51,52,58,112] (.useD 22836659982257892217105028754470239201707212930 [7,13,30,44,54,69,112] (.useD 2945839934814210063816945018812006645736419688706 [7,22,52,112] (.useD 2945839934814210063816945021154743143097541099522 [13,28,56,112] (.useD 22836660067328483947301262396909375230088069378 [7,11,26,29,57,60,67,112] (.useD 707872398979579097155702470637619093995648 [30,46,54,60,70,92,108,112] (.useD 22836659982257892217105027583101990521148588290 [7,29,30,38,60,67,112] (.useD 45672623236364321515790003950230271887253996036 [11,23,28,51,54,56,71,112] (.useD 68511374253787590392671506454558640906117939974 [7,30,46,54,58,60,112] (.useD 91344549659506426123667100056738760662152446343 [15,27,28,45,53,56,69,75,112] (.useD 69045198086734487261528550545502189343960203651 [11,19,25,26] (.useD 68510013124304328797504098302069582269629121283 [15,26,29,55,57,60,71,75,78,92,112] (.useD 23015066028911496070755502600147279900051521794 [7,27,30,43,46,58,60,67,112] (.useD 707872398979579097156873838886299652604032 [30,46,58,60,70,90,92,106,108,112] (.useD 23015066028911496070755502600147279900051538050 [7,28,44,59,69,112] (.useD 707872399020143916514112387622899697058049 [11,26,51,56,88,106,112] (.useD 22836670956358992555654196436569235897123340546 [11,49,56,97,112] .stop))))))))))))))))))),
  (111233,(.useD 23015055139875754283812019363069997334656991360 [14] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 22836659982247467058549558908743012882076156033 [7,27,28,112] .stop)))),
  (111234,(.useD 23015055139875754283812019363069997334656991360 [14] (.useD 22836659982252659038476099685536676193310359553 [13,28] (.useD 22836659982252659038476099685536676193310343297 [11,26] (.useD 22836659982252659038476099685536676193308262529 [7,22] .stop))))),
  (111244,(.useD 23015055139875754283812019363069997334656991360 [14] (.useD 696898962534120153412661619386576258777218 [7,13,22,28,69,112] (.useD 707787993042414050236261566635087333703938 [7,11,26,28,81] (.useD 707787993042414050236261566635087333720194 [7,13,27,28,81] (.useD 707787993042411593697824669402364093956225 [15,22,28,71,77,78,112] (.useD 707787993042414050236261566635087331623170 [7,22,27,28,81] (.useD 707787993042411593698996109704240641900802 [7,22,27,28,49] (.useD 696898962534120153411490251137895700152578 [7,22,28,67,112] (.useD 537276424968541592713769302661808968039449350 [7,26,28,67,97,112] (.useD 537276424968541592713769302661808968039498118 [7,27,28,69,97,112] (.useD 707787993042411593698996109704240643981570 [7,11,26,28,49] (.useD 707787993042411593698996109704240643997826 [7,13,27,28,49] (.useD 23016459825491596531560381048911988940156715137 [22,39,71,97,102,112] (.useD 3484746680322026916954031208927753572237699 [15,26,28,39,71,97,102,112] .stop))))))))))))))),
  (111333,(.useD 23015055139870562303885477396389283675116666880 [112] .stop)),
  (111334,(.useD 23015055139875754283812019363069997334656991360 [14] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 23015066028911495753862192994947897215808454657 [13,28,49] (.useD 538702633423321142104810230030758163716768131 [11,26,81] (.useD 23193461101464040150676313576225524313885786241 [7,52,97,112] (.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 23193461101464040150676314756745087437261258753 [13,60,69,97,112] (.useD 23193461101464040150676314756745087437261242497 [11,58,67,97,112] (.useD 538702633423321142104810230030758265990725635 [13,44,97] (.useD 23015065943840904340521035488775217891940237313 [56,73,97,112] (.useD 179113834651879129436479515265006096290447361 [13,28,56,76,97,112] (.useD 179113834651879129436479506113691653473566977 [11,26,56,74,97,112] (.useD 538702633423321142104810230030758265984434563 [7,38,97] (.useD 23550294887782685920875728312815582072094589186 [11,50,56,88,97,104,112] (.useD 538702633423321142104810230030758265990676867 [11,42,97] (.useD 23015066028911495753862192994947897215808438401 [11,26,49] (.useD 23015066028911495753862192994947897215806357633 [7,22,49] (.useD 70114283700902850324562507673730396778131391109 [7,11,30,50,53,56,82,92,97,102,106,112] .stop))))))))))))))))))),
  (111344,(.useD 23015055139875754283812019363069997334656991360 [14] (.useD 538702633423321142104810230030758163716816899 [13,28,81] (.useD 538702633423321142104810230030758163716768131 [11,26,81] (.useD 1073887851080954325235135297105936960775569795 [7,22,67,112] (.useD 1073887851080954325235138811210683002451443715 [13,28,69,112] (.useD 1073887851080954325235138811210683002451394947 [11,26,67,112] (.useD 69580415971499344862120979865456530905465144067 [7,22,99,102,112] (.useD 538702633423321134735198433659965623647601027 [11,26,49] (.useD 538702633423321134735198433659965623641358723 [7,22,49] (.useD 538702633423321134735198433659965623647649795 [13,28,49] (.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 69581809768074253026067325847632398645951725955 [11,26,99,105,106,112] (.useD 179113749576095099867297618343292488080441473 [15,23,27,28,71,75,77,78,108,112] (.useD 535947451493956390253306851680783532619268357 [7,13,21,25,28,97,110,112] (.useD 357530600869929050901794452691289824907264260 [15,23,27,28,39,43,45,71,75,77,97,108,112] (.useD 2141688475960269035030055047993308015023588751 [7,13,27,28,51,83,97,102,112] (.fork 1 5 (.useD 46391789688319915294331201638240715663225143427 [15,26,28,71,73,97,112] (.useD 46391789688319915294331201638240715663223062659 [15,22,28,69,75,97,112] .stop)) (.useD 3390486742018573497159204108513724706796586402 [7,13,27,28,51,67,97,112] (.useD 69580415971499344862120979865242046973217866118 [11,26,99,105,112] (.useD 69580415971499344862120979865242046973211623814 [7,22,99,101,112] (.useD 374147988103520325258850049493888352089985249445414 [7,13,21,25,28,67,97,112] .stop)))))))))))))))))))))),
  (111444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (112222,(.useD 8906029022156854869444775788169158480348634415104 [88] (.useD 8906029022156854869444775788169158454166513778688 [56] (.useD 2923003971645169074516455333110939701144316821504 [28,108,112] .stop)))),
  (112223,(.useD 5868843209561091683936970917376381752880872374401 [7,22,28,52,112] (.useD 8906029022156854869444775788169158454166513778688 [56] (.useD 5868843209561091683936970767441245921769370501249 [7,28,46,54,112] (.useD 91344549489354856804305622811696398309380915716 [7,27,29,30,51,53,54,60,112] (.useD 2968675897898164843931823717683671239440386293889 [7,29,30,45,46,60,78,92,108,112] (.useD 2968675897728013316442495308027401141156889788674 [7,27,29,30,60,92,107,108,112] .stop))))))),
  (112224,(.useD 8906029022156854869444775788169158454166513778688 [56] (.useD 2945839934729139512651529311559823237283076702466 [7,14,28,54,112] (.useD 22836660067323291650442574092514266658092646658 [7,27,28,51,52,112] (.useD 2945839934729139512651529611430094899506080448770 [7,22,28,52,112] (.useD 2945839934729139512651529161624687406171574829314 [7,14,28,44,112] (.useD 2945839934729139512651567844889731832939058102530 [7,29,30,38,44,112] (.useD 22836660067323291650442424157378435546590773506 [7,27,28,43,44,112] (.useD 8837521198239205099614780502752256758841713197830 [7,30,46,54,58,60,112] .stop))))))))),
  (112233,(.useD 14660688996885701750828250555138517614030022148354 [7,22,28,112] (.useD 5868843209646162235102386024888021836819758923905 [7,14,28,88] (.useD 5868843209646162235099929487622564905973069201537 [7,14,28,56] (.useD 3105691676742217712602989510841920991697217651720 [7,27,28,112] (.useD 3060019750404166726791613088107292860230741917954 [7,14,28,108,112] .stop)))))),
  (112234,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (112244,(.useD 8769013308987309483794533772498061037673799319552 [28] .stop)),
  (112333,(.useD 23015055139870562303885477396389283675116666880 [112] .stop)),
  (112334,(.useD 69045187282764145858699100869988697655600005505 [7,14,28,54,70,81,88,112] (.useD 69046591883309396376212846699066294183221313539 [13,28,69,81,88] (.useD 22836660067323251085623215682597844293087428866 [7,14,28,67,81,88] (.useD 69046591883309396376212846699066294183221264771 [11,26,67,81,88] (.useD 138088305478591036337357956245044293138246582659 [15,30,49,54,56,71,112] (.useD 23193461101464040150676313576225524313885786241 [7,52,97,112] (.useD 22836692734425283198895858956079475684980867459 [7,27,28,49,52,120] (.useD 2090952083678973558042508565941327176450051 [13,28,56,69,97,112] (.useD 729650470503084036053101199929806537408769 [15,22,28,70,77,108,112] (.useD 23015087892053570741090463396233043246082736386 [7,22,28,49,52,112] (.useD 69046624550416620786305339183028607736048828803 [15,30,46,54,58,60,71,113,120] (.useD 538702633423321142104810230030758265984434563 [7,38,97] (.useD 697069757865860111073623172465987374039169 [7,14,28,56,112] (.useD 707873058442164358159054225493528036786305 [15,27,28,55,56,71,112] (.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 707872399020143935705818997377174431891713 [7,14,28,108,113,118,120] (.useD 46207862814119522522457831526281659757180813699 [7,22,29,38,45,51,53,60,67,112] (.useD 138088337890486485556688572692134148709898355078 [7,13,30,46,53,54,59,60,69,113,120] (.useD 68510012613865080781800666454539507176898084867 [25,28,69,73,81,88] (.useD 68510012613865080781800666454539507176898036099 [25,26,67,73,81,88] (.useD 23194876761181022984918785964636587303219773569 [15,30,54,58,60,71,81,86,88,110,112] (.useD 45672677511391298552480571790501307017051832451 [7,21,28,45,46,49,52,69,89,105,120] (.useD 707787323236116842555116301822783303729281 [7,27,28,108,112] (.useD 179124723023006599098972319006407796077904001 [15,30,54,58,60,71,75,77,78,86,90,92,97,102,106,108,112] (.useD 69045198086718911321690896233788662274718695424 [56,88,104,112] .stop))))))))))))))))))))))))))]
lemma batch7_132_ok : checkBatch 7 batch7_132 = true := by decide +kernel
def batch7_154 : Batch := [
  (112344,(.useD 69046591883309396376212846699066281092160995331 [13,28,37,49,56] (.useD 2090952083678973499560749928359235504145155 [7,14,28,56,99,102,113] (.useD 69046591883309396376212846699066281092160946563 [11,26,35,49,56] (.useD 1073887851080954325235135297105936960775569795 [7,22,67,112] (.useD 180496827261637551110579331991671812267196544 [14,54,70,112] (.useD 69581809768074253026067325847632398645945483651 [7,22,99,101,102,112] (.useD 22836660067323251085623215682597839929400656130 [7,14,28,35,49,56] (.useD 536001987740361533659222847667898827977950486 [7,22,27,28,56,89,97,112] (.useD 22836660067323251085623215682597844293087428866 [7,14,28,67,81,88] (.useD 2630702947980660723490078169281818433561729555465998 [7,26,28,49,54,112] (.useD 1122433265169449386664020919175184042591524952834822 [7,26,28,81,86,88,110,112] (.useD 374144419897337058276165288409245874150195714916868 [7,22,27,28,81] (.useD 707787993082976412756373466039864505958658 [7,14,27,29,51,67,112] (.useD 374144419897337058276155462260184046435605049049602 [7,22,28,49,70,112] (.useD 707873063634141828163746226471617670709506 [7,14,28,108,113,118,120] (.useD 2630702947980660723490127300027127572152481229276942 [7,26,28,56,81,86,112] (.useD 3549829654982024312382839272121865575907721 [7,25,26,28,56,97] (.useD 2090695537401721736785184857609274986086530 [7,14,97] (.useD 180496742191046137788613523205370328500944897 [13,28,69,113,120] (.useD 180496742191046137788613523205370328500928641 [11,26,67,113,120] (.useD 179146501764459994664209901699305176133878282 [7,27,28,69,97,104,112] (.useD 68510012613865080781800666454539507176898084867 [25,28,69,73,81,88] (.useD 68510012613865080781800666454539507176898036099 [25,26,67,73,81,88] (.useD 2923004026348233589946886412493622828604342780807 [7,14,28,57,75,77,81,86,105,120] (.useD 374144419897337058276160375334714960297298428494338 [7,22,28,70,81,112] (.useD 374144419864583546120852091432475201286573654032513 [7,26,28,106,108,112] (.useD 374144419897337058276155462260184046426808956027396 [7,22,27,28,49] (.useD 68510012613865080781800666454539494085837766659 [25,28,37,41,49,56] (.useD 2923004026348233589939516800697252036064273613703 [7,14,28,49,54,75,77,89,105,120] (.useD 68510012613865080781800666454539494085837717891 [25,26,35,41,49,56] (.useD 22838075641969683388275731909787999289609322754 [7,26,28,97,102,112] (.useD 536099983080508760621658164350862457777063190 [7,22,27,28,43,45,57,75,77,89,97,108,112] (.useD 1122434685524473525548240304796500905328881327933480 [7,22,27,28,46,52,56,97,108,112] (.fork 1 5 (.useD 68511373743332887180850095575938691311092105603 [26,67,97,112] (.useD 68511373743332887180850095575938691311092154371 [28,69,97,112] .stop)) (.useD 374144419897251323233637330627693842739734668952070 [7,26,28,51,67,97,112] (.useD 69053626710853580759470768231667152201954985106 [7,11,26,28,97,112] (.useD 374145847275529391888606905437759603458465593459988 [7,19,21,22,52,99,101,112] .stop)))))))))))))))))))))))))))))))))))))),
  (112444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (113333,(.useD 23015055139870562303866285699002901402610565120 [88] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 23015055139870562303885477396389283674850328576 [104] .stop)))),
  (113334,(.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 23193461101464040150676163641089693168292610177 [7,28,81,88] (.useD 23193461101464040150676313576225524313885786241 [7,52,97,112] (.useD 538702633423321142104810230030758265984434563 [7,38,97] (.useD 69580415971499344862120983407015220275591561603 [7,30,46,54,58,60,113,120] (.useD 23193482964600922524152590780987799674416038145 [7,28,44,57,70,104,113,116] (.useD 23193482964600922524152590780987799674682376449 [7,28,52,57,70,105,108,112] (.useD 46386247252853292619948882068640796092223521155 [7,22,28,49,52,89,105,120] (.useD 23193461101464040150676163641089693202383913089 [7,44,97,104] (.useD 179113833982072832209606663462492644797595777 [7,27,28,57,89,113,116,120] (.useD 538702633423321142104810230030758162911510915 [7,14,73] (.useD 179113833982072832228798360777384670999363585 [28,69,100,104,112] (.useD 23371889011264992101216577346247165359211725058 [7,14,28,41,44,104,113,118] (.useD 23371889011264992101216577346247165359744401666 [7,22,28,49,52,105,110,112] (.useD 23371899900300733571266750978053012044371738882 [7,26,29,43,46,57,60,67,104,113,114] (.useD 179113748911481101974839691042703400488681601 [7,11,13,14,67,102,104] (.useD 23371899900300733571266750978053012044638077186 [7,26,29,51,54,57,60,67,105,106,112] (.useD 374145311905621470190185374290996628928650199220611 [7,30,58,60,88,97,102,108,116] (.useD 179113748911481101974839691042703400755019905 [7,19,21,22,67,102,112] (.useD 23371899900300733571266750978053012044371755138 [7,27,28,45,46,57,58,69,104,113,116] (.useD 69043880513399385744915614949729763939575775365 [7,13,28,37,41,44,54,69,102,104,113,116] (.useD 23371899900300733571266750978053012044638093442 [7,27,28,53,54,57,58,69,105,108,112] (.useD 69043880513399385744915614949729763940374790277 [7,21,28,37,46,49,52,69,102,105,108,112] (.useD 374145311905621470190185431866088788075398735905155 [7,27,28,46,58,89,104,113,116] (.useD 374145311905621470190185431866088788075399002243459 [7,27,28,54,58,89,105,108,112] (.useD 70115667033794976303533675160058491471503966982 [7,28,46,54,57,89,105,108,113,116,120] (.useD 374145133521352212989864935167604606028705972683268 [7,27,28,43,44,73,76,113,116,120] (.useD 23371899730154357813861613184728581137288446210 [7,29,30,37,38,43,51,60,67,78,86,104,112] .stop)))))))))))))))))))))))))))))),
  (113344,(.useD 538702633423321142104810230030758163710525827 [7,22,81] (.useD 538702633423321134735198433659965623641358723 [7,22,49] (.useD 23193461101464040150676163641089693168292610177 [7,28,81,88] (.useD 1073887851080954325235135297105936960775569795 [7,22,67,112] (.useD 357530769676691899319853650831191007561810178 [7,25,28,113,116,120] (.useD 1870725664514285589735440115708110814286998302589978 [7,22,28,56,69,97,112] (.useD 69581809768074253026067325847632398645945483651 [7,22,99,101,102,112] (.useD 374146560704052357963177682655391137877912717493270 [7,28,97,104,112] (.useD 1122435042205725573223500892385405651108259489219342 [7,26,28,56,97,112] (.useD 374144776687652294164459532495993605249020209431046 [7,26,28,67,88,97] (.useD 374144776687652294164459532495993605249020209463558 [7,27,28,69,88,97] (.useD 23193461101464040150676163641089688804605837441 [7,28,49,56] (.useD 180496742191046137788613523205370328500944897 [28,57,69,89,105,113,120] (.useD 180496742191046137788613523205370328500928641 [26,57,67,89,105,113,120] (.useD 538702633423321142104810230030758162911510915 [7,14,73] (.useD 538702633423321134735198433659965622842343811 [7,14,41] (.useD 2619012718897900398611584531653343471995986804540166 [7,26,28,57,67,104,112] (.useD 748289374239349599139976132587382270461944449220737 [7,26,28,57,102,104,112] (.useD 2619012718897900398611584531653343471995986804572678 [7,26,28,57,69,104,112] (.useD 1870724951129648404785719353123585757327205366760974 [7,27,28,45,53,56,89,101,102,105,108,113,116] (.useD 1122437551193200576377762231949977854746519574613010 [7,26,28,43,51,56,89,99,102,105,106,113,114] (.useD 2619012718897900398611599270876936213581066942906886 [7,26,28,69,89,104,112] (.useD 2619012718897900398611599270876936213581066942874374 [7,26,28,67,89,104,112] (.useD 748289374239349599139978589124647727392791138943105 [7,26,28,89,102,104,112] (.useD 1428010607112536590315381059509889528513036432 [7,22,28,69,84,88,97,108,112] (.useD 538702632083709181476364658843069793622311041 [7,26,28,88,99,101,102,105,113] (.useD 1613320303101310258428840044202284570002899331 [7,26,28,57,88,105,110,113,118] (.useD 1613320303101310265798451840573050927951430019 [7,26,28,46,54,56,89,105,113] .stop))))))))))))))))))))))))))))),
  (113444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (114444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (122222,(.useD 8814682425443704993241721166248131801536746520576 [28,112] .stop)),
  (122223,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (122224,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (122233,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (122234,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (122244,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (122333,(.useD 45672623151277990635721992608397153119976308736 [28,112] .stop)),
  (122334,(.useD 2123874402677623615979071920976421317608195 [7,14,28,81,108,112] (.useD 2123874402677623615979071920976523591516931 [7,14,44,92,97,112] (.useD 8769011947604608412605701053073147493288186626435 [7,30,44,54,92,97,112] (.useD 45672634210454956131002426910265411685922685313 [7,14,28,44,49,112] (.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 3484748642888552412676769751113540684480512 [56,112] (.useD 8769011947604608412605701056587252239329862451587 [7,30,44,58,92,97,112] (.useD 8769011947604608412605701053073147493185912717699 [7,28,46,54,81,108,112] (.useD 8769011947604608412605701056587252239227588542851 [7,28,46,58,81,108,112] (.useD 8860354395167767985074919290402032753347278242050 [7,28,44,49,58,112] (.useD 8860354395167767985074919288059296255986161025282 [7,28,44,49,54,112] .stop)))))))))))),
  (122344,(.useD 8769013308987309483794533765469851545588849541888 [14] (.useD 22838053863898200131301420196683711255553261697 [7,26,28,99,112] (.useD 22838053863898200131301419025315462574994653313 [7,22,28,99,112] (.useD 379990426424882598547793603651197405644249907659010 [7,26,28,49,112] (.useD 379990426424882598547793603648854669146888790442242 [7,22,28,49,112] (.useD 379990426424882598547798516725728319505943287103746 [7,26,28,81,112] (.useD 379990426424882598547798516723385583008582169886978 [7,22,28,81,112] .stop)))))))),
  (122444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (123333,(.useD 23015055139870562303866285699002901402610565120 [88] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (123334,(.useD 3484748642888552412676769751113540678238208 [52,112] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888552412676769751113539879223296 [44,104] .stop))))),
  (123344,(.useD 3484748642888552412676769751113437605314560 [28,88] (.useD 3484748642888545043064973380320897536147456 [28,56] (.useD 69584597361239769840469148117113708669512548742 [7,22,28,97,108,112] (.useD 69046591883309396376212846699066281091355689347 [7,14,35,41,44] (.useD 69584597361239769840469148117113708668713533830 [7,14,28,97,104,116] (.useD 69046591883309396376212846699066281092154704259 [7,22,35,49,52] (.useD 69046591883309396376212846699066294183215022467 [7,22,67,81,84] (.useD 69046591883309396376212846699066294182416007555 [7,14,67,73,76] (.useD 1122433615001073269521201212426004931053404471492866 [7,22,28,89,102,105,108,112] (.useD 1122433615001073269521201212426004931053403938816258 [7,14,28,89,102,104,113,116] (.useD 1870722810148368292492216637075641599060293774868740 [7,22,28,69,89,105,108,112] (.useD 1870722810148368292492216637075641599060293242192132 [7,14,28,69,89,104,112] (.useD 1870722810148368292492206810926579771336906483302660 [7,14,28,57,69,104,112] (.useD 1870722810148368292492206810926579771336907015979268 [7,22,28,57,69,105,108,112] (.useD 70656426927359847450980388654777816178311086473 [7,26,28,97,104,112] (.useD 1122433615001073269521196299351474017191710559371522 [7,14,28,57,102,104,113,116] (.useD 1122433615001073269521196299351474017191711092048130 [7,22,28,57,102,105,108,112] (.useD 374144776687482152979721586514971714453363713147138 [7,27,28,43,51,57,58,67,105,106,108,113,114,116,120] (.useD 748289374239349599139976132587382270461944449220737 [7,26,28,57,102,104,112] (.useD 1122433971812997110625481388374935147534542411186306 [7,26,28,57,69,104,112] (.useD 1122433971812997110625486301449466061396235790631042 [7,26,28,69,89,104,112] (.useD 374144776687482152979726499589502628315057092591874 [7,27,28,67,89,90,105,106,108,113,114,116,120] (.useD 748289374239349599139978589124647727392791138943105 [7,26,28,89,102,104,112] .stop)))))))))))))))))))))))),
  (123444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (124444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop))))]
lemma batch7_154_ok : checkBatch 7 batch7_154 = true := by decide +kernel
def batch7_176 : Batch := [
  (133333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (133334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (133344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (133444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (134444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (144444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (222222,(.useD 8814682425443704993241721166248131801536746520576 [28,112] .stop)),
  (222223,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (222224,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (222233,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (222234,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (222244,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (222333,(.useD 45672623151277990635721992608397153119976308736 [28,112] .stop)),
  (222334,(.useD 8906029022156854869444774881530133975207992460032 [14] (.useD 8769011914939494909452994352700810172749504987523 [7,22,28,52,81,112] (.useD 3082855691624969088207182644485634169652086128772 [7,13,28,49,54,56] (.useD 8769013308991297413087251001684609501371727807238 [7,22,28,81,110,112] (.useD 3082855691624969088207182645657002418332644688388 [7,11,26,29,49,56] (.useD 8769013308991297414988612651508790529284190274310 [7,22,52,97,112] (.useD 3082855691624969088207182645657002418332644737156 [7,13,27,28,49,56] (.useD 8769011914939494909452994356214914918791180812675 [7,28,54,58,81,112] (.useD 3082855691624969088207182640971529423610404012548 [7,22,29,49,52] (.useD 8769013308991297414988612665565209513450906157062 [13,28,56,97,112] (.useD 8769013308991297413087251001684609501576275624710 [7,30,46,54,60,97,102,108,112] (.useD 8769013308991297414988612665565209513450906059526 [11,26,56,97,112] (.useD 8769013308995284855601907442751750686259028264454 [7,30,50,60,91,97,112] (.useD 3060019815739679169335454970851521437154905522950 [7,27,29,30,49,50,52,112] (.useD 3060019815739679169335454970851521437154909684486 [7,11,29,30,49,50,56,112] (.useD 8769013308991297413087251008712818993455079457542 [7,26,28,81,110,112] (.useD 8769011914939494909452994356214914918791187054979 [15,26,28,56,81,112] (.useD 8837521197987949734852153299364228132189428089603 [7,30,46,54,58,60,91,93,107,109,112] (.useD 8906027693439267180664929647572324230923928306435 [7,30,46,49,54,58,60,112] (.useD 8769013308991297413087251008712818993659627275014 [7,30,46,58,60,97,106,108,112] (.useD 2945839945533089004371111355117633914945639825537 [7,27,29,30,43,45,46,49,58,60] (.useD 2945839945533089004371111353946265666265081217153 [7,29,30,45,46,49,54,60] .stop))))))))))))))))))))))),
  (222344,(.useD 8906029022156854869444774881530133975207992460032 [14] (.useD 2090780602760590293657739140261990593740801 [13,28,81] (.useD 2090780602760587837120473683331143904018433 [13,28,49] (.useD 2090780602760590293657739140261990593724545 [11,26,81] (.useD 2090779938187154744527027530499035509031041 [11,26,49,56] (.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 2090779938187154744527027530499035506950273 [7,22,49,52] (.useD 8769010553638546429000565622776370710329157534212 [7,11,25,26,28,49] (.useD 2968678663714572447152861232716240899047732314370 [7,26,28,97] (.useD 8769010553638546429000565619262265964287479628292 [7,21,22,27,28,49] (.useD 2968678663714572447152861230373504401686615097602 [7,22,28,97] (.useD 379990426424882598466663965231868501571982699037188 [7,11,26,28,45,49] (.useD 379990426424882598466663965231868501571982694875652 [7,22,27,28,45,49] .stop)))))))))))))),
  (222444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (223333,(.useD 23015055139870562303866285699002901402610565120 [88] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (223334,(.useD 1131202273567232299402756013722765806160633751962374 [7,22,28,52,81,88,112] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 1122433263743246881893533904733496317534781508257286 [7,26,54,60,81,88,112] (.useD 8769013308991297414988612651508790529284190274310 [7,22,52,97,112] (.useD 2923003993509635185524436010205485924427333959938 [7,29,30,53,54,57,60,89,113,120] (.useD 2090952083678973557589189053701950988714371 [7,30,46,54,60,97,102,108,112] (.useD 68511374000538505323396910931700738479639069443 [7,30,46,54,58,60,92,108,112] (.useD 8769013308991297414988610852287160555944569766662 [7,14,44,97,104] (.useD 1122433263743246881893533905633107132521655067313670 [7,30,50,60,89,97,112] (.useD 377067423128442721147326360353730362671600710516994 [7,14,54,60,89,97,120] (.useD 8769013308991297414988610852287160555535474131718 [7,14,28,81,88] (.useD 179102945616137976318149980567336188844720257 [7,26,28,81,110,112] (.useD 2090952083678973557589189053701848714805635 [7,22,28,81,110,112] (.useD 2090952083678973557589189053701847915790723 [7,14,28,89,105,108,113,118,120] (.useD 179102945616137976318299915703167334437896321 [7,30,54,58,60,97,110,112] (.useD 179102945616137976318149980567336222936023169 [7,30,46,58,60,97,106,108,112] (.useD 91344549404273800615890091736219865335623401730 [7,14,29,41,44,92,113,118,120] (.useD 91344549404273800615890391606491527559159824642 [7,22,29,49,52,92,110,112] (.useD 91344549404273800615890091736219865267440795906 [7,14,25,28,45,108,113,118,120] (.useD 92058217061976410776996963887430606903981441540 [7,27,29,30,41,42,44,104,113,118] (.useD 92058217061976410776939388795271460019079545348 [7,25,26,28,88,110,113,118] (.useD 22836670956353800258814853315406344487451000961 [7,29,30,45,46,53,54,57,60,102,105,108,113,116,120] (.useD 92058217061976410776996963887430606905313133060 [7,27,29,30,49,50,52,110,112] (.useD 2123619175204798558826813096248620078907779 [7,27,29,30,43,45,46,57,58,60,89,105,113,120] .stop))))))))))))))))))))))))),
  (223344,(.useD 2090780602760590293657739140261990591643777 [7,22,81] (.useD 2090780602760587837120473683331143901921409 [7,22,49] (.useD 8769013308991297414988610852287160555535474131718 [7,14,28,81,88] (.useD 374144598259741833789852345971228570616024866504833 [7,26,28,81,88,112] (.useD 8769013308991297414973871628694418944273215161094 [7,14,28,49,56] (.useD 374144598259741169216414340303251503922223092088961 [7,26,28,49,56,112] (.useD 6239674701180005984052814869240213254750595 [7,22,52,97] (.useD 2253635536547728249564580216314179524313267533284108 [7,22,28,56,97,112] (.useD 137554448468082211846528980379847082165510701443 [7,22,28,97,110,116,120] (.useD 137554448468082211846528980379847082164711686531 [7,14,28,97,108,118,120] (.useD 1122434331456753457399626329616722047710061693862662 [7,25,26,28,88,113,118] (.useD 1122433263721123190523459409856561038781936396468740 [7,26,28,56,97] (.useD 2123619175326485646836954418128965947457923 [7,27,28,57,89,110,113,118,120] (.useD 1122434331456749469959013034832452389132331185701638 [7,25,26,28,56,113,116] (.useD 374144782219453931627923942834142181686473136308482 [7,26,28,88,97] (.useD 374144422641544206392470816326715064422383908618498 [7,14,28,88,97,102] (.useD 2624856941409556329792494598964821442736570622936072 [7,26,28,57,88,105,113] (.useD 1122433260955139321084295093531492270479190727525126 [7,14,28,89,105,108,113,118,120] (.useD 2624856941409555000645623500703398223210660453549064 [7,26,28,56,89,105,113] (.useD 1122433260955139321084280354307899528894110589190918 [7,14,28,57,105,108,113,118,120] (.useD 374144425407532094750548132310585023358368676413956 [7,14,28,54,58,73,88,97] (.useD 46209223943592399206995522299967743398967787650 [7,26,28,97,106,108,114,116,120] (.useD 1122433272041202540932713894229849147350429980721926 [7,14,28,56,97,118] (.useD 1122434329997110266226192152715894354025061506138499 [7,26,28,57,105,106,108,112] (.useD 1122433263743242894450989655594670189872972453577478 [7,14,28,56,89,105,113,118] (.useD 1122434329997110266226199522327690724817601575305603 [7,26,28,89,105,106,108,112] (.useD 1122433263743242894451004394818262931458052591911686 [7,14,28,57,88,105,113,118] .stop)))))))))))))))))))))))))))),
  (223444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (224444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (233333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop))]
lemma batch7_176_ok : checkBatch 7 batch7_176 = true := by decide +kernel
def batch7_198 : Batch := [
  (233334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (233344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (233444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (234444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (244444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (333333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (333334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (333344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (333444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (334444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (344444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (444444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (1111111,(.useD 23015055139875754283831514472574965974491496577 [7,29,30,60,92,112] .stop)),
  (1111112,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111113,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111114,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111122,(.useD 22836660152398994230984661321285767640574394626 [7,28,112] .stop)),
  (1111123,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111124,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111133,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111134,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop)),
  (1111144,(.useD 23015055139875754283812020543733675646374674561 [7,28] .stop))]
lemma batch7_198_ok : checkBatch 7 batch7_198 = true := by decide +kernel
def batch7_220 : Batch := [
  (1111222,(.useD 2968675897898164802733217892332221752705172914305 [7,112] .stop)),
  (1111223,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 22836660067323210520804008379256433482989076609 [7,60,92,108,112] (.useD 22836660152398994230984509006519946622221189378 [7,59,60] .stop)))),
  (1111224,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 696983363238109066324874555252998234210433 [7,44] (.useD 22836660152398994230984509006519946622221189378 [7,59,60] .stop)))),
  (1111233,(.useD 696983363238109066324874555252964142907521 [7,28] .stop)),
  (1111234,(.useD 696983363238109066324874555252964142907521 [7,28] .stop)),
  (1111244,(.useD 696983363238109066324874555252964142907521 [7,28] .stop)),
  (1111333,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1111334,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1111344,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1111444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1112222,(.useD 2968675897898164802733179508937448988160160710785 [7,88] (.useD 2968675897898164802733179508937448979432787165313 [7,56] (.useD 2923003971645169074516455333110939701144316821504 [28,108,112] .stop)))),
  (1112223,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 45672623236358966642722191339852878426151108866 [7,60,92,108,116,120] (.useD 2968675897898164802733179508937448979432787165313 [7,56] .stop)))),
  (1112224,(.useD 22836660152398994230984507835151697941662580994 [7,52] (.useD 22836660152398994230984507835151697941396242690 [7,44] (.useD 2968675897898164802733179508937448979432787165313 [7,56] .stop)))),
  (1112233,(.useD 22836660152398994230984507835151697907304939778 [7,28] .stop)),
  (1112234,(.useD 22836660152398994230984507835151697907304939778 [7,28] .stop)),
  (1112244,(.useD 22836660152398994230984507835151697907304939778 [7,28] .stop)),
  (1112333,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1112334,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1112344,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1112444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1113333,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1113334,(.useD 23015055139875754283812019353918682891838046337 [7] .stop))]
lemma batch7_220_ok : checkBatch 7 batch7_220 = true := by decide +kernel
def batch7_242 : Batch := [
  (1113344,(.useD 23015055139875754283812019353918682891838046337 [7] .stop)),
  (1113444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1114444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (1122222,(.useD 8814682425443704993241721166248131801536746520576 [28,112] .stop)),
  (1122223,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1122224,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1122233,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1122234,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1122244,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1122333,(.useD 45672623151277990635721992608397153119976308736 [28,112] .stop)),
  (1122334,(.useD 2923003971901715270638560649936743643878862717442 [7,14,28,52,112] (.useD 2923003971901715270638560649936600654590693703940 [7,13,28,52,112] (.useD 697068433870404139489676334028092415705345 [7,14,28,108,112] (.useD 697068433870404139489676262533448331198594 [7,13,28,108,112] (.useD 2923003971817298908631889954830315332088094556416 [14,28,56,112] (.useD 2923003971817298908631889954830172342799925542914 [13,28,56,112] (.useD 2923003971731574087178091420547648722336015778050 [7,28,52,59,112] (.useD 2923003971731574087178091420547648722336019939586 [15,27,28,55,56,112] (.useD 696983363278673904874981786567320992235649 [7,27,28,107,108,112] .stop)))))))))),
  (1122344,(.useD 757057848834986594971218735101757318260571695612930 [7,14,28,112] (.useD 757057848834986594971218735101757175271283526598920 [7,13,28,112] (.useD 1505346687148579051207690103785043309923633257940234 [7,27,28,112] .stop)))),
  (1122444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1123333,(.useD 23015055139870562303866285699002901402610565120 [88] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))),
  (1123334,(.useD 377067423128612862330786829585462194090505207382274 [7,28,52,88,112] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 697154174309313332989231361146926621868290 [7,28,88,108,112] (.useD 697154174309313352180928747529199127970050 [7,28,52,108,112] (.useD 697154174309313352180928747529198861631746 [7,28,44,104,112] .stop)))))),
  (1123344,(.useD 748288839010746609613065407823424754088836813897986 [7,28,88,112] (.useD 748288839010746609613058038211628383296296744730882 [7,28,56,112] (.useD 374144598259826914846984110198032356412666935329026 [7,28,108,112] .stop)))),
  (1123444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1124444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (1133333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (1133334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (1133344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (1133444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop))]
lemma batch7_242_ok : checkBatch 7 batch7_242 = true := by decide +kernel
def batch7_264 : Batch := [
  (1134444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (1144444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (1222222,(.useD 8814682425443704993241721166248131801536746520576 [28,112] .stop)),
  (1222223,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1222224,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1222233,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1222234,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1222244,(.useD 8906029022156854869444774888558343467292942237696 [28] .stop)),
  (1222333,(.useD 45672623151277990635721992608397153119976308736 [28,112] .stop)),
  (1222334,(.useD 8906029022156854869444774881530133975207992460032 [14] (.useD 2923003971817298908631889952487435845438802051330 [7,22,52,112] (.useD 8769013308989303326746377186519924760449174831878 [7,27,29,30,51,53,54,60,112] (.useD 2923003971901715270004773733217114603130026262788 [7,13,30,46,54,60,112] (.useD 2923003971817298908631889954830172342799925542914 [13,28,56,112] (.useD 2923003971645833688833717130666224954077964419201 [7,27,29,30,57,58,60,112] (.useD 2923003971731574086544304503828162670875348336898 [7,27,29,30,46,54,58,60,112] (.useD 2923003971730244939673206242404943153692552495362 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (1222344,(.useD 8906029022156854869444774881530133975207992460032 [14] (.useD 379990426403273344130854038970072166036542706483588 [7,13,28,112] (.useD 759980852109393183921904462642598668070226940215941 [7,27,28,112] .stop)))),
  (1222444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1223333,(.useD 45672623151277990635683459278488557463460135040 [14,88] (.useD 22836660152393802253533997062625085836182438017 [7,27,29,30,88,112] (.useD 45672623151277990635683459278488548736086589568 [14,56] (.useD 22836660152393802251077459797168154989492715649 [7,27,29,30,56,112] (.useD 45672623151277990635702800911010770847468109952 [30,86,88,112] (.useD 45672623151277990635702800911010766483781337216 [30,54,56,112] (.useD 22836659982247426493730200489602655564620382208 [28,108,112] .stop)))))))),
  (1223334,(.useD 379990426403274668167194199250894760129817072468226 [7,28,52,88,112] (.useD 2091207295453213523936420820099633720164739 [7,29,30,54,60,86,88,110,112] (.useD 23015055139870562303866285699002897038923792384 [56] (.useD 2091207295453213581511512979246450439455107 [7,29,30,46,54,60,102,104,112] (.useD 696984022660129488778109711874673394860161 [7,30,46,54,58,60,112] (.useD 2968675897983900090544158829994245785093746573570 [7,29,30,52,86,92,110,112] (.useD 2968675897898164884496642926186050452126011851010 [7,29,30,45,46,60,78,92,108,112] (.useD 696983363278673904874981786567320992235649 [7,27,29,30,60,92,107,108,112] .stop))))))))),
  (1223344,(.useD 751211842285409744596343875750280539645331474825474 [7,22,28,88,112] (.useD 751211842285409744596336506138484168852791405658370 [7,22,28,56,112] (.useD 379990426403446138660413955501374037392132428431876 [7,14,28,88,112] (.useD 374144419853779580930549932696229789847157014020225 [7,27,28,88,112] (.useD 379990426403446138660404129352312209668745669542404 [7,14,28,56,112] (.useD 374144419853779580930547476158964332916310324297857 [7,27,28,56,112] (.useD 1128279264717037265748098010789912185893532985426694 [7,28,108,112] .stop)))))))),
  (1223444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1224444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1122434334113163798237711384917737191087293576773632 [104] .stop)))),
  (1233333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (1233334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (1233344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (1233444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1234444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop))))]
lemma batch7_264_ok : checkBatch 7 batch7_264 = true := by decide +kernel
def batch7_286 : Batch := [
  (1244444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (1333333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (1333334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (1333344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (1333444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (1334444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (1344444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (1444444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (2222222,(.useD 14660688974767316666056460497131854739422262132994 [7,29,30,60,92,112] .stop)),
  (2222223,(.useD 8814682425443704993241682178409040080142298317058 [7,28] .stop)),
  (2222224,(.useD 8814682425443704993241682178409040080142298317058 [7,28] .stop)),
  (2222233,(.useD 8814682425443704993241682178409040080142298317058 [7,28] .stop)),
  (2222234,(.useD 8814682425443704993241682178409040080142298317058 [7,28] .stop)),
  (2222244,(.useD 8814682425443704993241682178409040080142298317058 [7,28] .stop)),
  (2222333,(.useD 2968675897898154418773287437164995835082676666626 [7,112] .stop)),
  (2222334,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop)),
  (2222344,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop)),
  (2222444,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop)),
  (2223333,(.useD 2968675897898154418773287437164995835082676666626 [7,112] .stop)),
  (2223334,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop)),
  (2223344,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop)),
  (2223444,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop))]
lemma batch7_286_ok : checkBatch 7 batch7_286 = true := by decide +kernel
def batch7_308 : Batch := [
  (2224444,(.useD 8906029022156854869444774881475226088551078789894 [7] .stop)),
  (2233333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (2233334,(.useD 45672623151277990635683158236848637764337451137 [7,28] .stop)),
  (2233344,(.useD 696984022700691851600453209735312430907521 [7,28,112] .stop)),
  (2233444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (2234444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (2244444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (2333333,(.useD 23015055139870562303885629692708356221445357568 [28,112] .stop)),
  (2333334,(.useD 23015055139870562303866135763867065893328535552 [28] .stop)),
  (2333344,(.useD 357508991605208959258194355895441621143027712 [28,112] .stop)),
  (2333444,(.useD 1122434334113163798237711384917737191087295174803456 [112] .stop)),
  (2334444,(.useD 1122434334113163798237711269767552872793660138192896 [88] (.useD 1122434334113163798237711269767552872767478017556480 [56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (2344444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (2444444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (3333333,(.useD 23015055139870562303885629702003785852338077825 [7,29,30,60,92,112] .stop)),
  (3333334,(.useD 23015055139870562303866135773162495524221255809 [7,28] .stop)),
  (3333344,(.useD 23015055139870562303866135773162495524221255809 [7,28] .stop)),
  (3333444,(.useD 374144776665702752269419526551930866918404380459266 [7,112] .stop)),
  (3334444,(.useD 374144776665702752269419488168536094153859368255746 [7,88] (.useD 374144776665702752269419488168536094145131994710274 [7,56] (.useD 1870723166894955914920767272473040101699695692283904 [28,104,112] .stop)))),
  (3344444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (3444444,(.useD 1122433614957346985291359816615259549197505916862464 [28,112] .stop)),
  (4444444,(.useD 1870722453270769279411646450966015046120605164306690 [7,29,30,60,92,112] .stop))]
lemma batch7_308_ok : checkBatch 7 batch7_308 = true := by decide +kernel
lemma complete7 : Complete 7 := by
  apply by_batches 7 [batch7_0,batch7_22,batch7_44,batch7_66,batch7_88,batch7_110,batch7_132,batch7_154,batch7_176,batch7_198,batch7_220,batch7_242,batch7_264,batch7_286,batch7_308]
  · decide +kernel
  · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨batch7_0_ok,batch7_22_ok,batch7_44_ok,batch7_66_ok,batch7_88_ok,batch7_110_ok,batch7_132_ok,batch7_154_ok,batch7_176_ok,batch7_198_ok,batch7_220_ok,batch7_242_ok,batch7_264_ok,batch7_286_ok,batch7_308_ok⟩
end P.Cert



-- part Interface
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set

/-- A label is a finite vertex set, its body is the convex hull. -/
def hull (S : Finset Plane) : Set Plane := convexHull ℝ (S : Set Plane)

/-- The plane seen from the first probe, in mass coordinates. A position is a real number s;
s and s+65 are the same direction. `lap s x` counts the visits of the lifted ray position to
the direction of x before s, so x lies in the arc [a,b) (length at most 65) iff
`lap b x = lap a x + 1`. `f` is the antipode. The label S lies in the halfplane cap
[start S, f (start S)). All masses are exact: the arc [a,b) has mass b - a. -/
structure Circle (L : Finset (Finset Plane)) where
  μ : Measure Plane
  tot : μ univ = 65
  lap : ℝ → Plane → ℤ
  lap_meas : ∀ s, Measurable (lap s)
  lap_mono : ∀ x, Monotone (fun s => lap s x)
  lap_turn : ∀ s x, lap (s + 65) x = lap s x + 1
  lap_mass : ∀ a b, ∫ x, ((lap b x : ℝ) - (lap a x : ℝ)) ∂μ = b - a
  f : ℝ → ℝ
  f_mono : StrictMono f
  f_cont : Continuous f
  f_f : ∀ s, f (f s) = s + 65
  start : Finset Plane → ℝ
  cap : ∀ S ∈ L, ∀ x ∈ hull S, lap (f (start S)) x = lap (start S) x + 1
  heavy : ∀ S ∈ L, 30 < μ.real (hull S)

/-- e = (0,p,0,q,0), extended with period 5. -/
def exc (p q : ℝ) (i : ℤ) : ℝ := if i % 5 = 1 then p else if i % 5 = 3 then q else 0

/-- The five anchors, indexed by the integers with A (i+5) = A i + 65. B i = f (A i). -/
structure Anchors {L : Finset (Finset Plane)} (C : Circle L) where
  u : ℝ
  p : ℝ
  q : ℝ
  A : ℤ → ℝ
  u_pos : 0 < u
  u_lt : u < 5/3
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q
  turn : ∀ i, A (i + 5) = A i + 65
  /-- every halfplane has mass at least 25+u -/
  depth : ∀ s, 25 + u ≤ C.f s - s
  /-- (a) -/
  len : ∀ i, C.f (A i) = A i + 25 + u + exc p q i
  /-- (b): o_i = f (A (i-2)) - A i ≥ 0 -/
  ov : ∀ i, A i ≤ C.f (A (i - 2))
  /-- g_i > 0 -/
  gap : ∀ i, C.f (A (i - 2)) < A (i + 1)
  /-- (c) -/
  p_le : p ≤ 5 - u
  q_le : q ≤ 5 - 2 * u
  o2_le : C.f (A 0) - A 2 ≤ u
  /-- (d), for all caps, not only those of labels -/
  short : ∀ i s, A (i - 1) ≤ s → s ≤ A i → C.f s - s ≤ 40 - u - exc p q (i + 2)

/-- What the winding lemma and the certificate have to provide. -/
def Pierce : Prop := ∀ (L : Finset (Finset Plane)) (C : Circle L), Nonempty (Anchors C) →
  ∃ Q : Finset Plane, Q.card ≤ 3 ∧ ∀ S ∈ L, ∃ q ∈ Q, q ∈ hull S

/-- Final form of the reduction. -/
def Interface : Prop := Pierce → Target

/-- A finite measure of mass 65 for which lines are null and open sets are not. -/
structure Nice (μ : Measure Plane) : Prop where
  tot : μ univ = 65
  null : ∀ A : Set Plane, volume A = 0 → μ A = 0
  pos : ∀ U : Set Plane, IsOpen U → U.Nonempty → 0 < μ U

/-- The dichotomy for one measure and a finite family of heavy polygons. -/
def Dichotomy : Prop := ∀ (μ : Measure Plane), Nice μ → ∀ F : Finset (Finset Plane),
  (∀ S ∈ F, 30 < μ.real (hull S)) →
  (∃ Q : Finset Plane, Q.card ≤ 4 ∧ ∀ S ∈ F, ∃ q ∈ Q, q ∈ hull S) ∨
  ∃ (O : Plane) (L : Finset (Finset Plane)) (C : Circle L),
    (∀ S ∈ F, O ∈ hull S ∨ S ∈ L) ∧ (∀ S ∈ L, S ∈ F ∧ O ∉ hull S) ∧ C.μ = μ ∧
    Nonempty (Anchors C)

end
end Anch
end P

-- part Dual
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
open Classical in
/-- 0/1 incidence. -/
def ind (A : Set Plane) (x : Plane) : ℝ := if x ∈ A then 1 else 0

lemma hull_meas (S : Finset Plane) : MeasurableSet (hull S) :=
  (S.finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet

namespace Circle
variable {L : Finset (Finset Plane)} (C : Circle L)

lemma fin : IsFiniteMeasure C.μ := ⟨by rw [C.tot]; exact ENNReal.ofNat_lt_top⟩

lemma lap_nat (s : ℝ) (x : Plane) (n : ℕ) : C.lap (s + 65 * n) x = C.lap s x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [show s + 65 * ((n+1:ℕ):ℝ) = (s + 65 * n) + 65 by push_cast; ring,
      C.lap_turn, ih]; push_cast; ring

lemma lap_bound (a b : ℝ) : ∃ M : ℝ, ∀ x, |(C.lap b x : ℝ) - C.lap a x| ≤ M := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|b - a| / 65)
  refine ⟨n, fun x => ?_⟩
  have h1 : |b - a| ≤ 65 * n := by linarith [(div_le_iff₀ (by norm_num : (0:ℝ) < 65)).mp hn]
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  have u : C.lap b x ≤ C.lap a x + n := by
    rw [← C.lap_nat]; exact C.lap_mono x (by linarith)
  have v : C.lap a x ≤ C.lap b x + n := by
    rw [← C.lap_nat]; exact C.lap_mono x (by linarith)
  have u' : (C.lap b x : ℝ) ≤ C.lap a x + n := by exact_mod_cast u
  have v' : (C.lap a x : ℝ) ≤ C.lap b x + n := by exact_mod_cast v
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma lap_integrable (a b : ℝ) :
    Integrable (fun x => (C.lap b x : ℝ) - C.lap a x) C.μ := by
  have := C.fin
  obtain ⟨M, hM⟩ := C.lap_bound a b
  refine Integrable.of_bound (C := M) ?_ (Filter.Eventually.of_forall hM)
  have h (s : ℝ) : Measurable (fun x => (C.lap s x : ℝ)) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (C.lap_meas s)
  exact ((h b).sub (h a)).aestronglyMeasurable

lemma ind_integrable {A : Set Plane} (hA : MeasurableSet A) : Integrable (ind A) C.μ := by
  have := C.fin
  have : ind A = A.indicator (fun _ => (1:ℝ)) := by
    funext x; simp [ind, indicator]
  rw [this]; exact (integrable_const 1).indicator hA

lemma ind_integral {A : Set Plane} (hA : MeasurableSet A) : ∫ x, ind A x ∂C.μ = C.μ.real A := by
  have : ind A = A.indicator (fun _ => (1:ℝ)) := by
    funext x; simp [ind, indicator]
  rw [this, integral_indicator hA]; simp

/-- Integration of a pointwise inequality between incidences and arcs. -/
theorem integrate {K J : Type} [Fintype K] [Fintype J] (y : K → ℝ) (X : K → Set Plane)
    (hX : ∀ k, MeasurableSet (X k)) (z a b : J → ℝ) (t : ℝ)
    (h : ∀ x, ∑ k, y k * ind (X k) x ≤
      ∑ j, z j * ((C.lap (b j) x : ℝ) - C.lap (a j) x) + t) :
    ∑ k, y k * C.μ.real (X k) ≤ ∑ j, z j * (b j - a j) + 65 * t := by
  have := C.fin
  have i1 : Integrable (fun x => ∑ k, y k * ind (X k) x) C.μ :=
    integrable_finsetSum _ fun k _ => (C.ind_integrable (hX k)).const_mul _
  have i2 : Integrable (fun x => ∑ j, z j * ((C.lap (b j) x : ℝ) - C.lap (a j) x)) C.μ :=
    integrable_finsetSum _ fun j _ => (C.lap_integrable _ _).const_mul _
  have i3 : Integrable (fun x => ∑ j, z j * ((C.lap (b j) x : ℝ) - C.lap (a j) x) + t) C.μ :=
    i2.add (integrable_const t)
  have e := integral_mono i1 i3 h
  have hr : C.μ.real univ = 65 := by simp [Measure.real, C.tot]
  have e1 : ∫ x, ∑ k, y k * ind (X k) x ∂C.μ = ∑ k, y k * C.μ.real (X k) := by
    rw [integral_finsetSum _ fun k _ => (C.ind_integrable (hX k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, C.ind_integral (hX k)]
  have e2 : ∫ x, (∑ j, z j * ((C.lap (b j) x : ℝ) - C.lap (a j) x) + t) ∂C.μ =
      ∑ j, z j * (b j - a j) + 65 * t := by
    rw [integral_add i2 (integrable_const t), integral_const, hr,
      integral_finsetSum _ fun j _ => (C.lap_integrable _ _).const_mul _]
    simp only [integral_const_mul, C.lap_mass, smul_eq_mul]
  rwa [e1, e2] at e

/-- The dual certificate for labels S k and any caps [s j, f (s j)). -/
theorem caps {K J : Type} [Fintype K] [Fintype J] (y : K → ℝ) (S : K → Finset Plane)
    (z s : J → ℝ) (t : ℝ)
    (h : ∀ x, ∑ k, y k * ind (hull (S k)) x ≤
      ∑ j, z j * ((C.lap (C.f (s j)) x : ℝ) - C.lap (s j) x) + t) :
    ∑ k, y k * C.μ.real (hull (S k)) ≤ ∑ j, z j * (C.f (s j) - s j) + 65 * t :=
  C.integrate y _ (fun k => hull_meas (S k)) z s _ t h

lemma f_turn (s : ℝ) : C.f (s + 65) = C.f s + 65 := by rw [← C.f_f, C.f_f]

lemma lap_short {a b : ℝ} (h : a ≤ b) (k : b ≤ a + 65) (x : Plane) :
    C.lap b x = C.lap a x ∨ C.lap b x = C.lap a x + 1 := by
  have u : C.lap a x ≤ C.lap b x := C.lap_mono x h
  have v : C.lap b x ≤ C.lap (a+65) x := C.lap_mono x k
  rw [C.lap_turn] at v
  omega

end Circle
end
end Anch
end P

-- part C1
namespace P
namespace Anch
noncomputable section
open Set

lemma helly (L : Finset (Finset Plane)) (G : Finset Plane → Prop)
    (hg : ∀ A ∈ L, ∀ B ∈ L, ∀ D ∈ L, G A → G B → G D →
      ∃ x, x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D) :
    ∃ q : Plane, ∀ S ∈ L, G S → q ∈ hull S := by
  classical
  let F := (L.filter G).image hull
  have tri : ∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F, ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ D := by
    intro A ha B hb D hd
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨d, hd', rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter] at ha' hb' hd'
    exact hg a ha'.1 b hb'.1 d hd'.1 ha'.2 hb'.2 hd'.2
  suffices h : (⋂₀ (F : Set (Set Plane))).Nonempty by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, fun S hS gS => mem_sInter.mp hp _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem hull (Finset.mem_filter.mpr ⟨hS, gS⟩)))⟩
  apply Convex.helly_theorem_set' (𝕜 := ℝ)
  · intro X hX
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hX
    exact convex_convexHull ℝ _
  intro I hI hi
  rw [finrank_euclideanSpace_fin] at hi
  have hh : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
  rcases hh with h|h|h|h
  · rw [Finset.card_eq_zero.mp h]
    exact ⟨0, by simp⟩
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h
    have a := hI (show A ∈ ({A} : Finset (Set Plane)) by simp)
    obtain ⟨p, pa, _⟩ := tri A a A a A a
    exact ⟨p, by simpa using pa⟩
  · obtain ⟨A, B, _, rfl⟩ := Finset.card_eq_two.mp h
    obtain ⟨p, pa, pb, _⟩ := tri A (hI (by simp)) B (hI (by simp)) B (hI (by simp))
    exact ⟨p, by simp [pa, pb]⟩
  · obtain ⟨A, B, D, _, _, _, rfl⟩ := Finset.card_eq_three.mp h
    obtain ⟨p, pa, pb, pd⟩ := tri A (hI (by simp)) B (hI (by simp)) D (hI (by simp))
    exact ⟨p, by simp [pa, pb, pd]⟩

/-- A bad triple in the order of the placement σ. -/
def Bad (σ : Finset Plane → ℝ) (A B D : Finset Plane) : Prop :=
  σ A ≤ σ B ∧ σ B ≤ σ D ∧ ∀ x, ¬(x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D)

variable {L : Finset (Finset Plane)} (σ : Finset Plane → ℝ) (G : Finset Plane → Prop)

lemma hit (safe : ∀ A B D, A ∈ L → B ∈ L → D ∈ L → G A → G B → G D → ¬ Bad σ A B D) :
    ∃ q : Plane, ∀ S ∈ L, G S → q ∈ hull S := by
  apply helly
  have key : ∀ A B D, A ∈ L → B ∈ L → D ∈ L → G A → G B → G D → σ A ≤ σ B → σ B ≤ σ D →
      ∃ x, x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D := by
    intro A B D ha hb hd ga gb gd h k
    by_contra hh
    exact safe A B D ha hb hd ga gb gd ⟨h, k, not_exists.mp hh⟩
  intro A ha B hb D hd ga gb gd
  rcases le_total (σ A) (σ B) with h|h <;> rcases le_total (σ B) (σ D) with k|k <;>
    rcases le_total (σ A) (σ D) with m|m
  · exact key A B D ha hb hd ga gb gd h k
  · exact key A B D ha hb hd ga gb gd h k
  · obtain ⟨x, a, b, c⟩ := key A D B ha hd hb ga gd gb m k; exact ⟨x, a, c, b⟩
  · obtain ⟨x, a, b, c⟩ := key D A B hd ha hb gd ga gb m h; exact ⟨x, b, c, a⟩
  · obtain ⟨x, a, b, c⟩ := key B A D hb ha hd gb ga gd h m; exact ⟨x, b, a, c⟩
  · obtain ⟨x, a, b, c⟩ := key B D A hb hd ha gb gd ga k m; exact ⟨x, c, a, b⟩
  · obtain ⟨x, a, b, c⟩ := key D B A hd hb ha gd gb ga k h; exact ⟨x, c, b, a⟩
  · obtain ⟨x, a, b, c⟩ := key D B A hd hb ha gd gb ga k h; exact ⟨x, c, b, a⟩

/-- No five-chain: two points. -/
lemma two (no : ∀ A B D E K, A ∈ L → B ∈ L → D ∈ L → E ∈ L → K ∈ L →
    G A → G B → G D → G E → G K → Bad σ A B D → Bad σ D E K → False) :
    ∃ q r : Plane, ∀ S ∈ L, G S → q ∈ hull S ∨ r ∈ hull S := by
  let one (D : Finset Plane) := ∃ A B, A ∈ L ∧ B ∈ L ∧ G A ∧ G B ∧ Bad σ A B D
  obtain ⟨q, hq⟩ := hit (L := L) σ (fun S => G S ∧ ¬ one S)
    (fun A B D ha hb _ ga gb gd h => gd.2 ⟨A, B, ha, hb, ga.1, gb.1, h⟩)
  obtain ⟨r, hr⟩ := hit (L := L) σ (fun S => G S ∧ one S) (by
    rintro D E K hd he hk ⟨gd, A, B, ha, hb, ga, gb, h⟩ ge gk h'
    exact no A B D E K ha hb hd he hk ga gb gd ge.1 gk.1 h h')
  refine ⟨q, r, fun S hS gS => ?_⟩
  by_cases h : one S
  · exact .inr (hr S hS ⟨gS, h⟩)
  · exact .inl (hq S hS ⟨gS, h⟩)

/-- No seven-chain: three points. -/
lemma three (no : ∀ A B D E K M N, A ∈ L → B ∈ L → D ∈ L → E ∈ L → K ∈ L → M ∈ L → N ∈ L →
    Bad σ A B D → Bad σ D E K → Bad σ K M N → False) :
    ∃ q r s : Plane, ∀ S ∈ L, q ∈ hull S ∨ r ∈ hull S ∨ s ∈ hull S := by
  let one (D : Finset Plane) := ∃ A B, A ∈ L ∧ B ∈ L ∧ Bad σ A B D
  obtain ⟨q, hq⟩ := hit (L := L) σ (fun S => ¬ one S)
    (fun A B D ha hb _ _ _ gd h => gd ⟨A, B, ha, hb, h⟩)
  obtain ⟨r, s, hr⟩ := two (L := L) σ one (by
    rintro D E K M N hd he hk hm hn ⟨A, B, ha, hb, h⟩ _ _ _ _ h1 h2
    exact no A B D E K M N ha hb hd he hk hm hn h h1 h2)
  refine ⟨q, r, s, fun S hS => ?_⟩
  by_cases h : one S
  · exact .inr (hr S hS h)
  · exact .inl (hq S hS h)
end
end Anch
end P

-- part C2
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set

open Classical in
def bi (A : Set Plane) (x : Plane) : ℤ := if x ∈ A then 1 else 0
lemma ind_bi (A : Set Plane) (x : Plane) : ind A x = (bi A x : ℝ) := by
  unfold ind bi; split <;> simp
lemma bi_01 (A : Set Plane) (x : Plane) : bi A x = 0 ∨ bi A x = 1 := by
  unfold bi; split <;> simp
lemma bi_one {A : Set Plane} {x : Plane} : bi A x = 1 ↔ x ∈ A := by unfold bi; split <;> simp_all
lemma bi_bad {A B D : Set Plane} (h : ∀ x, ¬(x ∈ A ∧ x ∈ B ∧ x ∈ D)) (x : Plane) :
    bi A x + bi B x + bi D x ≤ 2 := by
  have := h x
  simp only [← bi_one] at this
  rcases bi_01 A x with a|a <;> rcases bi_01 B x with b|b <;> rcases bi_01 D x with d|d <;>
    simp_all

namespace Circle
variable {L : Finset (Finset Plane)} (C : Circle L)

lemma f_gt (s : ℝ) : s < C.f s := by
  by_contra! h
  have := C.f_mono.monotone h
  rw [C.f_f] at this; linarith
lemma f_lt (s : ℝ) : C.f s < s + 65 := by
  rw [← C.f_f]; exact C.f_gt _
lemma f_back (s : ℝ) : C.f (C.f s - 65) = s := by
  have := C.f_turn (C.f s - 65)
  rw [sub_add_cancel, C.f_f] at this; linarith
lemma f_sub (s : ℝ) : C.f (s - 65) = C.f s - 65 := by
  have := C.f_turn (s - 65)
  rw [sub_add_cancel] at this; linarith
lemma lap_sub (s : ℝ) (x : Plane) : C.lap (s - 65) x = C.lap s x - 1 := by
  have := C.lap_turn (s - 65) x
  rw [sub_add_cancel] at this; omega

def Cap (S : Finset Plane) (s : ℝ) : Prop := ∀ x ∈ hull S, C.lap (C.f s) x = C.lap s x + 1
abbrev w (S : Finset Plane) : ℝ := C.μ.real (hull S)
def arc (a b : ℝ) : Set Plane := {x | C.lap b x = C.lap a x + 1}
def wq (S : Finset Plane) (a b : ℝ) : ℝ := C.μ.real (hull S ∩ C.arc a b)

variable {C}
lemma Cap.turn {S : Finset Plane} {s : ℝ} (h : C.Cap S s) : C.Cap S (s + 65) := by
  intro x hx
  rw [C.f_turn, C.lap_turn, C.lap_turn, h x hx]
lemma Cap.back {S : Finset Plane} {s : ℝ} (h : C.Cap S s) : C.Cap S (s - 65) := by
  intro x hx
  rw [C.f_sub, C.lap_sub, C.lap_sub, h x hx]; ring
lemma Cap.le {S : Finset Plane} {s : ℝ} (h : C.Cap S s) (x : Plane) :
    bi (hull S) x ≤ C.lap (C.f s) x - C.lap s x := by
  have m := C.lap_mono x (C.f_gt s).le
  dsimp only at m
  rcases bi_01 (hull S) x with a|a
  · omega
  · have := h x (bi_one.mp a); omega
variable (C)
lemma arc_meas (a b : ℝ) : MeasurableSet (C.arc a b) :=
  measurableSet_eq_fun (C.lap_meas b) ((C.lap_meas a).add_const 1)
lemma arc_bi {a b : ℝ} (h : a ≤ b) (k : b ≤ a + 65) (H : Set Plane) (x : Plane) :
    bi (H ∩ C.arc a b) x ≤ bi H x ∧ bi (H ∩ C.arc a b) x ≤ C.lap b x - C.lap a x ∧
    bi H x + (C.lap b x - C.lap a x) - 1 ≤ bi (H ∩ C.arc a b) x := by
  rcases C.lap_short h k x with e|e <;> by_cases hx : x ∈ H <;>
    simp [bi, arc, hx, e]

variable {A B D E K M N : Finset Plane} {s1 s2 s3 s4 s5 s6 s7 : ℝ}

/-- inequality (1) -/
lemma count3 (h1 : C.Cap A s1) (h2 : C.Cap B s2) (h3 : C.Cap D s3) (l1 : s1 ≤ s2) (l2 : s2 ≤ s3)
    (bad : ∀ x, ¬(x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D)) :
    C.w A + C.w B + C.w D ≤ (C.f s2 - s2) + (C.f s3 - s1) := by
  have h := C.integrate ![1,1,1] ![hull A, hull B, hull D]
    (by intro k; fin_cases k <;> exact hull_meas _) ![1,1] ![s2,s1] ![C.f s2, C.f s3] 0 (by
      intro x
      have a := h1.le x
      have b := h2.le x
      have c := h3.le x
      have e := bi_bad bad x
      have m1 := C.lap_mono x l1
      have m2 := C.lap_mono x l2
      have m3 := C.lap_mono x (C.f_mono.monotone l1)
      have m4 := C.lap_mono x (C.f_mono.monotone l2)
      have m5 := C.lap_mono x (C.f_gt s1).le
      have m6 := C.lap_mono x (C.f_gt s2).le
      have m7 := C.lap_mono x (C.f_gt s3).le
      have b1 := bi_01 (hull A) x
      have b2 := bi_01 (hull B) x
      have b3 := bi_01 (hull D) x
      have key : bi (hull A) x + bi (hull B) x + bi (hull D) x ≤
          (C.lap (C.f s2) x - C.lap s2 x) + (C.lap (C.f s3) x - C.lap s1 x) := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) + bi (hull B) x + bi (hull D) x ≤
          (C.lap (C.f s2) x - C.lap s2 x) + (C.lap (C.f s3) x - C.lap s1 x) := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w; linarith

/-- (1) with the part of the first label before e charged to Q = [q1,q2) -/
lemma count3L (h1 : C.Cap A s1) (h2 : C.Cap B s2) (h3 : C.Cap D s3) (l1 : s1 ≤ s2) (l2 : s2 ≤ s3)
    (bad : ∀ x, ¬(x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D)) {q1 q2 e : ℝ}
    (k1 : q1 ≤ s1) (k2 : q1 ≤ e) (k3 : e ≤ q2) (k4 : e ≤ s3) (k5 : q2 ≤ q1 + 65) :
    C.w A + C.w B + C.w D ≤ (C.f s2 - s2) + (C.f s3 - e) + C.wq A q1 q2 := by
  have h := C.integrate ![1,1,1,-1] ![hull A, hull B, hull D, hull A ∩ C.arc q1 q2]
    (by intro k; fin_cases k <;> first | exact hull_meas _ | exact (hull_meas _).inter (C.arc_meas _ _))
    ![1,1] ![s2,e] ![C.f s2, C.f s3] 0 (by
      intro x
      have a := h1.le x
      have b := h2.le x
      have c := h3.le x
      have e' := bi_bad bad x
      have m1 := C.lap_mono x l1
      have m2 := C.lap_mono x l2
      have m3 := C.lap_mono x (C.f_mono.monotone l1)
      have m4 := C.lap_mono x (C.f_mono.monotone l2)
      have m5 := C.lap_mono x (C.f_gt s1).le
      have m6 := C.lap_mono x (C.f_gt s2).le
      have m7 := C.lap_mono x (C.f_gt s3).le
      have n1 := C.lap_mono x k1
      have n2 := C.lap_mono x k2
      have n3 := C.lap_mono x k3
      have n4 := C.lap_mono x k4
      have q := C.lap_short (k2.trans k3) k5 x
      have r := C.arc_bi (k2.trans k3) k5 (hull A) x
      have b1 := bi_01 (hull A) x
      have b2 := bi_01 (hull B) x
      have b3 := bi_01 (hull D) x
      have b4 := bi_01 (hull A ∩ C.arc q1 q2) x
      have key : bi (hull A) x + bi (hull B) x + bi (hull D) x ≤
          (C.lap (C.f s2) x - C.lap s2 x) + (C.lap (C.f s3) x - C.lap e x) +
            bi (hull A ∩ C.arc q1 q2) x := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) + bi (hull B) x + bi (hull D) x ≤
          (C.lap (C.f s2) x - C.lap s2 x) + (C.lap (C.f s3) x - C.lap e x) +
            bi (hull A ∩ C.arc q1 q2) x := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w wq; linarith

/-- (1) with the part of the last label after e charged to Q = [q1,q2) -/
lemma count3R (h1 : C.Cap A s1) (h2 : C.Cap B s2) (h3 : C.Cap D s3) (l1 : s1 ≤ s2) (l2 : s2 ≤ s3)
    (bad : ∀ x, ¬(x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D)) {q1 q2 e : ℝ}
    (k1 : C.f s3 ≤ q2) (k2 : q1 ≤ e) (k3 : e ≤ q2) (k4 : C.f s1 ≤ e) (k5 : q2 ≤ q1 + 65) :
    C.w A + C.w B + C.w D ≤ (C.f s2 - s2) + (e - s1) + C.wq D q1 q2 := by
  have h := C.integrate ![1,1,1,-1] ![hull A, hull B, hull D, hull D ∩ C.arc q1 q2]
    (by intro k; fin_cases k <;> first | exact hull_meas _ | exact (hull_meas _).inter (C.arc_meas _ _))
    ![1,1] ![s2,s1] ![C.f s2, e] 0 (by
      intro x
      have a := h1.le x
      have b := h2.le x
      have c := h3.le x
      have e' := bi_bad bad x
      have m1 := C.lap_mono x l1
      have m2 := C.lap_mono x l2
      have m3 := C.lap_mono x (C.f_mono.monotone l1)
      have m4 := C.lap_mono x (C.f_mono.monotone l2)
      have m5 := C.lap_mono x (C.f_gt s1).le
      have m6 := C.lap_mono x (C.f_gt s2).le
      have m7 := C.lap_mono x (C.f_gt s3).le
      have n1 := C.lap_mono x k1
      have n2 := C.lap_mono x k2
      have n3 := C.lap_mono x k3
      have n4 := C.lap_mono x k4
      have q := C.lap_short (k2.trans k3) k5 x
      have r := C.arc_bi (k2.trans k3) k5 (hull D) x
      have b1 := bi_01 (hull A) x
      have b2 := bi_01 (hull B) x
      have b3 := bi_01 (hull D) x
      have b4 := bi_01 (hull D ∩ C.arc q1 q2) x
      have key : bi (hull A) x + bi (hull B) x + bi (hull D) x ≤
          (C.lap (C.f s2) x - C.lap s2 x) + (C.lap e x - C.lap s1 x) +
            bi (hull D ∩ C.arc q1 q2) x := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) + bi (hull B) x + bi (hull D) x ≤
          (C.lap (C.f s2) x - C.lap s2 x) + (C.lap e x - C.lap s1 x) +
            bi (hull D ∩ C.arc q1 q2) x := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w wq; linarith

/-- a label whose cap contains Q = [q1,q2) -/
lemma countV (h1 : C.Cap A s1) {q1 q2 : ℝ} (k1 : s1 ≤ q1) (k2 : q1 ≤ q2) (k3 : q2 ≤ C.f s1) :
    C.w A ≤ (C.f s1 - s1) - (q2 - q1) + C.wq A q1 q2 := by
  have k5 : q2 ≤ q1 + 65 := by linarith [C.f_lt s1]
  have h := C.integrate ![1,-1] ![hull A, hull A ∩ C.arc q1 q2]
    (by intro k; fin_cases k <;> first | exact hull_meas _ | exact (hull_meas _).inter (C.arc_meas _ _))
    ![1,-1] ![s1,q1] ![C.f s1, q2] 0 (by
      intro x
      have a := h1.le x
      have n1 := C.lap_mono x k1
      have n3 := C.lap_mono x k3
      have q := C.lap_short k2 k5 x
      have r := C.arc_bi k2 k5 (hull A) x
      have b1 := bi_01 (hull A) x
      have b4 := bi_01 (hull A ∩ C.arc q1 q2) x
      have key : bi (hull A) x ≤ (C.lap (C.f s1) x - C.lap s1 x) - (C.lap q2 x - C.lap q1 x) +
            bi (hull A ∩ C.arc q1 q2) x := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) ≤ (C.lap (C.f s1) x - C.lap s1 x) -
          (C.lap q2 x - C.lap q1 x) + bi (hull A ∩ C.arc q1 q2) x := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w wq; linarith

/-- three labels with a large total on Q meet -/
lemma countQ {q1 q2 : ℝ} (k2 : q1 ≤ q2) (k5 : q2 ≤ q1 + 65)
    (big : 2 * (q2 - q1) < C.wq A q1 q2 + C.wq B q1 q2 + C.wq D q1 q2) :
    ∃ x, x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D := by
  by_contra bad
  rw [not_exists] at bad
  have h := C.integrate ![1,1,1] ![hull A ∩ C.arc q1 q2, hull B ∩ C.arc q1 q2, hull D ∩ C.arc q1 q2]
    (by intro k; fin_cases k <;> exact (hull_meas _).inter (C.arc_meas _ _))
    ![2] ![q1] ![q2] 0 (by
      intro x
      have e' := bi_bad bad x
      have q := C.lap_short k2 k5 x
      have r1 := C.arc_bi k2 k5 (hull A) x
      have r2 := C.arc_bi k2 k5 (hull B) x
      have r3 := C.arc_bi k2 k5 (hull D) x
      have key : bi (hull A ∩ C.arc q1 q2) x + bi (hull B ∩ C.arc q1 q2) x +
          bi (hull D ∩ C.arc q1 q2) x ≤ 2 * (C.lap q2 x - C.lap q1 x) := by
        omega
      have key' : (bi (hull A ∩ C.arc q1 q2) x : ℝ) + bi (hull B ∩ C.arc q1 q2) x +
          bi (hull D ∩ C.arc q1 q2) x ≤ 2 * (C.lap q2 x - C.lap q1 x) := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold wq at big; linarith

end Circle
end
end Anch
end P

-- part C3
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Circle
variable {L : Finset (Finset Plane)} (C : Circle L)

/-- The mirror image: s becomes -s. -/
def rev : Circle L where
  μ := C.μ
  tot := C.tot
  lap s x := - C.lap (-s) x
  lap_meas s := (C.lap_meas (-s)).neg
  lap_mono x a b h := neg_le_neg (C.lap_mono x (neg_le_neg h))
  lap_turn s x := by
    have := C.lap_turn (-(s+65)) x
    rw [show -(s+65)+65 = -s by ring] at this
    omega
  lap_mass a b := by
    have := C.lap_mass (-b) (-a)
    rw [show -a - -b = b - a by ring] at this
    rw [← this]
    congr 1; funext x; push_cast; ring
  f s := 65 - C.f (-s)
  f_mono a b h := by
    have := C.f_mono (neg_lt_neg h)
    dsimp only; linarith
  f_cont := continuous_const.sub (C.f_cont.comp continuous_neg)
  f_f s := by
    have h := C.f_turn (C.f (-s) - 65)
    rw [sub_add_cancel, C.f_f] at h
    rw [show -(65 - C.f (-s)) = C.f (-s) - 65 by ring]
    linarith
  start S := - C.f (C.start S)
  cap S hS x hx := by
    have h := C.cap S hS x hx
    have t := C.lap_turn (-C.start S - 65 + C.start S + C.start S) x
    rw [neg_neg, C.f_f, show -(65 - (C.start S + 65)) = C.start S by ring, h]
    ring
  heavy := C.heavy

@[simp] lemma rev_f (s : ℝ) : C.rev.f s = 65 - C.f (-s) := rfl
@[simp] lemma rev_μ : C.rev.μ = C.μ := rfl
end Circle
end
end Anch
end P

-- part C4
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Circle
variable {L : Finset (Finset Plane)} (C : Circle L)
variable {A B D E K M N : Finset Plane} {s1 s2 s3 s4 s5 s6 s7 : ℝ}
abbrev Emp (A B D : Finset Plane) : Prop := ∀ x, ¬(x ∈ hull A ∧ x ∈ hull B ∧ x ∈ hull D)

/-- inequality (2) for a five-chain whose middle label misses Q and Q-65 -/
lemma count5 (h1 : C.Cap A s1) (h2 : C.Cap B s2) (h3 : C.Cap D s3) (h4 : C.Cap E s4) (h5 : C.Cap K s5)
    (l1 : s1 ≤ s2) (l2 : s2 ≤ s3) (l3 : s3 ≤ s4) (l4 : s4 ≤ s5) (u1 : Emp A B D) (u2 : Emp D E K) {q1 q2 m0 m1 : ℝ}
    (k1 : q1 - 65 ≤ s1) (k2 : C.f s1 ≤ m1) (k3 : m0 ≤ s5) (k4 : C.f s5 ≤ q2)
    (k5 : q2 - 65 ≤ s3) (k6 : C.f s3 ≤ q1) (k7 : m0 ≤ m1) (k8 : m1 ≤ q1) (k9 : q2 - 65 ≤ m0)
    (k10 : q1 ≤ q2) (k11 : q2 ≤ q1 + 65) :
    C.w A + C.w B + C.w D + C.w E + C.w K ≤ (C.f s2 - s2) + (C.f s4 - s4) + (q1 - (q2 - 65)) +
      (m1 - m0) + C.wq A q1 q2 + C.wq K q1 q2 := by
  have h := C.integrate ![1,1,1,1,1,-1,-1]
    ![hull A, hull B, hull D, hull E, hull K, hull A ∩ C.arc q1 q2, hull K ∩ C.arc q1 q2]
    (by intro k; fin_cases k <;> first | exact hull_meas _ | exact (hull_meas _).inter (C.arc_meas _ _))
    ![1,1,1,1] ![s2,s4,q2-65,m0] ![C.f s2, C.f s4, q1, m1] 0 (by
      intro x
      have a1 := h1.le x
      have b1 := bi_01 (hull A) x
      have g1 := C.lap_mono x (C.f_gt s1).le
      have a2 := h2.le x
      have b2 := bi_01 (hull B) x
      have g2 := C.lap_mono x (C.f_gt s2).le
      have a3 := h3.le x
      have b3 := bi_01 (hull D) x
      have g3 := C.lap_mono x (C.f_gt s3).le
      have a4 := h4.le x
      have b4 := bi_01 (hull E) x
      have g4 := C.lap_mono x (C.f_gt s4).le
      have a5 := h5.le x
      have b5 := bi_01 (hull K) x
      have g5 := C.lap_mono x (C.f_gt s5).le
      have o1 := C.lap_mono x l1
      have v1 := C.lap_mono x (C.f_mono.monotone l1)
      have o2 := C.lap_mono x l2
      have v2 := C.lap_mono x (C.f_mono.monotone l2)
      have o3 := C.lap_mono x l3
      have v3 := C.lap_mono x (C.f_mono.monotone l3)
      have o4 := C.lap_mono x l4
      have v4 := C.lap_mono x (C.f_mono.monotone l4)
      have e1 := bi_bad u1 x
      have e2 := bi_bad u2 x
      have p0 := C.lap_mono x k1
      have p1 := C.lap_mono x k2
      have p2 := C.lap_mono x k3
      have p3 := C.lap_mono x k4
      have p4 := C.lap_mono x k5
      have p5 := C.lap_mono x k6
      have p6 := C.lap_mono x k7
      have p7 := C.lap_mono x k8
      have p8 := C.lap_mono x k9
      have t1 := C.lap_sub q1 x
      have t2 := C.lap_sub q2 x
      have q := C.lap_short k10 k11 x
      have r1 := C.arc_bi k10 k11 (hull A) x
      have r2 := C.arc_bi k10 k11 (hull K) x
      have b8 := bi_01 (hull A ∩ C.arc q1 q2) x
      have b9 := bi_01 (hull K ∩ C.arc q1 q2) x
      have key : bi (hull A) x + bi (hull B) x + bi (hull D) x + bi (hull E) x + bi (hull K) x ≤ (C.lap (C.f s2) x - C.lap (s2) x) + (C.lap (C.f s4) x - C.lap (s4) x) + (C.lap (q1) x - C.lap (q2-65) x) + (C.lap (m1) x - C.lap (m0) x) + bi (hull A ∩ C.arc q1 q2) x + bi (hull K ∩ C.arc q1 q2) x := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) + (bi (hull B) x : ℝ) + (bi (hull D) x : ℝ) + (bi (hull E) x : ℝ) + (bi (hull K) x : ℝ) ≤ ((C.lap (C.f s2) x : ℝ) - (C.lap (s2) x : ℝ)) + ((C.lap (C.f s4) x : ℝ) - (C.lap (s4) x : ℝ)) + ((C.lap (q1) x : ℝ) - (C.lap (q2-65) x : ℝ)) + ((C.lap (m1) x : ℝ) - (C.lap (m0) x : ℝ)) + (bi (hull A ∩ C.arc q1 q2) x : ℝ) + (bi (hull K ∩ C.arc q1 q2) x : ℝ) := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w wq; linarith

/-- inequality (2) for a seven-chain -/
lemma count7a (h1 : C.Cap A s1) (h2 : C.Cap B s2) (h3 : C.Cap D s3) (h4 : C.Cap E s4) (h5 : C.Cap K s5) (h6 : C.Cap M s6) (h7 : C.Cap N s7)
    (l1 : s1 ≤ s2) (l2 : s2 ≤ s3) (l3 : s3 ≤ s4) (l4 : s4 ≤ s5) (l5 : s5 ≤ s6) (l6 : s6 ≤ s7) (u1 : Emp A B D) (u2 : Emp D E K) (u3 : Emp K M N)
    (k1 : C.f s1 ≤ s5) (k2 : C.f s3 ≤ s7) :
    C.w A + C.w B + C.w D + C.w E + C.w K + C.w M + C.w N ≤ (C.f s2 - s2) + (C.f s4 - s4) + (C.f s6 - s6) + (C.f s7 - s1) := by
  have h := C.integrate ![1,1,1,1,1,1,1]
    ![hull A, hull B, hull D, hull E, hull K, hull M, hull N]
    (by intro k; fin_cases k <;> exact hull_meas _)
    ![1,1,1,1] ![s2, s4, s6, s1] ![C.f s2, C.f s4, C.f s6, C.f s7] 0 (by
      intro x
      have a1 := h1.le x
      have b1 := bi_01 (hull A) x
      have g1 := C.lap_mono x (C.f_gt s1).le
      have a2 := h2.le x
      have b2 := bi_01 (hull B) x
      have g2 := C.lap_mono x (C.f_gt s2).le
      have a3 := h3.le x
      have b3 := bi_01 (hull D) x
      have g3 := C.lap_mono x (C.f_gt s3).le
      have a4 := h4.le x
      have b4 := bi_01 (hull E) x
      have g4 := C.lap_mono x (C.f_gt s4).le
      have a5 := h5.le x
      have b5 := bi_01 (hull K) x
      have g5 := C.lap_mono x (C.f_gt s5).le
      have a6 := h6.le x
      have b6 := bi_01 (hull M) x
      have g6 := C.lap_mono x (C.f_gt s6).le
      have a7 := h7.le x
      have b7 := bi_01 (hull N) x
      have g7 := C.lap_mono x (C.f_gt s7).le
      have o1 := C.lap_mono x l1
      have v1 := C.lap_mono x (C.f_mono.monotone l1)
      have o2 := C.lap_mono x l2
      have v2 := C.lap_mono x (C.f_mono.monotone l2)
      have o3 := C.lap_mono x l3
      have v3 := C.lap_mono x (C.f_mono.monotone l3)
      have o4 := C.lap_mono x l4
      have v4 := C.lap_mono x (C.f_mono.monotone l4)
      have o5 := C.lap_mono x l5
      have v5 := C.lap_mono x (C.f_mono.monotone l5)
      have o6 := C.lap_mono x l6
      have v6 := C.lap_mono x (C.f_mono.monotone l6)
      have e1 := bi_bad u1 x
      have e2 := bi_bad u2 x
      have e3 := bi_bad u3 x
      have p1 := C.lap_mono x k1
      have p2 := C.lap_mono x k2
      have key : bi (hull A) x + bi (hull B) x + bi (hull D) x + bi (hull E) x + bi (hull K) x + bi (hull M) x + bi (hull N) x ≤ (C.lap (C.f s2) x - C.lap (s2) x) + (C.lap (C.f s4) x - C.lap (s4) x) + (C.lap (C.f s6) x - C.lap (s6) x) + (C.lap (C.f s7) x - C.lap (s1) x) := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) + (bi (hull B) x : ℝ) + (bi (hull D) x : ℝ) + (bi (hull E) x : ℝ) + (bi (hull K) x : ℝ) + (bi (hull M) x : ℝ) + (bi (hull N) x : ℝ) ≤ ((C.lap (C.f s2) x : ℝ) - (C.lap (s2) x : ℝ)) + ((C.lap (C.f s4) x : ℝ) - (C.lap (s4) x : ℝ)) + ((C.lap (C.f s6) x : ℝ) - (C.lap (s6) x : ℝ)) + ((C.lap (C.f s7) x : ℝ) - (C.lap (s1) x : ℝ)) := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w; linarith

/-- inequality (2) for a seven-chain -/
lemma count7b (h1 : C.Cap A s1) (h2 : C.Cap B s2) (h3 : C.Cap D s3) (h4 : C.Cap E s4) (h5 : C.Cap K s5) (h6 : C.Cap M s6) (h7 : C.Cap N s7)
    (l1 : s1 ≤ s2) (l2 : s2 ≤ s3) (l3 : s3 ≤ s4) (l4 : s4 ≤ s5) (l5 : s5 ≤ s6) (l6 : s6 ≤ s7) (u1 : Emp A B D) (u2 : Emp D E K) (u3 : Emp K M N)
    (k1 : C.f s1 ≤ s5) (k2 : s7 ≤ C.f s3) :
    C.w A + C.w B + C.w D + C.w E + C.w K + C.w M + C.w N ≤ (C.f s2 - s2) + (C.f s4 - s4) + (C.f s6 - s6) + (C.f s7 - s1) + (C.f s3 - s7) := by
  have h := C.integrate ![1,1,1,1,1,1,1]
    ![hull A, hull B, hull D, hull E, hull K, hull M, hull N]
    (by intro k; fin_cases k <;> exact hull_meas _)
    ![1,1,1,1,1] ![s2, s4, s6, s1, s7] ![C.f s2, C.f s4, C.f s6, C.f s7, C.f s3] 0 (by
      intro x
      have a1 := h1.le x
      have b1 := bi_01 (hull A) x
      have g1 := C.lap_mono x (C.f_gt s1).le
      have a2 := h2.le x
      have b2 := bi_01 (hull B) x
      have g2 := C.lap_mono x (C.f_gt s2).le
      have a3 := h3.le x
      have b3 := bi_01 (hull D) x
      have g3 := C.lap_mono x (C.f_gt s3).le
      have a4 := h4.le x
      have b4 := bi_01 (hull E) x
      have g4 := C.lap_mono x (C.f_gt s4).le
      have a5 := h5.le x
      have b5 := bi_01 (hull K) x
      have g5 := C.lap_mono x (C.f_gt s5).le
      have a6 := h6.le x
      have b6 := bi_01 (hull M) x
      have g6 := C.lap_mono x (C.f_gt s6).le
      have a7 := h7.le x
      have b7 := bi_01 (hull N) x
      have g7 := C.lap_mono x (C.f_gt s7).le
      have o1 := C.lap_mono x l1
      have v1 := C.lap_mono x (C.f_mono.monotone l1)
      have o2 := C.lap_mono x l2
      have v2 := C.lap_mono x (C.f_mono.monotone l2)
      have o3 := C.lap_mono x l3
      have v3 := C.lap_mono x (C.f_mono.monotone l3)
      have o4 := C.lap_mono x l4
      have v4 := C.lap_mono x (C.f_mono.monotone l4)
      have o5 := C.lap_mono x l5
      have v5 := C.lap_mono x (C.f_mono.monotone l5)
      have o6 := C.lap_mono x l6
      have v6 := C.lap_mono x (C.f_mono.monotone l6)
      have e1 := bi_bad u1 x
      have e2 := bi_bad u2 x
      have e3 := bi_bad u3 x
      have p1 := C.lap_mono x k1
      have p2 := C.lap_mono x k2
      have key : bi (hull A) x + bi (hull B) x + bi (hull D) x + bi (hull E) x + bi (hull K) x + bi (hull M) x + bi (hull N) x ≤ (C.lap (C.f s2) x - C.lap (s2) x) + (C.lap (C.f s4) x - C.lap (s4) x) + (C.lap (C.f s6) x - C.lap (s6) x) + (C.lap (C.f s7) x - C.lap (s1) x) + (C.lap (C.f s3) x - C.lap (s7) x) := by
        dsimp only at *
        omega
      have key' : (bi (hull A) x : ℝ) + (bi (hull B) x : ℝ) + (bi (hull D) x : ℝ) + (bi (hull E) x : ℝ) + (bi (hull K) x : ℝ) + (bi (hull M) x : ℝ) + (bi (hull N) x : ℝ) ≤ ((C.lap (C.f s2) x : ℝ) - (C.lap (s2) x : ℝ)) + ((C.lap (C.f s4) x : ℝ) - (C.lap (s4) x : ℝ)) + ((C.lap (C.f s6) x : ℝ) - (C.lap (s6) x : ℝ)) + ((C.lap (C.f s7) x : ℝ) - (C.lap (s1) x : ℝ)) + ((C.lap (C.f s3) x : ℝ) - (C.lap (s7) x : ℝ)) := by exact_mod_cast key
      simp [Fin.sum_univ_succ, ind_bi]
      linarith)
  simp [Fin.sum_univ_succ] at h
  unfold w; linarith

end Circle
end
end Anch
end P

-- part C5
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set

/-- the representative of s in [c,c+65) -/
def rep (c s : ℝ) : ℝ := toIcoMod (by norm_num : (0:ℝ) < 65) c s
lemma rep_mem (c s : ℝ) : c ≤ rep c s ∧ rep c s < c + 65 := toIcoMod_mem_Ico _ c s

namespace Circle
variable {L : Finset (Finset Plane)} {C : Circle L}

lemma Cap.addInt {S : Finset Plane} {s : ℝ} (h : C.Cap S s) (n : ℤ) : C.Cap S (s + n * 65) := by
  induction n using Int.induction_on with
  | zero => simpa using h
  | succ i ih => rw [show s + ((i:ℤ)+1 : ℤ) * 65 = s + (i:ℤ) * 65 + 65 by push_cast; ring]; exact ih.turn
  | pred i ih => rw [show s + (-(i:ℤ)-1 : ℤ) * 65 = s + (-(i:ℤ) : ℤ) * 65 - 65 by push_cast; ring]
                 exact ih.back

lemma cap_rep {S : Finset Plane} (hS : S ∈ L) (c : ℝ) : C.Cap S (rep c (C.start S)) := by
  have h : C.Cap S (C.start S) := C.cap S hS
  have e : rep c (C.start S) = C.start S + (-toIcoDiv (by norm_num : (0:ℝ) < 65) c (C.start S) : ℤ) * 65 := by
    unfold rep toIcoMod; push_cast; rw [zsmul_eq_mul]; ring
  rw [e]; exact h.addInt _

variable (C)
/-- no three points hit all labels -/
def No3 : Prop := ∀ q r s : Plane, ∃ S ∈ L, q ∉ hull S ∧ r ∉ hull S ∧ s ∉ hull S

/-- a placed bad triple -/
structure Bd (A : Finset Plane) (a : ℝ) (B : Finset Plane) (b : ℝ) (D : Finset Plane) (d : ℝ) : Prop where
  la : A ∈ L
  lb : B ∈ L
  ld : D ∈ L
  ca : C.Cap A a
  cb : C.Cap B b
  cd : C.Cap D d
  ab : a ≤ b
  bd : b ≤ d
  em : Emp A B D

lemma chain7 (no : No3 (L := L)) (c : ℝ) : ∃ (A B D E K M N : Finset Plane) (s1 s2 s3 s4 s5 s6 s7 : ℝ),
    c ≤ s1 ∧ s7 < c + 65 ∧ C.Bd A s1 B s2 D s3 ∧ C.Bd D s3 E s4 K s5 ∧ C.Bd K s5 M s6 N s7 := by
  let σ := fun S => rep c (C.start S)
  by_contra h
  obtain ⟨q, r, s, hh⟩ := three (L := L) σ (by
    intro A B D E K M N ha hb hd he hk hm hn u v w
    apply h
    exact ⟨A, B, D, E, K, M, N, σ A, σ B, σ D, σ E, σ K, σ M, σ N, (rep_mem _ _).1, (rep_mem _ _).2,
      ⟨ha, hb, hd, cap_rep ha c, cap_rep hb c, cap_rep hd c, u.1, u.2.1, u.2.2⟩,
      ⟨hd, he, hk, cap_rep hd c, cap_rep he c, cap_rep hk c, v.1, v.2.1, v.2.2⟩,
      ⟨hk, hm, hn, cap_rep hk c, cap_rep hm c, cap_rep hn c, w.1, w.2.1, w.2.2⟩⟩)
  obtain ⟨S, hS, h1, h2, h3⟩ := no q r s
  rcases hh S hS with k|k|k <;> contradiction

variable {C}
variable {A B D E K M N : Finset Plane} {s1 s2 s3 s4 s5 s6 s7 a : ℝ}

lemma cap_le (hd : ∀ s, 26 + a ≤ C.f s - s) (s : ℝ) : C.f s - s ≤ 39 - a := by
  have := hd (C.f s); rw [C.f_f] at this; linarith

lemma Bd.long (h : C.Bd A s1 B s2 D s3) (hd : ∀ s, 26 + a ≤ C.f s - s) : 51 + a < C.f s3 - s1 := by
  have := C.count3 h.ca h.cb h.cd h.ab h.bd h.em
  have h1 := C.heavy A h.la
  have h2 := C.heavy B h.lb
  have h3 := C.heavy D h.ld
  have := cap_le hd s2
  unfold w at *; linarith

/-- the two outcomes of a seven-chain cut at a minimum z followed by a minimum z+26+x -/
def HL (C : Circle L) (a z x : ℝ) : Prop := ∃ l n, C.f (z + 52 + l) = z + 78 + n ∧ a - 1 < l ∧
  l ≤ x + a ∧ n ≤ l + 2 - 2 * a
def HR (C : Circle L) (a z x : ℝ) : Prop := ∃ h k, C.f (z + 13 + h) = z + 39 + k ∧ x - 1 + a ≤ h ∧ k ≤ 1

lemma seven (hd : ∀ s, 26 + a ≤ C.f s - s) (h1 : C.Bd A s1 B s2 D s3) (h2 : C.Bd D s3 E s4 K s5)
    (h3 : C.Bd K s5 M s6 N s7) (k : C.f s1 ≤ s5) :
    210 < 117 - 3 * a + (C.f s7 - s1) ∨
      (s7 < C.f s3 ∧ 210 < 117 - 3 * a + (39 - a) + C.f s3 - s1) := by
  have w1 := C.heavy A h1.la
  have w2 := C.heavy B h1.lb
  have w3 := C.heavy D h1.ld
  have w4 := C.heavy E h2.lb
  have w5 := C.heavy K h2.ld
  have w6 := C.heavy M h3.lb
  have w7 := C.heavy N h3.ld
  have t2 := cap_le hd s2
  have t4 := cap_le hd s4
  have t6 := cap_le hd s6
  have t7 := cap_le hd s7
  rcases le_or_gt (C.f s3) s7 with j|j
  · have := C.count7a h1.ca h1.cb h1.cd h2.cb h2.cd h3.cb h3.cd h1.ab h1.bd h2.ab h2.bd h3.ab h3.bd
      h1.em h2.em h3.em k j
    left; unfold w at *; linarith
  · have := C.count7b h1.ca h1.cb h1.cd h2.cb h2.cd h3.cb h3.cd h1.ab h1.bd h2.ab h2.bd h3.ab h3.bd
      h1.em h2.em h3.em k j.le
    right; refine ⟨j, ?_⟩; unfold w at *; linarith

lemma LR (no : No3 (L := L)) (hd : ∀ s, 26 + a ≤ C.f s - s) {z x : ℝ} (ha : -1 < a) (hx : x ≤ a)
    (m1 : C.f z = z + 26 + a) (m2 : C.f (z + 26 + x) = z + 52 + x + a) : HL C a z x ∨ HR C a z x := by
  obtain ⟨A, B, D, E, K, M, N, s1, s2, s3, s4, s5, s6, s7, c1, c2, h1, h2, h3⟩ := C.chain7 no z
  have e7 : C.f s7 ≤ z + 91 + a := by
    have := C.f_mono.monotone c2.le
    rw [C.f_turn, m1] at this; linarith
  have l1 := h1.long hd
  have l2 := h2.long hd
  have l3 := h3.long hd
  rcases le_or_gt s3 (z + 26 + x) with j|j
  · left
    have b3 : C.f s3 ≤ z + 52 + x + a := by rw [← m2]; exact C.f_mono.monotone j
    have k : s5 < C.f s1 := by
      by_contra! k
      rcases seven hd h1 h2 h3 k with t|⟨_, t⟩ <;> linarith
    have b5 : C.f s5 < s1 + 65 := by rw [← C.f_f]; exact C.f_mono k
    refine ⟨C.f s3 - z - 52, s3 + 65 - z - 78, ?_, ?_, ?_, ?_⟩
    · rw [show z + 52 + (C.f s3 - z - 52) = C.f s3 by ring, C.f_f]; ring
    · linarith
    · linarith
    · linarith
  · right
    refine ⟨C.f s5 - 65 - z - 13, s5 - z - 39, ?_, ?_, ?_⟩
    · rw [show z + 13 + (C.f s5 - 65 - z - 13) = C.f s5 - 65 by ring, C.f_back]; ring
    · linarith
    · linarith

/-- Large depth: three points suffice. -/
lemma deep (no : No3 (L := L)) (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : 2/3 ≤ a) {z : ℝ}
    (m1 : C.f z = z + 26 + a) : False := by
  obtain ⟨A, B, D, E, K, M, N, s1, s2, s3, s4, s5, s6, s7, c1, c2, h1, h2, h3⟩ := C.chain7 no z
  have e7 : C.f s7 ≤ z + 91 + a := by
    have := C.f_mono.monotone c2.le
    rw [C.f_turn, m1] at this; linarith
  have l1 := h1.long hd
  have l2 := h2.long hd
  have l3 := h3.long hd
  have t3 := cap_le hd s3
  have t5 := cap_le hd s5
  have j1 : C.f s1 ≤ s5 := by
    apply le_of_lt; apply C.f_mono.lt_iff_lt.mp; rw [C.f_f]; linarith
  have j2 : C.f s3 ≤ s7 := by
    apply le_of_lt; apply C.f_mono.lt_iff_lt.mp; rw [C.f_f]; linarith
  rcases seven hd h1 h2 h3 j1 with t|⟨t, _⟩ <;> linarith

end Circle
end
end Anch
end P

-- part C6
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Circle
variable {L : Finset (Finset Plane)} {C : Circle L} {a : ℝ}

lemma wq_sub (S : Finset Plane) (p q : ℝ) : C.wq S (p - 65) (q - 65) = C.wq S p q := by
  unfold wq arc
  congr 2; ext x
  simp only [lap_sub, mem_ofPred_eq]
  constructor <;> intro h <;> omega

lemma long_cap (no : No3 (L := L)) (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a)
    {A0 A2 A3 A4 κ : ℝ} (o1 : A0 ≤ A2) (o2 : A2 ≤ A3) (o3 : A3 ≤ A4) (o4 : A4 ≤ A0 + 65)
    (k1 : 3 - a ≤ κ) (k2 : κ < 4)
    (u2 : C.f A0 ≤ A2 + 1 + a) (v2 : A2 ≤ C.f A0) (v4 : A4 ≤ C.f A2) (v0 : A0 + 65 ≤ C.f A3)
    (r1 : C.f A4 - A2 ≤ 51 + κ) (r2 : C.f A0 + 65 - A3 ≤ 51 + κ) (r3 : C.f A3 - A4 ≤ 15)
    (r4 : A3 - A0 ≤ 40) (r5 : C.f A2 + 25 ≤ C.f A4) (r6 : C.f A2 - A0 ≤ 52 + 2 * a)
    (r7 : C.f A4 - A3 ≤ 51 + κ) (r8 : C.f A3 - A2 ≤ 51 + a) (r9 : C.f A0 + 65 - A4 ≤ 51 + a)
    (r10 : C.f A0 ≤ A4) (r11 : C.f A3 - 65 ≤ A2) :
    ∃ s, A3 ≤ s ∧ s ≤ A4 ∧ 39 - κ < C.f s - s := by
  by_contra! hV
  obtain ⟨q, hq⟩ : ∃ q, q = C.f A3 - A4 := ⟨_, rfl⟩
  obtain ⟨lam, hl⟩ : ∃ lam, lam = (q + 9 - κ) / 2 := ⟨_, rfl⟩
  have q0 : A4 ≤ C.f A3 := by linarith
  have q1 : C.f A3 ≤ A4 + 65 := by linarith
  let σ := fun S => rep A0 (C.start S)
  have sm (S) : A0 ≤ σ S ∧ σ S < A0 + 65 := rep_mem _ _
  have sc (S) (h : S ∈ L) : C.Cap S (σ S) := cap_rep h _
  let W := fun S => C.wq S A4 (C.f A3)
  let V := fun S => A3 ≤ σ S ∧ σ S < A4
  let G := fun S => A2 ≤ σ S ∧ (V S ∨ lam < W S)
  have wV (S) (h : S ∈ L) (v : V S) : q - 9 + κ < W S := by
    have h1 := C.countV (sc S h) v.2.le q0 (C.f_mono.monotone v.1)
    have h2 := hV _ v.1 v.2.le
    have h3 := C.heavy S h
    change q - 9 + κ < C.wq S A4 (C.f A3)
    unfold w at h1; linarith
  obtain ⟨p1, hp1⟩ := hit (L := L) σ G (by
    rintro A B D hA hB hD ⟨ga, ga'⟩ ⟨gb, gb'⟩ ⟨gd, gd'⟩ ⟨ab, bd, em⟩
    have small : ¬ (2 * (C.f A3 - A4) < W A + W B + W D) := fun h => by
      obtain ⟨x, hx⟩ := C.countQ q0 q1 h
      exact em x hx
    have cnt := C.count3 (sc A hA) (sc B hB) (sc D hD) ab bd em
    have wa := C.heavy A hA
    have wb := C.heavy B hB
    have wd := C.heavy D hD
    unfold w at cnt
    have ed := C.f_mono.monotone (sm D).2.le
    rw [C.f_turn] at ed
    by_cases va : V A <;> by_cases vb : V B <;> by_cases vd : V D
    · have := hV _ vb.1 vb.2.le
      have := C.f_mono.monotone vd.2.le
      linarith [va.1]
    · have := hV _ vb.1 vb.2.le
      linarith [va.1]
    · exact vb ⟨va.1.trans ab, bd.trans_lt vd.2⟩
    · have := wV A hA va
      have := gb'.resolve_left vb
      have := gd'.resolve_left vd
      apply small; linarith
    · have := hV _ vb.1 vb.2.le
      have := C.f_mono.monotone vd.2.le
      linarith
    · have := wV B hB vb
      have := ga'.resolve_left va
      have := gd'.resolve_left vd
      apply small; linarith
    · have := wV D hD vd
      have := ga'.resolve_left va
      have := gb'.resolve_left vb
      apply small; linarith
    · have := ga'.resolve_left va
      have := gb'.resolve_left vb
      have := gd'.resolve_left vd
      apply small; linarith)
  let τ := fun S => if A4 ≤ σ S then σ S - 65 else σ S
  have tc (S) (h : S ∈ L) : C.Cap S (τ S) := by
    unfold τ; split
    · exact (sc S h).back
    · exact sc S h
  have t1 (S) : A4 - 65 ≤ τ S := by
    have := sm S
    unfold τ; split <;> linarith
  have t2 (S) (h : ¬ G S) : τ S < A3 := by
    have s := sm S
    unfold τ; split
    · linarith
    · rename_i k
      by_contra! j
      exact h ⟨by linarith, .inl ⟨j, not_le.mp k⟩⟩
  have t3 (S) (h : ¬ G S) (j : τ S < A0 ∨ A2 ≤ τ S) : W S ≤ lam := by
    have s := sm S
    by_contra! k
    apply h
    refine ⟨?_, .inr k⟩
    unfold τ at j
    split at j <;> rcases j with j|j <;> linarith
  obtain ⟨p2, p3, hp2⟩ := two (L := L) τ (fun S => ¬ G S) (by
    rintro A B D E K hA hB hD hE hK gA gB gD gE gK ⟨l1, l2, em1⟩ ⟨l3, l4, em2⟩
    have b1 : C.Bd A (τ A) B (τ B) D (τ D) := ⟨hA, hB, hD, tc A hA, tc B hB, tc D hD, l1, l2, em1⟩
    have b2 : C.Bd D (τ D) E (τ E) K (τ K) := ⟨hD, hE, hK, tc D hD, tc E hE, tc K hK, l3, l4, em2⟩
    have g1 := b1.long hd
    have g2 := b2.long hd
    have hA' := C.heavy A hA
    have hB' := C.heavy B hB
    have hD' := C.heavy D hD
    have hE' := C.heavy E hE
    have hK' := C.heavy K hK
    have cB := cap_le hd (τ B)
    have cE := cap_le hd (τ E)
    have cD := cap_le hd (τ D)
    have f5 : C.f (τ K) ≤ C.f A3 := C.f_mono.monotone (t2 K gK).le
    have f1 : A0 ≤ τ D := by
      by_contra! h
      have := C.f_mono.monotone h.le
      linarith [t1 A]
    have f1' : τ D < A2 := by
      by_contra! h
      linarith
    have fD : C.f (τ D) ≤ C.f A2 := C.f_mono.monotone f1'.le
    have f2 : A0 + 51 + a - lam < C.f (τ D) := by
      rcases le_or_gt A0 (τ A) with h|h
      · linarith
      · have c := C.count3L b1.ca b1.cb b1.cd l1 l2 em1 (q1 := A4 - 65) (q2 := C.f A3 - 65) (e := A0)
          (t1 A) (by linarith) (by linarith) f1 (by linarith)
        rw [wq_sub] at c
        have := t3 A gA (.inl h)
        change C.wq A A4 (C.f A3) ≤ lam at this
        unfold w at c; linarith
    have f3 : τ D < C.f A2 - 51 - a + lam := by
      rcases lt_or_ge (τ K) A2 with h|h
      · have := C.f_mono.monotone h.le
        linarith
      · have c := C.count3R b2.ca b2.cb b2.cd l3 l4 em2 (q1 := A4) (q2 := C.f A3) (e := C.f A2)
          f5 v4 (C.f_mono.monotone o2) fD q1
        have := t3 K gK (.inr h)
        change C.wq K A4 (C.f A3) ≤ lam at this
        unfold w at c; linarith
    have f4 : A3 < C.f (τ D) := by linarith
    have f5' : τ D < C.f A4 - 65 := by linarith
    have f6 : C.f A3 - 65 < τ D := by
      apply C.f_mono.lt_iff_lt.mp; rwa [C.f_back]
    have f7 : C.f (τ D) < A4 := by
      have := C.f_mono f5'; rwa [C.f_back] at this
    have f8 : τ A < A0 := by
      by_contra! h
      linarith
    have f9 : A2 ≤ τ K := by
      by_contra! h
      have := C.f_mono.monotone h.le
      linarith
    have c := C.count5 b1.ca b1.cb b1.cd b2.cb b2.cd l1 l2 l3 l4 em1 em2
      (q1 := A4) (q2 := C.f A3) (m0 := A2) (m1 := C.f A0)
      (t1 A) (C.f_mono.monotone f8.le) f9 f5 f6.le f7.le v2 r10 r11 q0 q1
    have w1 := t3 A gA (.inl f8)
    have w2 := t3 K gK (.inr f9)
    change C.wq A A4 (C.f A3) ≤ lam at w1
    change C.wq K A4 (C.f A3) ≤ lam at w2
    unfold w at c; linarith)
  obtain ⟨S, hS, n1, n2, n3⟩ := no p1 p2 p3
  by_cases g : G S
  · exact n1 (hp1 S hS g)
  · rcases hp2 S hS g with k|k <;> contradiction

end Circle
end
end Anch
end P

-- part Cp
namespace P.Anch.Circle
/-- five anchors before minimisation, a = u - 1 -/
def Pre {L : Finset (Finset Plane)} (C : Circle L) (a : ℝ) : Prop := ∃ A0 A1 A2 A3 A4 : ℝ,
  C.f A0 = A0 + 26 + a ∧ C.f A2 = A2 + 26 + a ∧ C.f A4 = A4 + 26 + a ∧
  A0 + 65 ≤ C.f A3 ∧ A1 + 65 ≤ C.f A4 ∧ A2 ≤ C.f A0 ∧ A3 ≤ C.f A1 ∧ A4 ≤ C.f A2 ∧
  C.f A1 ≤ A1 + 30 ∧ C.f A3 ≤ A3 + 29 - a ∧ C.f A0 ≤ A2 + 1 + a
end P.Anch.Circle

-- part C7
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Circle
variable {L : Finset (Finset Plane)} {C : Circle L} {a z x p0 : ℝ}

/-- a reversed L outcome read in the original orientation -/
def HS (C : Circle L) (a z x : ℝ) : Prop := ∃ j n, C.f (z + 39 + x + a - n) = z + 65 + x + a - j ∧
  a - 1 < j ∧ j ≤ x + a ∧ n ≤ j + 2 - 2 * a

lemma HS_of_rev (h : HL C.rev a (-(z + 52 + x + a)) x) : HS C a z x := by
  obtain ⟨j, n, e, h1, h2, h3⟩ := h
  refine ⟨j, n, ?_, h1, h2, h3⟩
  rw [rev_f, show -(-(z + 52 + x + a) + 52 + j) = z + x + a - j by ring] at e
  have : C.f (z + x + a - j) = z + 39 + x + a - n := by linarith
  rw [← this, C.f_f]; ring

lemma HS_rev (h : HL C a z x) : HS C.rev a (-(z + 52 + x + a)) x := by
  obtain ⟨l, n, e, h1, h2, h3⟩ := h
  refine ⟨l, n, ?_, h1, h2, h3⟩
  rw [rev_f, show -(-(z + 52 + x + a) + 39 + x + a - n) = z + 78 + n - 65 by ring, ← e, C.f_back]
  ring

lemma caseR (no : No3 (L := L)) (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a) (ha' : a < 2/3)
    (hx0 : -1 < x) (hx : x ≤ a) (m1 : C.f z = z + 26 + a) (m2 : C.f (z + 26 + x) = z + 52 + x + a)
    (m3 : C.f p0 = p0 + 26 + a) {h k : ℝ} (e : C.f (z + 13 + h) = z + 39 + k) (e1 : x - 1 + a ≤ h)
    (e2 : k ≤ 1) (g1 : z + 39 - a ≤ p0) (g2 : p0 ≤ z + 39 + k) : Pre C a := by
  have f2 : C.f (z + 65) = z + 91 + a := by rw [C.f_turn, m1]; ring
  have f3 : C.f (z + 78 + h) = z + 104 + k := by
    rw [show z + 78 + h = z + 13 + h + 65 by ring, C.f_turn, e]; ring
  have f4 : C.f (z + 91 + x) = z + 117 + x + a := by
    rw [show z + 91 + x = z + 26 + x + 65 by ring, C.f_turn, m2]; ring
  have hk := hd (z + 13 + h)
  rw [e] at hk
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = max (3 - a) (2 + (p0 - z - 39) - x) := ⟨_, rfl⟩
  have κ1 : 3 - a ≤ κ := by rw [hκ]; exact le_max_left _ _
  have κ2 : 2 + (p0 - z - 39) - x ≤ κ := by rw [hκ]; exact le_max_right _ _
  have κ3 : κ < 4 := by rw [hκ]; exact max_lt (by linarith) (by linarith)
  obtain ⟨s, s1, s2, s3⟩ := long_cap (A0 := p0) (A2 := z + 65) (A3 := z + 78 + h) (A4 := z + 91 + x)
    (κ := κ) no hd ha (by linarith) (by linarith) (by linarith) (by linarith) κ1 κ3
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have f1 := C.f_back s
  have s4 := C.f_mono.monotone s2
  refine ⟨p0, C.f s - 65, z + 65, z + 78 + h, z + 91 + x, m3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith

lemma preL (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a) (hx0 : -1 < x) (hx : x ≤ a)
    (m1 : C.f z = z + 26 + a) (m2 : C.f (z + 26 + x) = z + 52 + x + a)
    (m3 : C.f p0 = p0 + 26 + a) {j n s : ℝ} (e : C.f (z + 39 + x + a - n) = z + 65 + x + a - j)
    (e2 : j ≤ x + a) (e3 : n ≤ j + 2 - 2 * a) (g2 : p0 ≤ z + 52 + x + a)
    (s1 : z + 39 + x + a - n ≤ s) (s2 : s ≤ p0) (s3 : 36 + a < C.f s - s) : Pre C a := by
  have f1 := C.f_back s
  have s4 := C.f_mono.monotone s2
  refine ⟨z, C.f s - 65, z + 26 + x, z + 39 + x + a - n, p0, m1, ?_, m3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith

lemma mixed (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a) (hx0 : -1 < x) (hx : x ≤ a)
    (m1 : C.f z = z + 26 + a) (m2 : C.f (z + 26 + x) = z + 52 + x + a)
    (m3 : C.f p0 = p0 + 26 + a) {j n h k : ℝ} (e : C.f (z + 39 + x + a - n) = z + 65 + x + a - j)
    (e1 : a - 1 < j) (e2 : j ≤ x + a) (e3 : n ≤ j + 2 - 2 * a) (g2 : p0 ≤ z + 52 + x + a)
    (r : C.f (z + 13 + h) = z + 39 + k) (r1 : x - 1 + a ≤ h) (r2 : k ≤ 1) (g3 : z + 39 + k < p0) :
    Pre C a := by
  have s4 := C.f_mono g3
  rw [← r, C.f_f] at s4
  have s5 : z + 39 + x + a - n ≤ z + 39 + k := by
    by_contra! w
    have := C.f_mono w
    rw [← r, C.f_f, e] at this
    linarith
  refine ⟨z, z + 13 + h, z + 26 + x, z + 39 + x + a - n, p0, m1, ?_, m3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith

lemma longLL (no : No3 (L := L)) (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a) (ha' : a < 2/3)
    (hx0 : -1 < x) (hx : x ≤ a) (m1 : C.f z = z + 26 + a) (m2 : C.f (z + 26 + x) = z + 52 + x + a)
    {j n' l n : ℝ} (e : C.f (z + 39 + x + a - n') = z + 65 + x + a - j)
    (e1 : a - 1 < j) (e2 : j ≤ x + a) (e3 : n' ≤ j + 2 - 2 * a)
    (r : C.f (z + 52 + l) = z + 78 + n) (r1 : a - 1 < l) (r2 : l ≤ x + a) (r3 : n ≤ l + 2 - 2 * a) :
    ∃ s, z + 39 + x + a - n' ≤ s ∧ s ≤ z + 52 + l ∧ 36 + a < C.f s - s := by
  have k1 := hd (z + 39 + x + a - n')
  have k2 := hd (z + 52 + l)
  rw [e] at k1
  rw [r] at k2
  obtain ⟨s, s1, s2, s3⟩ := long_cap (A0 := z) (A2 := z + 26 + x) (A3 := z + 39 + x + a - n')
    (A4 := z + 52 + l) (κ := 3 - a) no hd ha (by linarith) (by linarith) (by linarith) (by linarith)
    le_rfl (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  exact ⟨s, s1, s2, by linarith⟩

lemma five (no : No3 (L := L)) (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a) (ha' : a < 2/3)
    (hx0 : -1 < x) (hx : x ≤ a) (m1 : C.f z = z + 26 + a) (m2 : C.f (z + 26 + x) = z + 52 + x + a)
    (m3 : C.f p0 = p0 + 26 + a) (g1 : z + 39 - a ≤ p0) (g2 : p0 ≤ z + 52 + x + a) :
    Pre C a ∨ Pre C.rev a := by
  obtain ⟨z', hz⟩ : ∃ z', z' = -(z + 52 + x + a) := ⟨_, rfl⟩
  have hd' : ∀ s, 26 + a ≤ C.rev.f s - s := by
    intro s; have := cap_le hd (-s); rw [rev_f]; linarith
  have m1' : C.rev.f z' = z' + 26 + a := by
    rw [rev_f, hz, neg_neg, ← m2, C.f_f, m2]; ring
  have m2' : C.rev.f (z' + 26 + x) = z' + 52 + x + a := by
    rw [rev_f, hz, show -(-(z + 52 + x + a) + 26 + x) = z + 26 + a by ring, ← m1, C.f_f]; ring
  have m3' : C.rev.f (65 - C.f p0) = 65 - C.f p0 + 26 + a := by
    rw [rev_f, show -(65 - C.f p0) = C.f p0 - 65 by ring, C.f_back, m3]; ring
  have g1' : z' + 39 - a ≤ 65 - C.f p0 := by linarith
  have g2' : 65 - C.f p0 ≤ z' + 52 + x + a := by linarith
  have T := LR no hd ha hx m1 m2
  have T' := LR no hd' ha hx m1' m2'
  rcases T' with t'|⟨h', k', e', e1', e2'⟩
  · have S : HS C a z x := by rw [hz] at t'; exact HS_of_rev t'
    obtain ⟨j, n', s0, s1, s2, s3⟩ := S
    rcases T with t|⟨h, k, e, e1, e2⟩
    · have S' : HS C.rev a z' x := by rw [hz]; exact HS_rev t
      obtain ⟨l', nn, u0, u1, u2, u3⟩ := S'
      obtain ⟨l, n, t0, t1, t2, t3⟩ := t
      obtain ⟨j', nn', v0, v1, v2, v3⟩ := t'
      by_cases hs : ∃ s, z + 39 + x + a - n' ≤ s ∧ s ≤ p0 ∧ 36 + a < C.f s - s
      · obtain ⟨s, w1, w2, w3⟩ := hs
        exact .inl (preL hd ha hx0 hx m1 m2 m3 s0 s2 s3 g2 w1 w2 w3)
      · right
        obtain ⟨s, w1, w2, w3⟩ := longLL no hd ha ha' hx0 hx m1 m2 s0 s1 s2 s3 t0 t1 t2 t3
        have w4 : p0 < s := by
          by_contra! w; exact hs ⟨s, w1, w, w3⟩
        have q0 : C.rev.f (z' + 39 + x + a - n) = z' + 65 + x + a - l := by
          rw [rev_f, hz, show -(-(z + 52 + x + a) + 39 + x + a - n) = z + 78 + n - 65 by ring, ← t0,
            C.f_back]; ring
        have w5 := C.f_mono.monotone w2
        have w6 := C.f_mono.monotone w4.le
        refine preL (s := 65 - C.f s) hd' ha hx0 hx m1' m2' m3' q0 t2 t3 g2' ?_ (by linarith) ?_
        · linarith
        · rw [rev_f, show -(65 - C.f s) = C.f s - 65 by ring, C.f_back]; linarith
    · rcases le_or_gt p0 (z + 39 + k) with g|g
      · exact .inl (caseR no hd ha ha' hx0 hx m1 m2 m3 e e1 e2 g1 g)
      · exact .inl (mixed hd ha hx0 hx m1 m2 m3 s0 s1 s2 s3 g2 e e1 e2 g)
  · rcases le_or_gt (65 - C.f p0) (z' + 39 + k') with g'|g'
    · exact .inr (caseR no hd' ha ha' hx0 hx m1' m2' m3' e' e1' e2' g1' g')
    rcases T with t|⟨h, k, e, e1, e2⟩
    · have S' : HS C.rev a z' x := by rw [hz]; exact HS_rev t
      obtain ⟨l', nn, u0, u1, u2, u3⟩ := S'
      exact .inr (mixed hd' ha hx0 hx m1' m2' m3' u0 u1 u2 u3 g2' e' e1' e2' g')
    · rcases le_or_gt p0 (z + 39 + k) with g|g
      · exact .inl (caseR no hd ha ha' hx0 hx m1 m2 m3 e e1 e2 g1 g)
      · exfalso
        have s4 := C.f_mono g
        rw [← e, C.f_f] at s4
        have s5 := C.rev.f_mono g'
        rw [← e', C.rev.f_f, m3'] at s5
        linarith

end Circle
end
end Anch
end P

-- part C8
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Circle
variable {L : Finset (Finset Plane)} {C : Circle L} {a : ℝ}

lemma f_int (s : ℝ) (n : ℤ) : C.f (s + 65 * n) = C.f s + 65 * n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [show s + 65 * (((i:ℤ)+1 : ℤ):ℝ) = s + 65 * (i:ℤ) + 65 by push_cast; ring, C.f_turn, ih]
                 push_cast; ring
  | pred i ih => rw [show s + 65 * ((-(i:ℤ)-1 : ℤ):ℝ) = s + 65 * (-(i:ℤ) : ℤ) - 65 by push_cast; ring,
                   C.f_sub, ih]
                 push_cast; ring

def base (A0 A1 A2 A3 A4 : ℝ) (r : ℤ) : ℝ :=
  if r = 0 then A0 else if r = 1 then A1 else if r = 2 then A2 else if r = 3 then A3 else A4
def seq (A0 A1 A2 A3 A4 : ℝ) (i : ℤ) : ℝ := base A0 A1 A2 A3 A4 (i % 5) + 65 * ((i / 5 : ℤ) : ℝ)

section
variable (A0 A1 A2 A3 A4 : ℝ) (k : ℤ)
lemma seq0 : seq A0 A1 A2 A3 A4 (5 * k) = A0 + 65 * k := by
  have h : (5 * k) % 5 = 0 := by omega
  have h' : (5 * k) / 5 = k := by omega
  simp [seq, base, h, h']
lemma seq1 : seq A0 A1 A2 A3 A4 (5 * k + 1) = A1 + 65 * k := by
  have h : (5 * k + 1) % 5 = 1 := by omega
  have h' : (5 * k + 1) / 5 = k := by omega
  simp [seq, base, h, h']
lemma seq2 : seq A0 A1 A2 A3 A4 (5 * k + 2) = A2 + 65 * k := by
  have h : (5 * k + 2) % 5 = 2 := by omega
  have h' : (5 * k + 2) / 5 = k := by omega
  simp [seq, base, h, h']
lemma seq3 : seq A0 A1 A2 A3 A4 (5 * k + 3) = A3 + 65 * k := by
  have h : (5 * k + 3) % 5 = 3 := by omega
  have h' : (5 * k + 3) / 5 = k := by omega
  simp [seq, base, h, h']
lemma seq4 : seq A0 A1 A2 A3 A4 (5 * k + 4) = A4 + 65 * k := by
  have h : (5 * k + 4) % 5 = 4 := by omega
  have h' : (5 * k + 4) / 5 = k := by omega
  simp [seq, base, h, h']
end
lemma exc_val (p q : ℝ) (k : ℤ) : exc p q (5*k) = 0 ∧ exc p q (5*k+1) = p ∧ exc p q (5*k+2) = 0 ∧
    exc p q (5*k+3) = q ∧ exc p q (5*k+4) = 0 := by
  have h0 : (5 * k) % 5 = 0 := by omega
  have h1 : (5 * k + 1) % 5 = 1 := by omega
  have h2 : (5 * k + 2) % 5 = 2 := by omega
  have h3 : (5 * k + 3) % 5 = 3 := by omega
  have h4 : (5 * k + 4) % 5 = 4 := by omega
  simp [exc, h0, h1, h2, h3, h4]

lemma refine_pre (hd : ∀ s, 26 + a ≤ C.f s - s) (ha : -1 < a) (ha' : a < 2/3) (h : Pre C a) :
    Nonempty (Anchors C) := by
  obtain ⟨A0, B1, A2, B3, A4, m0, m2, m4, t0, t1, t2, t3, t4, t5, t6, t7⟩ := h
  let K : Set (ℝ × ℝ) := {y | y.1 + 65 ≤ C.f A4 ∧ y.2 ≤ C.f y.1 ∧ A0 + 65 ≤ C.f y.2 ∧
    C.f y.1 ≤ y.1 + 30 ∧ C.f y.2 ≤ y.2 + 29 - a}
  have c1 : Continuous (fun y : ℝ × ℝ => C.f y.1) := C.f_cont.comp continuous_fst
  have c2 : Continuous (fun y : ℝ × ℝ => C.f y.2) := C.f_cont.comp continuous_snd
  have closed : IsClosed K :=
    ((isClosed_le (continuous_fst.add continuous_const) continuous_const).inter
    ((isClosed_le continuous_snd c1).inter ((isClosed_le continuous_const c2).inter
    ((isClosed_le c1 (continuous_fst.add continuous_const)).inter
      (isClosed_le c2 ((continuous_snd.add continuous_const).sub continuous_const))))))
  have sub : K ⊆ Icc A0 (C.f A4 - 65) ×ˢ Icc (C.f A0) A4 := by
    rintro ⟨y, w⟩ ⟨k1, k2, k3, k4, k5⟩
    dsimp only at k1 k2 k3 k4 k5
    have j1 : C.f A0 ≤ w := by
      rw [← C.f_f A0] at k3
      exact C.f_mono.le_iff_le.mp k3
    have j2 : A0 ≤ y := C.f_mono.le_iff_le.mp (j1.trans k2)
    have j3 : y ≤ C.f A4 - 65 := by linarith
    have j4 := C.f_mono.monotone j3
    rw [C.f_back] at j4
    exact ⟨⟨j2, j3⟩, ⟨j1, k2.trans j4⟩⟩
  have comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed sub
  have ne : K.Nonempty := ⟨(B1, B3), t1, t3, t0, t5, t6⟩
  obtain ⟨⟨A1, A3⟩, ⟨k1, k2, k3, k4, k5⟩, min⟩ := comp.exists_isMinOn ne
    (f := fun y => (C.f y.1 - y.1) + (C.f y.2 - y.2))
    ((c1.sub continuous_fst).add (c2.sub continuous_snd)).continuousOn
  dsimp only at k1 k2 k3 k4 k5
  have min' : ∀ y w, (y, w) ∈ K → (C.f A1 - A1) + (C.f A3 - A3) ≤ (C.f y - y) + (C.f w - w) :=
    fun y w h => min h
  obtain ⟨p, hp⟩ : ∃ p, p = C.f A1 - A1 - 26 - a := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = C.f A3 - A3 - 26 - a := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by linarith [hd A1]
  have q0 : 0 ≤ q := by linarith [hd A3]
  have top (s : ℝ) : C.f s - s ≤ 39 - a := by
    have := hd (C.f s); rw [C.f_f] at this; linarith
  have d1 (s : ℝ) (h1 : A0 ≤ s) (h2 : s ≤ A1) : C.f s - s ≤ 39 - a - q := by
    by_contra! w
    have := C.f_mono.monotone h2
    have := min' A1 (C.f s) ⟨k1, this, by dsimp only; rw [C.f_f]; linarith, k4,
      by dsimp only; rw [C.f_f]; linarith⟩
    rw [C.f_f] at this; linarith
  have d4 (s : ℝ) (h1 : A3 ≤ s) (h2 : s ≤ A4) : C.f s - s ≤ 39 - a - p := by
    by_contra! w
    have := C.f_mono.monotone h2
    have := min' (C.f s - 65) A3 ⟨by dsimp only; linarith, by dsimp only; rwa [C.f_back], k3,
      by dsimp only; rw [C.f_back]; linarith, k5⟩
    rw [C.f_back] at this; linarith
  have five (i : ℤ) : ∃ k : ℤ, i = 5*k ∨ i = 5*k+1 ∨ i = 5*k+2 ∨ i = 5*k+3 ∨ i = 5*k+4 :=
    ⟨i/5, by omega⟩
  let S := seq A0 A1 A2 A3 A4
  have S0 := seq0 A0 A1 A2 A3 A4
  have S1 := seq1 A0 A1 A2 A3 A4
  have S2 := seq2 A0 A1 A2 A3 A4
  have S3 := seq3 A0 A1 A2 A3 A4
  have S4 := seq4 A0 A1 A2 A3 A4
  refine ⟨⟨1 + a, p, q, S, by linarith, by linarith, p0, q0, ?_, ?_, ?_, ?_, ?_, by linarith,
    by linarith, ?_, ?_⟩⟩
  · intro i
    have h1 : (i + 5) % 5 = i % 5 := by omega
    have h2 : (i + 5) / 5 = i / 5 + 1 := by omega
    simp only [S, seq, h1, h2]; push_cast; ring
  · intro s; linarith [hd s]
  · intro i
    obtain ⟨k, rfl|rfl|rfl|rfl|rfl⟩ := five i <;> obtain ⟨e0, e1, e2, e3, e4⟩ := exc_val p q k
    · simp only [S, S0, f_int, e0]; linarith
    · simp only [S, S1, f_int, e1]; linarith
    · simp only [S, S2, f_int, e2]; linarith
    · simp only [S, S3, f_int, e3]; linarith
    · simp only [S, S4, f_int, e4]; linarith
  · intro i
    obtain ⟨k, rfl|rfl|rfl|rfl|rfl⟩ := five i
    · rw [show 5*k-2 = 5*(k-1)+3 by ring]; simp only [S, S0, S3, f_int]; push_cast; linarith
    · rw [show 5*k+1-2 = 5*(k-1)+4 by ring]; simp only [S, S1, S4, f_int]; push_cast; linarith
    · rw [show 5*k+2-2 = 5*k by ring]; simp only [S, S2, S0, f_int]; linarith
    · rw [show 5*k+3-2 = 5*k+1 by ring]; simp only [S, S3, S1, f_int]; linarith
    · rw [show 5*k+4-2 = 5*k+2 by ring]; simp only [S, S4, S2, f_int]; linarith
  · intro i
    obtain ⟨k, rfl|rfl|rfl|rfl|rfl⟩ := five i
    · rw [show 5*k-2 = 5*(k-1)+3 by ring]; simp only [S, S1, S3, f_int]; push_cast; linarith
    · rw [show 5*k+1-2 = 5*(k-1)+4 by ring, show 5*k+1+1 = 5*k+2 by ring]
      simp only [S, S2, S4, f_int]; push_cast; linarith
    · rw [show 5*k+2-2 = 5*k by ring, show 5*k+2+1 = 5*k+3 by ring]
      simp only [S, S3, S0, f_int]; linarith
    · rw [show 5*k+3-2 = 5*k+1 by ring, show 5*k+3+1 = 5*k+4 by ring]
      simp only [S, S4, S1, f_int]; linarith
    · rw [show 5*k+4-2 = 5*k+2 by ring, show 5*k+4+1 = 5*(k+1) by ring]
      simp only [S, S0, S2, f_int]; push_cast; linarith
  · have h0 := S0 0
    have h2 := S2 0
    norm_num at h0 h2
    simp only [S, h0, h2]; linarith
  · intro i s
    have sh (k : ℤ) : C.f s - s = C.f (s - 65*k) - (s - 65*k) := by
      have := f_int (C := C) (s - 65*k) k
      rw [sub_add_cancel] at this; linarith
    obtain ⟨k, rfl|rfl|rfl|rfl|rfl⟩ := five i <;> obtain ⟨e0, e1, e2, e3, e4⟩ := exc_val p q k
    · rw [e2]; intro _ _; linarith [top s]
    · rw [show 5*k+1+2 = 5*k+3 by ring, show 5*k+1-1 = 5*k by ring, e3]
      simp only [S, S0, S1]; intro h1 h2
      rw [sh k]; linarith [d1 (s - 65*k) (by linarith) (by linarith)]
    · rw [show 5*k+2+2 = 5*k+4 by ring, e4]; intro _ _; linarith [top s]
    · rw [show 5*k+3+2 = 5*(k+1) by ring, (exc_val p q (k+1)).1]; intro _ _; linarith [top s]
    · rw [show 5*k+4+2 = 5*(k+1)+1 by ring, (exc_val p q (k+1)).2.1, show 5*k+4-1 = 5*k+3 by ring]
      simp only [S, S3, S4]; intro h1 h2
      rw [sh k]; linarith [d4 (s - 65*k) (by linarith) (by linarith)]

end Circle
end
end Anch
end P

-- part C9
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Circle
variable {L : Finset (Finset Plane)} {C : Circle L} {a : ℝ}

/-- the last minimum in the half-turn after a minimum -/
lemma next (ha : a < 2/3) (mn : ∀ s, ∃ y, s ≤ y ∧ y ≤ C.f s ∧ C.f y = y + 26 + a) {z : ℝ}
    (hz : C.f z = z + 26 + a) : ∃ y, z < y ∧ y < C.f z ∧ C.f y = y + 26 + a ∧
      ∀ w, y < w → w ≤ C.f z → C.f w ≠ w + 26 + a := by
  let M : Set ℝ := {y | C.f y = y + 26 + a}
  have cM : IsClosed M := isClosed_eq C.f_cont ((continuous_id.add continuous_const).add continuous_const)
  have hk : IsCompact (Icc z (C.f z) ∩ M) := isCompact_Icc.inter_right cM
  obtain ⟨y, ⟨⟨y1, y2⟩, y3⟩, ym⟩ := hk.exists_isGreatest ⟨z, ⟨le_rfl, (C.f_gt z).le⟩, hz⟩
  have last : ∀ w, y < w → w ≤ C.f z → C.f w ≠ w + 26 + a := by
    intro w h1 h2 h3
    exact h1.not_ge (ym ⟨⟨y1.trans h1.le, h2⟩, h3⟩)
  have nf : C.f z ∉ M := by
    intro h
    change C.f (C.f z) = C.f z + 26 + a at h
    rw [C.f_f, hz] at h; linarith
  refine ⟨y, ?_, lt_of_le_of_ne y2 (fun h => nf (h ▸ y3)), y3, last⟩
  refine lt_of_le_of_ne y1 fun h => ?_
  subst h
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp cM.isOpen_compl _ nf
  obtain ⟨r, hr, hc⟩ := Metric.continuous_iff.mp C.f_cont z e he
  have h1 := hc (z + r/2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.mp h1).2
  obtain ⟨w, w1, w2, w3⟩ := mn (z + r/2)
  rcases le_or_gt w (C.f z) with k|k
  · exact last w (by linarith) k w3
  · refine hb ?_ w3
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith

/-- The combinatorial reduction. -/
theorem comb (hd : ∀ s, 26 + a ≤ C.f s - s)
    (mn : ∀ s, ∃ y, s ≤ y ∧ y ≤ C.f s ∧ C.f y = y + 26 + a) (no : No3 (L := L)) :
    Nonempty (Anchors C) ∨ Nonempty (Anchors C.rev) := by
  obtain ⟨z1, _, _, m1⟩ := mn 0
  rcases le_or_gt (2/3) a with ha|ha
  · exact (deep no hd ha m1).elim
  obtain ⟨z2, u1, u2, m2, u3⟩ := next ha mn m1
  obtain ⟨z3, v1, v2, m3, _⟩ := next ha mn m2
  have v4 : C.f z1 < z3 := by
    by_contra! h
    exact u3 z3 v1 h m3
  have v5 := C.f_mono v4
  rw [C.f_f] at v5
  have hd' : ∀ s, 26 + a ≤ C.rev.f s - s := by
    intro s; have := cap_le hd (-s); rw [rev_f]; linarith
  have fin (ha1 : -1 < a) (h : Pre C a ∨ Pre C.rev a) :
      Nonempty (Anchors C) ∨ Nonempty (Anchors C.rev) :=
    h.imp (refine_pre hd ha1 ha) (refine_pre hd' ha1 ha)
  have t1 : C.f (z1 + 65) = z1 + 65 + 26 + a := by rw [C.f_turn, m1]; ring
  have t2 : C.f (z2 + 65) = z2 + 65 + 26 + a := by rw [C.f_turn, m2]; ring
  by_cases g1 : 25 < z2 - z1
  · apply fin (by linarith)
    refine five (z := z1) (x := z2 - z1 - 26) (p0 := z3) no hd (by linarith) ha (by linarith)
      (by linarith) m1 ?_ m3 (by linarith) (by linarith)
    rw [show z1 + 26 + (z2 - z1 - 26) = z2 by ring, m2]; ring
  by_cases g2 : 25 < z3 - z2
  · apply fin (by linarith)
    refine five (z := z2) (x := z3 - z2 - 26) (p0 := z1 + 65) no hd (by linarith) ha (by linarith)
      (by linarith) m2 ?_ t1 (by linarith) (by linarith)
    rw [show z2 + 26 + (z3 - z2 - 26) = z3 by ring, m3]; ring
  by_cases g3 : 25 < z1 + 65 - z3
  · apply fin (by linarith)
    refine five (z := z3) (x := z1 + 65 - z3 - 26) (p0 := z2 + 65) no hd (by linarith) ha (by linarith)
      (by linarith) m3 ?_ t2 (by linarith) (by linarith)
    rw [show z3 + 26 + (z1 + 65 - z3 - 26) = z1 + 65 by ring, t1]; ring
  exfalso
  let σ := fun S => rep z1 (C.start S)
  have sm (S) : z1 ≤ σ S ∧ σ S < z1 + 65 := rep_mem _ _
  have block (l r : ℝ) (h : C.f r - l ≤ 51 + a) : ∃ q : Plane, ∀ S ∈ L, (l ≤ σ S ∧ σ S ≤ r) → q ∈ hull S := by
    apply hit (L := L) σ
    rintro A B D hA hB hD ⟨ga, _⟩ _ ⟨_, gd⟩ ⟨ab, bd, em⟩
    have b : C.Bd A (σ A) B (σ B) D (σ D) :=
      ⟨hA, hB, hD, cap_rep hA _, cap_rep hB _, cap_rep hD _, ab, bd, em⟩
    have := b.long hd
    have := C.f_mono.monotone gd
    linarith
  obtain ⟨q1, h1⟩ := block z1 z2 (by linarith)
  obtain ⟨q2, h2⟩ := block z2 z3 (by linarith)
  obtain ⟨q3, h3⟩ := block z3 (z1 + 65) (by linarith)
  obtain ⟨S, hS, n1, n2, n3⟩ := no q1 q2 q3
  rcases le_total (σ S) z2 with k|k
  · exact n1 (h1 S hS ⟨(sm S).1, k⟩)
  rcases le_total (σ S) z3 with k'|k'
  · exact n2 (h2 S hS ⟨k, k'⟩)
  · exact n3 (h3 S hS ⟨k', (sm S).2.le⟩)

end Circle
end
end Anch
end P

-- part G1
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology Real

/-- signed height of x over the directed line through O with direction t -/
def ht (O : Plane) (t : ℝ) (x : Plane) : ℝ := (x 1 - O 1) * cos t - (x 0 - O 0) * sin t
/-- open halfplane whose rays start at angle t -/
def hp (O : Plane) (t : ℝ) : Set Plane := {x | 0 < ht O t x}
def zz (O x : Plane) : ℂ := ⟨x 0 - O 0, x 1 - O 1⟩
def an (O x : Plane) : ℝ := (zz O x).arg
def lp (O : Plane) (t : ℝ) (x : Plane) : ℤ := ⌈(t - an O x) / (2*π)⌉

lemma ht_eq (O : Plane) (t : ℝ) (x : Plane) : ht O t x = ‖zz O x‖ * sin (an O x - t) := by
  have h1 : ‖zz O x‖ * cos (an O x) = x 0 - O 0 := Complex.norm_mul_cos_arg (zz O x)
  have h2 : ‖zz O x‖ * sin (an O x) = x 1 - O 1 := Complex.norm_mul_sin_arg (zz O x)
  rw [sin_sub, ht, ← h1, ← h2]; ring

lemma tp : 0 < 2*π := by positivity

lemma lp_mono (O x : Plane) : Monotone (fun t => lp O t x) := by
  intro a b h
  exact Int.ceil_mono (div_le_div_of_nonneg_right (by linarith) tp.le)
lemma lp_turn (O : Plane) (t : ℝ) (x : Plane) : lp O (t + 2*π) x = lp O t x + 1 := by
  unfold lp
  rw [show (t + 2*π - an O x)/(2*π) = (t - an O x)/(2*π) + 1 by field_simp; ring, Int.ceil_add_one]
lemma co (i : Fin 2) : Continuous (fun x : Plane => x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
lemma an_meas (O : Plane) : Measurable (an O) := by
  apply Complex.measurable_arg.comp
  have e : zz O = fun x : Plane => ((x 0 - O 0 : ℝ) : ℂ) + ((x 1 - O 1 : ℝ) : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [zz]
  rw [e]
  exact ((Complex.continuous_ofReal.comp ((co 0).sub continuous_const)).add
    ((Complex.continuous_ofReal.comp ((co 1).sub continuous_const)).mul continuous_const)).measurable
lemma lp_meas (O : Plane) (t : ℝ) : Measurable (lp O t) :=
  Int.measurable_ceil.comp ((measurable_const.sub (an_meas O)).div_const _)

/-- normal form of the angle -/
lemma nf (O : Plane) (t : ℝ) (x : Plane) : ∃ b, 0 ≤ b ∧ b < 2*π ∧
    an O x = t + b - 2*π*(lp O t x : ℝ) ∧ ht O t x = ‖zz O x‖ * sin b := by
  refine ⟨an O x - t + 2*π*(lp O t x : ℝ), ?_, ?_, by ring, ?_⟩
  · have := Int.le_ceil ((t - an O x)/(2*π))
    rw [div_le_iff₀ tp] at this
    unfold lp; linarith
  · have := Int.ceil_lt_add_one ((t - an O x)/(2*π))
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ tp] at this
    unfold lp; linarith
  · rw [ht_eq, show an O x - t + 2*π*(lp O t x : ℝ) = an O x - t + (lp O t x : ℝ) * (2*π) by ring,
      sin_add_int_mul_two_pi]

lemma lp_eq {O x : Plane} {t c : ℝ} {n : ℤ} (h : an O x = t + c - 2*π*n) (h0 : 0 ≤ c) (h1 : c < 2*π) :
    lp O t x = n := by
  unfold lp
  rw [Int.ceil_eq_iff, lt_div_iff₀ tp, div_le_iff₀ tp]
  constructor <;> linarith

lemma sin_pos_lt {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 2*π) (h : 0 < sin b) : 0 < b ∧ b < π := by
  constructor
  · rcases h0.eq_or_lt with e|e
    · rw [← e] at h; simp at h
    · exact e
  · by_contra! k
    have := sin_nonneg_of_nonneg_of_le_pi (x := b - π) (by linarith) (by linarith)
    rw [sin_sub_pi] at this; linarith

lemma hp_cap {O x : Plane} {t : ℝ} (h : x ∈ hp O t) : lp O (t + π) x = lp O t x + 1 := by
  obtain ⟨b, h0, h1, h2, h3⟩ := nf O t x
  have hh : 0 < ‖zz O x‖ * sin b := by rw [← h3]; exact h
  have hs : 0 < sin b := pos_of_mul_pos_right hh (norm_nonneg _)
  obtain ⟨_, k⟩ := sin_pos_lt h0 h1 hs
  exact lp_eq (c := b + π) (by push_cast; linarith) (by linarith [pi_pos]) (by linarith)

lemma hp_not {O x : Plane} {t : ℝ} (h : ht O t x < 0) : lp O (t + π) x = lp O t x := by
  obtain ⟨b, h0, h1, h2, h3⟩ := nf O t x
  have hh : ‖zz O x‖ * sin b < 0 := by rw [← h3]; exact h
  have k : π ≤ b := by
    by_contra! k
    have := mul_nonneg (norm_nonneg (zz O x)) (sin_nonneg_of_nonneg_of_le_pi h0 k.le)
    linarith
  exact lp_eq (c := b - π) (by linarith) (by linarith) (by linarith [pi_pos])

/-- a point strictly between the directions a and b -/
lemma sector {O x : Plane} {a b : ℝ} (h1 : 0 < ht O a x) (h2 : ht O b x < 0) (h : a < b) (k : b < a + π) :
    lp O a x + 1 ≤ lp O b x := by
  obtain ⟨c, c0, c1, c2, c3⟩ := nf O a x
  have hh : 0 < ‖zz O x‖ * sin c := by rw [← c3]; exact h1
  obtain ⟨p0, p1⟩ := sin_pos_lt c0 c1 (pos_of_mul_pos_right hh (norm_nonneg _))
  have e : ht O b x = ‖zz O x‖ * sin (c - (b - a)) := by
    rw [ht_eq, c2, show a + c - 2*π*(lp O a x : ℝ) - b = c - (b-a) - (lp O a x : ℝ)*(2*π) by ring,
      sin_sub_int_mul_two_pi]
  have m : c < b - a := by
    by_contra! m
    have := mul_nonneg (norm_nonneg (zz O x))
      (sin_nonneg_of_nonneg_of_le_pi (x := c - (b-a)) (by linarith) (by linarith))
    linarith
  have := lp_eq (O := O) (x := x) (t := b) (c := c - (b - a) + 2*π) (n := lp O a x + 1)
    (by push_cast; linarith) (by linarith) (by linarith)
  exact this.ge

lemma pc2 (i : Fin 2) : Continuous (fun p : (Plane × ℝ) × Plane => p.2 i) := (co i).comp continuous_snd
lemma pc1 (i : Fin 2) : Continuous (fun p : (Plane × ℝ) × Plane => p.1.1 i) :=
  (co i).comp (continuous_fst.comp continuous_fst)
lemma pcc : Continuous (fun p : (Plane × ℝ) × Plane => cos p.1.2) :=
  continuous_cos.comp (continuous_snd.comp continuous_fst)
lemma pcs : Continuous (fun p : (Plane × ℝ) × Plane => sin p.1.2) :=
  continuous_sin.comp (continuous_snd.comp continuous_fst)
lemma ht_cont : Continuous (fun p : (Plane × ℝ) × Plane => ht p.1.1 p.1.2 p.2) := by
  unfold ht
  exact (((pc2 1).sub (pc1 1)).mul pcc).sub (((pc2 0).sub (pc1 0)).mul pcs)
lemma ht_contx (O : Plane) (t : ℝ) : Continuous (ht O t) := by
  unfold ht
  exact (((co 1).sub continuous_const).mul continuous_const).sub
    (((co 0).sub continuous_const).mul continuous_const)
lemma hp_open (O : Plane) (t : ℝ) : IsOpen (hp O t) := isOpen_lt continuous_const (ht_contx O t)

def pt (O : Plane) (m : ℝ) : Plane := !₂[O 0 + cos m, O 1 + sin m]
lemma ht_pt (O : Plane) (t m : ℝ) : ht O t (pt O m) = sin (m - t) := by
  simp [ht, pt, sin_sub]; 

/-- lines are null -/
lemma line_null (O : Plane) (t : ℝ) : (volume : Measure Plane) {x | ht O t x = 0} = 0 := by
  let ℓ : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 1 * cos t - x 0 * sin t
      map_add' := by intro x y; simp; ring
      map_smul' := by intro r x; simp; ring }
  let S : AffineSubspace ℝ Plane := AffineSubspace.mk' O (LinearMap.ker ℓ)
  have hS : {x | ht O t x = 0} = (S : Set Plane) := by
    ext x
    simp only [mem_ofPred_eq, SetLike.mem_coe, S, AffineSubspace.mem_mk', LinearMap.mem_ker, ℓ, ht]
    constructor <;> intro h <;> simpa using h
  rw [hS]
  apply Measure.addHaar_affineSubspace
  intro h
  have : pt O (t + π/2) ∈ S := by rw [h]; trivial
  have k : pt O (t + π/2) ∈ {x | ht O t x = 0} := by rw [hS]; exact this
  rw [mem_ofPred_eq, ht_pt] at k
  simp at k

end
end Anch
end P

-- part G2
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology Real

lemma Nice.fin {μ : Measure Plane} (h : Nice μ) : IsFiniteMeasure μ :=
  ⟨by rw [h.tot]; exact ENNReal.ofNat_lt_top⟩

lemma lp_nat (O : Plane) (t : ℝ) (x : Plane) (n : ℕ) : lp O (t + 2*π*n) x = lp O t x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [show t + 2*π*((n+1:ℕ):ℝ) = (t + 2*π*n) + 2*π by push_cast; ring, lp_turn, ih]
                 push_cast; ring
lemma lp_bound (O : Plane) {t : ℝ} {n : ℕ} (h : |t| ≤ 2*π*n) (x : Plane) :
    ‖(lp O t x : ℝ) - lp O 0 x‖ ≤ n := by
  obtain ⟨h2, h3⟩ := abs_le.mp h
  have u : lp O t x ≤ lp O 0 x + n := by rw [← lp_nat]; exact lp_mono O x (by linarith)
  have v : lp O 0 x ≤ lp O t x + n := by rw [← lp_nat]; exact lp_mono O x (by linarith)
  have u' : (lp O t x : ℝ) ≤ lp O 0 x + n := by exact_mod_cast u
  have v' : (lp O 0 x : ℝ) ≤ lp O t x + n := by exact_mod_cast v
  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
lemma ex_nat (t : ℝ) : ∃ n : ℕ, |t| ≤ 2*π*n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|t| / (2*π))
  exact ⟨n, by linarith [(div_le_iff₀ tp).mp hn]⟩

lemma lpr_meas (O : Plane) (t : ℝ) : Measurable (fun x => (lp O t x : ℝ)) :=
  (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (lp_meas O t)

variable {μ : Measure Plane} (hμ : Nice μ) (O : Plane)
include hμ

lemma lp_int0 (t : ℝ) : Integrable (fun x => (lp O t x : ℝ) - lp O 0 x) μ := by
  have := hμ.fin
  obtain ⟨n, hn⟩ := ex_nat t
  exact Integrable.of_bound (C := n) ((lpr_meas O t).sub (lpr_meas O 0)).aestronglyMeasurable
    (Eventually.of_forall (lp_bound O hn))

omit hμ in
/-- mass coordinate of the angle t -/
def mc (μ : Measure Plane) (O : Plane) (t : ℝ) : ℝ := ∫ x, ((lp O t x : ℝ) - lp O 0 x) ∂μ

lemma lp_int (s t : ℝ) : Integrable (fun x => (lp O t x : ℝ) - lp O s x) μ := by
  refine ((lp_int0 hμ O t).sub (lp_int0 hμ O s)).congr (Eventually.of_forall fun x => ?_)
  simp

lemma mc_sub (s t : ℝ) : ∫ x, ((lp O t x : ℝ) - lp O s x) ∂μ = mc μ O t - mc μ O s := by
  unfold mc
  rw [← integral_sub (lp_int0 hμ O t) (lp_int0 hμ O s)]
  congr 1; funext x; ring

lemma mc_turn (t : ℝ) : mc μ O (t + 2*π) = mc μ O t + 65 := by
  have := hμ.fin
  have h := mc_sub hμ O t (t + 2*π)
  simp only [lp_turn, Int.cast_add, Int.cast_one, add_sub_cancel_left, integral_const,
    smul_eq_mul, mul_one] at h
  have hr : μ.real univ = 65 := by simp [Measure.real, hμ.tot]
  linarith

lemma ae_ne (t : ℝ) : ∀ᵐ x ∂μ, ht O t x ≠ 0 := by
  rw [ae_iff]; simp only [not_not]
  exact hμ.null _ (line_null O t)

lemma mc_half (t : ℝ) : mc μ O (t + π) - mc μ O t = μ.real (hp O t) := by
  rw [← mc_sub hμ O, ← integral_indicator_one (hp_open O t).measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_ne hμ O t] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · rw [hp_not h, indicator_of_notMem (fun k : x ∈ hp O t => lt_asymm h k)]; simp
  · rw [hp_cap h, indicator_of_mem (show x ∈ hp O t from h)]; simp

lemma mc_strict : StrictMono (mc μ O) := by
  intro a b h
  rw [← sub_pos, ← mc_sub hμ O]
  have nn : 0 ≤ (fun x => (lp O b x : ℝ) - lp O a x) := fun x => by
    have : lp O a x ≤ lp O b x := lp_mono O x h.le
    simp only [Pi.zero_apply, sub_nonneg]; exact_mod_cast this
  rw [integral_pos_iff_support_of_nonneg nn (lp_int hμ O a b)]
  let b' := min b (a + 1)
  have h1 : a < b' := lt_min h (by linarith)
  have h2 : b' ≤ a + 1 := min_le_right _ _
  have h3 : b' ≤ b := min_le_left _ _
  have p3 := pi_gt_three
  let U : Set Plane := {x | 0 < ht O a x} ∩ {x | ht O b' x < 0}
  have oU : IsOpen U := (isOpen_lt continuous_const (ht_contx O a)).inter
    (isOpen_lt (ht_contx O b') continuous_const)
  have nU : U.Nonempty := by
    refine ⟨pt O ((a+b')/2), ?_, ?_⟩
    · rw [mem_ofPred_eq, ht_pt]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    · rw [mem_ofPred_eq, ht_pt]; exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  refine (hμ.pos U oU nU).trans_le (measure_mono ?_)
  rintro x ⟨x1, x2⟩
  have k := sector x1 x2 h1 (by linarith)
  have k' : lp O b' x ≤ lp O b x := lp_mono O x h3
  have : (lp O a x : ℝ) + 1 ≤ lp O b x := by exact_mod_cast k.trans k'
  rw [Function.mem_support]; linarith

omit hμ in
lemma lp_loc {O x : Plane} {t : ℝ} (h : ht O t x ≠ 0) : ContinuousAt (fun s => (lp O s x : ℝ)) t := by
  obtain ⟨b, b0, b1, b2, b3⟩ := nf O t x
  have hb : 0 < b := by
    rcases b0.eq_or_lt with e|e
    · rw [b3, ← e] at h; simp at h
    · exact e
  have ev : ∀ᶠ s in 𝓝 t, lp O s x = lp O t x := by
    have h1 : ∀ᶠ s in 𝓝 t, s < t + b := (isOpen_Iio).mem_nhds (by simp [hb])
    have h2 : ∀ᶠ s in 𝓝 t, t + b - 2*π < s := (isOpen_Ioi).mem_nhds (by simp; linarith)
    filter_upwards [h1, h2] with s s1 s2
    exact lp_eq (c := t + b - s) (by linarith) (by linarith) (by linarith)
  refine (continuousAt_const (y := (lp O t x : ℝ))).congr ?_
  filter_upwards [ev] with s hs; rw [hs]

lemma mc_cont : Continuous (mc μ O) := by
  have := hμ.fin
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := ex_nat (|t| + 1)
  rw [abs_of_nonneg (by positivity)] at hn
  refine continuousAt_of_dominated (bound := fun _ => (n : ℝ))
    (Eventually.of_forall fun s => ((lpr_meas O s).sub (lpr_meas O 0)).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · have : ∀ᶠ s in 𝓝 t, |s| < |t| + 1 :=
      (continuous_abs.continuousAt).eventually_lt continuousAt_const (by linarith)
    filter_upwards [this] with s hs
    exact Eventually.of_forall (lp_bound O (hs.le.trans hn))
  · filter_upwards [ae_ne hμ O t] with x hx
    exact (lp_loc hx).sub continuousAt_const

lemma mc_nat (n : ℕ) (t : ℝ) : mc μ O (t + 2*π*n) = mc μ O t + 65*n := by
  induction n with
  | zero => simp
  | succ n ih => rw [show t + 2*π*((n+1:ℕ):ℝ) = (t + 2*π*n) + 2*π by push_cast; ring, mc_turn hμ, ih]
                 push_cast; ring

lemma mc_surj : Function.Surjective (mc μ O) := by
  intro s
  obtain ⟨n, hn⟩ := exists_nat_ge (|s - mc μ O 0| / 65)
  rw [div_le_iff₀ (by norm_num)] at hn
  obtain ⟨h1, h2⟩ := abs_le.mp hn
  have k1 := mc_nat hμ O n 0
  have k2 := mc_nat hμ O n (-(2*π*n))
  rw [neg_add_cancel] at k2
  have := mem_range_of_exists_le_of_exists_ge (mc_cont hμ O) (c := s)
    ⟨-(2*π*n), by linarith⟩ ⟨0 + 2*π*n, by linarith⟩
  exact this

end
end Anch
end P

-- part G3
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology Real

/-- mass of an open halfplane -/
def hm (μ : Measure Plane) (y : Plane × ℝ) : ℝ := μ.real (hp y.1 y.2)

lemma ht_conts (x : Plane) : Continuous (fun s : Plane × ℝ => ht s.1 s.2 x) := by
  unfold ht
  have b (i : Fin 2) : Continuous (fun s : Plane × ℝ => s.1 i) := (co i).comp continuous_fst
  exact ((continuous_const.sub (b 1)).mul (continuous_cos.comp continuous_snd)).sub
    ((continuous_const.sub (b 0)).mul (continuous_sin.comp continuous_snd))

variable {μ : Measure Plane} (hμ : Nice μ)
include hμ

lemma hm_cont : Continuous (hm μ) := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ.tot]; exact ENNReal.ofNat_lt_top⟩
  have e : hm μ = fun y => ∫ x, (hp y.1 y.2).indicator (fun _ => (1:ℝ)) x ∂μ := by
    funext y
    rw [integral_indicator (hp_open _ _).measurableSet]; simp [hm]
  rw [e, continuous_iff_continuousAt]
  intro y
  refine continuousAt_of_dominated (bound := fun _ => (1:ℝ))
    (Eventually.of_forall fun s =>
      (measurable_const.indicator (hp_open _ _).measurableSet).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    by_cases h : x ∈ hp s.1 s.2 <;> simp [indicator, h]
  · have nz : ∀ᵐ x ∂μ, ht y.1 y.2 x ≠ 0 := by
      rw [ae_iff]; simp only [not_not]; exact hμ.null _ (line_null _ _)
    filter_upwards [nz] with x hx
    have c := ht_conts x
    rcases lt_or_gt_of_ne hx with h|h
    · have ev : ∀ᶠ s in 𝓝 y, ht s.1 s.2 x < 0 := c.continuousAt.eventually_lt continuousAt_const h
      refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [ev] with s hs
      rw [indicator_of_notMem (fun k : x ∈ hp s.1 s.2 => lt_asymm hs k)]
    · have ev : ∀ᶠ s in 𝓝 y, 0 < ht s.1 s.2 x := continuousAt_const.eventually_lt c.continuousAt h
      refine (continuousAt_const (y := (1:ℝ))).congr ?_
      filter_upwards [ev] with s hs
      rw [indicator_of_mem (show x ∈ hp s.1 s.2 from hs)]

omit hμ in
lemma hp_turn (O : Plane) (t : ℝ) (n : ℤ) : hp O (t + n * (2*π)) = hp O t := by
  ext x; simp only [hp, ht, mem_ofPred_eq, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- least halfplane mass at O -/
def dep (μ : Measure Plane) (O : Plane) : ℝ := sInf ((fun t => hm μ (O, t)) '' Icc 0 (2*π))

lemma dep_cont : Continuous (dep μ) :=
  isCompact_Icc.continuous_sInf (f := fun O t => hm μ (O, t)) (hm_cont hμ)

lemma dep_spec (O : Plane) : (∃ t, hm μ (O, t) = dep μ O) ∧ ∀ t, dep μ O ≤ hm μ (O, t) := by
  have c : Continuous (fun t => hm μ (O, t)) := (hm_cont hμ).comp (continuous_const.prodMk continuous_id)
  have K : IsCompact ((fun t => hm μ (O, t)) '' Icc 0 (2*π)) := isCompact_Icc.image c
  have N : ((fun t => hm μ (O, t)) '' Icc 0 (2*π)).Nonempty := ⟨_, 0, ⟨le_rfl, tp.le⟩, rfl⟩
  constructor
  · obtain ⟨t, _, h⟩ := K.sInf_mem N
    exact ⟨t, h⟩
  · intro t
    have m := toIcoMod_mem_Ico tp 0 t
    have e : hm μ (O, t) = hm μ (O, toIcoMod tp 0 t) := by
      unfold hm; dsimp only
      rw [← hp_turn O (toIcoMod tp 0 t) (toIcoDiv tp 0 t)]
      congr 2
      have := toIcoMod_add_toIcoDiv_zsmul tp 0 t
      rw [zsmul_eq_mul] at this; exact this.symm
    rw [e]
    exact csInf_le K.bddBelow ⟨_, ⟨m.1, by linarith [m.2]⟩, rfl⟩

lemma dep_pos (O : Plane) : 0 < dep μ O := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ.tot]; exact ENNReal.ofNat_lt_top⟩
  obtain ⟨⟨t, h⟩, _⟩ := dep_spec hμ O
  rw [← h]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  refine (hμ.pos _ (hp_open O t) ⟨pt O (t + π/2), ?_⟩).ne'
  rw [hp, mem_ofPred_eq, ht_pt]; simp

end
end Anch
end P

-- part G4
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology Real
variable {μ : Measure Plane} (hμ : Nice μ)
include hμ

/-- a deepest point exists -/
lemma deep_max : ∃ O, ∀ O', dep μ O' ≤ dep μ O := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ.tot]; exact ENNReal.ofNat_lt_top⟩
  have d0 := dep_pos hμ 0
  have d1 : dep μ 0 ≤ 65 := by
    refine ((dep_spec hμ 0).2 0).trans ?_
    have : μ.real univ = 65 := by simp [Measure.real, hμ.tot]
    rw [← this]; exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  obtain ⟨K, _, hK, hm'⟩ := MeasurableSet.univ.exists_lt_isCompact (μ := μ)
    (r := ENNReal.ofReal (65 - dep μ 0)) (by
      rw [hμ.tot, ENNReal.ofReal_lt_ofNat]
      change 65 - dep μ 0 < (65:ℝ); linarith)
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top _ _)] at hm'
  change 65 - dep μ 0 < μ.real K at hm'
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have small : μ.real Kᶜ < dep μ 0 := by
    rw [measureReal_compl hK.measurableSet]
    have : μ.real univ = 65 := by simp [Measure.real, hμ.tot]
    linarith
  obtain ⟨O, _, hO⟩ := (isCompact_closedBall (0:Plane) (max R 0)).exists_isMaxOn
    ⟨0, by simp⟩ (dep_cont hμ).continuousOn
  refine ⟨O, fun O' => ?_⟩
  by_cases h : O' ∈ Metric.closedBall (0:Plane) (max R 0)
  · exact hO h
  refine le_trans ?_ (hO (show (0:Plane) ∈ _ by simp))
  -- the halfplane at O' pointing away from the origin
  let w : ℂ := ⟨O' 1, -O' 0⟩
  let t := w.arg
  have h1 : ‖w‖ * cos t = O' 1 := Complex.norm_mul_cos_arg w
  have h2 : ‖w‖ * sin t = -O' 0 := Complex.norm_mul_sin_arg w
  have nw : ‖w‖ ^ 2 = ‖O'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp [Fin.sum_univ_two, w]; ring
  have nw' : ‖w‖ = ‖O'‖ := by
    have := (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg O')).mp nw; exact this
  refine ((dep_spec hμ O').2 t).trans (le_trans ?_ small.le)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx hxK
  have hx' : 0 < ht O' t x := hx
  have n1 : ‖x‖ ≤ max R 0 := by
    have := hR hxK; rw [mem_closedBall_zero_iff] at this; exact this.trans (le_max_left _ _)
  have n2 : max R 0 < ‖O'‖ := by
    rw [mem_closedBall_zero_iff] at h; exact not_le.mp h
  have n3 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have n4 : ‖O'‖ ^ 2 = O' 0 ^ 2 + O' 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have p : 0 < ‖w‖ := by rw [nw']; exact (le_max_right R 0).trans_lt n2
  have key : 0 < (x 1 - O' 1) * O' 1 + (x 0 - O' 0) * O' 0 := by
    have := mul_pos p hx'
    unfold ht at this
    have e : ‖w‖ * ((x 1 - O' 1) * cos t - (x 0 - O' 0) * sin t) =
      (x 1 - O' 1) * (‖w‖ * cos t) - (x 0 - O' 0) * (‖w‖ * sin t) := by ring
    rw [e, h1, h2] at this; linarith
  have lt : ‖x‖ ^ 2 < ‖O'‖ ^ 2 := by
    have := norm_nonneg x
    nlinarith
  nlinarith [sq_nonneg (x 0 - O' 0), sq_nonneg (x 1 - O' 1)]


/-- every closed half-turn of directions contains a minimum -/
lemma deepest : ∃ (O : Plane) (d : ℝ), (∀ t, d ≤ hm μ (O, t)) ∧
    ∀ s, ∃ t, s ≤ t ∧ t ≤ s + π ∧ hm μ (O, t) = d := by
  have : IsFiniteMeasure μ := ⟨by rw [hμ.tot]; exact ENNReal.ofNat_lt_top⟩
  obtain ⟨O, hO⟩ := deep_max hμ
  refine ⟨O, dep μ O, (dep_spec hμ O).2, fun s => ?_⟩
  by_contra! no
  let v : Plane := !₂[cos s, sin s]
  let q : ℝ → Plane := fun e => O - e • v
  have qc : Continuous q := continuous_const.sub (continuous_id.smul continuous_const)
  have q0 : q 0 = O := by simp [q]
  have hq (e t : ℝ) (x : Plane) : ht (q e) t x = ht O t x - e * sin (t - s) := by
    simp [ht, q, v, sin_sub]; ring
  have ev : ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc s (s + π), dep μ O < hm μ (q e, t) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht'
    have c : Continuous (fun z : ℝ × ℝ => hm μ (q z.1, z.2)) :=
      (hm_cont hμ).comp ((qc.comp continuous_fst).prodMk continuous_snd)
    refine continuousAt_const.eventually_lt c.continuousAt ?_
    dsimp only; rw [q0]
    exact lt_of_le_of_ne ((dep_spec hμ O).2 t) (Ne.symm (no t ht'.1 ht'.2))
  obtain ⟨e, he, hh⟩ := ev.exists_gt
  obtain ⟨⟨t0, h0⟩, _⟩ := dep_spec hμ (q e)
  have m := toIcoMod_mem_Ico tp s t0
  obtain ⟨t, ht0⟩ : ∃ t, t = toIcoMod tp s t0 := ⟨_, rfl⟩
  rw [← ht0] at m
  have e0 : hm μ (q e, t) = dep μ (q e) := by
    rw [← h0]; unfold hm; dsimp only
    rw [← hp_turn (q e) t (toIcoDiv tp s t0)]
    congr 2
    have := toIcoMod_add_toIcoDiv_zsmul tp s t0
    rw [zsmul_eq_mul, ← ht0] at this; exact this
  rcases le_or_gt t (s + π) with k|k
  · have := hh t ⟨m.1, k⟩
    linarith [hO (q e)]
  have neg : sin (t - s) < 0 := by
    have h1 : 0 < sin (t - s - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [m.2])
    rw [sin_sub_pi] at h1; linarith
  have pos : 0 < -(e * sin (t - s)) := by
    have := mul_neg_of_pos_of_neg he neg; linarith
  let U : Set Plane := {x | e * sin (t - s) < ht O t x} ∩ {x | ht O t x < 0}
  have oU : IsOpen U := (isOpen_lt continuous_const (ht_contx O t)).inter
    (isOpen_lt (ht_contx O t) continuous_const)
  have nU : U.Nonempty := by
    let r := e * sin (t - s) / 2
    have hr : ht O t (!₂[O 0 - r * sin t, O 1 + r * cos t] : Plane) = r := by
      simp only [ht, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination r * sin_sq_add_cos_sq t
    refine ⟨(!₂[O 0 - r * sin t, O 1 + r * cos t] : Plane), ?_, ?_⟩
    · rw [mem_ofPred_eq, hr]; change e * sin (t - s) < e * sin (t - s) / 2; linarith
    · rw [mem_ofPred_eq, hr]; change e * sin (t - s) / 2 < 0; linarith
  have dj : Disjoint (hp O t) U := by
    rw [Set.disjoint_left]
    rintro x x1 ⟨_, x2⟩
    exact lt_asymm (show 0 < ht O t x from x1) x2
  have sub : hp O t ∪ U ⊆ hp (q e) t := by
    rintro x (x1|⟨x1, _⟩)
    · have : 0 < ht O t x := x1
      change 0 < ht (q e) t x
      rw [hq]; linarith
    · have : e * sin (t - s) < ht O t x := x1
      change 0 < ht (q e) t x
      rw [hq]; linarith
  have big := measureReal_mono sub (measure_ne_top μ _)
  rw [measureReal_union dj oU.measurableSet] at big
  have pU : 0 < μ.real U := ENNReal.toReal_pos (hμ.pos U oU nU).ne' (measure_ne_top _ _)
  have l1 : dep μ O ≤ μ.real (hp O t) := (dep_spec hμ O).2 t
  have l2 : μ.real (hp (q e) t) = dep μ (q e) := e0
  linarith [hO (q e)]

end
end Anch
end P

-- part G5
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology Real

lemma lin_co (f : StrongDual ℝ Plane) (p : Plane) :
    f p = f !₂[1,0] * p 0 + f !₂[0,1] * p 1 := by
  have hp : p = p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  calc
    f p = f (p 0 • (!₂[1,0] : Plane) + p 1 • (!₂[0,1] : Plane)) := congrArg f hp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

lemma sepd {S : Finset Plane} {O : Plane} (h : O ∉ hull S) : ∃ t, ∀ x ∈ hull S, x ∈ hp O t := by
  obtain ⟨f, u, hq, hf⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (S : Set Plane)) (S.finite_toSet.isCompact_convexHull ℝ).isClosed h
  let w : ℂ := ⟨f !₂[0,1], -f !₂[1,0]⟩
  have h1 : ‖w‖ * cos w.arg = f !₂[0,1] := Complex.norm_mul_cos_arg w
  have h2 : ‖w‖ * sin w.arg = -f !₂[1,0] := Complex.norm_mul_sin_arg w
  refine ⟨w.arg, fun x hx => ?_⟩
  have k := hq.trans (hf x hx)
  rw [lin_co f O, lin_co f x] at k
  have e : ‖w‖ * ht O w.arg x =
      (x 1 - O 1) * (‖w‖ * cos w.arg) - (x 0 - O 0) * (‖w‖ * sin w.arg) := by unfold ht; ring
  have : 0 < ‖w‖ * ht O w.arg x := by rw [e, h1, h2]; linarith
  exact pos_of_mul_pos_right this (norm_nonneg _)

/-- The circle seen from O. -/
lemma mk_circle {μ : Measure Plane} (hμ : Nice μ) (O : Plane) (L : Finset (Finset Plane))
    (miss : ∀ S ∈ L, O ∉ hull S) (heavy : ∀ S ∈ L, 30 < μ.real (hull S)) :
    ∃ C : Circle L, C.μ = μ ∧ ∀ t, C.f (mc μ O t) = mc μ O (t + π) := by
  classical
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective _ (mc_strict hμ O) (mc_surj hμ O)
  have he (t : ℝ) : e t = mc μ O t := rfl
  have hs (s : ℝ) : mc μ O (e.symm s) = s := e.apply_symm_apply s
  have hb (t : ℝ) : e.symm (mc μ O t) = t := e.symm_apply_apply t
  have ex (S : Finset Plane) : ∃ t, S ∈ L → ∀ x ∈ hull S, x ∈ hp O t := by
    by_cases h : S ∈ L
    · obtain ⟨t, ht⟩ := sepd (miss S h); exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose th hth using ex
  refine ⟨{
    μ := μ
    tot := hμ.tot
    lap := fun s x => lp O (e.symm s) x
    lap_meas := fun s => lp_meas O _
    lap_mono := fun x a b h => lp_mono O x (e.symm.monotone h)
    lap_turn := fun s x => by
      have : e.symm (s + 65) = e.symm s + 2*π := by
        rw [← hb (e.symm s + 2*π), mc_turn hμ, hs]
      rw [this, lp_turn]
    lap_mass := fun a b => by rw [mc_sub hμ, hs, hs]
    f := fun s => mc μ O (e.symm s + π)
    f_mono := fun a b h => mc_strict hμ O (by linarith [e.symm.strictMono h])
    f_cont := (mc_cont hμ O).comp (e.symm.continuous.add continuous_const)
    f_f := fun s => by
      rw [hb, show e.symm s + π + π = e.symm s + 2*π by ring, mc_turn hμ, hs]
    start := fun S => mc μ O (th S)
    cap := fun S hS x hx => by
      rw [hb, hb]; exact hp_cap (hth S hS x hx)
    heavy := heavy }, rfl, fun t => ?_⟩
  change mc μ O (e.symm (mc μ O t) + π) = _
  rw [hb]

theorem dichotomy : Dichotomy := by
  classical
  intro μ hμ F heavy
  obtain ⟨O, d, d1, d2⟩ := deepest hμ
  let L := F.filter (fun S => O ∉ hull S)
  have miss : ∀ S ∈ L, O ∉ hull S := fun S h => (Finset.mem_filter.mp h).2
  obtain ⟨C, hC, hf⟩ := mk_circle hμ O L miss (fun S h => heavy S (Finset.mem_filter.mp h).1)
  have half (t : ℝ) : C.f (mc μ O t) - mc μ O t = hm μ (O, t) := by rw [hf, mc_half hμ]; rfl
  have hd : ∀ s, 26 + (d - 26) ≤ C.f s - s := by
    intro s
    obtain ⟨t, rfl⟩ := mc_surj hμ O s
    rw [half]; linarith [d1 t]
  have mn : ∀ s, ∃ y, s ≤ y ∧ y ≤ C.f s ∧ C.f y = y + 26 + (d - 26) := by
    intro s
    obtain ⟨t, rfl⟩ := mc_surj hμ O s
    obtain ⟨r, r1, r2, r3⟩ := d2 t
    refine ⟨mc μ O r, (mc_strict hμ O).monotone r1, ?_, ?_⟩
    · rw [hf]; exact (mc_strict hμ O).monotone r2
    · have := half r; rw [r3] at this; linarith
  by_cases no : Circle.No3 (L := L)
  · right
    have sub : ∀ S ∈ F, O ∈ hull S ∨ S ∈ L := by
      intro S hS
      by_cases h : O ∈ hull S
      · exact .inl h
      · exact .inr (Finset.mem_filter.mpr ⟨hS, h⟩)
    have sub' : ∀ S ∈ L, S ∈ F ∧ O ∉ hull S := fun S h => Finset.mem_filter.mp h
    rcases Circle.comb hd mn no with h|h
    · exact ⟨O, L, C, sub, sub', hC, h⟩
    · exact ⟨O, L, C.rev, sub, sub', hC, h⟩
  · left
    unfold Circle.No3 at no
    push Not at no
    obtain ⟨q, r, s, h⟩ := no
    refine ⟨{O, q, r, s}, Finset.card_le_four, fun S hS => ?_⟩
    by_cases k : O ∈ hull S
    · exact ⟨O, by simp, k⟩
    · have h' := h S (Finset.mem_filter.mpr ⟨hS, k⟩)
      by_cases a : q ∈ hull S
      · exact ⟨q, by simp, a⟩
      by_cases b : r ∈ hull S
      · exact ⟨r, by simp, b⟩
      · exact ⟨s, by simp, h' a b⟩

end
end Anch
end P

-- part R1
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology

abbrev nu : Measure Plane := (volume : Measure Plane).toFinite
def mv (x : Plane) (r : ℝ) (z : Plane) : Plane := x + r • z
lemma mv_cont (x : Plane) (r : ℝ) : Continuous (mv x r) := by unfold mv; fun_prop

/-- mass 65 spread over concentrated copies of nu at the points of P -/
def spread (P : Finset Plane) (r : ℝ) : Measure Plane :=
  ∑ x ∈ P, ENNReal.ofReal (65 / P.card) • nu.map (mv x r)

lemma spread_apply (P : Finset Plane) (r : ℝ) {A : Set Plane} (hA : MeasurableSet A) :
    spread P r A = ∑ x ∈ P, ENNReal.ofReal (65 / P.card) * nu (mv x r ⁻¹' A) := by
  unfold spread
  rw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.smul_apply, Measure.map_apply (mv_cont x r).measurable hA, smul_eq_mul]

lemma nice (P : Finset Plane) (hP : P.Nonempty) {r : ℝ} (hr : 0 < r) : Nice (spread P r) := by
  have hc : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have tot : spread P r univ = 65 := by
    rw [spread_apply P r MeasurableSet.univ]
    simp only [preimage_univ, measure_univ, mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ _ hc.ne']
    simp
  refine ⟨tot, ?_, ?_⟩
  · intro A hA
    refine measure_mono_null (subset_toMeasurable volume A) ?_
    rw [spread_apply P r (measurableSet_toMeasurable _ _)]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : volume (toMeasurable volume A) = 0 := by rw [measure_toMeasurable]; exact hA
    have h1 : volume (mv x r ⁻¹' toMeasurable volume A) = 0 := by
      have e : mv x r ⁻¹' toMeasurable volume A =
        (r • ·) ⁻¹' ((x + ·) ⁻¹' toMeasurable volume A) := rfl
      rw [e, Measure.addHaar_preimage_smul _ hr.ne', measure_preimage_add, h0, mul_zero]
    rw [toFinite_absolutelyContinuous volume h1, mul_zero]
  · intro U oU nU
    obtain ⟨x, hx⟩ := hP
    rw [spread_apply P r oU.measurableSet]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun x => ENNReal.ofReal (65 / P.card) * nu (mv x r ⁻¹' U)) (fun _ _ => zero_le) hx)
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ?_
    intro h
    have h1 : volume (mv x r ⁻¹' U) = 0 := absolutelyContinuous_toFinite volume h
    have h2 : (mv x r ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := nU
      refine ⟨r⁻¹ • (y - x), ?_⟩
      change x + r • r⁻¹ • (y - x) ∈ U
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]; exact hy
    exact ((oU.preimage (mv_cont x r)).measure_pos volume h2).ne' h1

/-- the four corners around x -/
def corners (x : Plane) (r : ℝ) : Finset Plane :=
  {x + r • (!₂[1,1] : Plane), x + r • (!₂[1,-1] : Plane), x + r • (!₂[-1,1] : Plane),
    x + r • (!₂[-1,-1] : Plane)}
def thick (S : Finset Plane) (r : ℝ) : Finset Plane := S.biUnion (fun x => corners x r)

lemma abs_co (z : Plane) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i; rwa [Real.norm_eq_abs] at this

lemma ball_hull (x : Plane) {r : ℝ} (hr : 0 < r) : Metric.closedBall x r ⊆ hull (corners x r) := by
  intro y hy
  rw [mem_closedBall_iff_norm] at hy
  obtain ⟨a1, a2⟩ := abs_le.mp ((abs_co (y - x) 0).trans hy)
  obtain ⟨b1, b2⟩ := abs_le.mp ((abs_co (y - x) 1).trans hy)
  simp only [PiLp.sub_apply] at a1 a2 b1 b2
  have hc := convex_convexHull ℝ ((corners x r : Finset Plane) : Set Plane)
  have m (z : Plane) (h : z ∈ corners x r) : z ∈ convexHull ℝ ((corners x r : Finset Plane) : Set Plane) :=
    subset_convexHull ℝ _ h
  let s := (1 + (y 0 - x 0)/r)/2
  let t := (1 + (y 1 - x 1)/r)/2
  have es : r * (2*s - 1) = y 0 - x 0 := by simp only [s]; field_simp; ring
  have et : r * (2*t - 1) = y 1 - x 1 := by simp only [t]; field_simp; ring
  have s0 : 0 ≤ s := by by_contra! h; nlinarith
  have s1 : 0 ≤ 1 - s := by by_contra! h; nlinarith
  have t0 : 0 ≤ t := by by_contra! h; nlinarith
  have t1 : 0 ≤ 1 - t := by by_contra! h; nlinarith
  have u := hc (m (x + r • (!₂[1,1] : Plane)) (by simp [corners]))
    (m (x + r • (!₂[-1,1] : Plane)) (by simp [corners])) s0 s1 (by ring)
  have v := hc (m (x + r • (!₂[1,-1] : Plane)) (by simp [corners]))
    (m (x + r • (!₂[-1,-1] : Plane)) (by simp [corners])) s0 s1 (by ring)
  have w := hc u v t0 t1 (by ring)
  change y ∈ convexHull ℝ ((corners x r : Finset Plane) : Set Plane)
  convert w using 1
  apply PiLp.ext
  intro i
  fin_cases i
  · simp; linear_combination -es
  · simp; linear_combination -et

lemma hull_mono {S T : Finset Plane} (h : S ⊆ T) : hull S ⊆ hull T :=
  convexHull_mono (by exact_mod_cast h)

lemma thick_near (S : Finset Plane) {r : ℝ} (hr : 0 < r) {y : Plane} (hy : y ∈ hull (thick S r)) :
    Metric.infDist y (hull S) ≤ 2 * r := by
  have sub : hull (thick S r) ⊆ Metric.cthickening (2*r) (hull S) := by
    apply convexHull_min _ ((convex_convexHull ℝ _).cthickening _)
    intro z hz
    obtain ⟨x, hx, hz'⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
    apply Metric.mem_cthickening_of_dist_le z x _ _ (subset_convexHull ℝ _ hx)
    have key (v : Plane) (h0 : v 0 ^ 2 = 1) (h1 : v 1 ^ 2 = 1) : dist (x + r • v) x ≤ 2 * r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have n : ‖v‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, h0, h1]; norm_num
      have : ‖v‖ ≤ 2 := by nlinarith [norm_nonneg v]
      nlinarith
    simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl|rfl|rfl|rfl <;> apply key <;> simp
  have := sub hy
  rw [Metric.mem_cthickening_iff] at this
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) this

end
end Anch
end P

-- part R2
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set Filter Topology

lemma nu_big {e : ℝ} (he : 0 < e) : ∃ R : ℝ, 0 < R ∧ 1 - e < nu.real (Metric.closedBall 0 R) := by
  obtain ⟨K, _, hK, h⟩ := MeasurableSet.univ.exists_lt_isCompact (μ := nu)
    (r := ENNReal.ofReal (1 - e)) (by
      rw [measure_univ, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, ?_⟩
  have h1 := h.trans_le (measure_mono (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))))
  by_contra! w
  have := ENNReal.ofReal_le_ofReal w
  rw [ofReal_measureReal] at this
  exact absurd h1 (not_lt.mpr this)


def Net (F : Finset (Finset Plane)) : Prop :=
  ∃ Q : Finset Plane, Q.card ≤ 4 ∧ ∀ S ∈ F, ∃ q ∈ Q, q ∈ hull S

lemma spread_real (P : Finset Plane) (r : ℝ) {A : Set Plane} (hA : MeasurableSet A) :
    (spread P r).real A = ∑ x ∈ P, 65 / P.card * nu.real (mv x r ⁻¹' A) := by
  unfold Measure.real
  rw [spread_apply P r hA, ENNReal.toReal_sum (fun x _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

lemma step (H : ∀ μ : Measure Plane, Nice μ → ∀ F : Finset (Finset Plane),
      (∀ S ∈ F, 30 < μ.real (hull S)) → Net F)
    (P : Finset Plane) (hP : P.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Q : Finset Plane, Q.card ≤ 4 ∧ ∀ S ⊆ P, 6 * P.card < 13 * S.card →
      ∃ q ∈ Q, q ∈ hull (thick S ρ) := by
  classical
  have hn : (1:ℝ) ≤ P.card := by exact_mod_cast hP.card_pos
  have hn' : (0:ℝ) < P.card := by linarith
  obtain ⟨R, hR, big⟩ := nu_big (e := 1 / (14 * P.card)) (by positivity)
  have hr : 0 < ρ / R := by positivity
  let F := (P.powerset.filter (fun S => 6 * P.card < 13 * S.card)).image (fun S => thick S ρ)
  obtain ⟨Q, hQ, hit⟩ := H _ (nice P hP hr) F (by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
    have sP := Finset.mem_powerset.mp hS1
    have mT : MeasurableSet (hull (thick S ρ)) :=
      ((thick S ρ).finite_toSet.isCompact_convexHull ℝ).isClosed.measurableSet
    rw [spread_real P _ mT]
    have low : ∑ _x ∈ S, 65 / (P.card : ℝ) * (1 - 1 / (14 * P.card)) ≤
        ∑ x ∈ P, 65 / (P.card : ℝ) * nu.real (mv x (ρ / R) ⁻¹' hull (thick S ρ)) := by
      refine le_trans (Finset.sum_le_sum fun x hx => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg sP fun x _ _ => by positivity)
      refine mul_le_mul_of_nonneg_left (big.le.trans (measureReal_mono ?_ (measure_ne_top _ _)))
        (by positivity)
      intro z hz
      rw [mem_closedBall_zero_iff] at hz
      refine hull_mono (Finset.subset_biUnion_of_mem (fun x => corners x ρ) hx) (ball_hull x hρ ?_)
      rw [mem_closedBall_iff_norm]
      change ‖x + (ρ / R) • z - x‖ ≤ ρ
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc ρ / R * ‖z‖ ≤ ρ / R * R := mul_le_mul_of_nonneg_left hz hr.le
        _ = ρ := by field_simp
    refine lt_of_lt_of_le ?_ low
    rw [Finset.sum_const, nsmul_eq_mul]
    have k : 6 * (P.card : ℝ) + 1 ≤ 13 * S.card := by exact_mod_cast hS2
    have e : (S.card : ℝ) * (65 / P.card * (1 - 1 / (14 * P.card))) =
        65 * S.card * (14 * P.card - 1) / (14 * P.card ^ 2) := by field_simp
    rw [e, lt_div_iff₀ (by positivity)]
    nlinarith)
  refine ⟨Q, hQ, fun S hS h => hit _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, h⟩))⟩

lemma enum (Q : Finset Plane) (h : Q.card ≤ 4) : ∃ e : Fin 4 → Plane, ∀ q ∈ Q, ∃ i, e i = q := by
  classical
  refine ⟨fun i => if k : i.val < Q.card then (Q.equivFin.symm ⟨i.val, k⟩ : Plane) else 0, fun q hq => ?_⟩
  let j := Q.equivFin ⟨q, hq⟩
  refine ⟨⟨j.val, j.isLt.trans_le h⟩, ?_⟩
  have : j.val < Q.card := j.isLt
  simp [j]

lemma limit (P : Finset Plane) (hP : P.Nonempty)
    (net : ∀ ρ : ℝ, 0 < ρ → ∃ Q : Finset Plane, Q.card ≤ 4 ∧ ∀ S ⊆ P, 6 * P.card < 13 * S.card →
      ∃ q ∈ Q, q ∈ hull (thick S ρ)) :
    ∃ Q : Finset Plane, Q.card ≤ 4 ∧ ∀ S ⊆ P, 6 * P.card < 13 * S.card → ∃ q ∈ Q, q ∈ hull S := by
  classical
  let ρ : ℕ → ℝ := fun m => 1 / ((m:ℝ) + 1)
  have ρ0 (m) : 0 < ρ m := by simp only [ρ]; positivity
  have ρ1 (m) : ρ m ≤ 1 := by
    simp only [ρ]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  choose Q hQ hit using fun m => net (ρ m) (ρ0 m)
  choose e he using fun m => enum (Q m) (hQ m)
  obtain ⟨M, hM⟩ := (P.finite_toSet.isCompact_convexHull ℝ).isBounded.subset_closedBall 0
  let B := Metric.closedBall (0:Plane) (max M 0 + 3)
  have inB (S : Finset Plane) (hS : S ⊆ P) (ne : S.Nonempty) (m : ℕ) (y : Plane)
      (hy : y ∈ hull (thick S (ρ m))) : y ∈ B := by
    have h1 := thick_near S (ρ0 m) hy
    have h2 : Metric.infDist y (hull S) < 3 := by linarith [ρ1 m]
    obtain ⟨z, hz, hd⟩ := (Metric.infDist_lt_iff
      ((Finset.coe_nonempty.mpr ne).mono (subset_convexHull ℝ _))).mp h2
    have h3 := hM (hull_mono hS hz)
    rw [mem_closedBall_zero_iff] at h3
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at hd
    have := norm_le_norm_add_norm_sub' y z
    linarith [le_max_left M 0]
  let x : ℕ → Fin 4 → Plane := fun m i => if e m i ∈ B then e m i else 0
  have xB (m) : x m ∈ Set.pi univ (fun _ : Fin 4 => B) := by
    intro i _
    simp only [x]; split
    · assumption
    · rw [mem_closedBall_zero_iff, norm_zero]; positivity
  obtain ⟨a, _, φ, hφ, ta⟩ := (isCompact_univ_pi (fun _ : Fin 4 =>
    isCompact_closedBall (0:Plane) (max M 0 + 3))).tendsto_subseq xB
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans (by simp), fun S hS h => ?_⟩
  have ne : S.Nonempty := by rw [← Finset.card_pos]; omega
  by_contra! no
  have cl : IsClosed (hull S) := (S.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hne : (hull S).Nonempty := (Finset.coe_nonempty.mpr ne).mono (subset_convexHull ℝ _)
  have tr : Tendsto (fun m => 2 * ρ (φ m)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have t := this.const_mul 2
    rw [mul_zero] at t
    exact t
  have ev : ∀ᶠ m in atTop, ∀ i : Fin 4, 2 * ρ (φ m) < Metric.infDist (x (φ m) i) (hull S) := by
    rw [eventually_all]
    intro i
    have pos := (cl.notMem_iff_infDist_pos hne).mp (no (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have ti : Tendsto (fun m => x (φ m) i) atTop (𝓝 (a i)) := (tendsto_pi_nhds.mp ta) i
    exact tr.eventually_lt ((Metric.continuous_infDist_pt (hull S)).continuousAt.tendsto.comp ti) pos
  obtain ⟨m, hm⟩ := ev.exists
  obtain ⟨q, hq, hq'⟩ := hit (φ m) S hS h
  obtain ⟨i, rfl⟩ := he (φ m) q hq
  have b := inB S hS ne _ _ hq'
  have := hm i
  have ex : x (φ m) i = e (φ m) i := ite_eq_left b
  rw [ex] at this
  linarith [thick_near S (ρ0 (φ m)) hq']

/-- Reduction of the finite statement to nice measures. -/
theorem to_measure (H : ∀ μ : Measure Plane, Nice μ → ∀ F : Finset (Finset Plane),
      (∀ S ∈ F, 30 < μ.real (hull S)) → Net F) : Target := by
  classical
  intro P
  rcases P.eq_empty_or_nonempty with he|hP
  · subst he
    exact ⟨∅, by simp, by simp⟩
  obtain ⟨Q, hQ, h⟩ := limit P hP (fun ρ hρ => step H P hP hρ)
  refine ⟨Q, hQ, fun C hC big => ?_⟩
  let S := P.filter (· ∈ C)
  have b : 6 * P.card < 13 * S.card := by
    have big' : (6 / 13 : ℝ) * P.card < S.card := by convert big
    have : (6:ℝ) * P.card < 13 * S.card := by linarith
    exact_mod_cast this
  obtain ⟨q, hq, hq'⟩ := h S (Finset.filter_subset _ _) b
  exact ⟨q, hq, convexHull_min (fun y hy => (Finset.mem_filter.mp hy).2) hC hq'⟩

end
end Anch
end P

-- part F
namespace P
namespace Anch
theorem interface : Interface := by
  classical
  intro pierce
  apply to_measure
  intro μ hμ F heavy
  rcases dichotomy μ hμ F heavy with h | ⟨O, L, C, h1, _, _, h4⟩
  · exact h
  · obtain ⟨Q, hQ, h⟩ := pierce L C h4
    refine ⟨insert O Q, (Finset.card_insert_le _ _).trans (by omega), fun S hS => ?_⟩
    rcases h1 S hS with k | k
    · exact ⟨O, Finset.mem_insert_self _ _, k⟩
    · obtain ⟨q, hq, hq'⟩ := h S k
      exact ⟨q, Finset.mem_insert_of_mem hq, hq'⟩
end Anch
end P
namespace P
namespace Anch
noncomputable section
open MeasureTheory Set
namespace Anchors
variable {L : Finset (Finset Plane)} {C : Circle L} (K : Anchors C)

lemma lt_next (i : ℤ) : K.A i < K.A (i + 1) := (K.ov i).trans_lt (K.gap i)

/-- order of the breakpoints seen from any point x -/
lemma lap_order (i : ℤ) (x : Plane) : C.lap (K.A i) x ≤ C.lap (C.f (K.A (i - 2))) x ∧
    C.lap (C.f (K.A (i - 2))) x ≤ C.lap (K.A (i + 1)) x :=
  ⟨C.lap_mono x (K.ov i), C.lap_mono x (K.gap i).le⟩

/-- the type of a start placed after the cut A c -/
lemma type_cut (c : ℤ) {s : ℝ} (h1 : K.A c ≤ s) (h2 : s < K.A c + 65) :
    ∃ j, c < j ∧ j ≤ c + 5 ∧ K.A (j - 1) ≤ s ∧ s ≤ K.A j := by
  have e := K.turn c
  rcases le_total s (K.A (c+1)) with h|h
  · exact ⟨c+1, by omega, by omega, by rwa [add_sub_cancel_right], h⟩
  rcases le_total s (K.A (c+2)) with k|k
  · exact ⟨c+2, by omega, by omega, by rwa [show c+2-1 = c+1 by ring], k⟩
  rcases le_total s (K.A (c+3)) with l|l
  · exact ⟨c+3, by omega, by omega, by rwa [show c+3-1 = c+2 by ring], l⟩
  rcases le_total s (K.A (c+4)) with m|m
  · exact ⟨c+4, by omega, by omega, by rwa [show c+4-1 = c+3 by ring], m⟩
  · exact ⟨c+5, by omega, le_rfl, by rwa [show c+5-1 = c+4 by ring], by rw [e]; exact h2.le⟩

/-- A label placed after the cut A c, with its cap. -/
lemma place {S : Finset Plane} (hS : S ∈ L) (c : ℤ) : K.A c ≤ rep (K.A c) (C.start S) ∧
    rep (K.A c) (C.start S) < K.A c + 65 ∧ C.Cap S (rep (K.A c) (C.start S)) :=
  ⟨(rep_mem _ _).1, (rep_mem _ _).2, Circle.cap_rep hS _⟩

/-- The dual bound: y incidence, z cap, b anchor coefficients, t constant. -/
theorem dual {k : ℕ} (S : Fin k → Finset Plane) (hS : ∀ i, S i ∈ L) (s : Fin k → ℝ) (ty : Fin k → ℤ)
    (h1 : ∀ i, K.A (ty i - 1) ≤ s i) (h2 : ∀ i, s i ≤ K.A (ty i))
    (y z : Fin k → ℝ) (hy : ∀ i, 0 ≤ y i) (hy' : ∃ i, 0 < y i) (hz : ∀ i, 0 ≤ z i)
    (an : Fin 5 → ℤ) (b : Fin 5 → ℝ) (t : ℝ)
    (h : ∀ x, ∑ i, y i * ind (hull (S i)) x ≤
      ∑ i, z i * ((C.lap (C.f (s i)) x : ℝ) - C.lap (s i) x) +
      ∑ j, b j * ((C.lap (C.f (K.A (an j))) x : ℝ) - C.lap (K.A (an j)) x) + t) :
    30 * ∑ i, y i < ∑ i, z i * (40 - K.u - exc K.p K.q (ty i + 2)) +
      ∑ j, b j * (25 + K.u + exc K.p K.q (an j)) + 65 * t := by
  have e := C.caps (K := Fin k) (J := Fin k ⊕ Fin 5) y S (Sum.elim z b)
    (Sum.elim s (fun j => K.A (an j))) t (by intro x; simpa [Fintype.sum_sum_type] using h x)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at e
  have a1 : ∑ i, z i * (C.f (s i) - s i) ≤ ∑ i, z i * (40 - K.u - exc K.p K.q (ty i + 2)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (K.short _ _ (h1 i) (h2 i)) (hz i)
  have a2 : ∑ j, b j * (C.f (K.A (an j)) - K.A (an j)) =
      ∑ j, b j * (25 + K.u + exc K.p K.q (an j)) :=
    Finset.sum_congr rfl fun j _ => by rw [K.len]; ring
  have a3 : 30 * ∑ i, y i < ∑ i, y i * C.μ.real (hull (S i)) := by
    rw [Finset.mul_sum]
    obtain ⟨i, hi⟩ := hy'
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (C.heavy _ (hS j)).le (hy j)
    · rw [mul_comm]; exact mul_lt_mul_of_pos_left (C.heavy _ (hS i)) hi
  linarith
end Anchors
end
end Anch
end P


namespace P.Cert
open W Anch
noncomputable section
set_option maxHeartbeats 1000000

variable {L : Finset (Finset Plane)} (C : Anch.Circle L)
def inside (s : ℝ) (x : Plane) : Bool := decide (C.lap (C.f s) x = C.lap s x + 1)

lemma bit_eq (s : ℝ) (x : Plane) :
    ((inside C s x).toNat : ℤ) = C.lap (C.f s) x - C.lap s x := by
  rcases C.lap_short (C.f_gt s).le (C.f_lt s).le x with h|h <;> simp [inside,h]
lemma bit_real (s : ℝ) (x : Plane) :
    ((inside C s x).toNat : ℝ) = (C.lap (C.f s) x : ℝ) - C.lap s x := by
  exact_mod_cast bit_eq C s x
lemma bit_turn (s : ℝ) (x : Plane) : inside C (s+65) x = inside C s x := by
  simp only [inside,C.f_turn,C.lap_turn,add_left_inj]

variable {C} {a b u v : ℝ}
lemma middle (x : Plane) (a1 : a ≤ u) (u1 : u ≤ b) (b1 : b ≤ C.f a)
    (e : inside C a x = inside C b x) : inside C u x = inside C a x := by
  have p := C.lap_mono x a1
  have q := C.lap_mono x u1
  have r := C.lap_mono x b1
  have s := C.lap_mono x (C.f_mono.monotone a1)
  have t := C.lap_mono x (C.f_mono.monotone u1)
  have w := C.lap_mono x (C.f_mono.monotone b1)
  dsimp only at *
  rw [C.f_f,C.lap_turn] at w
  simp only [inside,decide_eq_decide] at e ⊢
  omega

lemma comparison (x : Plane) (a1 : a ≤ u) (u1 : u ≤ b) (b1 : b ≤ C.f a)
    (b2 : b ≤ v) (v2 : v ≤ a+65) (e : inside C a x ≠ inside C b x) :
    inside C u x = (inside C b x != decide (C.f u ≤ v)) ∨
    inside C v x = (inside C b x != decide (C.f u ≤ v)) := by
  have p := C.lap_mono x a1
  have q := C.lap_mono x u1
  have r := C.lap_mono x b1
  have s := C.lap_mono x (C.f_mono.monotone a1)
  have t := C.lap_mono x (C.f_mono.monotone u1)
  have w := C.lap_mono x (C.f_mono.monotone b1)
  have q1 := C.lap_mono x b2
  have q2 := C.lap_mono x v2
  have q3 := C.lap_mono x (C.f_mono.monotone b2)
  have q4 := C.lap_mono x (C.f_mono.monotone v2)
  dsimp only at *
  rw [C.f_f,C.lap_turn] at w
  rw [C.lap_turn] at q2
  rw [C.f_turn,C.lap_turn] at q4
  by_cases z : C.f u ≤ v
  · have z1 := C.lap_mono x z
    have z2 := C.lap_mono x (C.f_mono.monotone z)
    dsimp only at z1 z2
    rw [C.f_f,C.lap_turn] at z2
    simp [inside,z] at e ⊢
    by_cases e0 : C.lap (C.f b) x = C.lap b x + 1 <;> simp [e0] at e ⊢ <;> omega
  · have z1 := C.lap_mono x (le_of_not_ge z)
    have z2 := C.lap_mono x (C.f_mono.monotone (le_of_not_ge z))
    dsimp only at z1 z2
    rw [C.f_f,C.lap_turn] at z2
    simp [inside,z] at e ⊢
    omega
end
end P.Cert


namespace P.Cert
open W Anch
noncomputable section
set_option maxHeartbeats 1600000

lemma ten {a b c d e f g h i j : ℤ}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e) (h5 : e ≤ f)
    (h6 : f ≤ g) (h7 : g ≤ h) (h8 : h ≤ i) (h9 : i ≤ j) (h10 : j ≤ a+1) :
    ∃ w ∈ anchors, w.testBit 0 = decide (f=a+1) ∧ w.testBit 1 = decide (h=c+1) ∧
      w.testBit 2 = decide (j=e+1) ∧ w.testBit 3 = decide (b+1=g+1) ∧ w.testBit 4 = decide (d+1=i+1) := by
  by_cases e1 : a < b
  · refine ⟨25, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e2 : a < c
  · refine ⟨17, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e3 : a < d
  · refine ⟨19, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e4 : a < e
  · refine ⟨3, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e5 : a < f
  · refine ⟨7, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e6 : a < g
  · refine ⟨6, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e7 : a < h
  · refine ⟨14, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e8 : a < i
  · refine ⟨12, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  by_cases e9 : a < j
  · refine ⟨28, by decide, ?_⟩
    norm_num [Nat.testBit_eq_decide_div_mod_eq]
    omega
  refine ⟨24, by decide, ?_⟩
  norm_num [Nat.testBit_eq_decide_div_mod_eq]
  omega

variable {L : Finset (Finset Plane)} {C : Anch.Circle L} (A : Anchors C)

lemma mask_ex (x : Plane) : ∃ w ∈ anchors, ∀ i : ℕ,
    w.testBit (i%5) = inside C (A.A i) x := by
  have e (i : ℤ) := A.lap_order i x
  have t3 : C.lap (C.f (A.A (-2))) x = C.lap (C.f (A.A 3)) x - 1 := by
    rw [show (3:ℤ) = -2 + 5 from rfl,A.turn,C.f_turn,C.lap_turn]; omega
  have t4 : C.lap (C.f (A.A (-1))) x = C.lap (C.f (A.A 4)) x - 1 := by
    rw [show (4:ℤ) = -1 + 5 from rfl,A.turn,C.f_turn,C.lap_turn]; omega
  have t0 : C.lap (A.A 5) x = C.lap (A.A 0) x + 1 := by
    rw [show (5:ℤ) = 0 + 5 from rfl,A.turn,C.lap_turn]
  obtain ⟨w,hw,B⟩ := ten (e 0).1 (e 0).2 (e 1).1 (e 1).2 (e 2).1 (e 2).2
    (e 3).1 (e 3).2 (e 4).1 ((e 4).2.trans_eq t0)
  change w.testBit 0 = inside C (A.A 0) x ∧ w.testBit 1 = inside C (A.A 1) x ∧
    w.testBit 2 = inside C (A.A 2) x ∧
    w.testBit 3 = decide (C.lap (C.f (A.A (-2))) x+1 = C.lap (A.A 3) x+1) ∧
    w.testBit 4 = decide (C.lap (C.f (A.A (-1))) x+1 = C.lap (A.A 4) x+1) at B
  rw [t3,t4,sub_add_cancel,sub_add_cancel] at B
  obtain ⟨b0,b1,b2,b3,b4⟩ := B
  refine ⟨w,hw,?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases l : i < 5
    · interval_cases i
      · exact b0
      · exact b1
      · exact b2
      · exact b3
      · exact b4
    have u := ih (i-5) (by omega)
    rw [show (i:ℤ) = ↑(i-5 : ℕ) + 5 by omega,A.turn,bit_turn,
      show i%5 = (i-5)%5 by omega]
    exact u

lemma monoA : Monotone A.A := by
  exact (strictMono_int_of_lt_succ A.lt_next).monotone
lemma next_le (j : ℤ) : A.A (j+1) ≤ C.f (A.A j) := by
  have e := A.ov (j+2)
  rw [add_sub_cancel_right] at e
  exact (monoA A (show j+1 ≤ j+2 by omega)).trans e
end
end P.Cert


namespace P.Cert
open W Anch
noncomputable section
set_option maxHeartbeats 1200000

variable {L : Finset (Finset Plane)} {C : Anch.Circle L} (A : Anchors C)
def idx (r : ℕ) (i : ℕ) : ℤ := (cut r : ℤ) + i

def Located (r : ℕ) (x : ℝ) (i : ℕ) :=
  i < 5 ∧ A.A (idx r i) ≤ x ∧ x < A.A (idx r i + 1)

lemma locations (r : ℕ) :
    ∃ z : ℝ → ℕ, ∀ x : ℝ, A.A (cut r) ≤ x → x < A.A (cut r)+65 → Located A r x (z x) := by
  have f (x : ℝ) : ∃ i, A.A (cut r) ≤ x → x < A.A (cut r)+65 → Located A r x i := by
    by_cases h0 : x < A.A ((cut r:ℤ)+1)
    · exact ⟨0,fun a _ => ⟨by decide,by simpa [idx] using a,by simpa [idx] using h0⟩⟩
    by_cases h1 : x < A.A ((cut r:ℤ)+2)
    · exact ⟨1,fun _ _ => ⟨by decide,by simpa [idx] using le_of_not_gt h0,by
        rw [idx,show (cut r:ℤ)+(↑(1:ℕ):ℤ)+1 = (cut r:ℤ)+2 by omega]; exact h1⟩⟩
    by_cases h2 : x < A.A ((cut r:ℤ)+3)
    · exact ⟨2,fun _ _ => ⟨by decide,by simpa [idx] using le_of_not_gt h1,by
        rw [idx,show (cut r:ℤ)+(↑(2:ℕ):ℤ)+1 = (cut r:ℤ)+3 by omega]; exact h2⟩⟩
    by_cases h3 : x < A.A ((cut r:ℤ)+4)
    · exact ⟨3,fun _ _ => ⟨by decide,by simpa [idx] using le_of_not_gt h2,by
        rw [idx,show (cut r:ℤ)+(↑(3:ℕ):ℤ)+1 = (cut r:ℤ)+4 by omega]; exact h3⟩⟩
    exact ⟨4,fun _ k => ⟨by decide,by simpa [idx] using le_of_not_gt h3,by
      rw [idx,show (cut r:ℤ)+(↑(4:ℕ):ℤ)+1 = (cut r:ℤ)+5 by omega,A.turn]; exact k⟩⟩
  choose z hz using f
  exact ⟨z,hz⟩

structure Placed (r : ℕ) (s : Word) (y : K → ℝ) : Prop where
  loc : ∀ j, Located A r (y j) (s j)
  order : Monotone y

def Fits (y : K → ℝ) (D : Space) :=
  ∀ (z : Plane) (a k : ℕ) (x : K → Bool),
    (∀ i : ℕ, a.testBit (i%5) = inside C (A.A i) z) →
    Site k (fun j => inside C (y j) z) x → (D a).testBit (12*k) = true

variable {A} {r a : ℕ} {s : Word} {y : K → ℝ}

lemma Placed.ordered (p : Placed A r s y) : Monotone s := by
  intro i j h
  by_contra! e
  have b := monoA A (show idx r (s j)+1 ≤ idx r (s i) by unfold idx; omega)
  exact (p.loc j).2.2.not_ge (b.trans ((p.loc i).2.1.trans (p.order h)))

lemma left_val {z : Plane} (h : ∀ i : ℕ, a.testBit (i%5) = inside C (A.A i) z) (j : K) :
    leftBit r s a j = inside C (A.A (idx r (s j))) z := by
  unfold leftBit idx; rw [h, Nat.cast_add]
lemma right_val {z : Plane} (h : ∀ i : ℕ, a.testBit (i%5) = inside C (A.A i) z) (j : K) :
    rightBit r s a j = inside C (A.A (idx r (s j)+1)) z := by
  unfold rightBit idx; rw [h, Nat.cast_add,Nat.cast_add,Nat.cast_one]

lemma Placed.first (p : Placed A r s y) : Fits A y (initial r s) := by
  intro z a k x h b
  apply b.initial
  constructor
  · intro j
    rw [left_val h,right_val h]
    exact middle z (p.loc j).2.1 (p.loc j).2.2.le (next_le A _)
  · intro j e
    rw [left_val h]
    intro eq
    have hv : A.A (idx r (s j)) ≤ y (prev j) := by rw [← e]; exact (p.loc _).2.1
    have hy := p.order (show prev j ≤ j by change j.val-1 ≤ j.val; omega)
    exact middle z hv hy ((p.loc j).2.2.le.trans (next_le A _)) eq.symm

lemma Placed.branch (p : Placed A r s y) {D : Space} (d : Fits A y D)
    (i j : K) (hij : s i < s j) :
    Fits A y (narrow r s i j (decide (C.f (y i) ≤ y j)) D) := by
  intro z a k x h b
  apply b.narrow _ (d z a k x h b)
  intro e _
  rw [left_val h,right_val h] at e
  simp only [right_val h]
  have l : A.A (idx r (s i) + 1) ≤ y j :=
    (monoA A (by unfold idx; omega : idx r (s i) + 1 ≤ idx r (s j))).trans (p.loc j).2.1
  have u : y j ≤ A.A (idx r (s i)) + 65 := by
    rw [← A.turn]
    exact (p.loc j).2.2.le.trans (monoA A (by have := (p.loc j).1; unfold idx; omega))
  exact comparison z (p.loc i).2.1 (p.loc i).2.2.le (next_le A _) l u e

end
end P.Cert


namespace P.Cert
open W Anch Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {L : Finset (Finset Plane)} {C : Anch.Circle L} {A : Anchors C}
  {r n : ℕ} {s : Word} {y : K → ℝ} {t : Tri 7}

lemma Placed.get_dual (p : Placed A r s y) {q : Ticket} (h : inspect r s q = true)
    (m : (targetCols r s).testBit n = true) :
    ∃ D w us, Fits A y D ∧ checkMass r s w ∧ passSites D w us ∧ (eachCol us oddIn).testBit n = true := by
  have u : (coverCols r s q (initial r s)).testBit n = true := by
    have e := congrArg (fun a : ℕ => a.testBit n) (beq_iff_eq.mp h)
    rw [Nat.testBit_and,m,Bool.true_and] at e
    exact e
  clear h m
  generalize d : initial r s = D at u
  have d' : Fits A y D := d ▸ p.first
  clear d
  induction q generalizing D with
  | stop => simp [coverCols] at u
  | useD w us tail ih =>
    rw [coverCols,Nat.testBit_or,Bool.or_eq_true] at u
    rcases u with u | u
    · split at u
      · next e =>
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
        exact ⟨D,w,us,d',a,b,u⟩
      · simp at u
    · exact ih _ u d'
  | fork i j l r' il ir =>
    rw [coverCols] at u
    split at u
    · next e =>
      rw [Nat.testBit_and,Bool.and_eq_true] at u
      have z := p.branch d' i j e
      cases h : decide (C.f (y i) ≤ y j) <;> rw [h] at z
      · exact il _ u.1 z
      · exact ir _ u.2 z
    · simp at u

lemma extra_idx (p q : ℝ) (r : ℕ) (s : Word) (j : K) :
    exc p q (idx r (s j)+1+2) = extra p q (nextAt r s j) := by
  unfold exc extra
  rw [show (idx r (s j) + 1 + 2) % 5 = (↑(nextAt r s j) : ℤ) by
        unfold nextAt idx; rw [Int.natCast_emod]; push_cast; ring_nf]
  split_ifs <;> first | rfl | omega
lemma extra_anchor (p q : ℝ) (j : H) : exc p q j.val = extra p q j.val := by
  unfold exc extra
  have hj := j.isLt
  split_ifs <;> first | rfl | omega

open Classical in
lemma point_bound {D : Space} {w : ℕ} {us : List ℕ}
    (d : Fits A y D) (g : Graph n t) (b : passSites D w us = true)
    (u : (eachCol us oddIn).testBit n = true) (S : K → Finset Plane)
    (cap : ∀ j, C.Cap (S j) (y j))
    (v : ∀ i j k, ∀ x ∈ hull (S i), x ∈ hull (S j) → x ∈ hull (S k) → t i j k = 0)
    (z : Plane) :
    ∑ i, (wt w i : ℝ) * ind (hull (S i)) z ≤
      ∑ i, (cp w i : ℝ) * ((C.lap (C.f (y i)) z : ℝ) - C.lap (y i) z) +
      ∑ j : H, (an w j : ℝ) * ((C.lap (C.f (A.A j.val)) z : ℝ) - C.lap (A.A j.val) z) +
      ((ct w : ℝ)-64) := by
  obtain ⟨a,ha,e⟩ := mask_ex A z
  let x (i : K) := decide (z ∈ hull (S i))
  have v' : Cert.Compatible x t :=
    fun i j k a b c => v i j k z (of_decide_eq_true a) (of_decide_eq_true b) (of_decide_eq_true c)
  obtain ⟨k,h⟩ := site_ex (fun i => inside C (y i) z) x (fun i hx =>
    decide_eq_true (cap i z (of_decide_eq_true hx)))
  have y' := h.bound g v' ha (d z a k x e h) b u
  have i1 (j : K) : ((x j).toNat : ℝ) = ind (hull (S j)) z := by
    unfold ind x; split <;> simp_all only [decide_true,decide_false,Bool.toNat_true,Bool.toNat_false,
      Nat.cast_one,Nat.cast_zero]
  have i2 (j : H) : a.testBit j.val = inside C (A.A j.val) z := by
    simpa only [Nat.mod_eq_of_lt j.isLt] using e j.val
  rw [s7_eq,s7_eq,aw,s5_eq] at y'
  have q := (Nat.cast_le (α:=ℝ)).mpr y'
  push_cast at q
  simp only [i1,i2,bit_real] at q
  linarith only [q]

lemma Placed.exclude (p : Placed A r s y) (R : Region r A.u A.p A.q)
    (T : Complete r) (g : Graph n t) (m : (targetCols r s).testBit n = true)
    (S : K → Finset Plane) (hS : ∀ i, S i ∈ L) (cap : ∀ j, C.Cap (S j) (y j))
    (v : ∀ i j k, ∀ x ∈ hull (S i), x ∈ hull (S j) → x ∈ hull (S k) → t i j k = 0) : False := by
  obtain ⟨q,h⟩ := T s (fun j => (p.loc j).1) p.ordered
  obtain ⟨D,w,us,d,a,b,u⟩ := p.get_dual h m
  obtain ⟨hw,cost⟩ := R.cost a
  have pos : ∃ j, 0 < (wt w j : ℝ) := by
    rw [total7] at hw
    by_contra! e
    exact hw.not_ge (sum_nonpos fun j _ => e j)
  have l := A.dual S hS y (fun j => idx r (s j)+1)
    (fun j => by rw [add_sub_cancel_right]; exact (p.loc j).2.1) (fun j => (p.loc j).2.2.le)
    (fun j => wt w j) (fun j => cp w j) (fun j => Nat.cast_nonneg _) pos
    (fun j => Nat.cast_nonneg _) (fun j => j.val) (fun j => an w j) ((ct w : ℝ)-64)
    (point_bound d g b u S cap v)
  rw [total7] at cost
  simp only [extra_idx,extra_anchor] at l
  exact cost.not_gt l

end
end P.Cert



namespace P.Cert
open W Anch Finset
noncomputable section
set_option maxHeartbeats 1800000

lemma table {r : ℕ} (h : r ∈ [1,2,6,7]) : Complete r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact complete1
  · exact complete2
  · exact complete6
  · exact complete7

lemma size_bound (L : Finset (Finset Plane)) : ∃ M : ℝ, 0 < M ∧
    ∀ S ∈ L, ∀ x ∈ S, ∀ j, |x j| ≤ M/4 := by
  let B (s : Finset Plane) := ∑ x ∈ s, ‖x‖
  have b (s) : 0 ≤ B s := by unfold B; positivity
  let R := ∑ s ∈ L, B s
  have h : 0 ≤ R := sum_nonneg fun s _ => b s
  refine ⟨4*(R+1),by positivity,?_⟩
  intro s hs x hx j
  have v : B s ≤ R := single_le_sum (f:=B) (fun s _ => b s) hs
  have w : ‖x‖ ≤ B s := single_le_sum (f:=fun x => ‖x‖) (fun x _ => norm_nonneg _) hx
  linarith [abs_co x j]

lemma pierce : Anch.Pierce := by
  classical
  rintro L C ⟨A⟩
  by_contra no
  have fail (a b c : Plane) :
      ∃ i : (↑L : Type), a ∉ hull i.val ∧ b ∉ hull i.val ∧ c ∉ hull i.val := by
    by_contra! h
    apply no
    refine ⟨{a,b,c},Finset.card_le_three,?_⟩
    intro S hS
    by_cases e : a ∈ hull S
    · exact ⟨a,by simp,e⟩
    by_cases f : b ∈ hull S
    · exact ⟨b,by simp,f⟩
    exact ⟨c,by simp,h ⟨S,hS⟩ e f⟩
  obtain ⟨r,hr,R⟩ := select_region A.u_pos.le A.p_nonneg A.q_nonneg
    (by linarith [A.u_lt]) (by linarith [A.p_le]) (by linarith [A.q_le])
  obtain ⟨M,hM,bd⟩ := size_bound L
  obtain ⟨z,hz⟩ := locations A r
  let start (i : (↑L : Type)) := rep (A.A (cut r)) (C.start i.val)
  obtain ⟨w,hord,m,diag,_,v,h⟩ := W.lemmaW (fun i : (↑L : Type) => i.val)
    fail hM (fun i => bd i.val i.property) start (adjust r z)
  obtain ⟨n,g⟩ := graph_ex m diag
  have mark := support_ok g z _ r h
  have placed : Placed A r (z ∘ start ∘ w) (start ∘ w) := by
    refine ⟨fun j => ?_,hord⟩
    obtain ⟨a,b,_⟩ := A.place (w j).property (cut r)
    exact hz _ a b
  exact placed.exclude R (table hr) g mark (fun j => (w j).val) (fun j => (w j).property)
    (fun j => (A.place (w j).property (cut r)).2.2) v

end
end P.Cert

namespace P
theorem main : Target := by
  exact Anch.interface Cert.pierce
end P

end WeakNets.FourUpper
