import Mathlib
import WeakNets.NoLog.Statement

namespace WeakNets.NoLog

-- ===== Base =====
namespace P
open Classical Finset
noncomputable section

set_option linter.all false
set_option maxHeartbeats 1000000

/-! ## Vertical slices, the weighted picking rule, and the quadratic bound -/

lemma interp {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ u*a+v*c = b := by
  rcases (h.trans k).eq_or_lt with he|hlt
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by linarith⟩
  have hd : 0 < c-a := by linarith
  refine ⟨(c-b)/(c-a), (b-a)/(c-a), div_nonneg (by linarith) hd.le,
    div_nonneg (by linarith) hd.le, ?_, ?_⟩ <;> field_simp <;> ring

lemma vertical_mem {C : Set Plane} (hc : Convex ℝ C) {p q r : Plane}
    (hp : p ∈ C) (hr : r ∈ C) (h1 : p 0 = q 0) (h2 : r 0 = q 0)
    (h3 : p 1 ≤ q 1) (h4 : q 1 ≤ r 1) : q ∈ C := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := interp h3 h4
  have eq : u • p + v • r = q := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change u * p 0 + v * r 0 = q 0
      rw [h1,h2,← add_mul,hs,one_mul]
    · exact he
  exact eq ▸ hc hp hr hu hv hs

/-- Weighted one-dimensional transversal. Indices can coincide geometrically. -/
lemma pick {ι : Type*} (s : Finset ι) (z : ι → Plane) (w : ι → ℝ)
    (a X : ℝ) (hx : 0 < X) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : ∀ i ∈ s, z i 0 = a) :
    ∃ Q : Finset Plane, (Q.card : ℝ) * X ≤ ∑ i ∈ s, w i ∧
      ∀ C : Set Plane, Convex ℝ C → X ≤ ∑ i ∈ s with z i ∈ C, w i →
        ∃ p ∈ Q, p ∈ C := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    let L (i : ι) := s.filter (fun j => z j 1 ≤ z i 1)
    let A := s.filter (fun i => X ≤ ∑ j ∈ L i, w j)
    have max_pt (C : Set Plane) (h : X ≤ ∑ i ∈ s with z i ∈ C, w i) :
        ∃ i ∈ A, z i ∈ C := by
      have hn : (s.filter (fun i => z i ∈ C)).Nonempty := by
        by_contra! h0
        simp [h0] at h
        linarith
      obtain ⟨i,hi,hi'⟩ := exists_max_image _ (fun i => z i 1) hn
      refine ⟨i, mem_filter.mpr ⟨(mem_filter.mp hi).1, h.trans ?_⟩, (mem_filter.mp hi).2⟩
      apply sum_le_sum_of_subset_of_nonneg
      · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, hi' j hj⟩
      · exact fun j hj _ => hw j (mem_filter.mp hj).1
    by_cases hA : A.Nonempty
    · obtain ⟨i,hi,hi'⟩ := exists_min_image _ (fun i => z i 1) hA
      obtain ⟨his,hX⟩ := mem_filter.mp hi
      have hl : L i ⊆ s := filter_subset _ _
      have lt := sdiff_ssubset hl ⟨i,mem_filter.mpr ⟨his,le_rfl⟩⟩
      obtain ⟨Q,hQ,H⟩ := ih _ lt (fun j hj => hw j (lt.1 hj)) (fun j hj => hz j (lt.1 hj))
      refine ⟨insert (z i) Q, ?_, ?_⟩
      · have hv : ((insert (z i) Q).card : ℝ) ≤ Q.card + 1 := by
          exact_mod_cast card_insert_le (z i) Q
        have e := sum_sdiff (f := w) hl
        nlinarith
      intro C hc h
      obtain ⟨j,hj,hc'⟩ := max_pt C h
      by_cases ht : ∃ t ∈ L i, z t ∈ C
      · obtain ⟨t,ht,htc⟩ := ht
        exact ⟨z i, mem_insert_self .., vertical_mem hc htc hc'
          ((hz t (mem_filter.mp ht).1).trans (hz i his).symm)
          ((hz j (mem_filter.mp hj).1).trans (hz i his).symm)
          (mem_filter.mp ht).2 (hi' j hj)⟩
      have eq : (s \ L i).filter (fun t => z t ∈ C) = s.filter (fun t => z t ∈ C) := by
        ext t
        simp only [mem_filter, mem_sdiff]
        grind
      obtain ⟨p,hp,hpc⟩ := H C hc (by rw [eq]; exact h)
      exact ⟨p,mem_insert_of_mem hp,hpc⟩
    · refine ⟨∅, by simpa using sum_nonneg hw, fun C _ h => ?_⟩
      obtain ⟨i,hi,_⟩ := max_pt C h
      exact (hA ⟨i,hi⟩).elim

lemma by_rank {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (s : Finset ι) (n : ℕ) (h : n ≤ s.card) :
    ∃ A B : Finset ι, A ∪ B = s ∧ Disjoint A B ∧ A.card = n ∧
      ∀ u ∈ A, ∀ v ∈ B, f u ≤ f v := by
  induction n generalizing s with
  | zero => exact ⟨∅,s,by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hmin⟩ := exists_min_image s f (card_pos.mp (by omega))
    obtain ⟨A,B,he,hd,hn,hab⟩ := ih (s.erase u) (by rw [card_erase_of_mem hu]; omega)
    have hx : u ∉ A ∧ u ∉ B := by
      have : u ∉ A ∪ B := by rw [he]; simp
      simpa using this
    refine ⟨insert u A, B, by rw [insert_union,he,insert_erase hu],
      by simp [hx.2,hd], by rw [card_insert_of_notMem hx.1,hn], ?_⟩
    intro x hx' v hv
    rcases mem_insert.mp hx' with rfl|hA
    · exact hmin v (mem_of_mem_erase (he ▸ (mem_union_right A hv) : v ∈ s.erase x))
    · exact hab x hA v hv

lemma split (s : Finset Plane) (hne : s.Nonempty) :
    ∃ (A B : Finset Plane) (p : Plane), s = insert p (A ∪ B) ∧
      2*A.card ≤ s.card ∧ 2*B.card ≤ s.card ∧
      (∀ x ∈ A, x 0 ≤ p 0) ∧ ∀ x ∈ B, p 0 ≤ x 0 := by
  obtain ⟨A,D,he,hd,hn,ha⟩ := by_rank (fun x : Plane => x 0) s (s.card/2) (by omega)
  have he' := card_union_of_disjoint hd
  rw [he] at he'
  have hp := hne.card_pos
  obtain ⟨p,hp',hmin⟩ := exists_min_image D (fun x : Plane => x 0) (card_pos.mp (by omega))
  exact ⟨A, D.erase p, p, by rw [← union_insert,insert_erase hp',he], by omega,
    by rw [card_erase_of_mem hp']; omega, fun x hx => ha x hx p hp',
    fun x hx => hmin x (mem_of_mem_erase hx)⟩

lemma cross_exists (a : ℝ) (p q : Plane) (hp : p 0 ≤ a) (hq : a ≤ q 0) :
    ∃ r : Plane, r 0 = a ∧
      ∀ C : Set Plane, Convex ℝ C → p ∈ C → q ∈ C → r ∈ C := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := interp hp hq
  exact ⟨u • p + v • q, he, fun _ hc h k => hc h k hu hv hs⟩

def mass (s : Finset Plane) (C : Set Plane) : ℝ := (s.filter (· ∈ C)).card

def Net (s : Finset Plane) (m b : ℝ) : Prop :=
  ∃ Q : Finset Plane, (Q.card : ℝ) ≤ b ∧
    ∀ C : Set Plane, Convex ℝ C → m < mass s C → ∃ q ∈ Q, q ∈ C

lemma mass_le (s : Finset Plane) (C : Set Plane) : mass s C ≤ s.card := by
  unfold mass
  exact_mod_cast card_filter_le _ _

lemma Net.mono {s : Finset Plane} {m b m' b' : ℝ}
    (h : Net s m b) (hm : m ≤ m') (hb : b ≤ b') : Net s m' b' := by
  obtain ⟨Q,hQ,H⟩ := h
  exact ⟨Q,hQ.trans hb,fun C hc h => H C hc (hm.trans_lt h)⟩

lemma Net.trivial {s : Finset Plane} {m b : ℝ}
    (hm : (s.card : ℝ) ≤ m) (hb : 0 ≤ b) : Net s m b := by
  exact ⟨∅, by simpa using hb, fun C _ h => ((mass_le s C).trans hm |>.not_gt h).elim⟩

lemma Net.self {s : Finset Plane} {m b : ℝ}
    (hm : 0 ≤ m) (hb : (s.card : ℝ) ≤ b) : Net s m b := by
  refine ⟨s,hb,fun C _ h => ?_⟩
  have h' := hm.trans_lt h
  unfold mass at h'
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp h')
  exact ⟨p,mem_filter.mp hp⟩

lemma cross_net {A B : Finset Plane} {a X : ℝ}
    (ha : ∀ p ∈ A, p 0 ≤ a) (hb : ∀ q ∈ B, a ≤ q 0) (hx : 0 < X) :
    ∃ Q : Finset Plane, (Q.card : ℝ) * X ≤ A.card * (B.card : ℝ) ∧
      ∀ C : Set Plane, Convex ℝ C → X ≤ mass A C * mass B C →
        ∃ p ∈ Q, p ∈ C := by
  have ex : ∀ i ∈ A ×ˢ B, ∃ p : Plane, p 0 = a ∧
      ∀ C : Set Plane, Convex ℝ C → i.1 ∈ C → i.2 ∈ C → p ∈ C :=
    fun i hi => cross_exists a _ _ (ha _ (mem_product.mp hi).1) (hb _ (mem_product.mp hi).2)
  choose! z hz hC using ex
  obtain ⟨Q,hQ,H⟩ := pick (A ×ˢ B) z (fun _ => 1) a X hx (by simp) hz
  refine ⟨Q, by simpa [card_product] using hQ, fun C hc h => H C hc (h.trans ?_)⟩
  have hs : (A.filter (· ∈ C)) ×ˢ (B.filter (· ∈ C)) ⊆
      (A ×ˢ B).filter (fun i => z i ∈ C) := by
    intro i hi
    obtain ⟨ha',hb'⟩ := mem_product.mp hi
    have hi' := mem_product.mpr ⟨(mem_filter.mp ha').1,(mem_filter.mp hb').1⟩
    exact mem_filter.mpr ⟨hi',hC _ hi' C hc (mem_filter.mp ha').2 (mem_filter.mp hb').2⟩
  have he := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
  simpa [mass,card_product] using he

lemma union_cost (s t : Finset Plane) :
    ((s ∪ t).card : ℝ) ≤ s.card + (t.card : ℝ) := by
  exact_mod_cast card_union_le s t

lemma halving {s A B : Finset Plane} {p : Plane} {m b : ℝ}
    (hm : 0 < m) (hs : s = insert p (A ∪ B))
    (ha : ∀ u ∈ A, u 0 ≤ p 0) (hb : ∀ u ∈ B, p 0 ≤ u 0)
    (na : Net A (0.8478 * m) b) (nb : Net B (0.8478 * m) b) :
    Net s m (2*b + 1 + A.card * (B.card : ℝ) / (0.8478*0.1522*m^2)) := by
  obtain ⟨R,hR,HR⟩ := na
  obtain ⟨S,hS,HS⟩ := nb
  obtain ⟨T,hT,HT⟩ := cross_net (X := 0.8478*0.1522*m^2) ha hb (by positivity)
  refine ⟨insert p (R ∪ S ∪ T), ?_, ?_⟩
  · have h1 : ((insert p (R ∪ S ∪ T)).card : ℝ) ≤ (R ∪ S ∪ T).card + (1:ℝ) := by
      exact_mod_cast card_insert_le _ _
    linarith only [h1, union_cost R S, union_cost (R ∪ S) T, hR, hS,
      (le_div_iff₀ (by positivity : 0 < 0.8478*0.1522*m^2)).mpr hT]
  intro C hc h
  by_cases hp : p ∈ C
  · exact ⟨p,mem_insert_self ..,hp⟩
  by_cases hA : 0.8478*m < mass A C
  · obtain ⟨q,hq,hqc⟩ := HR C hc hA
    exact ⟨q, mem_insert_of_mem (mem_union_left _ (mem_union_left _ hq)), hqc⟩
  by_cases hB : 0.8478*m < mass B C
  · obtain ⟨q,hq,hqc⟩ := HS C hc hB
    exact ⟨q, mem_insert_of_mem (mem_union_left _ (mem_union_right _ hq)), hqc⟩
  have hsum : m < mass A C + mass B C := by
    apply h.trans_le
    unfold mass
    rw [hs,filter_insert, if_neg hp,filter_union]
    apply union_cost
  have hv : 0.8478*0.1522*m^2 ≤ mass A C * mass B C := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hA))
      (sub_nonneg.mpr (le_of_not_gt hB)), mul_lt_mul_of_pos_left hsum hm]
  obtain ⟨q,hq,hqc⟩ := HT C hc hv
  exact ⟨q, mem_insert_of_mem (mem_union_right _ hq), hqc⟩

lemma half_budget (n x y m : ℝ) (hm : 0 < m) (hn : m ≤ n)
    (hx : 2*x ≤ n) (hy : 2*y ≤ n) (hy' : 0 ≤ y) :
    2 * max 0 (6.36563 * ((n/2)/(0.8478*m))^2 - 1) + 1 +
      x*y/(0.8478*0.1522*m^2) ≤ 6.36563 * (n/m)^2 - 1 := by
  have hh : 4*(x*y) ≤ n^2 := by
    nlinarith only [mul_le_mul hx hy (by positivity) (hm.le.trans hn)]
  have hh' : m^2 ≤ n^2 := by gcongr
  rcases max_choice (0:ℝ) (6.36563 * ((n/2)/(0.8478*m))^2 - 1) with h|h <;>
    rw [h] <;> field_simp <;> nlinarith only [hh,hh',sq_nonneg m]

theorem quadratic (s : Finset Plane) (m : ℝ) (hm : 0 < m) :
    Net s m (max 0 (6.36563*(s.card/m)^2 - 1)) := by
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases h : (s.card : ℝ) ≤ m
    · exact Net.trivial h (le_max_left ..)
    have hn := lt_of_not_ge h
    have hp := Nat.cast_pos.mp (hm.trans hn)
    obtain ⟨A,B,p,he,ha,hb,hl,hr⟩ := split s (card_pos.mp hp)
    have hA : A ⊆ s := by rw [he]; exact fun x hx => mem_insert_of_mem (mem_union_left _ hx)
    have hB : B ⊆ s := by rw [he]; exact fun x hx => mem_insert_of_mem (mem_union_right _ hx)
    have recu (D : Finset Plane) (hd : D ⊆ s) (hd' : 2*D.card ≤ s.card) :
        Net D (0.8478*m) (max 0 (6.36563*((s.card/2)/(0.8478*m))^2 - 1)) := by
      refine (ih D (Finset.ssubset_iff_subset_ne.mpr ⟨hd,fun e => by subst D; omega⟩)
        _ (by positivity)).mono le_rfl ?_
      have : (D.card : ℝ) ≤ s.card/2 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
        exact_mod_cast hd'
      gcongr
    exact (halving hm he hl hr (recu _ hA ha) (recu _ hB hb)).mono le_rfl
      ((half_budget _ _ _ _ hm hn.le (by exact_mod_cast ha) (by exact_mod_cast hb)
        (Nat.cast_nonneg _)).trans (le_max_right ..))

theorem works_quadratic (k : ℕ) (e : ℝ) (he : 0 < e) (hk : 6.36563 ≤ (k+1:ℝ)*e^2) :
    Works k e := by
  intro s
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨∅, by simp, by simp⟩
  have hp : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  obtain ⟨Q,hQ,H⟩ := quadratic s (e*s.card) (by positivity)
  refine ⟨Q, Nat.cast_le (α := ℝ) |>.mp (hQ.trans ?_), H⟩
  refine max_le (Nat.cast_nonneg _) ?_
  field_simp
  linarith

/-! ## Finite harmonic estimates and slope weights -/

section Counting
variable {ι α : Type*}
def num (A : Finset ι) : ℝ := A.card

lemma nnonneg (A : Finset ι) : 0 ≤ num A := Nat.cast_nonneg _
lemma nmono {s t : Finset ι} (h : s ⊆ t) : num s ≤ num t :=
  Nat.cast_le.mpr (card_le_card h)

lemma nprod (s : Finset ι) (t : Finset α) : num (s ×ˢ t) = num s * num t := by
  simp [num]

lemma nsum {s : Finset ι} (f : ι → ℝ) (b : ℝ) (h : ∀ i ∈ s, f i ≤ b) :
    ∑ i ∈ s, f i ≤ num s * b := by simpa [num] using sum_le_card_nsmul s f b h

lemma sum_sub {s t : Finset ι} {f : ι → ℝ} (h : s ⊆ t) (hf : ∀ i ∈ t, 0 ≤ f i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hf i hi)

lemma nfilter (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    num (s.filter p) = ∑ i ∈ s, if p i then (1:ℝ) else 0 := by
  rw [← sum_filter]; simp [num]

lemma nsplit (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    num (s.filter p) + num (s.filter (fun i => ¬p i)) = num s := by
  unfold num
  exact_mod_cast card_filter_add_card_filter_not p

lemma nunion [DecidableEq ι] (s t : Finset ι) : num (s ∪ t) ≤ num s + num t :=
  by unfold num; exact_mod_cast card_union_le _ _

lemma nbiUnion [DecidableEq α] (s : Finset ι) (f : ι → Finset α) :
    num (s.biUnion f) ≤ ∑ i ∈ s, num (f i) := by
  unfold num
  exact_mod_cast card_biUnion_le

lemma harmonic_aux (s : Finset ι) (a D : ι → ℝ) (L U Y : ℝ)
    (hL : 0 < L) (hU : L ≤ U) (hY : 0 ≤ Y)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hD : ∀ i ∈ s, L ≤ D i ∧ D i ≤ U)
    (h : ∀ i ∈ s, (∑ j ∈ s with D i ≤ D j, a j) * D i ≤ Y) :
    ∑ i ∈ s, a i * (D i - L) ≤ Y * (Real.log U - Real.log L) := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty]
      exact mul_nonneg hY (sub_nonneg.mpr (Real.log_le_log hL hU))
    obtain ⟨i,hi,hm⟩ := exists_min_image s D hs
    have hd := hL.trans_le (hD i hi).1
    have hrec := ih (s.erase i) (erase_ssubset hi) (D i) hd (hD i hi).2
      (fun j hj => ha j (mem_of_mem_erase hj))
      (fun j hj => ⟨hm j (mem_of_mem_erase hj), (hD j (mem_of_mem_erase hj)).2⟩)
      (by
        intro j hj
        apply le_trans _ (h j (mem_of_mem_erase hj))
        apply mul_le_mul_of_nonneg_right _ (hL.le.trans (hD j (mem_of_mem_erase hj)).1)
        exact sum_sub (filter_subset_filter _ (erase_subset ..)) (fun k hk => ha k (mem_filter.mp hk).1))
    have hcap := h i hi
    rw [filter_eq_self.mpr hm] at hcap
    have hlog : 1 - L / D i ≤ Real.log (D i) - Real.log L := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hL hd)
      rw [Real.log_div hL.ne' hd.ne'] at h1
      linarith
    have hstep : (∑ j ∈ s, a j) * (D i - L) ≤ Y * (Real.log (D i) - Real.log L) := by
      calc
        _ = ((∑ j ∈ s, a j) * D i) * (1 - L / D i) := by field_simp
        _ ≤ _ := mul_le_mul hcap hlog
          (sub_nonneg.mpr ((div_le_one hd).mpr (hD i hi).1)) hY
    calc
      _ = (∑ j ∈ s.erase i, a j * (D j - D i)) + (∑ j ∈ s, a j) * (D i - L) := by
        have e := sum_erase_add s (fun j => a j * (D j - D i)) hi
        simp only [sub_self, mul_zero, add_zero] at e
        rw [e,sum_mul,← sum_add_distrib]
        exact sum_congr rfl (fun j _ => by ring)
      _ ≤ _ := by linarith only [hrec,hstep]

lemma harmonic (s : Finset ι) (a D : ι → ℝ) (L U Y : ℝ)
    (hL : 0 < L) (hU : L ≤ U) (hY : 0 ≤ Y)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hD : ∀ i ∈ s, L ≤ D i ∧ D i ≤ U)
    (h : ∀ i ∈ s, (∑ j ∈ s with D i ≤ D j, a j) * D i ≤ Y) :
    ∑ i ∈ s, a i * D i ≤ Y * (1 + Real.log (U/L)) := by
  have h1 := harmonic_aux s a D L U Y hL hU hY ha hD h
  have h2 : (∑ i ∈ s, a i) * L ≤ Y := by
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using hY
    obtain ⟨i,hi,hm⟩ := exists_min_image s D hs
    have hcap := h i hi
    rw [filter_eq_self.mpr hm] at hcap
    exact (mul_le_mul_of_nonneg_left (hD i hi).1 (sum_nonneg ha)).trans hcap
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h1
  rw [Real.log_div (hL.trans_le hU).ne' hL.ne']
  linarith

lemma harmonic_count (s : Finset ι) (D : ι → ℝ) (L U : ℝ)
    (hL : 0 < L) (hU : L ≤ U)
    (hD : ∀ i ∈ s, L ≤ D i ∧ D i ≤ U)
    (h : ∀ i ∈ s, num (s.filter fun j => D j ≤ D i) ≤ D i) :
    ∑ i ∈ s, (D i)⁻¹ ≤ 1 + Real.log (U/L) := by
  have hp i hi := hL.trans_le (hD i hi).1
  have h1 := harmonic s (fun _ => 1) (fun i => (D i)⁻¹) U⁻¹ L⁻¹ 1
    (by have := hL.trans_le hU; positivity) ((inv_le_inv₀ (hL.trans_le hU) hL).mpr hU)
    (by simp) (by simp)
    (fun i hi => ⟨(inv_le_inv₀ (hL.trans_le hU) (hp i hi)).mpr (hD i hi).2,
      (inv_le_inv₀ (hp i hi) hL).mpr (hD i hi).1⟩)
    (by
      intro i hi
      have eq : (s.filter fun j => (D i)⁻¹ ≤ (D j)⁻¹) =
          s.filter fun j => D j ≤ D i :=
        filter_congr (fun j hj => inv_le_inv₀ (hp i hi) (hp j hj))
      rw [eq,← div_eq_mul_inv,div_le_one (hp i hi)]
      simpa [num] using h i hi)
  simpa [div_eq_mul_inv,mul_comm] using h1

def rankCost (s : Finset ι) (f : ι → ℝ) (H : ℝ) (j : ι) :=
  max H (num (s.filter (fun k => f k ≤ f j)))

def limited (U x : ℝ) := if U⁻¹ ≤ x then x else 0

lemma limited_nn {U x : ℝ} (h : 0 ≤ x) : 0 ≤ limited U x := by
  unfold limited; split <;> simp [h]

lemma limited_mono {U x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y) : limited U x ≤ limited U y := by
  unfold limited
  split_ifs <;> linarith

lemma ranks (s : Finset ι) (f : ι → ℝ) (H U : ℝ) (hh : 0 < H) (hu : H ≤ U) :
    ∑ i ∈ s, limited U (rankCost s f H i)⁻¹ ≤ 1 + Real.log (U/H) := by
  unfold limited
  rw [← sum_filter]
  let A := s.filter fun i => U⁻¹ ≤ (rankCost s f H i)⁻¹
  refine harmonic_count A _ _ _ hh hu (fun i hi => ⟨le_max_left ..,
    (inv_le_inv₀ (hh.trans_le hu) (hh.trans_le (le_max_left ..))).mp (mem_filter.mp hi).2⟩) ?_
  intro i hi
  let t := A.filter (fun j => rankCost s f H j ≤ rankCost s f H i)
  obtain ⟨j,hj,hmax⟩ := exists_max_image t f ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
  apply le_trans _ (mem_filter.mp hj).2
  apply le_trans _ (le_max_right ..)
  exact nmono (fun k hk => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hk).1).1,hmax k hk⟩)

def fee (s : Finset ι) (f : ι → ℝ) (H : ℝ) (v w : ι) : ℝ :=
  (max H (num (s.filter fun z =>
    (f v ≤ f z ∧ f z ≤ f w) ∨ (f w ≤ f z ∧ f z ≤ f v))))⁻¹

lemma fee_nonneg (s : Finset ι) (f : ι → ℝ) (H : ℝ) (v w : ι) :
    0 ≤ fee s f H v w :=
  inv_nonneg.mpr ((nnonneg _).trans (le_max_right ..))

lemma fee_bound (s : Finset ι) (f : ι → ℝ) (H U : ℝ) (hh : 0 < H)
    (hu : H ≤ U) (v : ι) :
    ∑ w ∈ s, limited U (fee s f H v w) ≤ 2 * (1 + Real.log (U/H)) := by
  let a := s.filter (fun i => f v ≤ f i)
  let b := s.filter (fun i => f i < f v)
  let c := s.filter (fun i => f i ≤ f v)
  have ha : ∑ w ∈ a, limited U (fee s f H v w) ≤ 1 + Real.log (U/H) := by
    refine le_trans (sum_le_sum ?_) (ranks a f H U hh hu)
    intro w _
    apply limited_mono (inv_nonneg.mpr (hh.le.trans (le_max_left ..)))
    apply (inv_le_inv₀ (hh.trans_le (le_max_left ..)) (hh.trans_le (le_max_left ..))).mpr
    apply max_le_max le_rfl
    apply nmono
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,.inl ⟨(mem_filter.mp hz).2,hz'⟩⟩
  have hb : ∑ w ∈ b, limited U (fee s f H v w) ≤ 1 + Real.log (U/H) := by
    have bc : b ⊆ c := fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1,(mem_filter.mp hw).2.le⟩
    refine le_trans (sum_sub bc (fun _ _ => limited_nn (fee_nonneg ..))) ?_
    refine le_trans (sum_le_sum ?_)
      (ranks c (fun i => -f i) H U hh hu)
    intro w _
    apply limited_mono (inv_nonneg.mpr (hh.le.trans (le_max_left ..)))
    apply (inv_le_inv₀ (hh.trans_le (le_max_left ..)) (hh.trans_le (le_max_left ..))).mpr
    apply max_le_max le_rfl
    apply nmono
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,.inr ⟨neg_le_neg_iff.mp hz',(mem_filter.mp hz).2⟩⟩
  rw [← sum_filter_add_sum_filter_not s (fun i => f v ≤ f i),two_mul]
  simp only [not_le]
  exact add_le_add ha hb

lemma fee_lower (s : Finset ι) (f : ι → ℝ) (H l r : ℝ) (v w : ι)
    (hv : l ≤ f v ∧ f v ≤ r) (hw : l ≤ f w ∧ f w ≤ r)
    (hh : 0 < H) (h : H ≤ num (s.filter fun z => l ≤ f z ∧ f z ≤ r)) :
    (num (s.filter fun z => l ≤ f z ∧ f z ≤ r))⁻¹ ≤ fee s f H v w := by
  apply (inv_le_inv₀ (hh.trans_le h) (hh.trans_le (le_max_left ..))).mpr
  apply max_le h
  apply nmono
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,by grind⟩

/-! ## Repeated weighted sampling and greedy thinning -/

def misses {n : ℕ} (bad : α → ι → Prop) (R : Fin n → α) (i : ι) :=
  (univ.filter (fun j => bad (R j) i)).card

lemma boost_aux (E : Finset ι) (bad : α → ι → Prop)
    (step : ∀ w : ι → ℕ, (∀ e, 0 < w e) → ∃ a : α,
      (∑ e ∈ E with bad a e, (w e : ℝ)) ≤ 0.4 * ∑ e ∈ E, (w e : ℝ))
    (n : ℕ) (w : ι → ℕ) (hp : ∀ e, 0 < w e) :
    ∃ R : Fin n → α, (∑ e ∈ E, (w e : ℝ)*2^misses bad R e) ≤
      1.4^n * (∑ e ∈ E, (w e : ℝ)) := by
  induction n generalizing w with
  | zero => exact ⟨Fin.elim0, by simp [misses]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := step w hp
    let v := fun e => if bad a e then 2*w e else w e
    obtain ⟨R,hR⟩ := ih v (by intro e; have := hp e; unfold v; split <;> omega)
    have hv : (∑ e ∈ E, (v e : ℝ)) ≤ 1.4 * ∑ e ∈ E, (w e : ℝ) := by
      have hv' : (∑ e ∈ E, (v e : ℝ)) =
          (∑ e ∈ E, (w e : ℝ)) + (∑ e ∈ E with bad a e, (w e : ℝ)) := by
        rw [sum_filter,← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        unfold v
        split <;> push_cast <;> ring
      linarith
    let T : Fin (n+1) → α := Fin.cons a R
    refine ⟨T,?_⟩
    calc
      _ = ∑ e ∈ E, (v e : ℝ)*2^misses bad R e := by
        refine sum_congr rfl (fun e _ => ?_)
        simp only [misses, card_filter, Fin.sum_univ_succ, T, Fin.cons_succ, Fin.cons_zero,
          v, pow_add]
        split <;> simp <;> ring
      _ ≤ _ := hR
      _ ≤ _ := by rw [pow_succ,mul_assoc]; gcongr

lemma boost (E : Finset ι) (bad : α → ι → Prop)
    (step : ∀ w : ι → ℕ, (∀ e, 0 < w e) → ∃ a : α,
      (∑ e ∈ E with bad a e, (w e : ℝ)) ≤ 0.4 * ∑ e ∈ E, (w e : ℝ))
    (n : ℕ) :
    ∃ R : Fin (2*n) → α, num (E.filter fun e => n ≤ misses bad R e) ≤
      Real.exp (-(n:ℝ)/50) * num E := by
  obtain ⟨R,hR⟩ := boost_aux E bad step (2*n) (fun _ => 1) (by simp)
  simp only [Nat.cast_one,one_mul,sum_const,nsmul_eq_mul,mul_one,pow_mul] at hR
  refine ⟨R, ?_⟩
  let A := E.filter fun e => n ≤ misses bad R e
  have h1 : num A * 2^n ≤ (1.4^2)^n * num E := by
    calc
      _ = ∑ _ ∈ A, (2:ℝ)^n := by simp [num]
      _ ≤ ∑ e ∈ A, (2:ℝ)^misses bad R e := sum_le_sum fun e he =>
        pow_le_pow_right₀ (by norm_num) (mem_filter.mp he).2
      _ ≤ _ := (sum_sub (filter_subset _ _) (fun e _ => by positivity)).trans hR
  have h2 : (0.98:ℝ)^n ≤ Real.exp (-(n:ℝ)/50) := by
    rw [show -(n:ℝ)/50 = (n:ℝ)*(-0.02) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-0.02)]) _
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (nnonneg E))
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^n by positivity)
  rw [mul_right_comm ((0.98:ℝ)^n),← mul_pow,show (0.98:ℝ)*2=1.4^2 by norm_num]
  exact h1

lemma markov (s : Finset ι) (f : ι → ℝ) (t : ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    num (s.filter (fun i => t ≤ f i)) * t ≤ ∑ i ∈ s, f i := by
  let A := s.filter (fun i => t ≤ f i)
  calc
    _ = ∑ _ ∈ A, t := by simp [num,A]
    _ ≤ ∑ i ∈ A, f i := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ _ := sum_sub (filter_subset ..) hf

lemma incidence (s : Finset ι) (t : Finset α) (p : ι → α → Prop) :
    ∑ i ∈ s, num (t.filter (p i)) = ∑ j ∈ t, num (s.filter fun i => p i j) := by
  simp only [nfilter]
  rw [sum_comm]

lemma thin (S : Finset ι) (hS : S.Nonempty) (A : Finset α) (p : α → ι → Prop) (q : ℝ)
    (h : ∀ a ∈ A, q * num S ≤ num (S.filter (p a))) (n : ℕ) :
    ∃ Z : Finset ι, Z.card ≤ n ∧ num (A.filter fun a => ∀ i ∈ Z, ¬ p a i) ≤
      Real.exp (-(n:ℝ)*q) * num A := by
  induction n generalizing A with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    let F (i : ι) := A.filter (fun a => p a i)
    have hav : ∑ _ ∈ S, q * num A ≤ ∑ i ∈ S, num (F i) := by
      unfold F
      rw [← incidence]
      apply le_trans _ (sum_le_sum h)
      simp only [sum_const,nsmul_eq_mul,num]
      exact le_of_eq (by ring)
    obtain ⟨i,_,hi⟩ := exists_le_of_sum_le hS hav
    let B := A.filter (fun a => ¬p a i)
    obtain ⟨Z,hZ,hz⟩ := ih B (fun a ha => h a (mem_filter.mp ha).1)
    refine ⟨insert i Z, (card_insert_le ..).trans (by omega), ?_⟩
    have eq : (A.filter fun a => ∀ j ∈ insert i Z, ¬p a j) =
        (B.filter fun a => ∀ j ∈ Z, ¬p a j) := by ext; simp [B,and_assoc]
    have hb : num B ≤ Real.exp (-q) * num A := by
      have he : num (F i) + num B = num A := nsplit A (fun a => p a i)
      nlinarith only [he,hi,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-q)) (nnonneg A)]
    rw [eq,Nat.cast_succ,show -((n:ℝ)+1)*q = -(n:ℝ)*q + -q by ring, Real.exp_add,mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

end Counting

/-! ## Leave-one-out bound for sampling lines with multiplicity -/

/-- A wall is open at the sampled lines. A point on a line belongs to the
cell just above it. -/
def openGap (x y z : ℝ) : Prop := (z ≤ x ∧ z < y) ∨ (x < z ∧ y < z)

section Sample
variable {E I : Type*} {s : ℕ}
def isolated (f : E → ℝ) (x : ℝ) (R : Fin (s+1) → E) (j : Fin (s+1)) : Prop :=
  ∀ k, k ≠ j → openGap x (f (R j)) (f (R k))

lemma two_isolated (f : E → ℝ) (x : ℝ) (R : Fin (s+1) → E) :
    ∑ j, (if isolated f x R j then (1:ℝ) else 0) ≤ 2 := by
  let A := univ.filter (isolated f x R)
  let p := fun j => f (R j) ≤ x
  have one (t : Finset (Fin (s+1))) (ht : t ⊆ A)
      (hp : ∀ i ∈ t, ∀ j ∈ t, p i ↔ p j) : num t ≤ 1 := by
    unfold num
    norm_cast
    apply card_le_one.mpr
    intro i hi j hj
    by_contra h
    have h1 := (mem_filter.mp (ht hi)).2 j (Ne.symm h)
    have h2 := (mem_filter.mp (ht hj)).2 i h
    have h3 := hp i hi j hj
    unfold openGap at h1 h2
    unfold p at h3
    grind
  rw [← nfilter]
  change num A ≤ 2
  rw [← nsplit A p]
  have h1 := one (A.filter p) (filter_subset ..) (fun i hi j hj =>
    iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h2 := one (A.filter fun j => ¬p j) (filter_subset ..) (fun i hi j hj =>
    iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  linarith

def likelihood {n : ℕ} (w : E → ℝ) (R : Fin n → E) : ℝ := ∏ j, w (R j)

lemma iso_symm [Fintype E] (w : E → ℝ) (f : E → ℝ) (x : ℝ) (i j : Fin (s+1)) :
    (∑ R : Fin (s+1) → E, likelihood w R * (if isolated f x R i then 1 else 0)) =
    (∑ R : Fin (s+1) → E, likelihood w R * (if isolated f x R j then 1 else 0)) := by
  let e := Equiv.swap i j
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl E))
  intro R
  have hi : e i = j := Equiv.swap_apply_left ..
  have h : isolated f x R i ↔ isolated f x (R ∘ e.symm) j := by
    subst_vars
    simp only [isolated,Function.comp_apply,← hi,Equiv.symm_apply_apply]
    constructor
    · exact fun H k hk => H _ (by intro h; apply hk; rw [← h,e.apply_symm_apply])
    · intro H k hk
      simpa using H (e k) (e.injective.ne hk)
  have h' : likelihood w (R ∘ e.symm) = likelihood w R :=
    Equiv.prod_comp e.symm (fun k => w (R k))
  change _ = likelihood w (R ∘ e.symm) * (if isolated f x (R ∘ e.symm) j then 1 else 0)
  simp only [h,h']

lemma iso_sum [Fintype E] (s : ℕ) (w : E → ℝ) (hw : ∀ i, 0 < w i) (f : E → ℝ) (x : ℝ) :
    (s+1:ℝ) * (∑ R : Fin (s+1) → E, likelihood w R * (if isolated f x R 0 then 1 else 0))
     ≤ ∑ R : Fin (s+1) → E, likelihood w R * 2 := by
  calc
    _ = ∑ j : Fin (s+1), ∑ R : Fin (s+1) → E, likelihood w R *
        (if isolated f x R j then 1 else 0) := by
      simp_rw [fun j => iso_symm w f x j (0 : Fin (s+1))]
      simp
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun R _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (two_isolated f x R) (prod_pos (fun _ _ => hw _)).le

lemma break_draw [Fintype E] (w : E → ℝ) (g : (Fin (s+1) → E) → ℝ) :
    ∑ R, likelihood w R * g R = ∑ T : Fin s → E, likelihood w T *
      ∑ e, w e * g (Fin.cons e T) := by
  rw [← (Fin.consEquiv (fun _ : Fin (s+1) => E)).sum_comp (fun R => likelihood w R * g R),
    Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [Fin.consEquiv_apply, likelihood, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma iso_cons (f : E → ℝ) (x : ℝ) (T : Fin s → E) (e : E) :
    isolated f x (Fin.cons e T) 0 ↔ ∀ k, openGap x (f e) (f (T k)) := by
  constructor
  · intro h k
    simpa using h k.succ k.succ_ne_zero
  · intro h j hj
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simpa using h k

lemma sample [Fintype E] [Nonempty E] (s : ℕ) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    (S : Finset I) (x : I → ℝ) (f : I → E → ℝ) :
    ∃ T : Fin s → E, (s+1:ℝ) * (∑ i ∈ S, ∑ e, w e *
      if ∀ k, openGap (x i) (f i e) (f i (T k)) then 1 else 0) ≤
        num S * ((∑ e, w e) * 2) := by
  let l := likelihood (n := s) w
  let v (i : I) (T : Fin s → E) := ∑ e, w e *
      if ∀ k, openGap (x i) (f i e) (f i (T k)) then 1 else 0
  have step i : (s+1:ℝ) * (∑ T, l T * v i T) ≤ ∑ T, l T * ((∑ e, w e) * 2) := by
    have h := iso_sum s w hw (f i) (x i)
    rw [break_draw,break_draw] at h
    simpa only [iso_cons,← sum_mul] using h
  have hsum : ∑ T, l T * ((s+1:ℝ) * ∑ i ∈ S, v i T) ≤
      ∑ T, l T * (num S * ((∑ e, w e) * 2)) := by
    calc
      _ = ∑ i ∈ S, (s+1:ℝ) * ∑ T, l T * v i T := by
        simp_rw [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum (fun i _ => step i)
      _ = _ := by
        rw [sum_comm]
        simp [num,mul_left_comm]
  obtain ⟨T,_,hT⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨T,le_of_mul_le_mul_left hT (prod_pos (fun _ _ => hw _))⟩

end Sample

/-! ## Sign patterns in a convex set avoiding arrangement vertices -/

section Colors
variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]

lemma image_cost {s : Finset ι} {f : ι → α} {g : ι → β}
    (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j → g i = g j) :
    (s.image g).card ≤ (s.image f).card := by
  rcases isEmpty_or_nonempty ι with e|e
  · simp [eq_empty_of_isEmpty s]
  have ht : ∀ b ∈ s.image g, ∃ i ∈ s, g i = b := fun _ => mem_image.mp
  choose! r hr he using ht
  apply card_le_card_of_injOn (fun b => f (r b))
  · exact fun b hb => mem_image_of_mem _ (hr b hb)
  · intro b hb c hc eq
    exact (he b hb).symm.trans ((h _ (hr b hb) _ (hr c hc) eq).trans (he c hc))

lemma split_cost [DecidableEq ι] (s : Finset ι) (f : ι → α) (g : ι → β)
    (p : ι → Prop) [DecidablePred p]
    (h : ∀ i ∈ s, ∀ j ∈ s, f i = f j → (p i ↔ p j) → g i = g j)
    (h1 : ∀ i ∈ s, ∀ j ∈ s, f i = f j → p i → ¬p j →
      ∀ k ∈ s, ∀ l ∈ s, f k = f l → p k → ¬p l → f i = f k) :
    (s.image g).card ≤ (s.image f).card + 1 := by
  let a := s.filter p
  let b := s.filter fun i => ¬p i
  have eq : a ∪ b = s := filter_union_filter_not_eq p s
  have hi : (a.image f ∩ b.image f).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy z hz
    simp only [mem_inter, mem_image, a,b,mem_filter] at hy hz
    obtain ⟨⟨i,⟨hi,hpi⟩,rfl⟩,j,⟨hj,hpj⟩,he⟩ := hy
    obtain ⟨⟨k,⟨hk,hpk⟩,rfl⟩,l,⟨hl,hpl⟩,he'⟩ := hz
    exact h1 i hi j hj he.symm hpi hpj k hk l hl he'.symm hpk hpl
  have ha : (a.image g).card ≤ (a.image f).card :=
    image_cost fun i hi j hj e => h _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 e
      (iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hb : (b.image g).card ≤ (b.image f).card :=
    image_cost fun i hi j hj e => h _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 e
      (iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have hc := card_union_add_card_inter (a.image f) (b.image f)
  rw [← image_union,eq] at hc
  have hd := card_union_le (a.image g) (b.image g)
  rw [← image_union,eq] at hd
  omega
end Colors

def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

lemma point_eq {p q : Plane} (h : p 0 = q 0) (h' : p 1 = q 1) : p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h
  · exact h'

abbrev Graph := ℝ × ℝ
def height (l : Graph) (x : ℝ) := l.1*x+l.2
def line (p q : Plane) : Graph :=
  let m := (q 1 - p 1)/(q 0 - p 0)
  (m,p 1 - m*p 0)

inductive Cut
| graph (l : Graph)
| vert (a : ℝ)

def val : Cut → Plane → ℝ
  | .graph l, p => p 1 - height l (p 0)
  | .vert a, p => p 0 - a

lemma val_add (l : Cut) (p q : Plane) {u v : ℝ} (h : u+v=1) :
    val l (u • p + v • q) = u * val l p + v * val l q := by
  cases l <;> simp [val,height,PiLp.add_apply,PiLp.smul_apply] <;> rw [show v = 1-u by linarith] <;> ring

lemma val_meet {C : Set Plane} (hc : Convex ℝ C) {p q : Plane} (hp : p ∈ C) (hq : q ∈ C)
    (l : Cut) (h : 0 ≤ val l p) (k : val l q ≤ 0) :
    ∃ r ∈ C, val l r = 0 ∧ ∀ b : Cut, (0 ≤ val b p ↔ 0 ≤ val b q) →
      (0 ≤ val b p ↔ 0 ≤ val b r) := by
  obtain ⟨u,v,hu,hv,he,ht⟩ := interp k h
  refine ⟨_,hc hq hp hu hv he, (val_add _ _ _ he).trans ht, fun b hb => ?_⟩
  rw [val_add _ _ _ he]
  by_cases hb' : 0 ≤ val b p
  · exact iff_of_true hb' (add_nonneg (mul_nonneg hu (hb.mp hb')) (mul_nonneg hv hb'))
  · have h1 := lt_of_not_ge hb'
    have h2 := lt_of_not_ge (mt hb.mpr hb')
    exact iff_of_false hb' (by rcases hu.eq_or_lt with h0|h0 <;> nlinarith)

lemma meet_unique {p q : Plane} {l b : Cut} (hne : l ≠ b)
    (hp : val l p = 0) (hq : val l q = 0) (hp' : val b p = 0) (hq' : val b q = 0) : p = q := by
  cases l with
  | vert a =>
    cases b <;> simp only [val,sub_eq_zero] at *
    · apply point_eq <;> grind
    · grind
  | graph g =>
    cases b with
    | vert a =>
      simp only [val,sub_eq_zero] at *
      apply point_eq <;> grind
    | graph f =>
      simp only [val,height,sub_eq_zero] at *
      have eq : (g.1-f.1)*(p 0-q 0)=0 := by linarith
      rcases mul_eq_zero.mp eq with hm|hx
      · have h := sub_eq_zero.mp hm
        rw [h] at hp
        exact (hne (congrArg _ (Prod.ext h (by linarith)))).elim
      · apply point_eq (sub_eq_zero.mp hx)
        rw [hp,hq,sub_eq_zero.mp hx]

def common (l b : Cut) (p : Plane) := val l p = 0 ∧ val b p = 0
def vertex (l b : Cut) := if h : ∃ p, common l b p then h.choose else (0 : Plane)

def vertices (L : Finset Cut) := (L ×ˢ L).image (fun t => vertex t.1 t.2)

lemma in_vertices {L : Finset Cut} {p : Plane} {l b : Cut} (hl : l ∈ L) (hb : b ∈ L)
    (hne : l ≠ b) (hp : val l p = 0) (hp' : val b p = 0) : p ∈ vertices L := by
  refine mem_image.mpr ⟨(l,b),mem_product.mpr ⟨hl,hb⟩,?_⟩
  have h : ∃ p, common l b p := ⟨p,hp,hp'⟩
  change vertex l b = _
  rw [vertex,dif_pos h]
  exact meet_unique hne h.choose_spec.1 hp h.choose_spec.2 hp'

def cell (L : Finset Cut) (p : Plane) := L.filter fun l => 0 ≤ val l p

lemma cell_eq {L : Finset Cut} {p q : Plane} :
    cell L p = cell L q ↔ ∀ b ∈ L, (0 ≤ val b p ↔ 0 ≤ val b q) := by
  constructor
  · intro h b hb
    have : b ∈ cell L p ↔ b ∈ cell L q := by rw [h]
    simpa [cell,hb] using this
  · exact filter_congr

lemma cell_count (L : Finset Cut) (S : Finset Plane) {C : Set Plane} (hc : Convex ℝ C)
    (hs : ∀ p ∈ S, p ∈ C) (hv : ∀ p ∈ vertices L, p ∉ C) :
    (S.image (cell L)).card ≤ L.card + 1 := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_add]
    apply card_le_one.mpr
    simp [cell]
  | @insert l L hl ih =>
    have hv' : ∀ p ∈ vertices L, p ∉ C := by
      apply fun p hp => hv p ?_
      exact image_subset_image (product_subset_product (subset_insert ..) (subset_insert ..)) hp
    rw [card_insert_of_notMem hl]
    refine le_trans (split_cost S (cell L) _ (fun p => 0 ≤ val l p) ?_ ?_)
      (Nat.add_le_add_right (ih hv') _)
    · intro i _ j _ he h
      apply cell_eq.mpr
      intro b hb
      rcases mem_insert.mp hb with rfl|hb
      · exact h
      exact cell_eq.mp he _ hb
    intro i hi j hj e h h' k hk z hz e' g g'
    obtain ⟨u,hu,hu',tu⟩ := val_meet hc (hs i hi) (hs j hj) l h (le_of_not_ge h')
    obtain ⟨v,hv0,hv1,tv⟩ := val_meet hc (hs k hk) (hs z hz) l g (le_of_not_ge g')
    apply cell_eq.mpr
    intro b hb
    rw [tu b (cell_eq.mp e b hb),tv b (cell_eq.mp e' b hb)]
    have aux {u v : Plane} (hu : u ∈ C) (hv0 : v ∈ C) (he : val l u = 0)
        (he' : val l v = 0) (h1 : 0 ≤ val b u) : 0 ≤ val b v := by
      by_contra! h2
      obtain ⟨a,d,ha,hd,hsum,hh⟩ := interp h2.le h1
      apply hv _ (in_vertices (mem_insert_self ..) (mem_insert_of_mem hb)
        (by intro h; exact hl (h ▸ hb)) _ _) (hc hv0 hu ha hd hsum)
      · rw [val_add _ _ _ hsum,he,he']; ring
      · rw [val_add _ _ _ hsum]; exact hh
    exact ⟨aux hu hv0 hu' hv1,aux hv0 hu hv1 hu'⟩

def onGraph (l : Graph) (a : ℝ) := point a (height l a)

/-! ## Vertical walls and blocks within a cell -/

/-- At most two endpoints certify that the whole vertical slice stays in the
open cell when the slice meets the half-open cell. -/
lemma wall_ends (F : Finset Graph) (u : Plane) :
    ∃ Q : Finset Plane, num Q ≤ 2 ∧
    ∀ (C : Set Plane), Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
    ∀ r ∈ C, r 0 = u 0 →
      (∀ l ∈ F, height l (u 0) ≤ u 1 ↔ height l (u 0) ≤ r 1) →
    ∀ v ∈ C, v 0 = u 0 → ∀ l ∈ F, openGap (u 1) (v 1) (height l (u 0)) := by
  let A := F.filter fun l => height l (u 0) ≤ u 1
  let B := F.filter fun l => u 1 < height l (u 0)
  have a : ∃ z : Plane, z 0 = u 0 ∧
      (∀ l ∈ A, height l (u 0) ≤ z 1) ∧
      ∀ l ∈ A, ∃ b ∈ A, z 1 = height b (u 0) := by
    rcases A.eq_empty_or_nonempty with h|h
    · exact ⟨u,rfl,by simp [h]⟩
    obtain ⟨b,hb,hm⟩ := exists_max_image A (fun l => height l (u 0)) h
    exact ⟨onGraph b (u 0),rfl,hm, fun _ _ => ⟨b,hb,rfl⟩⟩
  have b : ∃ z : Plane, z 0 = u 0 ∧
      (∀ l ∈ B, z 1 ≤ height l (u 0)) ∧
      ∀ l ∈ B, ∃ b ∈ B, z 1 = height b (u 0) := by
    rcases B.eq_empty_or_nonempty with h|h
    · exact ⟨u,rfl,by simp [h]⟩
    obtain ⟨b,hb,hm⟩ := exists_min_image B (fun l => height l (u 0)) h
    exact ⟨onGraph b (u 0),rfl,hm, fun _ _ => ⟨b,hb,rfl⟩⟩
  obtain ⟨z,hz,hz',za⟩ := a
  obtain ⟨w,hw,hw',wb⟩ := b
  refine ⟨{z,w},?_,?_⟩
  · unfold num
    exact_mod_cast (show ({z,w} : Finset Plane).card ≤ 2 by simpa using card_insert_le z {w})
  intro C hc hQ r hr hx h v hv hx' l hl
  rcases le_or_gt (height l (u 0)) (u 1) with h1|h1
  · have h2 : l ∈ A := mem_filter.mpr ⟨hl,h1⟩
    obtain ⟨j,hj,he⟩ := za l h2
    left
    refine ⟨h1,(hz' l h2).trans_lt ?_⟩
    by_contra! hn
    apply hQ z (by simp)
    exact vertical_mem hc hv hr (hx'.trans hz.symm) (hx.trans hz.symm) hn
      (he.trans_le ((h j (mem_filter.mp hj).1).mp (mem_filter.mp hj).2))
  · have h2 : l ∈ B := mem_filter.mpr ⟨hl,h1⟩
    obtain ⟨j,hj,he⟩ := wb l h2
    right
    refine ⟨h1,lt_of_lt_of_le ?_ (hw' l h2)⟩
    by_contra! hn
    apply hQ w (by simp)
    have hy : r 1 < height j (u 0) :=
      lt_of_not_ge (mt (h j (mem_filter.mp hj).1).mpr (not_le.mpr (mem_filter.mp hj).2))
    exact vertical_mem hc hr hv (hx.trans hw.symm) (hx'.trans hw.symm) (hy.le.trans_eq he.symm) hn

lemma line_fst (p q : Plane) : height (line p q) (p 0) = p 1 := by
  simp [line,height]

lemma line_snd {p q : Plane} (h : p 0 ≠ q 0) : height (line p q) (q 0) = q 1 := by
  have hn : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [line,height]
  field_simp; ring

lemma on_line {p q : Plane} (a : ℝ) (h : p 0 < q 0) (ha : p 0 ≤ a) (hb : a ≤ q 0)
    {C : Set Plane} (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) :
    onGraph (line p q) a ∈ C := by
  obtain ⟨u,v,hu,hv,hs,he⟩ := interp ha hb
  let r := u • p + v • q
  have hr : r 0 = a := he
  have hh : val (.graph (line p q)) r = 0 := by
    unfold r
    rw [val_add _ _ _ hs]
    simp [val,line_fst,line_snd h.ne]
  simp only [val,sub_eq_zero,hr] at hh
  have eq : r = onGraph (line p q) a := point_eq hr hh
  exact eq ▸ (show r ∈ C from hc hp hq hu hv hs)

def block (L : Finset Cut) (W : Finset Plane) (p : Plane) :=
  (cell L p, W.filter fun u => cell L u = cell L p ∧ u 0 ≤ p 0)

lemma block_eq {L : Finset Cut} {W : Finset Plane} {p q : Plane} :
    block L W p = block L W q ↔ cell L p = cell L q ∧
      ∀ u ∈ W, cell L u = cell L p → (u 0 ≤ p 0 ↔ u 0 ≤ q 0) := by
  simp only [block,Prod.mk.injEq]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,fun u hu he => ?_⟩
    have h := Finset.ext_iff.mp h2 u
    simpa [hu,he,h1] using h
  · rintro ⟨h1,h2⟩
    refine ⟨h1,filter_congr ?_⟩
    intro u hu
    rw [← h1]
    exact and_congr_right (h2 u hu)

lemma block_count (S : Finset Plane) (L : Finset Cut) (W : Finset Plane) :
    (S.image (block L W)).card ≤ (S.image (cell L)).card + W.card := by
  induction W using Finset.induction_on with
  | empty =>
    rw [card_empty,add_zero]
    exact image_cost fun i _ j _ h => block_eq.mpr ⟨h,by simp⟩
  | @insert u W hu ih =>
    rw [card_insert_of_notMem hu,← add_assoc]
    apply le_trans _ (Nat.add_le_add_right ih 1)
    apply split_cost S (block L W) _ (fun p => cell L u = cell L p ∧ u 0 ≤ p 0)
    · intro i _ j _ he h
      obtain ⟨hc,ht⟩ := block_eq.mp he
      apply block_eq.mpr
      refine ⟨hc,fun v hv hv' => ?_⟩
      rcases mem_insert.mp hv with rfl|hv
      · simpa [hv',hc] using h
      exact ht _ hv hv'
    · intro i _ j _ e hi hj k _ l _ e' hk hl
      have h1 := (block_eq.mp e).1
      have h2 := (block_eq.mp e').1
      have hx : j 0 < u 0 := lt_of_not_ge (fun h => hj ⟨hi.1.trans h1,h⟩)
      have hy : l 0 < u 0 := lt_of_not_ge (fun h => hl ⟨hk.1.trans h2,h⟩)
      apply block_eq.mpr
      refine ⟨hi.1.symm.trans hk.1,fun v hv hv' => ?_⟩
      have g := (block_eq.mp e).2 v hv hv'
      have g' := (block_eq.mp e').2 v hv (hv'.trans (hi.1.symm.trans hk.1))
      have := hi.2
      have := hk.2
      grind

abbrev Edge := Plane × Plane
def passes (F : Finset Graph) (e : Edge) (u : Plane) : Prop :=
  ∀ l ∈ F, openGap (u 1) (height (line e.1 e.2) (u 0)) (height l (u 0))

lemma wall_net (F : Finset Graph) (L : Finset Cut) (hl : ∀ l ∈ F, Cut.graph l ∈ L)
    (W : Finset Plane) :
    ∃ Q : Finset Plane, num Q ≤ (num L)^2 + 2*num W ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
      ∀ p ∈ C, ∀ q ∈ C, p 0 < q 0 →
      ∀ S : Finset Plane, (∀ u ∈ S, u ∈ C ∧ p 0 ≤ u 0 ∧ u 0 ≤ q 0) →
      num (S.image (block L W)) ≤ num L + 1 + num (W.filter (passes F (p,q))) := by
  choose Z hz H using wall_ends F
  refine ⟨vertices L ∪ W.biUnion Z, ?_, ?_⟩
  · refine (nunion ..).trans (add_le_add ?_ ?_)
    · rw [sq,← nprod]
      exact Nat.cast_le.mpr card_image_le
    · rw [mul_comm]
      exact (nbiUnion ..).trans (nsum _ _ (fun _ _ => hz _))
  intro C hc hQ p hp q hq h S hs
  have hc' := cell_count L S hc (fun i hi => (hs i hi).1)
    (fun u hu => hQ u (mem_union_left _ hu))
  let A := W.filter (passes F (p,q))
  have ha (i : Plane) (hi : i ∈ S) (j : Plane) (hj : j ∈ S)
      (eq : block L A i = block L A j) (u : Plane) (hu : u ∈ W)
      (he : cell L u = cell L i) (hx : u 0 ≤ i 0) : u 0 ≤ j 0 := by
    by_contra! hj'
    obtain ⟨he',hh⟩ := block_eq.mp eq
    have hm : u ∈ A := by
      apply mem_filter.mpr
      refine ⟨hu,?_⟩
      obtain ⟨r,hr,hx',hr'⟩ := val_meet hc (hs i hi).1 (hs j hj).1 (.vert (u 0))
        (sub_nonneg.mpr hx) (sub_nonpos.mpr hj'.le)
      have ex : r 0 = u 0 := sub_eq_zero.mp hx'
      have eqr : cell L u = cell L r := he.trans (cell_eq.mpr
        fun b hb => hr' b (cell_eq.mp he' b hb))
      have ee (l : Graph) (hl' : l ∈ F) :
          height l (u 0) ≤ u 1 ↔ height l (u 0) ≤ r 1 := by
        simpa [val,ex] using cell_eq.mp eqr _ (hl l hl')
      have hu' := on_line (u 0) h ((hs j hj).2.1.trans hj'.le) (hx.trans (hs i hi).2.2)
        hc hp hq
      exact H u C hc (fun z hz => hQ z (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hz⟩)))
        r hr ex ee _ hu' rfl
    exact hj'.not_ge ((hh u hm he).mp hx)
  have hi : (S.image (block L W)).card ≤ (S.image (block L A)).card := by
    apply image_cost
    intro i hi j hj eq
    have hh := (block_eq.mp eq).1
    exact block_eq.mpr ⟨hh,fun u hu he =>
      ⟨ha i hi j hj eq u hu he,ha j hj i hi eq.symm u hu (he.trans hh)⟩⟩
  unfold num
  exact_mod_cast hi.trans ((block_count S L A).trans (Nat.add_le_add_right hc' _))

def Xsep (S : Finset Plane) : Prop := ∀ x ∈ S, ∀ y ∈ S, x 0 = y 0 → x = y
lemma Xsep.sub {S T : Finset Plane} (h : Xsep S) (hs : T ⊆ S) : Xsep T :=
  fun _ hx _ hy => h _ (hs hx) _ (hs hy)

section Order
variable {ι : Type*}
def idx (s : Finset ι) (f : ι → ℝ) (p : ι) := (s.filter (fun q => f q < f p)).card

lemma idx_lt {s : Finset ι} {f : ι → ℝ} {p q : ι} (hp : p ∈ s) (h : f p < f q) :
    idx s f p < idx s f q := by
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_trans (mem_filter.mp ha).2 h⟩, ?_⟩
  intro hs
  exact lt_irrefl (f p) (mem_filter.mp (hs (mem_filter.mpr ⟨hp,h⟩))).2

lemma idx_mono {s : Finset ι} {f : ι → ℝ} {p q : ι} (h : f p ≤ f q) :
    idx s f p ≤ idx s f q := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le h⟩

lemma idx_inj {s : Finset ι} {f : ι → ℝ} (hf : Set.InjOn f s) :
    Set.InjOn (idx s f) s := by
  intro i hi j hj h
  rcases lt_trichotomy (f i) (f j) with h'|h'|h'
  · exact ((idx_lt hi h').ne h).elim
  · exact hf hi hj h'
  · exact ((idx_lt hj h').ne h.symm).elim

lemma idx_image {s : Finset ι} {f : ι → ℝ} (hf : Set.InjOn f s) :
    s.image (idx s f) = range s.card := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (card_lt_card (filter_ssubset.mpr ⟨p,hp,lt_irrefl _⟩))
  rw [card_image_of_injOn (idx_inj hf),card_range]

lemma offset {m r : ℕ} (hr : r < m) (i : ℕ) :
    ∃ k, i < k ∧ k ≤ i + m ∧ k % m = r := by
  have hi := Nat.mod_add_div i m
  have hm := Nat.mod_lt i (show 0 < m by omega)
  by_cases h : i%m < r
  · exact ⟨r+m*(i/m),by omega,by omega,by simp [Nat.mod_eq_of_lt hr]⟩
  · refine ⟨r+m*(i/m+1),?_,?_,by simp [Nat.mod_eq_of_lt hr]⟩ <;> rw [Nat.mul_add,mul_one] <;> omega

end Order

def sectionAt (P : Finset Plane) (L : Finset Cut) (u : Plane) :=
  P.filter fun p => cell L p = cell L u
def localIdx (P : Finset Plane) (L : Finset Cut) (u : Plane) :=
  idx (sectionAt P L u) (fun p : Plane => p 0) u
def walls (P : Finset Plane) (L : Finset Cut) (M r : ℕ) :=
  P.filter fun p => localIdx P L p % M = r

lemma block_small {P : Finset Plane} (hp : Xsep P) (L : Finset Cut) {M r : ℕ} (hr : r < M)
    (u : Plane) :
    (P.filter (fun p => block L (walls P L M r) p = block L (walls P L M r) u)).card ≤ M := by
  let B := P.filter (fun p => block L (walls P L M r) p = block L (walls P L M r) u)
  let A := sectionAt P L u
  let f := fun p : Plane => p 0
  let d := idx A f
  have hf : Set.InjOn f A := fun _ hi _ hj => hp _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  have ba : B ⊆ A := fun i hi => mem_filter.mpr
    ⟨(mem_filter.mp hi).1,(block_eq.mp (mem_filter.mp hi).2).1⟩
  change B.card ≤ M
  rcases B.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi,hmin⟩ := exists_min_image B d h
  rw [← card_image_of_injOn ((idx_inj hf).mono (show (B : Set Plane) ⊆ A from ba))]
  refine le_trans (card_le_card (t := Ico (d i) (d i+M)) ?_) (by simp)
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  refine mem_Ico.mpr ⟨hmin j hj,?_⟩
  by_contra! hz
  change d i + M ≤ d j at hz
  obtain ⟨k,hk,hk',hk''⟩ := offset hr (d i)
  have hj' : d j < A.card := mem_range.mp ((idx_image hf) ▸ (mem_image_of_mem d (ba hj)))
  obtain ⟨p,hpa,hpk⟩ := mem_image.mp ((idx_image hf).symm ▸
    (mem_range.mpr (show k < A.card by omega)) : k ∈ A.image d)
  change d p = k at hpk
  have hcp := (mem_filter.mp hpa).2
  have hw : p ∈ walls P L M r := by
    apply mem_filter.mpr
    refine ⟨(mem_filter.mp hpa).1,?_⟩
    unfold localIdx sectionAt
    rw [hcp]
    exact (congrArg (· % M) hpk).trans hk''
  have he := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
  have hl := (block_eq.mp he).2 p hw (hcp.trans (mem_filter.mp (ba hj)).2.symm)
  have hx : p 0 ≤ j 0 := by
    by_contra! hy
    have lt : d j < d p := idx_lt (f := f) (ba hj) hy
    omega
  exact hk.not_ge (hpk ▸ (idx_mono (f := f) (s := A) (hl.mp hx) : d p ≤ d i))

/-! ## Averaging over block offsets and constructing the partitions -/

lemma choose_walls (P : Finset Plane) (L : Finset Cut) (M : ℕ) (hm : 0 < M)
    (c : Plane → ℝ) :
    ∃ r < M, (M:ℝ) * ∑ u ∈ walls P L M r, c u ≤ ∑ u ∈ P, c u := by
  obtain ⟨r,hr,hmin⟩ := exists_min_image (range M)
    (fun r => ∑ u ∈ walls P L M r, c u) (nonempty_range_iff.mpr hm.ne')
  refine ⟨r,mem_range.mp hr,?_⟩
  have hsum := sum_le_sum hmin
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  exact hsum.trans_eq (sum_fiberwise_of_maps_to
    (s := P) (t := range M) (g := fun p => localIdx P L p % M)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ hm)) c)

lemma nimage {ι α : Type*} [DecidableEq α] (s : Finset ι) (f : ι → α) :
    num (s.image f) ≤ num s := Nat.cast_le.mpr card_image_le

lemma select_graphs (P : Finset Plane) (E : Finset Edge) (hne : E.Nonempty)
    (s : ℕ) (w : Edge → ℝ) (hw : ∀ e, 0 < w e) :
    ∃ F : Finset Graph, num F ≤ s ∧
      (s+1:ℝ) * (∑ u ∈ P, ∑ e ∈ E with passes F e u, w e) ≤ num P * ((∑ e ∈ E, w e) * 2) := by
  letI : Nonempty ↥E := hne.to_subtype
  let lines := fun e : ↥E => line e.val.1 e.val.2
  obtain ⟨T,hT⟩ := sample s (fun e : ↥E => w e) (fun e => hw e) P (fun u => u 1)
    (fun u e => height (lines e) (u 0))
  let F := univ.image (fun k => lines (T k))
  refine ⟨F, by simpa [num] using nimage univ (fun k => lines (T k)),?_⟩
  rw [sum_subtype E (fun _ => Iff.rfl) w]
  apply le_trans _ hT
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro u _
  rw [sum_filter,sum_subtype E (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro e _
  have eq : passes F e u ↔ ∀ k, openGap (u 1) (height (lines e) (u 0))
      (height (lines (T k)) (u 0)) := by simp [F,passes,lines]
  simp [eq,lines]

lemma offset_cost (P : Finset Plane) (L : Finset Cut) (E : Finset Edge) (w : Edge → ℝ)
    (hw : ∀ e, 0 < w e) (he : E.Nonempty) (F : Finset Graph) (M s : ℕ) (N : ℝ)
    (hm : 0 < M) (h2 : 0 < N) (hn : num P ≤ M*N)
    (hf : (s+1:ℝ) * (∑ u ∈ P, ∑ e ∈ E with passes F e u, w e) ≤
      num P * ((∑ e ∈ E, w e) * 2)) :
    ∃ r < M, num (walls P L M r) ≤ 81*N ∧
      (∑ e ∈ E with 5.0625*N/(s+1) ≤ num ((walls P L M r).filter (passes F e)), w e)
        ≤ 0.4 * ∑ e ∈ E, w e := by
  let V := ∑ e ∈ E, w e
  have hv : 0 < V := sum_pos (fun i _ => hw i) he
  let c := fun (u : Plane) => ∑ e ∈ E with passes F e u, w e
  obtain ⟨r,hr,h⟩ := choose_walls P L M hm (fun i => (s+1:ℝ)*c i + 0.025*V)
  let W := walls P L M r
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  have hp : (s+1:ℝ)*(∑ i ∈ W, c i) + 0.025*(num W*V) ≤ N*(2.025*V) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<M by positivity)
    exact h.trans (by
      change (s+1:ℝ)*(∑ i ∈ P, c i) + 0.025*(num P*V) ≤ _
      change (s+1:ℝ)*(∑ i ∈ P, c i) ≤ num P*(V*2) at hf
      nlinarith only [hf,mul_le_mul_of_nonneg_right hn hv.le])
  have hs : 0 < (s+1:ℝ) := by positivity
  have h1 : 0 ≤ ∑ i ∈ W, c i := sum_nonneg fun _ _ => sum_nonneg fun e _ => (hw e).le
  refine ⟨r,hr,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hv
    change num W * V ≤ _
    nlinarith only [hp,mul_nonneg hs.le h1]
  let D := fun e => num (W.filter (passes F e))
  have hc : ∑ i ∈ W, c i = ∑ e ∈ E, w e * D e := by
    unfold c
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun e _ => ?_)
    unfold D
    rw [nfilter,mul_sum]
    simp
  have hd : (∑ e ∈ E with 5.0625*N/(s+1) ≤ D e, w e) * (5.0625*N/(s+1)) ≤
      ∑ i ∈ W, c i := by
    rw [sum_mul,hc]
    exact (sum_le_sum (fun e he => mul_le_mul_of_nonneg_left
      (mem_filter.mp he).2 (hw e).le)).trans
      (sum_sub (filter_subset ..) (fun e _ => mul_nonneg (hw e).le (nnonneg _)))
  rw [← mul_div_assoc,div_le_iff₀ hs] at hd
  apply le_of_mul_le_mul_right _ h2
  nlinarith only [hd,hp,mul_nonneg (nnonneg W) hv.le]

def same (V : Finset ℝ) (p q : Plane) :=
  ∀ a ∈ V, (a ≤ p 0 ↔ a ≤ q 0)

abbrev Label := Finset Cut × Finset Plane
structure Round (P : Finset Plane) (V : Finset ℝ) (M : ℕ) (T B : ℝ) where
  part : Plane → Label
  Q : Finset Plane
  bad : Edge → Prop
  cost : num Q ≤ B
  small : ∀ u, (P.filter (fun p => part p = part u)).card ≤ M
  slab : ∀ u v, part u = part v → same V u v
  cover : ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
    ∀ p ∈ C, ∀ q ∈ C, p 0 < q 0 → ¬bad (p,q) →
    ∀ S : Finset Plane, (∀ u ∈ S, u ∈ C ∧ p 0 ≤ u 0 ∧ u 0 ≤ q 0) →
    num (S.image part) ≤ T

lemma one_round {P : Finset Plane} (hP : P.Nonempty) (hx : Xsep P) (V : Finset ℝ)
    (M s : ℕ) (N T B : ℝ) (hm : 0 < M) (hN : 0 < N) (hn : num P ≤ M*N)
    (ht : s + num V + 1 + 5.0625*N/(s+1) ≤ T)
    (hb : (s + num V)^2 + 162*N ≤ B)
    (w : Edge → ℕ) (hw : ∀ e, 0 < w e) :
    ∃ R : Round P V M T B,
      (∑ e ∈ P ×ˢ P with R.bad e, (w e : ℝ)) ≤ 0.4 * ∑ e ∈ P ×ˢ P, (w e : ℝ) := by
  have hw' : ∀ e, (0:ℝ) < w e := fun e => Nat.cast_pos.mpr (hw e)
  obtain ⟨F,hF,hf⟩ := select_graphs P _ (hP.product hP) s _ hw'
  let L := F.image Cut.graph ∪ V.image Cut.vert
  have hl : num L ≤ s + num V :=
    (nunion ..).trans (add_le_add ((nimage ..).trans hF) (nimage ..))
  obtain ⟨r,hr,hr',h⟩ := offset_cost P L _ _ hw' (hP.product hP) F M s N hm hN hn hf
  let W := walls P L M r
  obtain ⟨Q,hQ,H⟩ := wall_net F L
    (fun l hl => mem_union_left _ (mem_image_of_mem _ hl)) W
  refine ⟨⟨block L W,Q,fun e => 5.0625*N/(s+1) ≤ num (W.filter (passes F e)),
    hQ.trans (le_trans ?_ hb),block_small hx L hr, ?_,?_⟩,h⟩
  · apply add_le_add
    · exact pow_le_pow_left₀ (nnonneg _) hl _
    · change 2*num (walls P L M r) ≤ _
      linarith
  · intro u v e a ha
    simpa [val] using cell_eq.mp (block_eq.mp e).1 (.vert a)
      (mem_union_right _ (mem_image_of_mem Cut.vert ha))
  intro C hc hmiss p hp q hq he hgood S hs
  exact (H C hc hmiss p hp q hq he S hs).trans
    ((add_le_add (add_le_add_left hl _) (le_of_not_ge hgood)).trans ht)

lemma partitions {P : Finset Plane} (hP : P.Nonempty) (hx : Xsep P) (V : Finset ℝ)
    (M s j : ℕ) (N T B : ℝ) (hm : 0 < M) (hN : 0 < N) (hn : num P ≤ M*N)
    (ht : s + num V + 1 + 5.0625*N/(s+1) ≤ T)
    (hb : (s + num V)^2 + 162*N ≤ B) :
    ∃ R : Fin (2*j) → Round P V M T B,
      num ((P ×ˢ P).filter fun e => j ≤ misses Round.bad R e) ≤
        Real.exp (-(j:ℝ)/50) * (num P)^2 := by
  rw [sq,← nprod]
  exact boost _ Round.bad (one_round hP hx V M s N T B hm hN hn ht hb) j

/-! ## Balanced binary cuts and the small nets in the leaves -/

abbrev Path := Plane → Finset ℝ
def Away (path : Path) (p q : Plane) :=
  ∃ a ∈ path p, a ∈ path q ∧ ¬ (a ≤ p 0 ↔ a ≤ q 0)

lemma Away.symm {path : Path} {p q : Plane} (h : Away path p q) : Away path q p := by
  obtain ⟨a,h1,h2,h3⟩ := h
  exact ⟨a,h2,h1,fun he => h3 he.symm⟩

structure Tree (d : ℕ) where
  V : Finset ℝ
  path : Path
  cost : num V + 1 ≤ (2:ℝ)^d
  sub : ∀ p, path p ⊆ V
  width : ∀ p, (path p).card ≤ d
  flat : ∀ p q, same V p q → path p = path q

def NearSet (path : Path) (P : Finset Plane) (C : Set Plane) (u : Plane) :=
  P.filter (fun v => v ∈ C ∧ ¬Away path u v)

lemma split_balanced (P : Finset Plane) (hx : Xsep P) :
    ∃ a : ℝ, 2*num (P.filter (fun p => p 0 < a)) ≤ num P + 1 ∧
      2*num (P.filter (fun p => a ≤ p 0)) ≤ num P + 1 := by
  rcases P.eq_empty_or_nonempty with rfl|h
  · exact ⟨0,by norm_num [num]⟩
  obtain ⟨A,B,he,hd,hn,ha⟩ := by_rank (fun p : Plane => p 0) P (P.card/2) (by omega)
  have he' := card_union_of_disjoint hd
  rw [he] at he'
  have hp := h.card_pos
  obtain ⟨p,hp',hm⟩ := exists_min_image B (fun p : Plane => p 0) (card_pos.mp (by omega))
  have hu : ∀ x ∈ A, x 0 < p 0 := by
    intro x h1
    apply (ha x h1 p hp').lt_of_ne
    intro h0
    have h2 : x = p := hx x (he ▸ mem_union_left _ h1) p (he ▸ mem_union_right _ hp') h0
    exact disjoint_left.mp hd h1 (h2.symm ▸ hp')
  have h1 : P.filter (fun x => x 0 < p 0) ⊆ A := by
    intro x h
    obtain ⟨hx,hx'⟩ := mem_filter.mp h
    rw [← he,mem_union] at hx
    exact hx.resolve_right (fun h => hx'.not_ge (hm x h))
  have h2 : P.filter (fun x => p 0 ≤ x 0) ⊆ B := by
    intro x h
    obtain ⟨hx,hx'⟩ := mem_filter.mp h
    rw [← he,mem_union] at hx
    exact hx.resolve_left (fun h => hx'.not_gt (hu x h))
  have := card_le_card h1
  have := card_le_card h2
  refine ⟨p 0,?_,?_⟩ <;> unfold num <;> norm_cast <;> omega

def joinPath (a : ℝ) (f g : Path) : Path :=
  fun p => insert a (if p 0 < a then f p else g p)

def joinTree {d : ℕ} (a : ℝ) (f g : Tree d) : Tree (d+1) where
  V := insert a (f.V ∪ g.V)
  path := joinPath a f.path g.path
  cost := by
    have h : num (insert a (f.V ∪ g.V)) ≤ num (f.V ∪ g.V) + 1 := by
      unfold num; exact_mod_cast card_insert_le _ _
    rw [pow_succ]
    linarith [f.cost,g.cost,nunion f.V g.V]
  sub := by
    intro p
    apply insert_subset_insert
    split
    · exact (f.sub _).trans subset_union_left
    · exact (g.sub _).trans subset_union_right
  width := by
    intro p
    apply (card_insert_le ..).trans
    split
    · exact Nat.add_le_add_right (f.width _) _
    · exact Nat.add_le_add_right (g.width _) _
  flat := by
    intro p q h
    have he := h a (mem_insert_self ..)
    have hf := f.flat p q (fun b hb => h b (mem_insert_of_mem (mem_union_left _ hb)))
    have hg := g.flat p q (fun b hb => h b (mem_insert_of_mem (mem_union_right _ hb)))
    unfold joinPath
    simp only [hf,hg,show p 0 < a ↔ q 0 < a by grind]

lemma near_join (a : ℝ) (f g : Path) (P : Finset Plane) (C : Set Plane) (u : Plane) :
    NearSet (joinPath a f g) P C u ⊆
      if u 0 < a then NearSet f (P.filter (fun p => p 0 < a)) C u
      else NearSet g (P.filter (fun p => a ≤ p 0)) C u := by
  intro v hv
  obtain ⟨hv,hc,h⟩ := mem_filter.mp hv
  have he : a ≤ u 0 ↔ a ≤ v 0 := by
    by_contra hn
    exact h ⟨a,mem_insert_self ..,mem_insert_self ..,hn⟩
  split
  · next hu =>
      have hv' : v 0 < a := by grind
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hv'⟩,hc,?_⟩
      rintro ⟨b,hb,hb',hn⟩
      exact h ⟨b,by simp [joinPath,hu,hb],by simp [joinPath,hv',hb'],hn⟩
  · next hu =>
      have hv' := he.mp (le_of_not_gt hu)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hv,hv'⟩,hc,?_⟩
      rintro ⟨b,hb,hb',hn⟩
      exact h ⟨b,by simp [joinPath,hu,hb],by simp [joinPath,not_lt.mpr hv',hb'],hn⟩

lemma slabs (d : ℕ) (P : Finset Plane) (hp : Xsep P) (A b : ℝ)
    (hb : 0 < b) (hP : num P ≤ (2:ℝ)^d * A + 1) :
    ∃ (t : Tree d) (Q : Finset Plane),
      num Q ≤ (2:ℝ)^d * (6.36563*((A+1)/b)^2) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
        ∀ u, num (NearSet t.path P C u) ≤ b := by
  induction d generalizing P with
  | zero =>
    obtain ⟨Q,hQ,H⟩ := quadratic P b hb
    refine ⟨⟨∅,fun _ => ∅,by simp [num],by simp,by simp,by simp⟩,Q,?_,?_⟩
    · simp only [pow_zero,one_mul] at hP ⊢
      apply hQ.trans
      apply max_le (by positivity)
      apply le_trans (sub_le_self _ zero_le_one)
      unfold num at hP
      gcongr
    intro C hc h u
    apply le_trans (nmono (t := P.filter (· ∈ C)) ?_)
    · by_contra! hn
      obtain ⟨q,hq,hc'⟩ := H C hc hn
      exact h q hq hc'
    exact fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.1⟩
  | succ d ih =>
    obtain ⟨a,h1,h2⟩ := split_balanced P hp
    rw [pow_succ] at hP
    obtain ⟨t,Q,hQ,H⟩ := ih (P.filter fun p => p 0 < a) (hp.sub (filter_subset ..)) (by linarith)
    obtain ⟨t',Q',hQ',H'⟩ := ih (P.filter fun p => a ≤ p 0) (hp.sub (filter_subset ..)) (by linarith)
    refine ⟨joinTree a t t',Q ∪ Q',?_,?_⟩
    · rw [pow_succ]
      linarith [nunion Q Q']
    intro C hc h u
    apply (nmono (near_join a t.path t'.path P C u)).trans
    split
    · exact H C hc (fun v hv => h v (mem_union_left _ hv)) u
    · exact H' C hc (fun v hv => h v (mem_union_right _ hv)) u

/-! ## Averaged marks and the weighted crossing nets -/

def flipR (i : Bool) (x : ℝ) := if i then -x else x
def X (i : Bool) (p : Plane) := flipR i (p 0)
def Y (j : Bool) (p : Plane) := flipR j (p 1)
def slope (i j : Bool) (p q : Plane) := (Y j q - Y j p)/(X i q - X i p)
def front (P : Finset Plane) (i : Bool) (u : Plane) := P.filter fun v => X i u < X i v
def dir (a : ℝ) (u : Plane) := decide (a ≤ u 0)

lemma X_flip (i : Bool) (p : Plane) : X (!i) p = -X i p := by cases i <;> simp [X,flipR]
lemma slope_flip (i j : Bool) (p q : Plane) : slope (!i) j p q = -slope i j p q := by
  unfold slope; rw [X_flip,X_flip,show -X i q - -X i p = -(X i q-X i p) by ring,div_neg]
lemma slope_neg (i : Bool) (p q : Plane) : slope i true p q = -slope i false p q := by
  simp [slope,Y,flipR]; ring

def Joined {P : Finset Plane} {V : Finset ℝ} {M : ℕ} {T B : ℝ}
    (r : Round P V M T B) (u v : Plane) : ℝ := if r.part u = r.part v then 1 else 0

structure Marks {d : ℕ} (P : Finset Plane) (t : Tree d) (M : ℕ) where
  w : Plane → Plane → ℝ
  pos : ∀ u v, 0 ≤ w u v
  symm : ∀ u v, w u v = w v u
  flat : ∀ u v, w u v ≠ 0 → same t.V u v
  rows : ∀ u, ∑ v ∈ P, w u v ≤ M

def marks {P : Finset Plane} {d : ℕ} {t : Tree d} {M J : ℕ} {T B : ℝ}
    (R : Fin J → Round P t.V M T B) (hJ : 0 < J) : Marks P t M where
  w := fun u v => (∑ k, Joined (R k) u v)/J
  pos := by
    intro u v
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg (fun _ _ => by unfold Joined; split <;> norm_num)
  symm := by
    intro u v
    simp only [Joined,eq_comm]
  flat := by
    intro u v h
    by_contra hn
    have he (k : Fin J) : (R k).part u ≠ (R k).part v := mt ((R k).slab u v) hn
    simp [Joined,he] at h
  rows := by
    intro u
    rw [← sum_div,sum_comm,div_le_iff₀ (by positivity : (0:ℝ)<J),mul_comm]
    apply le_trans (nsum _ (M : ℝ) ?_) (by simp [num])
    intro k _
    have h := Nat.cast_le (α := ℝ) |>.mpr ((R k).small u)
    simp only [Joined,eq_comm (a := (R k).part u),sum_boole]
    exact h

section Charge
variable {P : Finset Plane} {d M : ℕ} {t : Tree d}

def charge (m : Marks P t M) (H U a : ℝ) (u w : Plane) : ℝ :=
  let i := dir a u
  let F := front P i u
  if a ∈ t.path u ∧ w ∈ F then
    ∑ v ∈ F, m.w u v * limited U (fee F (slope i false u) H v w)
  else 0

lemma charge_nn (m : Marks P t M) (H U a : ℝ) (u w : Plane) :
    0 ≤ charge m H U a u w := by
  unfold charge
  dsimp only
  split
  · exact sum_nonneg fun _ _ => mul_nonneg (m.pos ..) (limited_nn (fee_nonneg ..))
  · exact le_rfl

def ndir (m : Marks P t M) (a : ℝ) (u v : Plane) :=
  if a ∈ t.path u ∧ X (dir a u) u < X (dir a u) v then m.w u v else 0

lemma charge_bound (m : Marks P t M) (a H U L : ℝ) (hH : 0 < H) (hh : H ≤ U)
    (hl : 1 + Real.log (U/H) ≤ L) (u : Plane) :
    ∑ w ∈ P, charge m H U a u w ≤ 2*L * ∑ v ∈ P, ndir m a u v := by
  by_cases h : a ∈ t.path u
  · let i := dir a u
    let F := front P i u
    simp only [charge,ndir,h,true_and]
    rw [← sum_filter,← sum_filter,show P.filter (fun w => w ∈ F) = F by
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_sum,mul_comm (2*L)]
    exact mul_le_mul_of_nonneg_left
      ((fee_bound F _ H U hH hh v).trans
        (mul_le_mul_of_nonneg_left hl (by norm_num))) (m.pos ..)
  · simp [charge,ndir,h]

lemma ndir_pair (m : Marks P t M) (a : ℝ) (u v : Plane) :
    ndir m a u v + ndir m a v u ≤ if a ∈ t.path u then m.w u v else 0 := by
  unfold ndir
  rw [m.symm v u]
  by_cases h : m.w u v = 0
  · simp [h]
  have hs := m.flat u v h
  have hp := t.flat _ _ hs
  rw [← hp]
  by_cases ha : a ∈ t.path u
  · have hd : dir a v = dir a u := by simp only [dir,hs a (t.sub _ ha)]
    simp only [ha,true_and,hd,if_true]
    have := m.pos u v
    split_ifs <;> linarith
  · simp [ha]

lemma total_marks (m : Marks P t M) :
    2 * (∑ a ∈ t.V, ∑ u ∈ P, ∑ v ∈ P, ndir m a u v) ≤
      num P * ((d:ℝ)*M) := by
  calc
    _ = ∑ u ∈ P, ∑ a ∈ t.V, ∑ v ∈ P, (ndir m a u v + ndir m a v u) := by
      rw [two_mul,sum_comm (s := P) (t := t.V),← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp_rw [sum_add_distrib]
      exact congrArg (_ + ·) sum_comm
    _ ≤ ∑ u ∈ P, ∑ a ∈ t.V, ∑ v ∈ P, if a ∈ t.path u then m.w u v else 0 :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => ndir_pair ..
    _ ≤ _ := by
      apply nsum
      intro u _
      rw [sum_comm]
      simp_rw [← sum_filter]
      simp only [sum_const,nsmul_eq_mul,← mul_sum]
      have hu : (t.V.filter (· ∈ t.path u)).card ≤ d :=
        (card_le_card (fun i hi => (mem_filter.mp hi).2)).trans (t.width u)
      exact mul_le_mul (Nat.cast_le.mpr hu) (m.rows u)
        (sum_nonneg fun _ _ => m.pos ..) (Nat.cast_nonneg _)

/-- Add a uniform term for cones of size greater than U. -/
def weight (m : Marks P t M) (H U h a : ℝ) (u w : Plane) : ℝ :=
  charge m H U a u w + (if a ∈ t.path u then h/U else 0)

lemma weight_nn (m : Marks P t M) {U h : ℝ} (hu : 0 < U) (hh : 0 ≤ h) (H a : ℝ) (u w : Plane) :
    0 ≤ weight m H U h a u w :=
  add_nonneg (charge_nn ..) (by split <;> positivity)

lemma total_weight (m : Marks P t M) (H U h L : ℝ) (hH : 0 < H) (hh : H ≤ U)
    (hl : 1 + Real.log (U/H) ≤ L) (hL : 0 ≤ L) (hp : 0 < h) :
    ∑ a ∈ t.V, ∑ u ∈ P, ∑ w ∈ P, weight m H U h a u w ≤
      L * (num P * ((d:ℝ)*M)) + num P * (d * (num P * (h/U))) := by
  have hu := hH.trans_le hh
  simp only [weight,sum_add_distrib]
  apply add_le_add
  · calc
      _ ≤ ∑ a ∈ t.V, ∑ u ∈ P, (2*L * ∑ v ∈ P, ndir m a u v) :=
          sum_le_sum fun a _ => sum_le_sum fun u _ => charge_bound m a H U L hH hh hl u
      _ ≤ _ := by
        simp_rw [← mul_sum]
        rw [mul_comm (2:ℝ),mul_assoc]
        exact mul_le_mul_of_nonneg_left (total_marks m) hL
  · rw [sum_comm]
    apply nsum
    intro u _
    simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_filter]
    have h' : (t.V.filter (· ∈ t.path u)).card ≤ d :=
      (card_le_card (fun i hi => (mem_filter.mp hi).2)).trans (t.width u)
    unfold num
    rw [mul_left_comm (d:ℝ)]
    gcongr

def deposit (m : Marks P t M) (H U h a : ℝ) (C : Set Plane) (u : Plane) :=
  ∑ w ∈ P with onGraph (line u w) a ∈ C, weight m H U h a u w

lemma charge_net (m : Marks P t M) (H U h L b : ℝ) (hH : 0 < H) (hh : H ≤ U)
    (hl : 1 + Real.log (U/H) ≤ L) (hL : 0 ≤ L) (hb : 0 < b) (hp : 0 < h) :
    ∃ Q : Finset Plane, num Q * b ≤
        L * (num P * ((d:ℝ)*M)) + num P * (d * (num P * (h/U))) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
        ∀ a ∈ t.V, ∑ u ∈ P, deposit m H U h a C u ≤ b := by
  have one (a : ℝ) : ∃ Q : Finset Plane,
      num Q * b ≤ ∑ u ∈ P, ∑ w ∈ P, weight m H U h a u w ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
        ∑ u ∈ P, deposit m H U h a C u ≤ b := by
    obtain ⟨Q,hQ,H'⟩ := pick (P ×ˢ P) (fun e => onGraph (line e.1 e.2) a)
      (fun e => weight m H U h a e.1 e.2) a b hb
      (fun _ _ => weight_nn m (hH.trans_le hh) hp.le ..) (fun _ _ => rfl)
    refine ⟨Q, by rw [sum_product] at hQ; exact hQ,?_⟩
    intro C hc hm
    by_contra! h'
    obtain ⟨p,hp',hp''⟩ := H' C hc (by
      rw [sum_filter,sum_product]
      simp only [deposit,sum_filter] at h'
      exact h'.le)
    exact hm p hp' hp''
  choose Q hQ h' using one
  refine ⟨t.V.biUnion Q, ?_, fun C hc hm a ha => h' a C hc
    (fun p hp => hm p (mem_biUnion.mpr ⟨a,ha,hp⟩))⟩
  apply le_trans (mul_le_mul_of_nonneg_right (nbiUnion ..) hb.le)
  rw [sum_mul]
  exact (sum_le_sum (fun i _ => hQ i)).trans (total_weight m H U h L hH hh hl hL hp)

end Charge

/-! ## Reflected coordinates, quadrilaterals, and nested cones -/

section Geo

lemma slope_swap (i j : Bool) (p q : Plane) : slope i j p q = slope i j q p := by
  unfold slope
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

lemma line_swap (p q : Plane) (h : p 0 ≠ q 0) : line q p = line p q := by
  have e : (line q p).1 = (line p q).1 := slope_swap false false q p
  apply Prod.ext e
  have h1 := line_snd h
  have h2 := line_fst q p
  unfold height at h1 h2
  rw [e] at h2
  linarith

lemma line_value (i j : Bool) (p q : Plane) (a : ℝ) :
    Y j (onGraph (line p q) a) = Y j p + slope i j p q * (flipR i a - X i p) := by
  have h : Y j (onGraph (line p q) a) = flipR j (height (line p q) a) := rfl
  rw [h]
  cases i <;> cases j <;>
    simp only [Bool.false_eq_true, ↓reduceIte,slope,X,Y,flipR,height,line, show ∀ x y : ℝ, -x - -y = -(x-y) by intros; ring, div_neg] <;> ring

lemma on_segment (i : Bool) {p q : Plane} (a : ℝ) (h : X i p < X i q)
    (ha : X i p ≤ flipR i a) (hb : flipR i a ≤ X i q)
    {C : Set Plane} (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) :
    onGraph (line p q) a ∈ C := by
  cases i
  · exact on_line a h ha hb hc hp hq
  · simp [X,flipR] at h ha hb
    rw [line_swap _ _ h.ne]
    exact on_line a h hb ha hc hq hp

lemma v_inside (j : Bool) {C : Set Plane} (hc : Convex ℝ C) {p q r : Plane}
    (hp : p ∈ C) (hr : r ∈ C) (h1 : p 0 = q 0) (h2 : r 0 = q 0)
    (h3 : Y j p ≤ Y j q) (h4 : Y j q ≤ Y j r) : q ∈ C := by
  cases j
  · exact vertical_mem hc hp hr h1 h2 h3 h4
  · simp [Y,flipR] at h3 h4
    exact vertical_mem hc hr hp h2 h1 h4 h3

def Band (j : Bool) (p q u : Plane) := p 0 < u 0 ∧ u 0 < q 0 ∧
  Y j (onGraph (line p q) (u 0)) ≤ Y j u

def far (i : Bool) (p q : Plane) := if i then p else q

lemma Band.after {j : Bool} {p q u : Plane} (h : Band j p q u) (i : Bool) :
    X i u < X i (far i p q) := by
  cases i <;> simp [X,flipR,far,h.1,h.2.1]

lemma slope_value (i j : Bool) (p q : Plane) (h : X i p ≠ X i q) :
    slope i j p q * (X i q - X i p) = Y j q - Y j p :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)

lemma Band.low {j : Bool} {p q u : Plane} (h : Band j p q u) (i : Bool) :
    slope i j u (far i p q) ≤ slope i j p q := by
  have hl := h.2.2
  rw [line_value i j] at hl
  change Y j p + slope i j p q * (X i u - X i p) ≤ Y j u at hl
  have he : Y j (far i p q) = Y j p + slope i j p q * (X i (far i p q) - X i p) := by
    cases i
    · have h0 : X false p ≠ X false q := (h.1.trans h.2.1).ne
      simp only [far, Bool.false_eq_true,↓reduceIte,slope_value _ _ _ _ h0]
      ring
    · simp [far]
  have hh := h.after i
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hh)
  rw [slope_value _ _ _ _ hh.ne]
  linarith

def above (i j : Bool) (u v w : Plane) :=
  Y j u + slope i j u v * (X i w - X i u) < Y j w

lemma above_flip (i j : Bool) (u v w : Plane) (h : X i u ≠ X i v) :
    above (!i) j v u w ↔ above i j u v w := by
  simp only [above,X_flip,slope_flip,slope_swap i j v u]
  have he := slope_value i j u v h
  constructor <;> intro <;> linarith

lemma above_iff {i j : Bool} {u v w : Plane} (h : X i u < X i w) :
    above i j u v w ↔ slope i j u v < slope i j u w := by
  rw [← mul_lt_mul_iff_of_pos_right (sub_pos.mpr h),slope_value _ _ _ _ h.ne]
  unfold above
  constructor <;> intro <;> linarith

lemma quad_inside {i j : Bool} {p q u v e : Plane}
    (hv : Band j p q v) (huv : X i u < X i v) (hve : X i v < X i e)
    (h : above i j u v e) {C : Set Plane} (hc : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C) (he : e ∈ C) : v ∈ C := by
  have h1 := on_line (v 0) (hv.1.trans hv.2.1) hv.1.le hv.2.1.le hc hp hq
  have h2 := on_segment i (v 0) (huv.trans hve) huv.le hve.le hc hu he
  apply v_inside (q := v) j hc h1 h2 rfl rfl hv.2.2
  rw [line_value i j]
  change _ ≤ Y j u + slope i j u e * (X i v - X i u)
  have h3 := mul_le_mul_of_nonneg_right ((above_iff (huv.trans hve)).mp h).le
    (sub_nonneg.mpr huv.le)
  rw [slope_value _ _ _ _ huv.ne] at h3
  linarith

def Separates (i : Bool) (a : ℝ) (u e : Plane) :=
  dir a u = i ∧ X i u ≤ flipR i a ∧ flipR i a ≤ X i e

lemma Away.cut {path : Path} {u e : Plane} (h : Away path u e) {i : Bool}
    (hx : X i u < X i e) : ∃ a ∈ path u, a ∈ path e ∧ Separates i a u e := by
  obtain ⟨a,ha,ha',h⟩ := h
  refine ⟨a,ha,ha',?_⟩
  cases i <;> simp [Separates,X,dir,flipR] at * <;> grind

lemma Away.beyond {path : Path} {u e v : Plane} (h : Away path u e) {i : Bool}
    (hx : X i u < X i e) (h' : same (path u) u v) : X i v < X i e := by
  obtain ⟨a,ha,_,hn⟩ := h
  have he := h' a ha
  cases i <;> simp [X,flipR] at hx ⊢ <;> grind

def cone (P : Finset Plane) (i j : Bool) (b : ℝ) (g : Plane → ℝ) (u : Plane) :=
  (front P i u).filter (fun w => b ≤ slope i j u w ∧ slope i j u w ≤ g u)

def below (i j : Bool) (g : Plane → ℝ) (u e : Plane) :=
  Y j e ≤ Y j u + g u * (X i e - X i u)

lemma slope_bounds {i j : Bool} {g : Plane → ℝ} {u e : Plane}
    (h : X i u < X i e) (h1 : below i j g u e) (h2 : below i j g e u) :
    g e ≤ slope i j u e ∧ slope i j u e ≤ g u := by
  unfold below at *
  constructor
  · rw [← mul_le_mul_iff_of_pos_right (sub_pos.mpr h),slope_value _ _ _ _ h.ne]
    linarith
  · rw [← mul_le_mul_iff_of_pos_right (sub_pos.mpr h),slope_value _ _ _ _ h.ne]
    linarith

lemma slope_between {i j : Bool} {b : ℝ} {u e w : Plane}
    (h : X i u < X i e) (h' : X i e < X i w)
    (h1 : b ≤ slope i j e w) (h2 : slope i j e w ≤ slope i j u e) :
    b ≤ slope i j u w ∧ slope i j u w ≤ slope i j u e := by
  have h3 := slope_value i j u e h.ne
  have h4 := slope_value i j e w h'.ne
  have h5 := slope_value i j u w (h.trans h').ne
  have he := sub_pos.mpr (h.trans h')
  constructor
  · apply le_of_mul_le_mul_right _ he
    linarith only [h3,h4,h5,mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h'.le),
      mul_le_mul_of_nonneg_right (h1.trans h2) (sub_nonneg.mpr h.le)]
  · apply le_of_mul_le_mul_right _ he
    linarith only [h3,h4,h5,mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h'.le)]

lemma cones {P : Finset Plane} {C : Set Plane} (hc : Convex ℝ C)
    {i j : Bool} {p q u e : Plane} {g : Plane → ℝ} {a : ℝ}
    (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C) (he : e ∈ C)
    (hbu : Band j p q u) (hbe : Band j p q e)
    (h : X i u < X i e) (h1 : below i j g u e) (h2 : below i j g e u)
    (ha : Separates i a u e) :
    ∀ w ∈ cone P i j (slope i j p q) g e,
      w ∈ cone P i j (slope i j p q) g u ∧ onGraph (line u w) a ∈ C := by
  intro w hw
  obtain ⟨hf,hl,hr⟩ := mem_filter.mp hw
  obtain ⟨hw,hx⟩ := mem_filter.mp hf
  obtain ⟨hs,ht⟩ := slope_bounds h h1 h2
  obtain ⟨hb,hc'⟩ := slope_between h hx hl (hr.trans hs)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hw,h.trans hx⟩,hb,hc'.trans ht⟩,?_⟩
  have hh : far i p q ∈ C := by unfold far; split <;> assumption
  have hq' := on_segment i a (hbu.after i) ha.2.1 (ha.2.2.trans (hbe.after i).le) hc hu hh
  have he' := on_segment i a h ha.2.1 ha.2.2 hc hu he
  apply v_inside (q := onGraph (line u w) a) j hc hq' he' rfl rfl
  · rw [line_value i j,line_value i j]
    exact add_le_add_right (mul_le_mul_of_nonneg_right ((hbu.low i).trans hb)
      (sub_nonneg.mpr ha.2.1)) _
  · rw [line_value i j,line_value i j]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr ha.2.1)) _

end Geo

/-! ## Selecting anchors and discarding exceptional apices -/

section Rich

def inside (a b : Edge) (z : Plane) :=
  ∀ C : Set Plane, Convex ℝ C → a.1 ∈ C → a.2 ∈ C → b.1 ∈ C → b.2 ∈ C → z ∈ C

def fat (P : Finset Plane) (τ : ℝ) (a b : Edge) :=
  τ ≤ num (P.filter (inside a b))

def qualifying (P : Finset Plane) (C : Set Plane) (τ : ℝ) (a b : Edge) :=
  a.1 ∈ C ∧ a.2 ∈ C ∧ b.1 ∈ C ∧ b.2 ∈ C ∧ fat P τ a b

def witnesses (P : Finset Plane) (C : Set Plane) (τ : ℝ) (a : Edge) :=
  (P ×ˢ P).filter (qualifying P C τ a)

lemma count_pairs {ι α : Type*} (s : Finset ι) (t : Finset α) (f : ι → α → Prop) :
    num ((s ×ˢ t).filter fun a => f a.1 a.2) = ∑ i ∈ s, num (t.filter (f i)) := by
  simp only [nfilter,sum_product]

lemma rich_net (P : Finset Plane) (hp : P.Nonempty) (τ q : ℝ)
    (hq : q*num P ≤ τ) (z : ℕ) :
    ∃ Z : Finset Plane, num Z ≤ z ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ v ∈ Z, v ∉ C) →
        ∑ a ∈ P ×ˢ P, num (witnesses P C τ a) ≤ Real.exp (-(z:ℝ)*q) * num P ^ 4 := by
  let A := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun e => fat P τ e.1 e.2
  obtain ⟨Z,hZ,h⟩ := thin P hp A (fun e => inside e.1 e.2) q
    (fun a ha => hq.trans (mem_filter.mp ha).2) z
  refine ⟨Z,Nat.cast_le.mpr hZ,?_⟩
  intro C hc hm
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_left
    (le_trans (nmono (filter_subset ..)) ?_) (Real.exp_pos _).le))
  · unfold witnesses
    let f := qualifying P C τ
    apply le_trans (le_of_eq (count_pairs (P ×ˢ P) (P ×ˢ P) f).symm)
    apply nmono
    intro e he
    obtain ⟨he,h1,h2,h3,h4,hf⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hf⟩, fun i hi hu => hm i hi (hu C hc h1 h2 h3 h4)⟩
  simp only [nprod]
  exact le_of_eq (by ring)

lemma same.beyond {V : Finset ℝ} {u e v : Plane} (hu : same V u v) {i : Bool}
    (hx : X i u < X i e) (hne : ¬same V u e) : X i v < X i e := by
  unfold same at hne
  push Not at hne
  obtain ⟨a,ha,h⟩ := hne
  have he := hu a ha
  cases i <;> simp [X,flipR] at hx ⊢ <;> grind

def later (V : Finset ℝ) (S : Finset Plane) (i j : Bool) (u v : Plane) :=
  S.filter (fun e => X i u < X i e ∧ ¬same V u e ∧ above i j u v e)

def wrong (V : Finset ℝ) (S : Finset Plane) (i j : Bool) (φ : ℝ) (u : Plane) :=
  S.filter (fun v => X i u < X i v ∧ same V u v ∧ φ ≤ num (later V S i j u v))

def apices (V : Finset ℝ) (S : Finset Plane) (i j : Bool) (φ τ : ℝ) :=
  S.filter (fun u => τ ≤ num (wrong V S i j φ u))

lemma many_witnesses {V : Finset ℝ} {P S : Finset Plane} {C : Set Plane} {p q : Plane} {i j : Bool}
    {φ τ : ℝ} (ht : 0 < τ) (hp : p ∈ C) (hq : q ∈ C)
    (hs : S ⊆ P) (hc : ∀ u ∈ S, u ∈ C) (hb : ∀ u ∈ S, Band j p q u)
    {u : Plane} (hu : u ∈ apices V S i j φ τ) :
    φ ≤ num ((P.filter fun e => (u,e) ∈ witnesses P C τ (p,q))) := by
  obtain ⟨hu,hw⟩ := mem_filter.mp hu
  have hn := card_pos.mp (Nat.cast_pos.mp (ht.trans_le hw))
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (slope i j u) hn
  obtain ⟨hv,huv,_,hv'⟩ := mem_filter.mp hv
  apply hv'.trans
  apply nmono
  intro e he
  obtain ⟨he,hue,hne,ha⟩ := mem_filter.mp he
  have he' := hs he
  refine mem_filter.mpr ⟨he',mem_filter.mpr ⟨mem_product.mpr ⟨hs hu,he'⟩,hp,hq,
    hc u hu,hc e he,hw.trans (nmono ?_)⟩⟩
  intro t ht'
  have hmt := hmax t ht'
  obtain ⟨ht',hut,hut',_⟩ := mem_filter.mp ht'
  refine mem_filter.mpr ⟨hs ht',fun K hK h1 h2 h3 h4 => ?_⟩
  have hlow := (above_iff hue).mp ha
  exact quad_inside (hb t ht') hut (hut'.beyond hue hne)
    ((above_iff hue).mpr (hmt.trans_lt hlow)) hK h1 h2 h3 h4

lemma nrows {ι α : Type*} [DecidableEq ι] [DecidableEq α] {A : Finset (ι × α)} {s : Finset ι} {t : Finset α}
    (h : A ⊆ s ×ˢ t) :
    ∑ i ∈ s, num (t.filter (fun j => (i,j) ∈ A)) = num A := by
  simp only [nfilter,← sum_product' ]
  rw [← nfilter]
  congr 1
  ext x
  exact mem_filter.trans (and_iff_right_of_imp fun h' => h h')

lemma few_apices {V : Finset ℝ} {P S : Finset Plane} {C : Set Plane} {p q : Plane} {j : Bool}
    {φ τ b : ℝ} (ht : 0 < τ) (hf : 0 < φ) (hp : p ∈ C) (hq : q ∈ C)
    (hs : S ⊆ P) (hc : ∀ u ∈ S, u ∈ C) (hb : ∀ u ∈ S, Band j p q u)
    (h : num (witnesses P C τ (p,q)) ≤ b*φ) (i : Bool) :
    num (apices V S i j φ τ) ≤ b := by
  let A := witnesses P C τ (p,q)
  let f := fun u => num (P.filter fun e => (u,e) ∈ A)
  have hA : ∑ u ∈ P, f u = num A := nrows (s := P) (t := P) (A := A) (filter_subset ..)
  apply le_of_mul_le_mul_right _ hf
  apply le_trans _ h
  rw [← hA]
  apply le_trans _ (markov P f φ (fun _ _ => nnonneg _))
  apply mul_le_mul_of_nonneg_right _ hf.le
  exact nmono fun u hu => mem_filter.mpr
    ⟨hs (mem_filter.mp hu).1,many_witnesses ht hp hq hs hc hb hu⟩

def Clean (V : Finset ℝ) (S : Finset Plane) (j : Bool) (φ τ : ℝ) :=
  S \ (apices V S false j φ τ ∪ apices V S true j φ τ)

lemma Clean.wrong_lt {V : Finset ℝ} {S : Finset Plane} {j : Bool}
    {φ τ : ℝ} {u : Plane} (h : u ∈ Clean V S j φ τ) (i : Bool) :
    num (wrong V S i j φ u) < τ := by
  obtain ⟨hu,h⟩ := mem_sdiff.mp h
  by_contra! he
  have ha : u ∈ apices V S i j φ τ := mem_filter.mpr ⟨hu,he⟩
  cases i
  · exact h (mem_union_left _ ha)
  · exact h (mem_union_right _ ha)

lemma ndiff {ι : Type*} [DecidableEq ι] (s t : Finset ι) :
    num s ≤ num (s \ t) + num t := by
  apply le_trans _ (nunion ..)
  exact nmono fun i hi => by by_cases h : i ∈ t <;> simp [h,hi]

lemma many_clean {V : Finset ℝ} {P S : Finset Plane} {C : Set Plane} {p q : Plane} {j : Bool}
    {φ τ k : ℝ} (ht : 0 < τ) (hf : 0 < φ) (hp : p ∈ C) (hq : q ∈ C)
    (hs : S ⊆ P) (hc : ∀ u ∈ S, u ∈ C) (hb : ∀ u ∈ S, Band j p q u)
    (h : num (witnesses P C τ (p,q)) ≤ 0.001*k*φ) (hk : 0.482*k ≤ num S) :
    0.48*k ≤ num (Clean V S j φ τ) := by
  have hf' := few_apices (V := V) ht hf hp hq hs hc hb h
  unfold Clean
  linarith only [ndiff S (apices V S false j φ τ ∪ apices V S true j φ τ),
    nunion (apices V S false j φ τ) (apices V S true j φ τ),hf' true,hf' false,hk]

end Rich

lemma split_strict {S : Finset Plane} (hx : Xsep S) (n : ℕ) (hn : n ≤ S.card) :
    ∃ A B : Finset Plane, A ⊆ S ∧ B ⊆ S ∧ A.card = n ∧ B.card+n = S.card ∧
      ∀ u ∈ A, ∀ v ∈ B, u 0 < v 0 := by
  obtain ⟨A,B,he,hd,ha,h⟩ := by_rank (fun p : Plane => p 0) S n hn
  have hA : A ⊆ S := he ▸ subset_union_left
  have hB : B ⊆ S := he ▸ subset_union_right
  refine ⟨A,B,hA,hB,ha,?_,fun u hu v hv => (h u hu v hv).lt_of_ne ?_⟩
  · have hcard := card_union_of_disjoint hd
    rw [he] at hcard
    omega
  intro e
  exact disjoint_left.mp hd hu (by rw [hx u (hA hu) v (hB hv) e]; exact hv)

lemma anchor_sets {S : Finset Plane} {k : ℝ} (hx : Xsep S)
    (hk : 1000 ≤ k) (hs : k ≤ num S) :
    ∃ A B D : Finset Plane, A ⊆ S ∧ B ⊆ S ∧ D ⊆ S ∧
      0.015*k ≤ num A ∧ 0.015*k ≤ num B ∧ 0.968*k ≤ num D ∧
      ∀ p ∈ A, ∀ q ∈ B, p 0 < q 0 ∧ ∀ u ∈ D, p 0 < u 0 ∧ u 0 < q 0 := by
  let n := ⌈0.015*k⌉₊
  have he : 0.015*k ≤ n := Nat.le_ceil _
  have he' : (n : ℝ) < 0.015*k+1 := Nat.ceil_lt_add_one (by linarith)
  unfold num at hs
  have hn : n+n ≤ S.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith
  obtain ⟨A,E,hA,hE,h1,h2,ha⟩ := split_strict hx n (by omega)
  obtain ⟨D,B,hD,hB,h3,h4,hb⟩ := split_strict (hx.sub hE) (E.card-n) (by omega)
  have hc : B.card = n := by omega
  refine ⟨A,B,D,hA,hB.trans hE,hD.trans hE,by simpa [num,h1] using he,
    by simpa [num,hc] using he,?_,fun p hp q hq =>
    ⟨ha p hp q (hB hq),fun u hu => ⟨ha p hp u (hD hu),hb u hu q hq⟩⟩⟩
  have heq : num D + n + n = num S := by unfold num; norm_cast; omega
  unfold num at heq ⊢
  linarith

lemma band_half {p q : Plane} {D : Finset Plane} {k : ℝ}
    (hD : 0.968*k ≤ num D) (hd : ∀ u ∈ D, p 0 < u 0 ∧ u 0 < q 0) :
    ∃ j : Bool, 0.482*k ≤ num (D.filter (Band j p q)) := by
  have h : D ⊆ D.filter (Band false p q) ∪ D.filter (Band true p q) := by
    intro u hu
    simp [Band,Y,flipR,hu,(hd u hu).1,(hd u hu).2]
    exact le_total ..
  have h' := (nmono h).trans (nunion ..)
  have hn := nnonneg (D.filter (Band false p q))
  by_cases he : 0.482*k ≤ num (D.filter (Band false p q))
  · exact ⟨false,he⟩
  exact ⟨true,by linarith⟩

lemma choose_anchors {P A B : Finset Plane} (ha : A ⊆ P) (hb : B ⊆ P)
    {k φ : ℝ} (hk : 0 < k) (hf : 0 < φ)
    (h1 : 0.015*k ≤ num A) (h2 : 0.015*k ≤ num B)
    (bad : Edge → Prop) [DecidablePred bad] (f : Edge → ℝ) (hn : ∀ a, 0 ≤ f a)
    (hbad : num ((P ×ˢ P).filter bad) ≤ 0.0001*k^2)
    (hsum : ∑ a ∈ P ×ˢ P, f a ≤ (0.0001*k^2)*(0.001*k*φ)) :
    ∃ p ∈ A, ∃ q ∈ B, ¬bad (p,q) ∧ f (p,q) ≤ 0.001*k*φ := by
  let b := (P ×ˢ P).filter bad
  let c := (P ×ˢ P).filter (fun a => 0.001*k*φ ≤ f a)
  have hc : num c ≤ 0.0001*k^2 :=
    le_of_mul_le_mul_right ((markov _ _ _ (fun _ _ => hn _)).trans hsum) (by positivity)
  by_contra! h
  have hsub : A ×ˢ B ⊆ b ∪ c := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hA,hB⟩ := mem_product.mp hpq
    have h' := mem_product.mpr ⟨ha hA,hb hB⟩
    by_cases he : bad (p,q)
    · exact mem_union_left _ (mem_filter.mpr ⟨h',he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h',(h p hA q hB he).le⟩)
  have hh := (nmono hsub).trans (nunion b c)
  rw [nprod] at hh
  change num b ≤ _ at hbad
  nlinarith only [hh,hbad,hc,mul_le_mul h1 h2 (by positivity) (nnonneg _),sq_pos_of_pos hk]

lemma harvest {P S : Finset Plane} {C : Set Plane} {k τ φ : ℝ}
    (hx : Xsep P) (hs : S ⊆ P) (hc : ∀ u ∈ S, u ∈ C)
    (hk : 1000 ≤ k) (hn : k ≤ num S) (ht : 0 < τ) (hf : 0 < φ)
    (V : Finset ℝ) (bad : Edge → Prop) [DecidablePred bad]
    (hbad : num ((P ×ˢ P).filter bad) ≤ 0.0001*k^2)
    (hsum : ∑ a ∈ P ×ˢ P, num (witnesses P C τ a) ≤ (0.0001*k^2)*(0.001*k*φ)) :
    ∃ (p q : Plane) (j : Bool) (D : Finset Plane),
      p ∈ C ∧ q ∈ C ∧ p 0 < q 0 ∧ ¬bad (p,q) ∧ D ⊆ S ∧
      (∀ u ∈ D, Band j p q u) ∧ 0.48*k ≤ num (Clean V D j φ τ) := by
  obtain ⟨A,B,E,hA,hB,hE,ha,hb,he,H⟩ := anchor_sets (hx.sub hs) hk hn
  obtain ⟨p,hp,q,hq,hb',hh⟩ := choose_anchors (hA.trans hs) (hB.trans hs) (by linarith)
    hf ha hb bad (fun a => num (witnesses P C τ a)) (fun _ => nnonneg _) hbad hsum
  obtain ⟨hpq,hx'⟩ := H p hp q hq
  obtain ⟨j,hj⟩ := band_half he hx'
  let D := E.filter (Band j p q)
  have hd : D ⊆ S := (filter_subset ..).trans hE
  have hu : ∀ u ∈ D, Band j p q u := fun _ h => (mem_filter.mp h).2
  exact ⟨p,q,j,D,hc _ (hA hp),hc _ (hB hq),hpq,hb',hd,hu,
    many_clean ht hf (hc _ (hA hp)) (hc _ (hB hq)) (hd.trans hs)
      (fun u h => hc u (hd h)) hu hh hj⟩

/-! ## Truncating the number of useful partners and averaging across rounds -/

section Links

def link (V : Finset ℝ) (S : Finset Plane) (i j : Bool) (p q : Plane) (φ : ℝ)
    (u v : Plane) : Prop :=
  X i u < X i v ∧ slope i j p q ≤ slope i j u v ∧
    v ∉ wrong V S i j φ u ∧ u ∉ wrong V S (!i) j φ v

abbrev bit (p : Prop) : ℝ := if p then 1 else 0
lemma bit_one (p : Prop) (h : p) : bit p = 1 := if_pos h
lemma bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

def attempts (V : Finset ℝ) (S : Finset Plane) (j : Bool) (p q : Plane) (φ : ℝ)
    (u v : Plane) :=
  bit (link V S false j p q φ u v) + bit (link V S true j p q φ u v) +
    bit (v ∈ wrong V S false j φ u) + bit (v ∈ wrong V S true j φ u)

lemma pair_tries (V : Finset ℝ) (S : Finset Plane) (j : Bool) (p q : Plane) (φ : ℝ)
    (u v : Plane) (he : u 0 = v 0 → u = v) :
    1 ≤ attempts V S j p q φ u v + attempts V S j p q φ v u + bit (u = v) := by
  have aux (x y : Plane) (h : x 0 < y 0) :
      1 ≤ attempts V S j p q φ x y + attempts V S j p q φ y x := by
    let L := link V S false j p q φ x y
    let R := link V S true j p q φ y x
    have h0 : X false x < X false y := h
    have h1 : X true y < X true x := neg_lt_neg h
    have h2 : slope true j y x = -slope false j x y := by
      rw [slope_swap]; exact slope_flip false ..
    have h3 : slope true j p q = -slope false j p q := slope_flip false ..
    have hor : L ∨ R ∨ y ∈ wrong V S false j φ x ∨ x ∈ wrong V S true j φ y := by
      simp only [L,R,link,Bool.not_false,Bool.not_true,h0,h1,true_and,h2,h3,neg_le_neg_iff]
      grind
    have hL := bit_nn (link V S false j p q φ x y)
    have hR := bit_nn (link V S true j p q φ y x)
    have hA := bit_nn (link V S false j p q φ y x)
    have hB := bit_nn (link V S true j p q φ x y)
    have hC := bit_nn (y ∈ wrong V S false j φ x)
    have hD := bit_nn (x ∈ wrong V S true j φ y)
    have hE := bit_nn (y ∈ wrong V S true j φ x)
    have hF := bit_nn (x ∈ wrong V S false j φ y)
    unfold L R at hor
    unfold attempts
    rcases hor with h|h|h|h <;>
      linarith only [bit_one _ h,hL,hR,hA,hB,hC,hD,hE,hF]
  rcases lt_trichotomy (u 0) (v 0) with h|h|h
  · linarith only [aux u v h,bit_nn (u=v)]
  · rw [bit_one _ (he h)]
    exact le_add_of_nonneg_left (by unfold attempts; repeat' first | apply add_nonneg | apply bit_nn)
  · linarith only [aux v u h,bit_nn (u=v)]

lemma sum_bits {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ i ∈ s, bit (p i) = num (s.filter p) := by
  rw [nfilter]
  apply sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [bit,h]

lemma part_pairs {A S : Finset Plane} {V : Finset ℝ} {j : Bool} {φ τ : ℝ}
    (p q : Plane) (hx : Xsep A) (ha : A ⊆ Clean V S j φ τ) :
    (num A)^2 ≤ 2*((∑ u ∈ A, ∑ v ∈ A, bit (link V S false j p q φ u v)) +
      (∑ u ∈ A, ∑ v ∈ A, bit (link V S true j p q φ u v)) + 2*num A*τ) + num A := by
  let f := attempts V S j p q φ
  have h : ∑ u ∈ A, ∑ _v ∈ A, (1:ℝ) ≤
      ∑ u ∈ A, ∑ v ∈ A, (f u v + f v u + bit (u=v)) := by
    exact sum_le_sum fun u hu => sum_le_sum fun v hv => pair_tries _ _ _ _ _ _ _ _ (hx u hu v hv)
  have he : (∑ u ∈ A, ∑ v ∈ A, bit (u=v)) = num A := by
    have hv (u : Plane) (hu : u ∈ A) : (∑ v ∈ A, bit (u=v)) = 1 := by
      rw [sum_bits,show A.filter (Eq u) = {u} by ext; simp; grind]
      simp [num]
    rw [sum_congr rfl hv]
    simp [num]
  have hw (i : Bool) : ∑ u ∈ A, ∑ v ∈ A, bit (v ∈ wrong V S i j φ u) ≤ num A * τ := by
    apply nsum
    intro u hu
    rw [sum_bits]
    exact (nmono (fun x hx => (mem_filter.mp hx).2)).trans (Clean.wrong_lt (ha hu) i).le
  simp only [sum_add_distrib,he] at h
  rw [sum_comm (f := fun u v => f v u)] at h
  have h0 : (∑ u ∈ A, ∑ _v ∈ A, (1:ℝ)) = num A ^2 := by simp [num,sq]
  rw [h0] at h
  simp only [f,attempts,sum_add_distrib] at h
  linarith only [h,hw true,hw false]

def gain (B : Finset Plane) (w : Plane → Plane → ℝ)
    (l : Plane → Plane → Prop) (h : ℝ) (u : Plane) :=
  min h (∑ v ∈ B, w u v * bit (l u v))

lemma gain_nn {B : Finset Plane} {w : Plane → Plane → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    {h : ℝ} (hh : 0 ≤ h) (l : Plane → Plane → Prop) (u : Plane) :
    0 ≤ gain B w l h u :=
  le_min hh (sum_nonneg fun _ _ => mul_nonneg (hw ..) (bit_nn _))

lemma part_scale (A B : Finset Plane) (w : Plane → Plane → ℝ)
    (l : Plane → Plane → Prop) (h a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hm : a*num A ≤ h) (hw : ∀ u v, 0 ≤ w u v)
    (he : ∀ u ∈ A, ∀ v ∈ A, w u v = 1) (hab : A ⊆ B) :
    a * (∑ u ∈ A, ∑ v ∈ A, bit (l u v)) ≤ ∑ u ∈ A, gain B w l h u := by
  rw [mul_sum]
  refine sum_le_sum fun u hu => le_min ?_ ?_
  · apply le_trans _ hm
    apply mul_le_mul_of_nonneg_left _ ha
    simpa using nsum (s := A) (fun v => bit (l u v)) 1
      (fun v _ => by unfold bit; split <;> simp)
  · rw [mul_sum]
    apply le_trans _ (sum_sub hab (fun v _ => mul_nonneg (hw u v) (bit_nn _)))
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
      (ha'.trans_eq (he u hu v hv).symm) (bit_nn _)

lemma part_gain {A B S : Finset Plane} {V : Finset ℝ} {j : Bool} {φ h : ℝ}
    (p q : Plane) (hx : Xsep A) (ha : A ⊆ Clean V S j φ (0.05*h))
    (hh : 0 < h) (w : Plane → Plane → ℝ) (hw : ∀ u v, 0 ≤ w u v)
    (he : ∀ u ∈ A, ∀ v ∈ A, w u v = 1) (hab : A ⊆ B) :
    (0.38*h - 0.5)*num A - 0.1152*h^2 ≤
      ∑ u ∈ A, (gain B w (link V S false j p q φ) h u + gain B w (link V S true j p q φ) h u) := by
  have hpp := part_pairs p q hx ha
  rw [sum_add_distrib]
  have hs (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : a*num A ≤ h)
      (hc : (0.38*h - 0.5)*num A - 0.1152*h^2 ≤
        a*(num A^2/2 - 2*num A*(0.05*h)-num A/2)) :
      (0.38*h - 0.5)*num A - 0.1152*h^2 ≤
      (∑ u ∈ A, gain B w (link V S false j p q φ) h u) +
      ∑ u ∈ A, gain B w (link V S true j p q φ) h u := by
    apply le_trans _ (add_le_add
      (part_scale A B w _ h a ha ha' hm hw he hab)
      (part_scale A B w _ h a ha ha' hm hw he hab))
    rw [← mul_add]
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith only [hpp]) ha)
  rcases le_total (num A) h with h1|h1
  · apply hs 1 zero_le_one le_rfl (by simpa using h1)
    nlinarith only [sq_nonneg (num A-0.48*h)]
  · have hp := hh.trans_le h1
    apply hs (h/num A) (by positivity) ((div_le_one hp).mpr h1) (by field_simp <;> norm_num)
    rw [show h/num A * (num A^2/2 - 2*num A*(0.05*h)-num A/2) =
      h*(num A/2 - 0.1*h-0.5) by field_simp; ring]
    nlinarith

lemma joined_nn {P V M T B} (r : Round P V M T B) (u v : Plane) : 0 ≤ Joined r u v := by
  unfold Joined
  split <;> simp

lemma fibers {ι α : Type*} [DecidableEq α] (s : Finset ι) (g : ι → α) (f : ι → ℝ) :
    ∑ a ∈ s.image g, ∑ x ∈ s with g x = a, f x = ∑ x ∈ s, f x :=
  sum_fiberwise_of_maps_to (fun _ h => mem_image_of_mem _ h) _

lemma fiber_card {ι α : Type*} [DecidableEq α] (s : Finset ι) (g : ι → α) :
    ∑ a ∈ s.image g, num (s.filter fun x => g x = a) = num s := by
  simpa [num] using fibers s g (fun _ => 1)

lemma round_gain {P V M T B} (r : Round P V M T B) {D S : Finset Plane}
    {j : Bool} {φ h k : ℝ} (p q : Plane) (hx : Xsep D)
    (ha : D ⊆ Clean V S j φ (0.05*h)) (hd : 0.48*k ≤ num D)
    (hh : 1000 ≤ h) (hk : 0 < k) (ht : h*T = k) (hc : num (D.image r.part) ≤ T) :
    0.0668*h*k ≤ ∑ u ∈ D,
      (gain D (Joined r) (link V S false j p q φ) h u +
       gain D (Joined r) (link V S true j p q φ) h u) := by
  rw [← fibers D r.part]
  let A := fun a => D.filter (fun v => r.part v = a)
  apply le_trans (b := ∑ a ∈ D.image r.part,
    ((0.38*h - 0.5)*num (A a) - 0.1152*h^2))
  · unfold A
    rw [sum_sub_distrib,← mul_sum,fiber_card,sum_const,nsmul_eq_mul]
    change _ ≤ _ - num (D.image r.part) * _
    have he : h^2*T = h*k := by rw [sq,mul_assoc,ht]
    linarith only [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 0.38*h-0.5),
      mul_le_mul_of_nonneg_left hc (sq_nonneg h),he,
      mul_le_mul_of_nonneg_right hh hk.le,hk]
  refine sum_le_sum fun a _ => part_gain p q (hx.sub (filter_subset ..))
    ((filter_subset ..).trans ha) (by linarith) _ (joined_nn r) ?_ (filter_subset ..)
  intro u hu v hv
  exact if_pos ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

lemma avg_gain {P : Finset Plane} {d : ℕ} {t : Tree d} {M J : ℕ} {T B : ℝ}
    (R : Fin J → Round P t.V M T B) (hJ : 0 < J)
    (D : Finset Plane) (l : Plane → Plane → Prop) (h : ℝ) :
    (∑ r, ∑ u ∈ D, gain D (Joined (R r)) l h u) ≤
      (J:ℝ) * ∑ u ∈ D, gain D (marks (t := t) R hJ).w l h u := by
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [gain, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  apply le_min
  · simpa [num] using nsum (s := univ) (fun r => gain D (Joined (R r)) l h u)
      h (fun _ _ => min_le_left ..)
  apply le_trans (sum_le_sum (s := univ) (fun r _ => min_le_right h
    (∑ v ∈ D, Joined (R r) u v * bit (l u v))))
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul]
  simp only [marks]
  apply le_of_eq
  field_simp

lemma direction_gain {P : Finset Plane} {d : ℕ} {t : Tree d} {M n : ℕ} {T B : ℝ}
    (R : Fin (2*n) → Round P t.V M T B) (hJ : 0 < 2*n)
    {D S : Finset Plane} {j : Bool} {φ h k : ℝ} (p q : Plane)
    (hx : Xsep D) (ha : D ⊆ Clean t.V S j φ (0.05*h)) (hd : 0.48*k ≤ num D)
    (hh : 1000 ≤ h) (hk : 0 < k) (ht : h*T = k)
    (hbad : ¬n ≤ misses Round.bad R (p,q))
    (hc : ∀ r, ¬(R r).bad (p,q) → num (D.image (R r).part) ≤ T) :
    ∃ i : Bool, 0.0167*h*k ≤ ∑ u ∈ D, gain D (marks (t := t) R hJ).w (link t.V S i j p q φ) h u := by
  let L := fun i => link t.V S i j p q φ
  let F := fun i r => ∑ u ∈ D, gain D (Joined (R r)) (L i) h u
  let G := fun i => ∑ u ∈ D, gain D (marks (t := t) R hJ).w (L i) h u
  let good := univ.filter fun r => ¬(R r).bad (p,q)
  have hg : (n:ℝ) ≤ num good := by
    have he := card_filter_add_card_filter_not (s := univ) (fun r => (R r).bad (p,q))
    rw [card_univ,Fintype.card_fin] at he
    unfold misses at hbad
    unfold good num
    norm_cast
    omega
  have hp : 0 < h := by linarith
  have hl : (n:ℝ)*(0.0668*h*k) ≤ ∑ r, (F false r + F true r) := by
    apply le_trans (mul_le_mul_of_nonneg_right hg (by positivity))
    have he : num good * (0.0668*h*k) = ∑ _ ∈ good, 0.0668*h*k := by simp [num]
    rw [he]
    apply le_trans _ (sum_sub (subset_univ good) (fun r _ => ?_))
    · refine sum_le_sum fun r hr => ?_
      simpa only [sum_add_distrib,F,L] using round_gain (R r) p q hx ha hd hh hk ht
        (hc r (mem_filter.mp hr).2)
    · exact add_nonneg (sum_nonneg fun _ _ => gain_nn (joined_nn _) hp.le _ _)
        (sum_nonneg fun _ _ => gain_nn (joined_nn _) hp.le _ _)
  rw [sum_add_distrib] at hl
  have up (i : Bool) : (∑ r, F i r) ≤ ((2*n:ℕ):ℝ) * G i := avg_gain (t := t) R hJ D _ h
  have hv := hl.trans (add_le_add (up false) (up true))
  push_cast at hv
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hg' : 0.0167*h*k ≤ G false
  · exact ⟨false,hg'⟩
  exact ⟨true,le_of_mul_le_mul_left (by
    change (n:ℝ) * _ ≤ (n:ℝ) * G true
    linarith only [hv,mul_lt_mul_of_pos_left (lt_of_not_ge hg') hn]) hn⟩

end Links

/-! ## Pruning and the harmonic upper bound on contributions -/

section Transport

lemma same.symm {V : Finset ℝ} {u v : Plane} (h : same V u v) : same V v u :=
  fun a ha => (h a ha).symm
lemma same.trans {V : Finset ℝ} {u v w : Plane} (h : same V u v) (h' : same V v w) :
    same V u w := fun a ha => (h a ha).trans (h' a ha)

def eligible (path : Path) (bad : Plane → Plane → Prop) (u v : Plane) :=
  Away path u v ∧ ¬bad u v ∧ ¬bad v u

lemma eligible.rev {path : Path} {bad : Plane → Plane → Prop} {u v : Plane}
    (h : eligible path bad u v) : eligible path bad v u :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

lemma Away.ne {path : Path} {u v : Plane} (h : Away path u v) : u 0 ≠ v 0 := by
  obtain ⟨a,_,_,hn⟩ := h
  exact fun e => hn (by rw [e])

lemma prune {U : Finset Plane} {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : num U ≤ 2*k)
    (path : Path) (bad : Plane → Plane → Prop)
    (he : ∀ u ∈ U, num (U.filter (bad u)) ≤ 2*(1e-11*s))
    (hn : ∀ u ∈ U, num (U.filter fun v => ¬Away path u v) ≤ 0.0003*s) :
    ∃ A ⊆ U, num U ≤ num A + 0.00004*k ∧
      ∀ u ∈ A, num (U.filter fun v => ¬eligible path bad u v) ≤ 0.000302*s := by
  let f := fun u => num (U.filter fun v => bad v u)
  let B := U.filter fun u => 1e-6*s ≤ f u
  have hB : num B ≤ 0.00004*k := by
    apply le_of_mul_le_mul_right _ (show 0 < 1e-6*s by positivity)
    refine (markov U f _ (fun _ _ => nnonneg _)).trans ?_
    unfold f
    rw [← incidence U U bad]
    exact (nsum _ _ he).trans (by nlinarith only [mul_le_mul_of_nonneg_right hu hs.le])
  refine ⟨U \ B,sdiff_subset, (ndiff U B).trans (by gcongr), ?_⟩
  intro u h
  obtain ⟨hu',hb⟩ := mem_sdiff.mp h
  have hf : f u < 1e-6*s := lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨hu',h⟩))
  apply le_trans _ ((nunion (U.filter fun v => ¬Away path u v)
    ((U.filter (bad u)) ∪ (U.filter fun v => bad v u))).trans ?_)
  · apply nmono
    intro v hv
    have hv := mem_filter.mp hv
    simp only [mem_union,mem_filter,eligible] at hv ⊢
    tauto
  · apply le_trans (add_le_add le_rfl (nunion ..))
    unfold f at hf
    linarith only [hn u hu',he u hu',hf,hs]

lemma X_ne {i : Bool} {u v : Plane} (h : u 0 ≠ v 0) : X i u ≠ X i v := by
  cases i <;> simp [X,flipR,h]

lemma trim {U A : Finset Plane} (ha : A ⊆ U) (i : Bool) (path : Path)
    (bad : Plane → Plane → Prop) (F : Plane → Finset Plane) {H E : ℝ}
    (hH : 0 < H) (hE : 0 ≤ E)
    (hex : ∀ u ∈ A, num (U.filter fun v => ¬eligible path bad u v) ≤ E)
    (h : ∀ u ∈ U, ∀ v ∈ U, X i u < X i v → eligible path bad u v → v ∈ F u) :
    num A ≤ num (A.filter (fun u => H ≤ num (F u))) + (E+H) := by
  let D := A.filter fun u => ¬H ≤ num (F u)
  rw [← nsplit A (fun u => H ≤ num (F u))]
  apply add_le_add le_rfl
  change num D ≤ E + H
  rcases D.eq_empty_or_nonempty with he|hd
  · rw [he]; simpa [num] using add_nonneg hE hH.le
  obtain ⟨u,hu,hm⟩ := exists_min_image _ (X i) hd
  obtain ⟨hua,hf⟩ := mem_filter.mp hu
  have hsub : D ⊆ (U.filter fun v => ¬eligible path bad u v) ∪ F u := by
    intro v hv
    have hvu := ha (mem_filter.mp hv).1
    by_cases hh : eligible path bad u v
    · have hl := (hm v hv).lt_of_ne (X_ne hh.1.ne)
      exact mem_union_right _ (h u (ha hua) v hvu hl hh)
    exact mem_union_left _ (mem_filter.mpr ⟨hvu,hh⟩)
  exact (nmono hsub).trans ((nunion ..).trans (add_le_add (hex u hua) (le_of_not_ge hf)))

lemma sweep {U A : Finset Plane} {V : Finset ℝ} (ha : A ⊆ U)
    (i : Bool) (path : Path) (bad : Plane → Plane → Prop)
    (D g : Plane → ℝ) (pay : ℝ → Plane → ℝ)
    {H n E h b depth : ℝ} (hH : 0 < H) (hn : H ≤ n)
    (hE : 0 ≤ E) (hh : 0 ≤ h) (hb : 0 ≤ b) (hd : 0 ≤ depth)
    (hg : ∀ u ∈ U, 0 ≤ g u ∧ g u ≤ h)
    (hD : ∀ u ∈ A, H ≤ D u ∧ D u ≤ n)
    (hex : ∀ u ∈ A, num (U.filter fun v => ¬eligible path bad u v) ≤ E)
    (hpath : ∀ u, path u ⊆ V ∧ num (path u) ≤ depth)
    (hpay : ∀ a ∈ V, ∑ u ∈ U, pay a u ≤ b)
    (hnn : ∀ a u, 0 ≤ pay a u)
    (hp : ∀ u ∈ A, ∀ v ∈ A, X i u < X i v → eligible path bad u v →
      ∃ a ∈ path v, g u / D u * D v ≤ pay a u) :
    ∑ u ∈ A, g u ≤ (depth*b + E*h) * (1 + Real.log (n/H)) := by
  have hpos (u) (hu : u ∈ A) := hH.trans_le (hD u hu).1
  have hq : ∑ u ∈ A, g u = ∑ u ∈ A, g u / D u * D u :=
    sum_congr rfl (fun u hu => (div_mul_cancel₀ _ (hpos u hu).ne').symm)
  rw [hq]
  refine harmonic A (fun u => g u / D u) D H n _ hH hn (by positivity)
    (fun u hu => div_nonneg (hg u (ha hu)).1 (hpos u hu).le) hD ?_
  intro z hz
  let S := A.filter fun u => D z ≤ D u
  obtain ⟨v,hv,hm⟩ := exists_max_image S (X i) ⟨z,mem_filter.mpr ⟨hz,le_rfl⟩⟩
  obtain ⟨hv',hvd⟩ := mem_filter.mp hv
  let R := U.filter fun u => ¬eligible path bad v u
  have h1 : (∑ u ∈ U, ∑ a ∈ path v, pay a u) ≤ depth*b := by
    rw [sum_comm]
    exact (nsum _ b (fun a ha => hpay a ((hpath v).1 ha))).trans
      (mul_le_mul_of_nonneg_right (hpath v).2 hb)
  have h2 : (∑ u ∈ U, if ¬eligible path bad v u then h else 0) ≤ E*h := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hex v hv') hh
  apply le_trans _ (add_le_add h1 h2)
  rw [sum_mul,← sum_add_distrib]
  apply le_trans _ (sum_sub (show S ⊆ U from (filter_subset ..).trans ha)
    (fun u _ => add_nonneg (sum_nonneg fun _ _ => hnn _ _) (by split <;> simp [hh])))
  apply sum_le_sum
  intro u hu
  obtain ⟨hu',hud⟩ := mem_filter.mp hu
  have hgu := hg u (ha hu')
  by_cases he : eligible path bad v u
  · rw [if_neg (not_not.mpr he),add_zero]
    have hl := (hm u hu).lt_of_ne (X_ne (Ne.symm he.1.ne))
    obtain ⟨a,ha',hap⟩ := hp u hu' v hv' hl he.rev
    exact (mul_le_mul_of_nonneg_left hvd (div_nonneg hgu.1 (hpos u hu').le)).trans
      (hap.trans (single_le_sum (f := fun a => pay a u) (fun _ _ => hnn _ _) ha'))
  rw [if_pos he]
  exact (mul_le_mul_of_nonneg_left hud (div_nonneg hgu.1 (hpos u hu').le)).trans
    ((div_mul_cancel₀ _ (hpos u hu').ne').trans_le
      (hgu.2.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => hnn _ _))))

lemma restore {U A : Finset Plane} {h r : ℝ} (ha : A ⊆ U)
    (g : Plane → ℝ) (hg : ∀ u ∈ U, g u ≤ h)
    (hn : num U ≤ num A + r) (hh : 0 ≤ h) :
    ∑ u ∈ U, g u ≤ (∑ u ∈ A, g u) + r*h := by
  have h1 : num (U \ A) + num A = num U := by
    unfold num
    exact_mod_cast (show (U \ A).card + A.card = U.card by
      rw [card_sdiff_of_subset ha]; exact Nat.sub_add_cancel (card_le_card ha))
  rw [← sum_sdiff ha, add_comm]
  exact add_le_add le_rfl ((nsum _ _ (fun u hu => hg u (mem_sdiff.mp hu).1)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hh))

lemma transport {U : Finset Plane} {V : Finset ℝ}
    (i : Bool) (path : Path) (bad : Plane → Plane → Prop)
    (F : Plane → Finset Plane) (g : Plane → ℝ) (pay : ℝ → Plane → ℝ)
    {k s n h b depth : ℝ} (hk : 0 < k) (hs : 0 < s) (hs' : s ≤ k) (hn : 0.001*k ≤ n)
    (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ depth) (hu : num U ≤ 2*k)
    (he : ∀ u ∈ U, num (U.filter (bad u)) ≤ 2*(1e-11*s))
    (hne : ∀ u ∈ U, num (U.filter fun v => ¬Away path u v) ≤ 0.0003*s)
    (hg : ∀ u ∈ U, 0 ≤ g u ∧ g u ≤ h)
    (hpath : ∀ u, path u ⊆ V ∧ num (path u) ≤ depth)
    (hpay : ∀ a ∈ V, ∑ u ∈ U, pay a u ≤ b)
    (hnn : ∀ a u, 0 ≤ pay a u)
    (hp : ∀ u ∈ U, ∀ v ∈ U, X i u < X i v → eligible path bad u v →
      v ∈ F u ∧ (0.001*k ≤ num (F u) →
      ∃ a ∈ path v, g u / min n (num (F u)) * num (F v) ≤ pay a u)) :
    ∑ u ∈ U, g u ≤ (depth*b + 0.000302*s*h) *
      (1 + Real.log (n/(0.001*k))) + 0.00135*k*h := by
  obtain ⟨A,ha,ha',hex⟩ := prune hk hs hu path bad he hne
  have ht := trim ha i path bad F (H := 0.001*k) (by positivity) (by positivity)
    hex (fun u hu v hv hl h => (hp u hu v hv hl h).1)
  let Z := A.filter (fun u => 0.001*k ≤ num (F u))
  have hza : Z ⊆ A := filter_subset ..
  have hz := hza.trans ha
  have h1 : num U ≤ num Z + 0.00135*k := by
    change num A ≤ num Z + _ at ht
    linarith
  refine (restore hz g (fun u hu => (hg u hu).2) h1 hh.le).trans (add_le_add ?_ le_rfl)
  refine sweep hz i path bad (fun u => min n (num (F u))) g pay (by positivity) hn
    (by positivity) hh.le hb hd hg (fun u hu => ⟨le_min hn (mem_filter.mp hu).2,min_le_left ..⟩)
    (fun u hu => hex u (hza hu)) hpath hpay hnn
    ?_
  intro u hu v hv hl he'
  obtain ⟨a,ha',hap⟩ := (hp u (hz hu) v (hz hv) hl he').2 (mem_filter.mp hu).2
  refine ⟨a,ha',le_trans (mul_le_mul_of_nonneg_left (min_le_right ..) ?_) hap⟩
  exact div_nonneg (hg u (hz hu)).1 (le_min (by linarith) (nnonneg _))

end Transport

/-! ## Contribution of a cone to a crossing net -/

section Pay
variable {P S D : Finset Plane} {d M : ℕ} {t : Tree d} {i j : Bool} {φ h : ℝ}
    {p q : Plane}

def partners (D : Finset Plane) (m : Marks P t M) (l : Plane → Plane → Prop) (u : Plane) :=
  D.filter (fun v => l u v ∧ m.w u v ≠ 0)

lemma gain_eq (D : Finset Plane) (m : Marks P t M) (l : Plane → Plane → Prop)
    (h : ℝ) (u : Plane) :
    gain D m.w l h u = min h (∑ v ∈ partners D m l u, m.w u v) := by
  unfold gain partners
  rw [sum_filter]
  congr 1
  apply sum_congr rfl
  intro v hv
  unfold bit
  split_ifs <;> simp_all only [mul_one,mul_zero] <;> tauto

lemma fee_flip (F : Finset Plane) (i j : Bool) (u : Plane) (H : ℝ) (v w : Plane) :
    fee F (slope i false u) H v w = fee F (slope i j u) H v w := by
  cases j
  · rfl
  unfold fee
  have he : (F.filter fun z =>
      (slope i false u v ≤ slope i false u z ∧ slope i false u z ≤ slope i false u w) ∨
      (slope i false u w ≤ slope i false u z ∧ slope i false u z ≤ slope i false u v)) =
      F.filter fun z =>
      (slope i true u v ≤ slope i true u z ∧ slope i true u z ≤ slope i true u w) ∨
      (slope i true u w ≤ slope i true u z ∧ slope i true u z ≤ slope i true u v) := by
    apply filter_congr
    intro a _
    simp only [slope_neg,neg_le_neg_iff]; tauto
  rw [he]

lemma pay_cone (m : Marks P t M) (l : Plane → Plane → Prop) (u : Plane)
    {a H U base : ℝ} {g : Plane → ℝ} {F : Finset Plane} {C : Set Plane}
    (ha : a ∈ t.path u) (hd : dir a u = i) (hh : 0 < H) (hu : H ≤ U) (h0 : 0 < h)
    (hb : H ≤ num (cone P i j base g u))
    (hp : partners D m l u ⊆ cone P i j base g u)
    (hf : ∀ w ∈ F, w ∈ cone P i j base g u ∧ onGraph (line u w) a ∈ C) :
    gain D m.w l h u / min U (num (cone P i j base g u)) * num F ≤ deposit m H U h a C u := by
  let Z := cone P i j base g u
  let A := front P i u
  have hz : Z ⊆ A := filter_subset ..
  have hz' : A ⊆ P := filter_subset ..
  have hh' := hh.trans_le hb
  rw [gain_eq]
  apply le_trans (b := ∑ w ∈ F, weight m H U h a u w) _ (sum_sub
    (fun w hw => mem_filter.mpr ⟨hz' (hz (hf w hw).1),(hf w hw).2⟩)
    (fun _ _ => weight_nn m (hh.trans_le hu) h0.le ..))
  rw [mul_comm, show num F = (F.card : ℝ) by rfl,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w hw
  have hw' := (hf w hw).1
  unfold weight
  rw [if_pos ha]
  rcases le_total (num Z) U with hsmall|hbig
  case inr =>
    rw [min_eq_left hbig]
    exact (div_le_div_of_nonneg_right (min_le_left ..) (hh.le.trans hu)).trans
      (le_add_of_nonneg_left (charge_nn ..))
  rw [min_eq_right hsmall]
  apply le_trans _ (le_add_of_nonneg_right (div_nonneg h0.le (hh.le.trans hu)))
  unfold charge
  dsimp only
  rw [hd,if_pos ⟨ha,hz hw'⟩]
  rw [div_eq_mul_inv]
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) (inv_nonneg.mpr hh'.le))
  rw [sum_mul]
  apply le_trans _ (sum_sub (hp.trans hz)
    (fun v _ => mul_nonneg (m.pos ..) (limited_nn (fee_nonneg ..))))
  refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (m.pos ..)
  rw [fee_flip _ _ j]
  have hlo := fee_lower A (slope i j u) H base (g u) v w (mem_filter.mp (hp hv)).2
    (mem_filter.mp hw').2 hh hb
  rw [limited,if_pos (((inv_le_inv₀ (hh.trans_le hu) hh').mpr hsmall).trans hlo)]
  exact hlo

def blocked (V : Finset ℝ) (i j : Bool) (g : Plane → ℝ) (u e : Plane) :=
  ¬same V u e ∧ ¬below i j g u e

lemma few_blocked (m : Marks P t M) {U : Finset Plane} {u v : Plane} {g : Plane → ℝ}
    (hd : D ⊆ S) (hu : U ⊆ S) (hu' : u ∈ S)
    (hv : v ∈ partners D m (link t.V S i j p q φ) u)
    (hg : g u = slope i j u v) :
    num (U.filter (blocked t.V i j g u)) ≤ 2*φ := by
  obtain ⟨hv,⟨hx,_,h1,h2⟩,hm⟩ := mem_filter.mp hv
  have hs := m.flat u v hm
  have h3 : num (later t.V S i j u v) < φ := lt_of_not_ge
    (fun h => h1 (mem_filter.mpr ⟨hd hv,hx,hs,h⟩))
  have hr : X (!i) v < X (!i) u := by rw [X_flip,X_flip]; linarith
  have h4 : num (later t.V S (!i) j v u) < φ := lt_of_not_ge
    (fun h => h2 (mem_filter.mpr ⟨hu',hr,hs.symm,h⟩))
  apply le_trans _ ((nunion (later t.V S i j u v) (later t.V S (!i) j v u)).trans
    (by linarith))
  apply nmono
  intro e he
  obtain ⟨he,ha,hb⟩ := mem_filter.mp he
  have hA : above i j u v e := by
    unfold below at hb
    rw [hg] at hb
    exact lt_of_not_ge hb
  by_cases hl : X i u < X i e
  · exact mem_union_left _ (mem_filter.mpr ⟨hu he,hl,ha,hA⟩)
  have hne : ¬same t.V v e := fun h => ha (hs.trans h)
  have hr' : X (!i) v < X (!i) e := by rw [X_flip,X_flip]; linarith
  exact mem_union_right _
    (mem_filter.mpr ⟨hu he,hr',hne,(above_flip i j u v e hx.ne).mpr hA⟩)

lemma gain_upper (m : Marks P t M) {C : Set Plane} (hc : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (hd : D ⊆ S) (hs : S ⊆ P)
    (hC : ∀ u ∈ S, u ∈ C) (hB : ∀ u ∈ S, Band j p q u)
    {k s b W : ℝ} (hk : 0 < k) (hr : 0 < s) (hr' : s ≤ k) (hn : 0.001*k ≤ W)
    (hh : 0 < h) (hb : 0 ≤ b) (hu : num S ≤ 2*k)
    (hne : ∀ u, num (NearSet t.path P C u) ≤ 0.0003*s)
    (hpay : ∀ a ∈ t.V, ∑ u ∈ P, deposit m (0.001*k) W h a C u ≤ b) (i : Bool) :
    ∑ u ∈ D, gain D m.w (link t.V S i j p q (1e-11*s)) h u ≤
      (d*b + 0.000302*s*h) * (1 + Real.log (W/(0.001*k))) + 0.00135*k*h := by
  let l := link t.V S i j p q (1e-11*s)
  let U := D.filter fun u => (partners D m l u).Nonempty
  let f := gain D m.w l h
  have hUD : U ⊆ D := filter_subset ..
  have hU := hUD.trans hd
  have hP := hU.trans hs
  have eq : ∑ u ∈ D, f u = ∑ u ∈ U, f u := by
    symm
    refine sum_subset hUD ?_
    intro u hu hu'
    have he : partners D m l u = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => hu' (mem_filter.mpr ⟨hu,h⟩))
    unfold f
    rw [gain_eq,he,sum_empty,min_eq_right hh.le]
  have sel (u) (h : u ∈ U) := exists_max_image _ (slope i j u) (mem_filter.mp h).2
  choose! v hv hmax using sel
  let g := fun u => slope i j u (v u)
  let F := cone P i j (slope i j p q) g
  have insideF (u) (hu : u ∈ U) : partners D m l u ⊆ F u := by
    intro w hw
    have ht := hmax u hu w hw
    obtain ⟨hw,⟨hx,hl,-⟩,_⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs (hd hw),hx⟩,hl,ht⟩
  let bad := blocked t.V i j g
  have pay_nn (a u) : 0 ≤ deposit m (0.001*k) W h a C u := sum_nonneg fun _ _ => weight_nn m (by linarith : 0 < W) hh.le ..
  rw [eq]
  apply transport i t.path bad F _ (fun a u => deposit m (0.001*k) W h a C u) hk hr hr' hn
    hh hb (Nat.cast_nonneg d) ((nmono hU).trans hu)
  · exact fun u hu => few_blocked m hd hU (hU hu) (hv u hu) rfl
  · intro u _
    apply le_trans _ (hne u)
    exact nmono fun w hw => mem_filter.mpr
      ⟨hP (mem_filter.mp hw).1,hC _ (hU (mem_filter.mp hw).1),(mem_filter.mp hw).2⟩
  · exact fun _ _ => ⟨gain_nn m.pos hh.le _ _,min_le_left ..⟩
  · exact fun u => ⟨t.sub _,Nat.cast_le.mpr (t.width _)⟩
  · exact fun a ha => (sum_sub hP (fun _ _ => pay_nn ..)).trans (hpay a ha)
  · exact pay_nn
  intro u hu e he hx hgood
  obtain ⟨a,ha,ha',hsep⟩ := hgood.1.cut hx
  have hns : ¬same t.V u e := by
    obtain ⟨z,hz,_,hne'⟩ := hgood.1
    exact fun h => hne' (h z (t.sub _ hz))
  have h1 : below i j g u e := by_contra fun h => hgood.2.1 ⟨hns,h⟩
  have h2 : below i j g e u := by_contra fun h => hgood.2.2 ⟨fun h => hns h.symm,h⟩
  refine ⟨?_, fun hD => ⟨a,ha',?_⟩⟩
  · obtain ⟨hl,hr⟩ := slope_bounds hx h1 h2
    have hb' : slope i j p q ≤ g e := (mem_filter.mp (insideF e he (hv e he))).2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hP he,hx⟩,hb'.trans hl,hr⟩
  exact pay_cone m l u ha hsep.1 (by positivity) hn hh hD (insideF u hu)
    (cones hc hp hq (hC _ (hU hu)) (hC _ (hU he)) (hB _ (hU hu))
      (hB _ (hU he)) hx h1 h2 hsep)

end Pay

/-- Absolute sizes, thresholds and bounds for a single instance. -/
structure Plan (n k b : ℝ) where
  d : ℕ
  M : ℕ
  s : ℕ
  j : ℕ
  z : ℕ
  N : ℝ
  T : ℝ
  h : ℝ
  A : ℝ
  B : ℝ
  L : ℝ
  w : ℝ
  q : ℝ
  W : ℝ
  X0 : ℝ
  hk : 1000 ≤ k
  hn : k ≤ n
  hw : 0 < w
  hw' : w ≤ k
  hh : 1000 ≤ h
  hx : 0 < X0
  hj : 0 < 2*j
  hm : 0 < M
  hN : 0 < N
  hL : 0 ≤ L
  hW : 0.001*k ≤ W
  hlog : 1 + Real.log (W/(0.001*k)) ≤ L
  hT : h*T = k
  hM : n ≤ M*N
  hA : n ≤ (2:ℝ)^d * A + 1
  hq : q*n ≤ 0.05*h
  hc : (s:ℝ) + 2^d + 5.0625*N/(s+1) ≤ T
  hb : ((s:ℝ) + 2^d)^2 + 162*N ≤ B
  herr : Real.exp (-(j:ℝ)/50)*n^2 ≤ 0.0001*k^2
  hfat : Real.exp (-(z:ℝ)*q)*n^4 ≤ (0.0001*k^2)*(0.001*k*(1e-11*w))
  hgap : (d*X0 + 0.000302*w*h) * L + 0.00135*k*h < 0.0167*h*k
  budget : (2:ℝ)^d * (6.36563*((A+1)/(0.0003*w))^2) + 2*j*B + z +
    (L * (n * ((d:ℝ)*M)) + n * (d * (n * (h/W)))) / X0 ≤ b

lemma heavy_subset {P : Finset Plane} {C : Set Plane} {k : ℝ}
    (hk : 1000 ≤ k) (hc : k < mass P C) :
    ∃ S ⊆ P, (∀ u ∈ S, u ∈ C) ∧ k ≤ num S ∧ num S ≤ 2*k := by
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hc.le)
  have he' : num S = ⌈k⌉₊ := by simp [num,he]
  exact ⟨S, hs.trans (filter_subset ..), fun _ hu => (mem_filter.mp (hs hu)).2,
    (Nat.le_ceil k).trans_eq he'.symm, by rw [he']; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ k)]⟩

lemma Plan.net {P : Finset Plane} {k b : ℝ} (a : Plan (num P) k b) (hx : Xsep P) :
    Net P k b := by
  have hk : 0 < k := by linarith [a.hk]
  have hn : 0.001*k ≤ num P := by linarith [a.hn]
  have hP : P.Nonempty := card_pos.mp (Nat.cast_pos.mp (hk.trans_le a.hn))
  have hh : 0 < a.h := by linarith [a.hh]
  have hw := a.hw
  obtain ⟨t,F,hF,HF⟩ := slabs a.d P hx a.A (0.0003*a.w) (by positivity) a.hA
  have hT : (a.s : ℝ) + num t.V + 1 + 5.0625*a.N/(a.s+1) ≤ a.T := by
    linarith only [a.hc,t.cost]
  have hB : ((a.s:ℝ) + num t.V)^2 + 162*a.N ≤ a.B := by
    apply le_trans _ a.hb
    have hv := nnonneg t.V
    gcongr
    linarith [t.cost]
  obtain ⟨R,hR⟩ := partitions hP hx t.V a.M a.s a.j a.N a.T a.B a.hm a.hN a.hM hT hB
  let W := univ.biUnion (fun r => (R r).Q)
  have hW : num W ≤ 2*a.j*a.B :=
    (nbiUnion ..).trans ((nsum _ _ (fun r _ => (R r).cost)).trans (by simp [num]))
  obtain ⟨Z,hZ,HZ⟩ := rich_net P hP (0.05*a.h) a.q a.hq a.z
  let m := marks (t := t) R a.hj
  obtain ⟨Q,hQ,HQ⟩ := charge_net m _ _ _ _ _ (by positivity) a.hW a.hlog a.hL a.hx hh
  refine ⟨F ∪ W ∪ Z ∪ Q, ?_, ?_⟩
  · change num _ ≤ _
    exact (nunion ..).trans ((add_le_add ((nunion ..).trans
      (add_le_add ((nunion ..).trans (add_le_add hF hW)) hZ))
      ((le_div_iff₀ a.hx).mpr hQ)).trans a.budget)
  intro C hc h
  by_contra! hmiss
  have hf := HF C hc (fun u hu => hmiss u (by simp [hu]))
  have hq := HQ C hc (fun u hu => hmiss u (by simp [hu]))
  have hz := HZ C hc (fun u hu => hmiss u (by simp [hu]))
  obtain ⟨S,hs,hc',hs',hs''⟩ := heavy_subset a.hk h
  obtain ⟨p,q,j,D,hp,hq',hpq,hgood,hd,hband,hcl⟩ := harvest hx hs hc' a.hk hs'
    (by positivity : 0 < 0.05*a.h) (by positivity : 0 < 1e-11*a.w) t.V
    (fun e => a.j ≤ misses Round.bad R e) (hR.trans a.herr) (hz.trans a.hfat)
  let E := Clean t.V D j (1e-11*a.w) (0.05*a.h)
  have hed : E ⊆ D := sdiff_subset
  have hes := hed.trans hd
  have hcov (r) (hr : ¬(R r).bad (p,q)) : num (E.image (R r).part) ≤ a.T := by
    apply (R r).cover C hc _ p hp q hq' hpq hr
    · intro u hu
      exact ⟨hc' u (hes hu),(hband u (hed hu)).1.le,(hband u (hed hu)).2.1.le⟩
    intro u hu
    apply hmiss u
    have hh : u ∈ W := mem_biUnion.mpr ⟨r,mem_univ _,hu⟩
    simp [hh]
  obtain ⟨i,hi⟩ := direction_gain (t := t) R a.hj p q (hx.sub (hes.trans hs))
    (Subset.refl E) hcl a.hh hk a.hT hgood hcov
  have hu := gain_upper m hc hp hq' hed (hd.trans hs) (fun u h => hc' u (hd h))
    hband hk a.hw a.hw' a.hW hh a.hx.le ((nmono hd).trans hs'') hf hq i
  have hu' := (add_le_add (mul_le_mul_of_nonneg_left a.hlog
    (by have := a.hx; positivity : 0 ≤ (a.d:ℝ)*a.X0 + 0.000302*a.w*a.h)) le_rfl).trans_lt a.hgap
  exact (hi.trans hu).not_gt hu'

/-! ## Removing coincident abscissas -/

def shear (a : ℝ) (p : Plane) : Plane := point (p 0 + a*p 1) (p 1)

lemma undo (a : ℝ) (p : Plane) : shear (-a) (shear a p) = p := by
  apply point_eq
  · change p 0 + a*p 1 + -a*p 1 = p 0
    ring
  · rfl

lemma separate (P : Finset Plane) : ∃ a : ℝ, Xsep (P.image (shear a)) := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset
    ((P ×ˢ P).image (fun z => (z.2 0-z.1 0)/(z.1 1-z.2 1)))
  refine ⟨a,?_⟩
  intro p hp q hq he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  change u 0+a*u 1 = v 0+a*v 1 at he
  by_cases h : u 1 = v 1
  · rw [h] at he
    exact congrArg _ (point_eq (by linarith) h)
  exact (ha (mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,
    (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩)).elim

lemma Plan.general {P : Finset Plane} {k b : ℝ} (a : Plan (num P) k b) : Net P k b := by
  obtain ⟨z,hz⟩ := separate P
  have inj : Function.Injective (shear z) := Function.LeftInverse.injective (undo z)
  have he : num (P.image (shear z)) = num P := by
    unfold num; rw [card_image_of_injOn inj.injOn]
  obtain ⟨Q,hQ,H⟩ := Plan.net (P := P.image (shear z)) (k := k) (b := b)
    (by rw [he]; exact a) hz
  refine ⟨Q.image (shear (-z)),(nimage ..).trans hQ,?_⟩
  intro C hc h
  let D : Set Plane := {p | shear (-z) p ∈ C}
  have hd : Convex ℝ D := by
    intro p hp q hq u v hu hv hsum
    have eq : shear (-z) (u • p + v • q) = u • shear (-z) p + v • shear (-z) q := by
      apply point_eq
      · change u*p 0 + v*q 0 + -z*(u*p 1+v*q 1) =
          u*(p 0 + -z*p 1)+v*(q 0 + -z*q 1)
        ring
      · rfl
    change shear (-z) _ ∈ C
    rw [eq]
    exact hc hp hq hu hv hsum
  have hs : (P.filter (· ∈ C)).image (shear z) ⊆ (P.image (shear z)).filter (· ∈ D) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1, by
      change shear (-z) _ ∈ C; rw [undo]; exact (mem_filter.mp hp).2⟩
  obtain ⟨p,hp,hp'⟩ := H D hd (h.trans_le (by
    unfold mass
    rw [← card_image_of_injOn (s := P.filter (· ∈ C)) inj.injOn]
    exact Nat.cast_le.mpr (card_le_card hs)))
  exact ⟨_,mem_image_of_mem _ hp,hp'⟩

/-! ## Exact parameters and rounding bounds -/

section Estimates

lemma log5 : Real.log 5 ≤ 1.62 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<5^3) (by norm_num : (5:ℝ)^3 ≤ 2^7)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

lemma log10 : Real.log 10 ≤ 2.32 := by
  rw [show (10:ℝ)=5*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [log5,Real.log_two_lt_d9]

/-- Scale y controls density. The auxiliary scale t pays for logarithms. -/
structure Scales (y t : ℝ) : Prop where
  hy : 1 ≤ y
  ht : 1 ≤ t
  hpow : t^3 ≤ y
  hlog : Real.log y ≤ 17*(t^2-1)

namespace Scales
variable {y t : ℝ} (a : Scales y t)
include a

lemma ypos : 0 < y := zero_lt_one.trans_le a.hy
lemma tpos : 0 < t := zero_lt_one.trans_le a.ht
lemma logt : Real.log t ≤ t^2-1 := by
  nlinarith [a.ht,Real.log_le_sub_one_of_pos a.tpos]

lemma logR : Real.log (9e11*y^2) ≤ 27.84 + 34*(t^2-1) := by
  have h := a.ypos
  have h1 := Real.log_le_log (by norm_num : (0:ℝ) < 9e11) (by norm_num : (9e11:ℝ) ≤ 10^12)
  rw [Real.log_pow] at h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast at h1 ⊢
  linarith [a.hlog, log10]

lemma logDepth {k : ℝ} (hk : 0 < k) :
    1 + Real.log (2e7*k*y*t/(0.001*k)) ≤ 25*t^2 := by
  have hy := a.ypos
  have ht := a.tpos
  rw [show 2e7*k*y*t/(0.001*k) = 2*10^10*y*t by field_simp <;> ring]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  push_cast
  linarith [log10,a.logt,a.hlog,Real.log_two_lt_d9,one_le_pow₀ (n := 2) a.ht]

lemma residual_est {n k : ℝ} {j : ℕ}
    (he : n = k*(9e11*y^2)) (hj : 5000*t^2 ≤ j) :
    Real.exp (-(j:ℝ)/50)*n^2 ≤ 0.0001*k^2 := by
  have hy := a.ypos
  have h : Real.exp (-(j:ℝ)/50) * (9e11*y^2)^2 ≤ (10^4 : ℝ)⁻¹ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
      Real.log_inv,Real.log_pow]
    push_cast
    linarith [a.logR, log10, one_le_pow₀ (n := 2) a.ht]
  rw [he,mul_pow,mul_comm (k^2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact h.trans (by norm_num)

lemma rich_est {n k q : ℝ} {z : ℕ}
    (he : n = k*(9e11*y^2)) (hz : 160*t^2 ≤ z*q) :
    Real.exp (-(z:ℝ)*q)*n^4 ≤ (0.0001*k^2)*(0.001*k*(1e-11*(k/t^2))) := by
  have hy := a.ypos
  have ht := a.tpos
  have h : Real.exp (-(z:ℝ)*q)*(9e11*y^2)^4 ≤ (10^18*t^2 : ℝ)⁻¹ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,Real.log_pow,
      Real.log_inv,Real.log_mul (x := (10:ℝ)^18) (by positivity) (by positivity),
      Real.log_pow,Real.log_pow]
    push_cast
    linarith [a.logR,log10,a.logt,one_le_pow₀ (n := 2) a.ht]
  rw [he,mul_pow,mul_comm (k^4),← mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ k^4))
  exact le_of_eq (by field_simp <;> ring)

lemma depth_exists :
    ∃ d : ℕ, (d:ℝ) ≤ 27*t^2 ∧ 67108864*y ≤ (2:ℝ)^d ∧
      (2:ℝ)^d ≤ 134217728*y := by
  have ht := a.tpos
  have hy := a.ypos
  have h2 : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2' : 0 < Real.log 2 := by linarith
  let m := ⌈Real.log y/Real.log 2⌉₊
  have h1 : Real.log y ≤ m * Real.log 2 := (div_le_iff₀ h2').mp (Nat.le_ceil _)
  have h0 := Real.log_nonneg a.hy
  have h3 : (m:ℝ) < Real.log y/Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 := (lt_div_iff₀ h2').mp (show (m:ℝ)-1 < Real.log y/Real.log 2 by linarith)
  refine ⟨26+m,?_,?_,?_⟩
  · push_cast
    have he : Real.log y/Real.log 2 ≤ 27*(t^2-1) := by
      rw [div_le_iff₀ h2']
      nlinarith [a.hlog, one_le_pow₀ (n := 2) a.ht]
    linarith
  · rw [show (67108864:ℝ)=2^26 by norm_num,pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact h1
  · rw [show (134217728:ℝ)=2^26*2 by norm_num,pow_add,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity)]
    linarith

lemma enough {n k : ℝ} (hn : 5.184e24*y^3*t^5 ≤ n) (he : n = k*(9e11*y^2)) :
    1000 ≤ k ∧ k ≤ n ∧ 1000 ≤ k/(8.35e8*(y*t^3)) ∧
      1000 ≤ n/(2.4e16*(y*t^3)^2) := by
  have ht := a.tpos
  have hy := a.ypos
  have h1 : 1000 ≤ k/(8.35e8*(y*t^3)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<9e11*y^2 by positivity)
    rw [← he]
    apply le_trans _ hn
    field_simp
    linarith [one_le_pow₀ (n := 2) a.ht]
  have hh := (le_div_iff₀ (by positivity : 0 < 8.35e8*(y*t^3))).mp h1
  have h2 := one_le_mul_of_one_le_of_one_le a.hy (one_le_pow₀ (n := 3) a.ht)
  have hk : 1000 ≤ k := by linarith
  refine ⟨hk,?_,h1,?_⟩
  · rw [he]
    exact le_mul_of_one_le_right (by linarith) (by linarith [one_le_pow₀ (n := 2) a.hy])
  · apply (le_div_iff₀ (by positivity)).mpr
    apply le_trans _ hn
    field_simp
    linarith [a.hpow,pow_le_pow_right₀ a.ht (by decide : 1 ≤ 3)]

lemma structure_cost {s d : ℕ}
    (hs : 3.5e8*(y*t^3) ≤ s) (hs' : (s:ℝ) ≤ 3.51e8*(y*t^3))
    (hd : (2:ℝ)^d ≤ 134217728*y) :
    (s:ℝ) + 2^d + 5.0625*(2.4e16*(y*t^3)^2)/(s+1) ≤ 8.35e8*(y*t^3) ∧
    ((s:ℝ) + 2^d)^2 + 162*(2.4e16*(y*t^3)^2) ≤ 4.2e18*(y*t^3)^2 := by
  have ht := a.tpos
  have hy := a.ypos
  have hg : (s:ℝ) + 2^d ≤ 4.86e8*(y*t^3) := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) a.ht) hy.le]
  constructor
  · have he : 5.0625*(2.4e16*(y*t^3)^2)/(s+1) ≤ 3.48e8*(y*t^3) := by
      rw [div_le_iff₀ (by positivity)]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (hs.trans (le_add_of_nonneg_right zero_le_one)) (by positivity : 0 ≤ 3.48e8*(y*t^3)))
      field_simp
      norm_num
    linarith [show 0 ≤ y*t^3 by positivity]
  · have he := pow_le_pow_left₀ (by positivity) hg 2
    linarith only [he,sq_nonneg (y*t^3)]

lemma gap_est {h k : ℝ} {d : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hd : (d:ℝ) ≤ 27*t^2) :
    (d*(1.15e-5*h*k/t^4) + 0.000302*(k/t^2)*h)*(25*t^2) + 0.00135*k*h < 0.0167*h*k := by
  have ht := a.tpos
  calc
    _ ≤ (27*t^2*(1.15e-5*h*k/t^4) + 0.000302*(k/t^2)*h)*(25*t^2) +
        0.00135*k*h := by gcongr
    _ = 0.0166625*h*k := by field_simp <;> ring
    _ < _ := by gcongr; norm_num

lemma fine_est {n k : ℝ} {d : ℕ} (hk : 0 < k)
    (hn : 5.184e24*y^3*t^5 ≤ n) (he : n = k*(9e11*y^2))
    (hl : 67108864*y ≤ (2:ℝ)^d) (hu : (2:ℝ)^d ≤ 134217728*y) :
    (2:ℝ)^d * (6.36563 * ((n/2^d + 1) / (0.0003*(k/t^2)))^2)
      ≤ 0.166*(5.184e24*y^3*t^5) := by
  have ht := a.tpos
  have hy := a.ypos
  have hn' : 0 < n := by rw [he]; positivity
  have hg : 1000*(2:ℝ)^d ≤ n := by
    apply le_trans (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1000))
    apply le_trans _ hn
    field_simp
    linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) a.hy)
      (one_le_pow₀ (n := 5) a.ht)]
  have ha : n/(2:ℝ)^d + 1 ≤ 1.001*n/2^d := by field_simp; linarith
  calc
    _ ≤ (2:ℝ)^d * (6.36563 * ((1.001*n/2^d) / (0.0003*(k/t^2)))^2) := by gcongr
    _ = 6.36563*(1.001*(9e11*y^2)*t^2/0.0003)^2/2^d := by
      rw [he]; field_simp <;> ring
    _ ≤ 6.36563*(1.001*(9e11*y^2)*t^2/0.0003)^2/(67108864*y) := by gcongr
    _ ≤ _ := by field_simp; linarith [a.ht]

lemma main_est {n k : ℝ} {d M : ℕ} (hk : 0 < k)
    (he : n = k*(9e11*y^2))
    (hm : (M:ℝ) ≤ 1.001*(n/(2.4e16*(y*t^3)^2))) (hd : (d:ℝ) ≤ 27*t^2) :
    let h := k/(8.35e8*(y*t^3))
    ((25*t^2) * (n * ((d:ℝ)*M)) + n * (d * (n * (h/(2e7*k*y*t))))) / (1.15e-5*h*k/t^4)
      ≤ 0.34*(5.184e24*y^3*t^5) := by
  have ht := a.tpos
  have hy := a.ypos
  have hn : 0 < n := by rw [he]; positivity
  dsimp only
  rw [add_div]
  have hS : 0.34*(5.184e24*y^3*t^5) =
      0.32*(5.184e24*y^3*t^5) + 0.02*(5.184e24*y^3*t^5) := by ring
  rw [hS]
  apply add_le_add
  · calc
      _ ≤ (25*t^2) * (n * (27*t^2*(1.001*(n/(2.4e16*(y*t^3)^2))))) /
          (1.15e-5*(k/(8.35e8*(y*t^3)))*k/t^4) := by gcongr
      _ ≤ _ := by rw [he]; field_simp; norm_num
  · calc
      _ ≤ n * (27*t^2*(n*((k/(8.35e8*(y*t^3)))/(2e7*k*y*t)))) /
          (1.15e-5*(k/(8.35e8*(y*t^3)))*k/t^4) := by gcongr
      _ ≤ _ := by rw [he]; field_simp; norm_num

lemma minor_est {j z : ℕ} (hj : (j:ℝ) ≤ 5001*t^2)
    (hz : (z:ℝ) ≤ 3200*(9e11*y^2)*(8.35e8*(y*t^3))*t^2+1) :
    2*j*(4.2e18*(y*t^3)^2) ≤ 0.009*(5.184e24*y^3*t^5) ∧
    (z:ℝ) ≤ 0.465*(5.184e24*y^3*t^5) := by
  have ht := a.tpos
  have hy := a.ypos
  constructor
  · calc
      _ ≤ 2*(5001*t^2)*(4.2e18*(y*t^3)^2) := by gcongr
      _ ≤ _ := by field_simp; linarith [a.hpow]
  · have h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 3) a.hy)
      (one_le_pow₀ (n := 5) a.ht)
    linarith only [h1,hz]

lemma mkPlan {n k : ℝ}
    (hn : 5.184e24*y^3*t^5 ≤ n) (he : n = k*(9e11*y^2)) :
    Nonempty (Plan n k (5.184e24*y^3*t^5)) := by
  have ht := a.tpos
  have hy := a.ypos
  obtain ⟨hk,hn',hh,hM⟩ := a.enough hn he
  have hk' : 0 < k := by linarith
  have hn0 : 0 < n := by linarith
  obtain ⟨d,hd,hl,hu⟩ := a.depth_exists
  let N := 2.4e16*(y*t^3)^2
  let T := 8.35e8*(y*t^3)
  let h := k/T
  let M := ⌈n/N⌉₊
  let s := ⌈3.5e8*(y*t^3)⌉₊
  let j := ⌈5000*t^2⌉₊
  let z := ⌈3200*(9e11*y^2)*T*t^2⌉₊
  let q := 0.05*h/n
  let b := 1.15e-5*h*k/t^4
  have hN : 0 < N := by unfold N; positivity
  have hT : 0 < T := by unfold T; positivity
  have hh' : 0 < h := by unfold h; positivity
  have hm : (M:ℝ) ≤ 1.001*(n/N) := by
    change 1000 ≤ n/N at hM
    have hm' : (M:ℝ) < n/N + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hj : 5000*t^2 ≤ j := Nat.le_ceil _
  have hj' : (j:ℝ) ≤ 5001*t^2 := by
    have he' : (j:ℝ) < 5000*t^2+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_pow₀ (n := 2) a.ht]
  have hs : 3.5e8*(y*t^3) ≤ s := Nat.le_ceil _
  have hs' : (s:ℝ) ≤ 3.51e8*(y*t^3) := by
    have he' : (s:ℝ) < 3.5e8*(y*t^3)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_mul_of_one_le_of_one_le a.hy (one_le_pow₀ (n := 3) a.ht)]
  obtain ⟨hc,hb⟩ := a.structure_cost hs hs' hu
  have hz : 3200*(9e11*y^2)*T*t^2 ≤ z := Nat.le_ceil _
  have hz' : (z:ℝ) ≤ 3200*(9e11*y^2)*T*t^2+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hq : 160*t^2 ≤ z*q := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hz (show 0 ≤ q by unfold q; positivity))
    unfold q h
    rw [he]
    exact le_of_eq (by field_simp <;> ring)
  have hW : 0.001*k ≤ 2e7*k*y*t := by
    calc
      _ ≤ 2e7*k := by linarith
      _ ≤ _ := (le_mul_of_one_le_right (by positivity) a.hy).trans
        (le_mul_of_one_le_right (by positivity) a.ht)
  refine ⟨⟨d,M,s,j,z,N,T,h,n/2^d,4.2e18*(y*t^3)^2,25*t^2,k/t^2,q,2e7*k*y*t,b,
    hk,hn',by positivity,div_le_self hk'.le (one_le_pow₀ a.ht),hh,by unfold b; positivity,
    ?_,?_,hN,by positivity,hW,a.logDepth hk',div_mul_cancel₀ _ hT.ne',
    (div_le_iff₀ hN).mp (Nat.le_ceil _),?_,(div_mul_cancel₀ _ hn0.ne').le,hc,hb,
    a.residual_est he hj,a.rich_est he hq,a.gap_est hh' hk' hd,?_⟩⟩
  · have : 0 < j := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hj)
    omega
  · exact Nat.ceil_pos.mpr (by positivity)
  · rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]
    linarith
  have h1 := a.fine_est hk' hn he hl hu
  obtain ⟨h2,h3⟩ := a.minor_est hj' hz'
  have h4 := a.main_est hk' he hm hd
  apply le_trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)
  linarith only [show 0 ≤ y^3*t^5 by positivity]

end Scales
end Estimates

/-- Explicit high-density-ratio bound, parametrized by y ≥ 1. -/
theorem log_net (P : Finset Plane) {y : ℝ} (hy : 1 ≤ y) :
    Net P (num P / (9e11*y^2)) (5.184e24*y^3*(Real.sqrt (1 + Real.log y/17))^5) := by
  have hy' := zero_lt_one.trans_le hy
  let t := Real.sqrt (1 + Real.log y/17)
  have hl := Real.log_nonneg hy
  have h0 : 0 ≤ 1 + Real.log y/17 := by linarith
  have he : t^2 = 1 + Real.log y/17 := Real.sq_sqrt h0
  have ht : 1 ≤ t := by
    have hp : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith
  have hlog : Real.log t ≤ Real.log y/34 := by
    unfold t
    rw [Real.log_sqrt h0]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.log y/17 by linarith)]
  have hpow : t^3 ≤ y := by
    have ht' := zero_lt_one.trans_le ht
    apply (Real.log_le_log_iff (by positivity) hy').mp
    rw [Real.log_pow]
    push_cast
    linarith
  have ha : Scales y t := ⟨hy,ht,hpow,by linarith⟩
  by_cases hn : num P ≤ 5.184e24*y^3*t^5
  · exact Net.self (div_nonneg (nnonneg P) (by positivity)) hn
  obtain ⟨p⟩ := ha.mkPlan (k := num P / (9e11*y^2)) (le_of_not_ge hn)
    (div_mul_cancel₀ _ (by positivity)).symm
  exact p.general

open Real in
lemma works_scale {k : ℕ} {e : ℝ} (hk : 1 ≤ k) (he : 0 < e)
    (hl : log (k:ℝ) ≤ log 5.184e24 →
      -log 9e11 + (log 5.184e24 - log (k:ℝ))/2 ≤ log e)
    (hu : log 5.184e24 ≤ log (k:ℝ) →
      ∃ z : ℝ, 0 ≤ z ∧
        log 5.184e24 + 3*z + 5/2*log (1+z/17) ≤ log (k:ℝ) ∧
        -log 9e11 - 2*z ≤ log e) :
    Works k e := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  rcases le_total (log (k:ℝ)) (log 5.184e24) with h|h
  · apply works_quadratic _ _ he
    have h1 : (5.184e24:ℝ)/(9e11:ℝ)^2 ≤ (k:ℝ)*e^2 := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_div (by positivity) (by positivity),log_mul hp.ne' (by positivity),
        log_pow,log_pow]
      push_cast
      linarith [hl h]
    exact le_trans (by norm_num : (6.36563:ℝ) ≤ 5.184e24/(9e11:ℝ)^2)
      (h1.trans (by nlinarith [sq_nonneg e]))
  obtain ⟨z,hz,hb,hε⟩ := hu h
  have hy := Real.one_le_exp_iff.mpr hz
  intro P
  obtain ⟨Q,hQ,H⟩ := log_net P hy
  have hcost : 5.184e24 * exp z ^ 3 * (√(1 + log (exp z)/17))^5 ≤ (k:ℝ) := by
    rw [log_exp]
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_exp,log_sqrt (by positivity)]
    push_cast
    linarith
  refine ⟨Q, Nat.cast_le (α := ℝ) |>.mp (hQ.trans hcost),fun C hc h => H C hc (lt_of_le_of_lt ?_ h)⟩
  have he' : (9e11 * exp z ^ 2)⁻¹ ≤ e := by
    apply (log_le_log_iff (by positivity) he).mp
    rw [log_inv,log_mul (by positivity) (by positivity),log_pow,log_exp]
    push_cast
    linarith
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right he' (nnonneg _)

open Real in
theorem works_power (k : ℕ) (hk : 1 ≤ k) (c α : ℝ) (hc : 0 < c)
    (ha : 1/2 ≤ α) (ha' : α ≤ 68/107)
    (h : α * log 5.184e24 ≤ log c + log 9e11) :
    Works k (c * (k:ℝ)^(-α)) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  apply works_scale hk (by positivity)
  · intro hl
    rw [log_mul hc.ne' (by positivity), log_rpow hp]
    linarith only [h,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl)]
  intro hu
  let z := 34/107*(log (k:ℝ)-log 5.184e24)
  have hz : 0 ≤ z := mul_nonneg (by norm_num) (sub_nonneg.mpr hu)
  refine ⟨z,hz,?_,?_⟩
  · have hl := log_le_sub_one_of_pos (by positivity : 0 < 1+z/17)
    unfold z at *
    linarith
  · rw [log_mul hc.ne' (by positivity), log_rpow hp]
    unfold z
    linarith only [h,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hu)]

open Real in
lemma power_constant (a b : ℕ) (c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : (5.184e24:ℝ)^a ≤ (c * 9e11)^b) :
    (a:ℝ)/b * log 5.184e24 ≤ log c + log 9e11 := by
  have he := log_le_log (by positivity : 0 < (5.184e24:ℝ)^a) h
  rw [log_pow,log_pow,log_mul hc.ne' (by norm_num)] at he
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<b),mul_comm _ (b:ℝ)]
  exact he

theorem faster (k : ℕ) (hk : 1 ≤ k) :
    Works k (996 * (k:ℝ)^(-(121/200) : ℝ)) := by
  apply works_power k hk _ _ (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast power_constant 121 200 996 (by norm_num) (by norm_num) (by norm_num)

theorem explicit (k : ℕ) (hk : 1 ≤ k) :
    Works k (749.13 * (k:ℝ)^(-(3/5) : ℝ)) := by
  apply works_power k hk _ _ (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast power_constant 3 5 749.13 (by norm_num) (by norm_num) (by norm_num)

/- The logarithmic bound retains the asymptotic dependence of the construction. -/
open Real in
theorem logarithmic (k : ℕ) (hk : 1 ≤ k) :
    Works k (33282 * (1 + max 0 (log (k:ℝ) - log 5.184e24)/51)^((5:ℝ)/3) *
      (k:ℝ)^(-(2/3) : ℝ)) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc : (2:ℝ)/3 * log 5.184e24 ≤ log 33282 + log 9e11 := by
    exact_mod_cast power_constant 2 3 33282 (by norm_num) (by norm_num) (by norm_num)
  have h0 := le_max_left (0:ℝ) (log (k:ℝ) - log 5.184e24)
  apply works_scale hk (by positivity)
  · intro hl
    rw [max_eq_left (sub_nonpos.mpr hl),zero_div,add_zero,Real.one_rpow,mul_one,
      log_mul (by norm_num) (by positivity),log_rpow hp]
    linarith
  intro hu
  let D := log (k:ℝ) - log 5.184e24
  have hd : 0 ≤ D := sub_nonneg.mpr hu
  let z := (D-5/2*log (1+D/51))/3
  have hm := log_le_sub_one_of_pos (by positivity : 0 < 1+D/51)
  have hl := log_nonneg (by linarith : 1 ≤ 1+D/51)
  have hz : 0 ≤ z := by unfold z; linarith
  refine ⟨z,hz,?_,?_⟩
  · have he := log_le_log (by positivity : 0 < 1+z/17)
      (show 1+z/17 ≤ 1+D/51 by unfold z; linarith)
    unfold z D at he ⊢
    linarith
  · rw [max_eq_right hd, log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow (by positivity),log_rpow hp]
    unfold z D
    linarith

lemma Works.mono {k : ℕ} {a b : ℝ} (h : Works k a) (hab : a ≤ b) : Works k b := by
  intro P
  obtain ⟨Q,hQ,H⟩ := h P
  exact ⟨Q,hQ,fun C hc h' => H C hc
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _)) h')⟩

open Real in
/-- Tangent bound for the logarithm at c. -/
lemma log_tangent {c L : ℝ} (hc : 0 < c) (hL : 0 < L) : log c + 1 - c/L ≤ log L := by
  have h := log_le_sub_one_of_pos (div_pos hc hL)
  rw [log_div hc.ne' hL.ne'] at h
  linarith

open Real in
/-- The quadratic bound suffices while log k ≤ 51. -/
lemma small_logs {L : ℝ} (h0 : 0.69 ≤ L) (h1 : L ≤ 51) :
    L/3 + 11/4*log 2 ≤ 11*log 2 + 10/3*log L := by
  have hp : 0 < L := by linarith
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  rcases le_total L 8 with h|h
  · have ht := log_tangent (by norm_num : (0:ℝ) < 2) hp
    have hd : 2/L ≤ 2.9 := by rw [div_le_iff₀ hp]; linarith
    have hd' : L * (2/L) = 2 := by field_simp
    nlinarith only [ht,hd,hd',l1,l2,h0,h]
  · have ht := log_tangent (by norm_num : (0:ℝ) < 16) hp
    have h16 : log 16 = 4*log 2 := by
      rw [show (16:ℝ)=2^4 by norm_num,log_pow]; norm_num
    have hd : 16/L ≤ 2 - (L-8)*(16/(8*51)) := by
      rw [div_le_iff₀ hp]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]
    rw [h16] at ht
    linarith only [ht,hd,l1,l2,h,h1]

open Real in
/-- ε_k ≤ 47.5 (ln k)^(5/3) k^(-2/3) for every k ≥ 2. -/
theorem sharp (k : ℕ) (hk : 2 ≤ k) :
    Works k (47.5 * log k ^ (5 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ)) := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have l1 := log_two_gt_d9
  have h2 : log 2 ≤ log (k:ℝ) := log_le_log (by norm_num) hk'
  have hL : 0 < log (k:ℝ) := by linarith
  rcases le_total (log (k:ℝ)) 51 with h|h
  · have he : 0 < 47.5 * log k ^ (5 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ) := by positivity
    apply works_quadratic _ _ he
    have h4 : log 6.36563 ≤ 11/4*log 2 := by
      have := log_le_log (by norm_num : (0:ℝ) < 6.36563^4)
        (by norm_num : (6.36563:ℝ)^4 ≤ 2^11)
      rw [log_pow,log_pow] at this
      push_cast at this
      linarith
    have h5 : 11*log 2 ≤ 2*log 47.5 := by
      have := log_le_log (by norm_num : (0:ℝ) < 2^11) (by norm_num : (2:ℝ)^11 ≤ 47.5^2)
      rw [log_pow,log_pow] at this
      push_cast at this
      linarith
    have h6 : (6.36563:ℝ) ≤ k*(47.5 * log k ^ (5 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ))^2 := by
      apply (log_le_log_iff (by norm_num) (by positivity)).mp
      rw [log_mul hp.ne' (by positivity),log_pow,log_mul (by positivity) (by positivity),
        log_mul (by norm_num) (by positivity),log_rpow hL,log_rpow hp]
      push_cast
      linarith [small_logs (by linarith : 0.69 ≤ log (k:ℝ)) h]
    exact h6.trans (by nlinarith [sq_nonneg (47.5 * log k ^ (5 / 3 : ℝ) * (k : ℝ) ^ (-(2 / 3) : ℝ))])
  apply (logarithmic k (by omega)).mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hA : 51 ≤ log (5.184e24:ℝ) := by
    have := log_le_log (by norm_num : (0:ℝ) < 2^80) (by norm_num : (2:ℝ)^80 ≤ 5.184e24)
    rw [log_pow] at this
    push_cast at this
    linarith
  have hm : 1 + max 0 (log (k:ℝ) - log 5.184e24)/51 ≤ log (k:ℝ)/51 := by
    have : max 0 (log (k:ℝ) - log 5.184e24) ≤ log (k:ℝ) - 51 :=
      max_le (by linarith) (by linarith)
    linarith
  have h51 : (33282:ℝ) ≤ 47.5*51^((5:ℝ)/3) := by
    apply (log_le_log_iff (by norm_num) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow (by norm_num)]
    have := log_le_log (by norm_num : (0:ℝ) < 33282^3)
      (by norm_num : (33282:ℝ)^3 ≤ 47.5^3*51^5)
    rw [log_mul (by norm_num) (by norm_num),log_pow,log_pow,log_pow] at this
    push_cast at this
    linarith
  calc
    _ ≤ (47.5*51^((5:ℝ)/3)) * (log (k:ℝ)/51)^((5:ℝ)/3) := by
      apply mul_le_mul h51 _ (by positivity) (by positivity)
      exact rpow_le_rpow (by positivity) hm (by norm_num)
    _ = _ := by
      rw [div_rpow hL.le (by norm_num)]
      field_simp

end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

structure Trial (P : Finset Plane) (T : ℝ) where
  S : Finset Plane
  sub : S ⊆ P
  f : Plane → Label
  g : Plane → ℝ
  cost : num (S.image f) ≤ T

namespace Trial
variable {P : Finset Plane} {T b : ℝ} (a : Trial P T)

def lost (Z : Finset Plane) : Finset Plane :=
  a.S.filter fun u => ¬∃ v ∈ Z, v ∈ a.S ∧ a.f v = a.f u ∧ a.g v ≤ a.g u

lemma drop (Z : Finset Plane) (p : Plane) : a.lost (insert p Z) ⊆ a.lost Z := by
  simp only [lost,mem_insert,exists_eq_or_imp]
  intro v hv
  simp at hv ⊢
  grind

lemma many (Z : Finset Plane) (ht : 0 < T) :
    num (a.lost Z)/2 ≤ num (P.filter fun p =>
      num (a.lost (insert p Z)) + num (a.lost Z)/(2*T) ≤ num (a.lost Z)) := by
  let D := a.lost Z
  let h := num D/(2*T)
  let B := D.filter fun p => num D < num (a.lost (insert p Z)) + h
  have ds : D ⊆ a.S := filter_subset ..
  have bs : B ⊆ D := filter_subset ..
  have hB : num B ≤ num D/2 := by
    rw [← fiber_card B a.f]
    apply (nsum _ h ?_).trans
    · have hh : 0 ≤ h := div_nonneg (nnonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_right ((nmono (image_subset_image (bs.trans ds))).trans a.cost) hh).trans ?_
      unfold h
      field_simp <;> nlinarith
    intro l hl
    obtain ⟨u,hu,he⟩ := mem_image.mp hl
    let E := B.filter fun p => a.f p = l
    obtain ⟨v,hv,hmin⟩ := exists_min_image E a.g ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
    obtain ⟨hvB,hev⟩ := mem_filter.mp hv
    have he' : a.lost (insert v Z) ⊆ D \ E := by
      intro w hw
      refine mem_sdiff.mpr ⟨a.drop Z v hw,fun hwE => (mem_filter.mp hw).2 ?_⟩
      exact ⟨v,mem_insert_self ..,ds (bs hvB),hev.trans (mem_filter.mp hwE).2.symm,hmin w hwE⟩
    have hsum : num (D \ E) + num E = num D := by
      have sub : E ⊆ D := (filter_subset ..).trans bs
      unfold num
      exact_mod_cast card_sdiff_add_card_eq_card sub
    change num E ≤ h
    linarith only [hsum,nmono he',(mem_filter.mp hvB).2]
  apply le_trans _ (nmono (s := D \ B) ?_)
  · change num D / 2 ≤ _
    linarith [ndiff D B]
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  exact mem_filter.mpr ⟨a.sub (ds hp),le_of_not_gt fun h => hp' (mem_filter.mpr ⟨hp,h⟩)⟩

def pot (b : ℝ) (Z : Finset Plane) :=
  if b ≤ num (a.lost Z) then Real.exp (-(b*T)/num (a.lost Z)) else 0

lemma pot_nn (b : ℝ) (Z : Finset Plane) : 0 ≤ a.pot b Z := by unfold pot; split <;> positivity

lemma pot_step (hb : 0 < b) (ht : 0 < T) (Z : Finset Plane) :
    (∑ p ∈ P, a.pot b (insert p Z)) ≤ (num P - b/8)*a.pot b Z := by
  let U := num (a.lost Z)
  let f := fun p => num (a.lost (insert p Z))
  have hm (p) : f p ≤ U := nmono (a.drop Z p)
  by_cases hU : b ≤ U
  case neg =>
    have h (p) : ¬b ≤ f p := fun h => hU (h.trans (hm p))
    unfold pot
    simp only [show ∀ p, ¬b ≤ num (a.lost (insert p Z)) from h,
      show ¬b ≤ num (a.lost Z) from hU,if_false,sum_const_zero,mul_zero,le_refl]
  have hu := hb.trans_le hU
  let G := P.filter fun p => f p + U/(2*T) ≤ U
  let c := b/(4*U)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
  have step (p) : a.pot b (insert p Z) ≤
      a.pot b Z - (if p ∈ G then c*a.pot b Z else 0) := by
    rw [pot, pot, if_pos (show b ≤ num (a.lost Z) from hU)]
    change (if b ≤ f p then Real.exp _ else 0) ≤ _
    by_cases hp : b ≤ f p
    case neg =>
      rw [if_neg hp]
      split <;> nlinarith [Real.exp_pos (-(b*T)/num (a.lost Z))]
    have hv := hb.trans_le hp
    rw [if_pos hp]
    change Real.exp (-(b*T)/f p) ≤ Real.exp (-(b*T)/U) - (if p ∈ G then c*Real.exp (-(b*T)/U) else 0)
    by_cases hg : p ∈ G
    case neg =>
      rw [if_neg hg,sub_zero,Real.exp_le_exp,div_le_div_iff₀ hv hu]
      nlinarith only [mul_le_mul_of_nonneg_left (hm p) (mul_pos hb ht).le]
    have hi : U ≤ 2*T*(U-f p) := by
      have h := (mem_filter.mp hg).2
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (by linarith)
    have he : 2*c ≤ -(b*T)/U - -(b*T)/f p := by
      unfold c
      field_simp
      nlinarith only [hi,hm p,mul_le_mul_of_nonneg_left hi hb.le,
        mul_le_mul_of_nonneg_left (hm p) hb.le]
    have he' : (2*c+1)*Real.exp (-(b*T)/f p) ≤ Real.exp (-(b*T)/U) := by
      rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
      exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr he)
    rw [if_pos hg]
    nlinarith only [mul_le_mul_of_nonneg_left he' (by linarith : 0 ≤ 1-c),
      mul_nonneg (show 0 ≤ c-2*c^2 by nlinarith) (Real.exp_pos (-(b*T)/f p)).le]
  apply (sum_le_sum (s := P) (fun p _ => step p)).trans
  rw [sum_sub_distrib,← sum_filter,show P.filter (· ∈ G) = G from
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))]
  simp only [sum_const,nsmul_eq_mul]
  change num P * _ - num G * _ ≤ _
  have he : b/8 ≤ num G*c := by
    have hg : U/2 ≤ num G := a.many Z ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hc.le)
    unfold c
    field_simp <;> nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right he (a.pot_nn b Z)]

lemma rare {ι : Type*} (A : Finset ι) (F : ι → Trial P T) (hne : P.Nonempty)
    (ht : 0 < T) (hb : 0 < b) (z : ℕ) :
    ∃ Z ⊆ P, Z.card ≤ z ∧ num (A.filter fun i => b ≤ num ((F i).lost Z)) ≤
      Real.exp (T-z*(b/(8*num P))) * num A := by
  have hn : 0 < num P := Nat.cast_pos.mpr hne.card_pos
  let q := b/(8*num P)
  have main (k : ℕ) : ∃ Z ⊆ P, Z.card ≤ k ∧
      (∑ i ∈ A, (F i).pot b Z) ≤ Real.exp (-(k:ℝ)*q)*num A := by
    induction k with
    | zero =>
      refine ⟨∅,empty_subset _,le_rfl,?_⟩
      simp only [Nat.cast_zero, neg_zero, zero_mul,Real.exp_zero,one_mul]
      refine (nsum _ 1 ?_).trans (by simp)
      intro i _
      unfold pot
      split
      · rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by have := mul_pos hb ht; linarith) (nnonneg _)
      · norm_num
    | succ k ih =>
      obtain ⟨Z,hz,hk,h⟩ := ih
      have hs : (∑ p ∈ P, ∑ i ∈ A, (F i).pot b (insert p Z)) ≤
          ∑ _p ∈ P, Real.exp (-q)*(∑ i ∈ A, (F i).pot b Z) := by
        rw [sum_comm,sum_const,nsmul_eq_mul,← mul_assoc,mul_sum]
        refine sum_le_sum fun i _ => ((F i).pot_step hb ht Z).trans
          (mul_le_mul_of_nonneg_right ?_ ((F i).pot_nn b Z))
        change num P - b/8 ≤ num P * _
        have he : num P - b/8 = num P*(-q+1) := by unfold q; field_simp; ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn.le
      obtain ⟨p,hp,hs'⟩ := exists_le_of_sum_le hne hs
      refine ⟨insert p Z,insert_subset hp hz,(card_insert_le ..).trans (by omega),hs'.trans ?_⟩
      rw [Nat.cast_succ,show -((k:ℝ)+1)*q = -q+ -(k:ℝ)*q by ring,Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  obtain ⟨Z,hz,hk,h⟩ := main z
  refine ⟨Z,hz,hk,?_⟩
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-T))
  rw [mul_right_comm,← Real.exp_add,show T-z*(b/(8*num P)) + -T = -(z:ℝ)*q by unfold q; ring]
  apply le_trans _ h
  rw [show ∀ s : Finset ι, num s * Real.exp (-T) = ∑ _ ∈ s, Real.exp (-T) by intro s; simp [num]]
  refine le_trans (sum_le_sum ?_) (sum_sub (filter_subset ..) (fun i _ => (F i).pot_nn b Z))
  intro i hi
  have hi' := (mem_filter.mp hi).2
  rw [pot,if_pos hi', Real.exp_le_exp,le_div_iff₀ (hb.trans_le hi')]
  nlinarith only [mul_le_mul_of_nonneg_right hi' ht.le]

end Trial
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

def OK (j : Bool) (p q u v : Plane) :=
  u 0 ≠ v 0 ∧ ∀ i, slope i j u (far i p q) ≤ slope i j u v

def residual (j : Bool) (p q u : Plane) :=
  Y j u - Y j (onGraph (line p q) (u 0))

lemma sample_ok {j : Bool} {p q u v : Plane} {C : Set Plane}
    (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C) (hv : v ∉ C)
    (hx : u 0 ≠ v 0) (bu : Band j p q u) (bv : Band j p q v)
    (hz : residual j p q v ≤ residual j p q u) : OK j p q u v := by
  refine ⟨hx,fun i => ?_⟩
  rcases lt_or_gt_of_ne (show X i u ≠ X i v from X_ne hx) with h|h
  · by_contra! hn
    apply hv
    have hf : far i p q ∈ C := by unfold far; split <;> assumption
    refine v_inside j hc (on_line (v 0) (bv.1.trans bv.2.1) bv.1.le bv.2.1.le hc hp hq)
      (on_segment i (v 0) (bu.after i) h.le (bv.after i).le hc hu hf) rfl rfl bv.2.2 ?_
    rw [line_value i j]
    change Y j v ≤ Y j u + slope i j u (far i p q) * (X i v - X i u)
    linarith only [slope_value i j u v h.ne,mul_lt_mul_of_pos_right hn (sub_pos.mpr h)]
  · refine (bu.low i).trans ?_
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
    unfold residual at hz
    rw [line_value i j,line_value i j] at hz
    change Y j v - (Y j p + slope i j p q * (X i v - X i p)) ≤
      Y j u - (Y j p + slope i j p q * (X i u - X i p)) at hz
    linarith only [hz,slope_value i j u v h.ne']

def graphCuts (F : Finset Graph) := F.image Cut.graph

lemma onG (l : Graph) (x : ℝ) : val (.graph l) (onGraph l x) = 0 :=
  sub_self _

def apt (j : Bool) (u : Plane) (l : Graph) : Prop :=
  (0 ≤ val (.graph l) u ↔ j = false)

def topG (F : Finset Graph) (j : Bool) (u : Plane) :=
  if h : (F.filter (apt j u)).Nonempty then
    (exists_max_image _ (fun l => Y j (onGraph l (u 0))) h).choose
  else (0,0)

def pivot (l : Graph) (u : Plane) := point (u 0 + 1) (u 1 + l.1)

lemma pivot_slope (l : Graph) (u v : Plane) (i j : Bool) :
    Y j (onGraph l (u 0)) + slope i j u (pivot l u)*(X i v-X i u) =
      Y j (onGraph l (v 0)) := by
  cases i <;> cases j <;>
    simp [X,Y,flipR,slope,pivot,onGraph,point,height] <;> ring

lemma vert_flip (j : Bool) (l : Graph) (v : Plane) :
    flipR j (val (.graph l) v) = Y j v - Y j (onGraph l (v 0)) := by
  cases j
  · rfl
  · change -(v 1 - height l (v 0)) = -v 1 - -height l (v 0)
    ring

lemma top_prop {F : Finset Graph} {j : Bool} {u r : Plane}
    (hx : r 0 = u 0) (hy : Y j r ≤ Y j u) (hne : cell (graphCuts F) u ≠ cell (graphCuts F) r) :
    let l := topG F j u
    l ∈ F ∧ apt j u l ∧ Y j r ≤ Y j (onGraph l (u 0)) ∧
      Y j (onGraph l (u 0)) ≤ Y j u ∧
      ∀ k ∈ F, apt j u k → Y j (onGraph k (u 0)) ≤ Y j (onGraph l (u 0)) := by
  obtain ⟨k,hk,hs⟩ : ∃ k ∈ F, ¬ (0 ≤ val (.graph k) u ↔ 0 ≤ val (.graph k) r) := by
    by_contra! h
    apply hne
    apply cell_eq.mpr
    intro c hc
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    exact h k hk
  have hk' : apt j u k ∧ Y j r ≤ Y j (onGraph k (u 0)) := by
    cases j <;> simp [apt,val,Y,flipR,hx,onGraph,point] at hy hs ⊢ <;> grind
  have hn : (F.filter (apt j u)).Nonempty := ⟨k,mem_filter.mpr ⟨hk,hk'.1⟩⟩
  let l := topG F j u
  have hl : l ∈ F.filter (apt j u) ∧
      ∀ a ∈ F.filter (apt j u), Y j (onGraph a (u 0)) ≤ Y j (onGraph l (u 0)) := by
    unfold l topG
    rw [dif_pos hn]
    exact (exists_max_image _ _ hn).choose_spec
  obtain ⟨hf,ha⟩ := mem_filter.mp hl.1
  refine ⟨hf,ha,hk'.2.trans (hl.2 k (mem_filter.mpr ⟨hk,hk'.1⟩)),?_,
    fun b hb h => hl.2 b (mem_filter.mpr ⟨hb,h⟩)⟩
  change Y j (onGraph l (u 0)) ≤ Y j u
  cases j <;> simp [apt,val,Y,flipR,onGraph,point] at ha ⊢ <;> grind

lemma sign_at_top {F : Finset Graph} {j : Bool} {u r : Plane}
    (hx : r 0 = u 0) (hy : Y j r ≤ Y j u) (hne : cell (graphCuts F) u ≠ cell (graphCuts F) r)
    {C : Set Plane} (hm : ∀ z ∈ vertices (graphCuts F), z ∉ C)
    {l : Graph} (he : topG F j u = l) (ha : onGraph l (u 0) ∈ C) :
    ∀ k ∈ F, k ≠ l → (0 ≤ val (.graph k) u ↔ 0 ≤ val (.graph k) (onGraph l (u 0))) := by
  have h := top_prop hx hy hne
  dsimp only at h
  rw [he] at h
  obtain ⟨hl,_,_,hu,hmax⟩ := h
  intro k hk hne'
  have hneq : height l (u 0) ≠ height k (u 0) := by
    intro h
    exact hm _ (in_vertices (mem_image_of_mem Cut.graph hl) (mem_image_of_mem Cut.graph hk)
      (by simpa using hne'.symm) (onG l (u 0)) (sub_eq_zero.mpr h)) ha
  specialize hmax k hk
  cases j <;> simp [apt,val,Y,flipR,onGraph,point] at hmax hu ⊢ <;> grind

lemma edge_same {F : Finset Graph} {l : Graph} (hl : l ∈ F)
    {C : Set Plane} (hc : Convex ℝ C) (hm : ∀ z ∈ vertices (graphCuts F), z ∉ C)
    {a b : Plane} (ha : a ∈ C) (hb : b ∈ C)
    (ha' : val (.graph l) a = 0) (hb' : val (.graph l) b = 0)
    (k : Graph) (hk : k ∈ F) (hn : k ≠ l) :
    (0 ≤ val (.graph k) a ↔ 0 ≤ val (.graph k) b) := by
  have aux {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
      (hx' : val (.graph l) x = 0) (hy' : val (.graph l) y = 0)
      (h : 0 ≤ val (.graph k) x) : 0 ≤ val (.graph k) y := by
    by_contra! h'
    obtain ⟨u,v,hu,hv,hs,ht⟩ := interp h'.le h
    apply hm _ (in_vertices (mem_image_of_mem Cut.graph hl) (mem_image_of_mem Cut.graph hk)
      (by simpa using hn.symm) _ _) (hc hy hx hu hv hs)
    · rw [val_add _ _ _ hs,hx',hy']; ring
    · rw [val_add _ _ _ hs]; exact ht
  exact ⟨aux ha hb ha' hb',aux hb ha hb' ha'⟩

lemma base_meet {j : Bool} {p q u : Plane} {l : Graph}
    (bu : Band j p q u)
    (hr : Y j (onGraph (line p q) (u 0)) ≤ Y j (onGraph l (u 0)))
    (hu : Y j (onGraph l (u 0)) ≤ Y j u)
    (h : ¬OK j p q u (pivot l u))
    {C : Set Plane} (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) :
    l ≠ line p q ∧ ∃ b ∈ C, val (.graph l) b = 0 ∧ val (.graph (line p q)) b = 0 := by
  have hn : u 0 ≠ pivot l u 0 := by change u 0 ≠ u 0 + 1; linarith
  obtain ⟨i,hi⟩ : ∃ i, slope i j u (pivot l u) < slope i j u (far i p q) := by
    by_contra! hs
    exact h ⟨hn,hs⟩
  let e := far i p q
  let r := onGraph (line p q) (u 0)
  have he : e ∈ C := by unfold e far; split <;> assumption
  have he' : val (.graph (line p q)) e = 0 := by
    simp [e,far,val,line_fst,line_snd (bu.1.trans bu.2.1).ne]; split <;>
      simp [line_fst,line_snd (bu.1.trans bu.2.1).ne]
  have hl : 0 < flipR j (val (.graph l) e) := by
    rw [vert_flip]
    have hx : X i u < X i e := bu.after i
    change slope i j u (pivot l u) < slope i j u e at hi
    linarith only [hu,pivot_slope l u e i j,slope_value i j u e hx.ne,
      mul_lt_mul_of_pos_right hi (sub_pos.mpr hx)]
  have hr' : flipR j (val (.graph l) r) ≤ 0 := by rw [vert_flip]; exact sub_nonpos.mpr hr
  have hrc : r ∈ C := on_line _ (bu.1.trans bu.2.1) bu.1.le bu.2.1.le hc hp hq
  refine ⟨?_,?_⟩
  · intro eq; rw [eq,he'] at hl; cases j <;> simp [flipR] at hl
  obtain ⟨s,t,hs,ht,hsum,heq⟩ := interp hr' hl.le
  refine ⟨_,hc hrc he hs ht hsum,?_,?_⟩
  · rw [val_add _ _ _ hsum]
    cases j <;> simp [flipR] at heq <;> linarith
  · rw [val_add _ _ _ hsum,he',onG]; ring
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

def stopG (F : Finset Graph) (j : Bool) (w : Plane) :=
  onGraph (topG F j w) (w 0)

lemma stop_eq {F : Finset Graph} {l : Graph} {j : Bool} {w r : Plane}
    (hl : l ∈ F) (ha : apt j w l) (hx : r 0 = w 0) (hr : val (.graph l) r = 0)
    (hs : ∀ k ∈ F, k ≠ l → (0 ≤ val (.graph k) w ↔ 0 ≤ val (.graph k) r)) :
    r = stopG F j w := by
  have hn : (F.filter (apt j w)).Nonempty := ⟨l,mem_filter.mpr ⟨hl,ha⟩⟩
  let k := topG F j w
  have hk : k ∈ F.filter (apt j w) ∧
      ∀ a ∈ F.filter (apt j w), Y j (onGraph a (w 0)) ≤ Y j (onGraph k (w 0)) := by
    unfold k topG
    rw [dif_pos hn]
    exact (exists_max_image _ _ hn).choose_spec
  have he : r 1 = height l (w 0) := by simpa [val,hx,sub_eq_zero] using hr
  refine point_eq hx ?_
  change r 1 = height k (w 0)
  by_cases e : k = l
  · rw [e,he]
  have h := (hs k (mem_filter.mp hk.1).1 e).symm.trans (mem_filter.mp hk.1).2
  have ht := hk.2 l (mem_filter.mpr ⟨hl,ha⟩)
  cases j <;> simp [val,Y,flipR,onGraph,point,hx] at h ht <;> grind

def testQ (F : Finset Graph) (W : Finset Plane) :=
  vertices (graphCuts F) ∪ W.image (stopG F false) ∪ W.image (stopG F true)

def possible (Q : Finset Plane) (p q u : Plane) :=
  ∃ C : Set Plane, Convex ℝ C ∧ (∀ z ∈ Q, z ∉ C) ∧ p ∈ C ∧ q ∈ C ∧ u ∈ C

def unmatched (F : Finset Graph) (p q u : Plane) :=
  cell (graphCuts F) u ≠ cell (graphCuts F) (onGraph (line p q) (u 0))

def fails (F : Finset Graph) (Q : Finset Plane) (j : Bool) (p q u : Plane) :=
  possible Q p q u ∧ Band j p q u ∧ ¬ OK j p q u (pivot (topG F j u) u)

lemma guide {F : Finset Graph} {W Q : Finset Plane} {j : Bool} {p q u : Plane} {l : Graph}
    (hs : testQ F W ⊆ Q) (hf : fails F Q j p q u) (hu : unmatched F p q u)
    (ht : topG F j u = l) :
    l ∈ F ∧ l ≠ line p q ∧ apt j u l ∧
    ∃ b : Plane, val (.graph l) b = 0 ∧ val (.graph (line p q)) b = 0 ∧
      (∀ k ∈ F, k ≠ l → (0 ≤ val (.graph k) u ↔ 0 ≤ val (.graph k) b)) ∧
      ∀ w ∈ W, cell (graphCuts F) w = cell (graphCuts F) u →
        (w 0 ≤ u 0 ↔ w 0 ≤ b 0) := by
  obtain ⟨⟨C,hc,hm,hp,hq,hcu⟩,bu,hno⟩ := hf
  rw [ht] at hno
  have hv : ∀ z ∈ vertices (graphCuts F), z ∉ C :=
    fun z hz => hm z (hs (by simp [testQ,hz]))
  have h := top_prop (F := F) (u := u) (j := j) (r := onGraph (line p q) (u 0)) rfl bu.2.2 hu
  dsimp only at h
  rw [ht] at h
  obtain ⟨hl,ha,h1,h2,-⟩ := h
  have hcu' : onGraph l (u 0) ∈ C := v_inside j hc
    (on_line (u 0) (bu.1.trans bu.2.1) bu.1.le bu.2.1.le hc hp hq) hcu rfl rfl h1 h2
  obtain ⟨hne,b,hb,hbl,hbb⟩ := base_meet bu h1 h2 hno hc hp hq
  have signs (k) (hk : k ∈ F) (hn : k ≠ l) :
      0 ≤ val (.graph k) u ↔ 0 ≤ val (.graph k) b :=
    (sign_at_top (u := u) (j := j) (r := onGraph (line p q) (u 0)) rfl bu.2.2 hu hv ht hcu' k hk hn).trans
      (edge_same hl hc hv hcu' hb (onG l _) hbl k hk hn)
  refine ⟨hl,hne,ha,b,hbl,hbb,signs,?_⟩
  intro w hw he
  have hw' (k) (hk : k ∈ F) : 0 ≤ val (.graph k) w ↔ 0 ≤ val (.graph k) u :=
    cell_eq.mp he _ (mem_image_of_mem _ hk)
  have aux {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
      (hx' : val (.graph l) x = 0) (hy' : val (.graph l) y = 0)
      (h1 : x 0 ≤ w 0) (h2 : w 0 ≤ y 0) : False := by
    obtain ⟨s,t,hs',ht',heq,heq'⟩ := interp h1 h2
    let r := s • x + t • y
    have hr : r ∈ C := hc hx hy hs' ht' heq
    have hr' : val (.graph l) r = 0 := by
      unfold r; rw [val_add _ _ _ heq,hx',hy']; ring
    have eq : r = stopG F j w := stop_eq hl ((hw' l hl).trans ha) heq' hr'
      (fun k hk hn => (hw' k hk).trans ((signs k hk hn).trans
        (edge_same hl hc hv hb hr hbl hr' k hk hn)))
    rw [eq] at hr
    apply hm _ (hs ?_) hr
    cases j
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hw))
    · exact mem_union_right _ (mem_image_of_mem _ hw)
  constructor
  · intro h0; by_contra! hn
    exact aux hb hcu' hbl (onG ..) hn.le h0
  · intro h0; by_contra! hn
    exact aux hcu' hb (onG ..) hbl hn.le h0

lemma canonical {F : Finset Graph} {W Q S : Finset Plane} {j : Bool} {p q : Plane}
    (hs : testQ F W ⊆ Q) (hf : ∀ u ∈ S, fails F Q j p q u ∧ unmatched F p q u) :
    num (S.image (block (graphCuts F) W)) ≤ num F := by
  have h (u) (hu : u ∈ S) := guide hs (hf u hu).1 (hf u hu).2 rfl
  apply le_trans _ (nmono (show S.image (topG F j) ⊆ F from image_subset_iff.mpr fun u hu => (h u hu).1))
  apply Nat.cast_le.mpr
  apply image_cost
  intro u hu v hv he
  obtain ⟨hl,hn,ha,b,hb,hb',st,sw⟩ := h u hu
  obtain ⟨_,_,ha',c,hc,hc',st',sw'⟩ := guide hs (hf v hv).1 (hf v hv).2 he.symm
  have eq : c = b := meet_unique (by simpa using hn) hc hb hc' hb'
  subst c
  have hec : cell (graphCuts F) u = cell (graphCuts F) v := by
    apply cell_eq.mpr
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    by_cases h' : k = topG F j u
    · subst k; exact ha.trans (Iff.symm ha')
    exact (st k hk h').trans (st' k hk h').symm
  exact block_eq.mpr ⟨hec,fun w hw he' =>
    (sw w hw he').trans (sw' w hw (he'.trans hec)).symm⟩

lemma gate_wall (F : Finset Graph) (W : Finset Plane) :
    ∃ Q : Finset Plane, num Q ≤ 2*num F^2 + 4*num W ∧
    ∀ p q j (S : Finset Plane), (∀ u ∈ S, fails F Q j p q u) →
      num (S.image (block (graphCuts F) W)) ≤
        2*num F + 1 + num (W.filter (passes F (p,q))) := by
  obtain ⟨Q,hQ,H⟩ := wall_net F (graphCuts F) (fun l hl => mem_image_of_mem _ hl) W
  have hl : num (graphCuts F) ≤ num F := nimage ..
  refine ⟨testQ F W ∪ Q,?_,?_⟩
  · have hv : num (vertices (graphCuts F)) ≤ num (graphCuts F)^2 :=
      (nimage ..).trans_eq (by rw [nprod,sq])
    have ht : num (testQ F W) ≤ num (graphCuts F)^2 + num W + num W :=
      (nunion ..).trans (add_le_add ((nunion ..).trans (add_le_add hv (nimage ..))) (nimage ..))
    linarith only [nunion (testQ F W) Q,ht,hQ,pow_le_pow_left₀ (nnonneg _) hl 2]
  intro p q j S hs
  let A := S.filter (unmatched F p q)
  let B := S.filter (fun u => ¬unmatched F p q u)
  let f := block (graphCuts F) W
  have ha : num (A.image f) ≤ num F :=
    canonical (Q := testQ F W ∪ Q) (j := j) (p := p) (q := q) subset_union_left
      (fun u hu => ⟨hs u (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)
  have hb : num (B.image f) ≤ num F + 1 + num (W.filter (passes F (p,q))) := by
    rcases B.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,image_empty]; simp [num]; positivity
    obtain ⟨⟨C,hc,hm,hp,hq,_⟩,bx,-⟩ := hs x (mem_filter.mp hx).1
    let g := fun u : Plane => onGraph (line p q) (u 0)
    have hsub : B.image f ⊆ (B.image g).image f := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨g u,mem_image_of_mem _ hu,Eq.symm (block_eq.mpr ⟨?_,fun _ _ _ => Iff.rfl⟩)⟩
      exact not_not.mp (mem_filter.mp hu).2
    refine (nmono hsub).trans ((H C hc (fun z hz => hm z (mem_union_right _ hz)) p hp q hq
      (bx.1.trans bx.2.1) (B.image g) ?_).trans (by linarith))
    intro r hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    have b := (hs u (mem_filter.mp hu).1).2.1
    exact ⟨on_line _ (b.1.trans b.2.1) b.1.le b.2.1.le hc hp hq,b.1.le,b.2.1.le⟩
  have he : S = A ∪ B := (filter_union_filter_not_eq _ _).symm
  rw [he,image_union]
  apply (nunion ..).trans
  change num (A.image f) + num (B.image f) ≤ _
  linarith
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

structure Layout (P : Finset Plane) (M : ℕ) (T B : ℝ) where
  f : Plane → Label
  F : Finset Graph
  Q : Finset Plane
  bad : Edge → Prop
  cost : num Q ≤ B
  small : ∀ u, (P.filter (fun p => f p = f u)).card ≤ M
  cover : ∀ p q j (S : Finset Plane), ¬bad (p,q) → (∀ u ∈ S, fails F Q j p q u) →
    num (S.image f) ≤ T

lemma layouts {P : Finset Plane} (hP : P.Nonempty) (hx : Xsep P)
    (M s j : ℕ) (N T B : ℝ) (hm : 0 < M) (hN : 0 < N) (hn : num P ≤ M*N)
    (ht : 2*(s:ℝ) + 1 + 5.0625*N/(s+1) ≤ T)
    (hb : 2*(s:ℝ)^2 + 324*N ≤ B) :
    ∃ R : Fin (2*j) → Layout P M T B,
      num ((P ×ˢ P).filter fun e => j ≤ misses Layout.bad R e) ≤
        Real.exp (-(j:ℝ)/50) * (num P)^2 := by
  rw [sq,← nprod]
  apply boost _ Layout.bad _ j
  intro w hw
  have hw' : ∀ e, (0:ℝ) < w e := fun e => Nat.cast_pos.mpr (hw e)
  obtain ⟨F,hF,hf⟩ := select_graphs P _ (hP.product hP) s _ hw'
  let L := graphCuts F
  obtain ⟨r,hr,hr',h⟩ := offset_cost P L _ _ hw' (hP.product hP) F M s N hm hN hn hf
  let W := walls P L M r
  obtain ⟨Q,hQ,H⟩ := gate_wall F W
  refine ⟨⟨block L W,F,Q,fun e => 5.0625*N/(s+1) ≤ num (W.filter (passes F e)),
    ?_,block_small hx L hr, ?_⟩,h⟩
  · change num W ≤ _ at hr'
    linarith only [hQ,hr',hb,pow_le_pow_left₀ (nnonneg _) hF 2]
  intro p q i S hgood hS
  exact (H p q i S hS).trans (by linarith only [ht,hF,le_of_not_ge hgood])

namespace Layout
variable {P : Finset Plane} {M J : ℕ} {T B : ℝ} (R : Layout P M T B)

def trial (hT : 0 < T) (e : Edge) (j : Bool) : Trial P T where
  S := P.filter fun u => ¬R.bad e ∧ fails R.F R.Q j e.1 e.2 u
  sub := filter_subset ..
  f := R.f
  g := residual j e.1 e.2
  cost := by
    by_cases h : R.bad e
    · simp [h,num,hT.le]
    exact R.cover _ _ _ _ h (fun u hu => (mem_filter.mp hu).2.2)

def pool (Z : Finset Plane) (u : Plane) :=
  {pivot (topG R.F false u) u,pivot (topG R.F true u) u} ∪
    Z.filter fun v => R.f u = R.f v

lemma pool_cost (Z : Finset Plane) :
    ∑ u ∈ P, num (R.pool Z u) ≤ 2*num P + num Z*M := by
  apply le_trans (b := ∑ u ∈ P, (2 + num (Z.filter fun v => R.f u = R.f v)))
  · refine sum_le_sum fun u _ => (nunion ..).trans (add_le_add ?_ le_rfl)
    apply le_trans (nunion {_} {_}) (by simp [num]; norm_num)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add (by simp [num,mul_comm])
  apply le_trans (b := ∑ v ∈ Z, num (P.filter fun u => R.f u = R.f v))
  · simp only [nfilter]; rw [sum_comm]
  exact nsum _ _ (fun v _ => Nat.cast_le.mpr (R.small v))

lemma successful {Z : Finset Plane} (hT : 0 < T) {p q u : Plane} {j : Bool}
    {C : Set Plane} (hx : Xsep P) (hc : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C) (hu' : u ∈ P) (bu : Band j p q u)
    (hm : ∀ v ∈ R.Q, v ∉ C) (hz : ∀ v ∈ Z, v ∉ C)
    (hgood : ¬R.bad (p,q)) (hn : u ∉ (R.trial hT (p,q) j).lost Z) :
    ∃ v ∈ R.pool Z u, OK j p q u v := by
  by_cases he : OK j p q u (pivot (topG R.F j u) u)
  · exact ⟨_,mem_union_left _ (by cases j <;> simp),he⟩
  let a := R.trial hT (p,q) j
  have hs : u ∈ a.S := mem_filter.mpr ⟨hu',hgood,⟨C,hc,hm,hp,hq,hu⟩,bu,he⟩
  obtain ⟨v,hv,hv',hef,hg⟩ : ∃ v ∈ Z, v ∈ a.S ∧ a.f v = a.f u ∧ a.g v ≤ a.g u :=
    by_contra fun h => hn (mem_filter.mpr ⟨hs,h⟩)
  have hne : u 0 ≠ v 0 := fun h => hz v hv ((hx u hu' v (a.sub hv') h) ▸ hu)
  have bv : Band j p q v := (mem_filter.mp hv').2.2.2.1
  exact ⟨v,mem_union_right _ (mem_filter.mpr ⟨hv,hef.symm⟩),
    sample_ok hc hp hq hu (hz v hv) hne bu bv hg⟩

end Layout

abbrev Bag (J : ℕ) := Plane → Finset (Fin J × Plane)

def score {J : ℕ} (t : Bag J) (j : Bool) (p q u : Plane) :=
  min (J:ℝ) (num ((t u).filter fun v => OK j p q u v.2))

section Bags
variable {P : Finset Plane} {M n : ℕ} {T B : ℝ} (R : Fin (2*n) → Layout P M T B)
  (Z : Finset Plane)

def bags : Bag (2*n) := fun u => univ.biUnion fun i => {i} ×ˢ (R i).pool Z u

lemma bags_cost :
    ∑ u ∈ P, num (bags R Z u) ≤ (2*n:ℕ)*(2*num P+num Z*M) := by
  refine (sum_le_sum fun u _ => nbiUnion univ (fun i => {i} ×ˢ (R i).pool Z u)).trans ?_
  simp only [nprod, show ∀ i : Fin (2*n), num {i} = 1 by simp [num],one_mul]
  rw [sum_comm]
  simpa [num] using nsum (s := univ) _ _ (fun i _ => (R i).pool_cost Z)

lemma bags_score (hT : 0 < T) {p q : Plane} {j : Bool} {C : Set Plane}
    {k : ℝ} {D : Finset Plane} (hk : 0 < k) (hx : Xsep P) (hc : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (hd : D ⊆ P) (hC : ∀ u ∈ D, u ∈ C)
    (hbu : ∀ u ∈ D, Band j p q u) (hnum : 0.482*k ≤ num D)
    (hm : ∀ i, ∀ v ∈ (R i).Q, v ∉ C) (hz : ∀ v ∈ Z, v ∉ C)
    (hgood : ¬ n ≤ misses Layout.bad R (p,q))
    (hrare : ∀ i, num (((R i).trial hT (p,q) j).lost Z) < 0.01*k) :
    0.4*n*k ≤ ∑ u ∈ D, score (bags R Z) j p q u := by
  let good := univ.filter fun i => ¬(R i).bad (p,q)
  let exc := fun i => ((R i).trial hT (p,q) j).lost Z
  have hg : (n:ℝ) ≤ num good := by
    have he := card_filter_add_card_filter_not (s := univ) (fun i => (R i).bad (p,q))
    rw [card_univ,Fintype.card_fin] at he
    unfold misses at hgood
    unfold good num
    norm_cast
    omega
  apply le_trans (b := ∑ i ∈ good, num (D.filter fun u => u ∉ exc i))
  · have h1 : (∑ i ∈ good, 0.4*k) ≤ ∑ i ∈ good, num (D.filter fun u => u ∉ exc i) := by
      apply sum_le_sum
      intro i _
      rw [← sdiff_eq_filter]
      have he : num (exc i) < 0.01*k := hrare i
      linarith only [hnum,ndiff D (exc i),he,hk]
    rw [sum_const,nsmul_eq_mul] at h1
    change num good * _ ≤ _ at h1
    nlinarith only [h1,mul_le_mul_of_nonneg_right hg hk.le]
  apply le_trans (b := ∑ u ∈ D, num (good.filter fun i => u ∉ exc i))
  · simp only [nfilter]; rw [sum_comm]
  apply sum_le_sum
  intro u hu
  apply le_min
  · simpa [num] using nmono (subset_univ (good.filter fun i => u ∉ exc i))
  apply le_trans _ (nimage _ Prod.fst)
  apply nmono
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hv'⟩ := (R i).successful hT hx hc hp hq (hC u hu) (hd hu) (hbu u hu)
    (hm i) hz (mem_filter.mp hi).2 hn
  exact mem_image.mpr ⟨(i,v),mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨i,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,hv⟩⟩,hv'⟩,rfl⟩

end Bags
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

lemma supply {P : Finset Plane} (hP : P.Nonempty) (hx : Xsep P)
    {k : ℝ} (hk : 1000 ≤ k) (M s n z : ℕ) (N T B : ℝ)
    (hm : 0 < M) (hN : 0 < N) (hn : num P ≤ M*N)
    (ht : 2*(s:ℝ) + 1 + 5.0625*N/(s+1) ≤ T)
    (hb : 2*(s:ℝ)^2 + 324*N ≤ B)
    (herr : Real.exp (-(n:ℝ)/50)*(num P)^2 +
      Real.exp (T-z*(0.01*k/(8*num P))) * ((num P)^2*(4*n)) ≤ 0.0001*k^2) :
    ∃ (Q : Finset Plane) (m : Bag (2*n)), num Q ≤ (2*n:ℕ)*B + z ∧
      (∑ u ∈ P, num (m u)) ≤ (2*n:ℕ)*(2*num P + z*(M:ℝ)) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ v ∈ Q, v ∉ C) → k < mass P C →
      ∃ (p q : Plane) (j : Bool) (D : Finset Plane),
        p ∈ C ∧ q ∈ C ∧ D ⊆ P ∧ num D ≤ 2*k ∧ (∀ u ∈ D, u ∈ C) ∧
        (∀ u ∈ D, Band j p q u) ∧ 0.4*n*k ≤ ∑ u ∈ D, score m j p q u := by
  have hT : 0 < T := lt_of_lt_of_le (by positivity) ht
  have hk' : 0 < k := by linarith
  obtain ⟨R,hR⟩ := layouts hP hx M s n N T B hm hN hn ht hb
  let E := P ×ˢ P
  let A := E ×ˢ (univ : Finset (Fin (2*n) × Bool))
  let f := fun a : Edge × Fin (2*n) × Bool => (R a.2.1).trial hT a.1 a.2.2
  obtain ⟨Z,hZ,hz,hrare⟩ := Trial.rare A f hP hT (by positivity : 0 < 0.01*k) z
  let U := (A.filter fun i => 0.01*k ≤ num ((f i).lost Z)).image Prod.fst
  let bad := fun e => n ≤ misses Layout.bad R e ∨ e ∈ U
  have hbad : num (E.filter bad) ≤ 0.0001*k^2 := by
    have he : num A = (num P)^2*(4*n) := by
      simp [A,E,num,card_product]; ring
    rw [he] at hrare
    have hsub : E.filter bad ⊆ (E.filter fun e => n ≤ misses Layout.bad R e) ∪ U := by
      intro e he
      obtain ⟨he,h|h⟩ := mem_filter.mp he
      · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
      · exact mem_union_right _ h
    exact (nmono hsub).trans ((nunion ..).trans
      ((add_le_add hR ((nimage ..).trans hrare)).trans herr))
  let W := univ.biUnion fun i => (R i).Q
  refine ⟨W ∪ Z,bags R Z,?_,?_,?_⟩
  · have hW : num W ≤ (2*n:ℕ)*B :=
      (nbiUnion ..).trans ((nsum _ _ (fun i _ => (R i).cost)).trans (by simp [num]))
    exact (nunion ..).trans (add_le_add hW (Nat.cast_le.mpr hz))
  · apply (bags_cost R Z).trans
    have he : num Z ≤ z := Nat.cast_le.mpr hz
    gcongr
  intro C hc hh hmass
  obtain ⟨S,hs,hc',hs',hs''⟩ := heavy_subset hk hmass
  obtain ⟨A',B',D,hA,hB,hD,ha,hb',hd,H⟩ := anchor_sets (hx.sub hs) hk hs'
  obtain ⟨p,hp,q,hq,hgood,_⟩ := choose_anchors (hA.trans hs) (hB.trans hs) hk'
    (by norm_num : (0:ℝ) < 1) ha hb' bad (fun _ => 0) (by simp) hbad (by simp; positivity)
  obtain ⟨_,hu⟩ := H p hp q hq
  obtain ⟨j,hj⟩ := band_half hd hu
  let D' := D.filter (Band j p q)
  have hsub : D' ⊆ S := (filter_subset ..).trans hD
  have hd' : D' ⊆ P := hsub.trans hs
  have hcD : ∀ u ∈ D', u ∈ C := fun u hu => hc' u (hsub hu)
  have hbu : ∀ u ∈ D', Band j p q u := fun u hu => (mem_filter.mp hu).2
  have hpc := hc' p (hA hp)
  have hqc := hc' q (hB hq)
  refine ⟨p,q,j,D',hpc,hqc,hd',(nmono hsub).trans hs'',hcD,hbu,
    bags_score R Z hT hk' hx hc hpc hqc hd' hcD hbu hj ?_ ?_ (fun h => hgood (Or.inl h)) ?_⟩
  · exact fun i v hv => hh v (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩))
  · exact fun v hv => hh v (mem_union_right _ hv)
  intro i
  by_contra! h
  apply hgood
  right
  exact mem_image.mpr ⟨((p,q),i,j),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_product.mpr ⟨hs (hA hp),hs (hB hq)⟩,mem_univ _⟩,h⟩,rfl⟩
end
end P

-- ===== Endpoint =====

/-!
Auxiliary lemmas for a weak-net construction with strip endpoint heights.
All x coordinates are rescaled to [0,1] by an invertible affine map.
-/
namespace P.Endpoint
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 800000

def h (l r x : ℝ) := (1-x)*l + x*r
def pt (x y : ℝ) : Plane := !₂[x,y]

@[simp] lemma pt_x (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_y (x y : ℝ) : pt x y 1 = y := rfl

lemma h_mono {l r L R x : ℝ} (hl : l ≤ L) (hr : r ≤ R) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    h l r x ≤ h L R x := by
  exact add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx'))
    (mul_le_mul_of_nonneg_left hr hx)

lemma vmid {C : Set Plane} (hc : Convex ℝ C) {x y b c : ℝ}
    (hb : pt x b ∈ C) (hc' : pt x c ∈ C) (hby : b ≤ y) (hyc : y ≤ c) :
    pt x y ∈ C := by
  by_cases hbc : b = c
  · rwa [show y = b by linarith]
  have hp : 0 < c-b := sub_pos.mpr ((hby.trans hyc).lt_of_ne hbc)
  let t := (y-b)/(c-b)
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have e : (1-t) • pt x b + t • pt x c = pt x y := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change (1-t)*x+t*x=x
      ring
    · change (1-t)*b+t*c=y
      unfold t
      field_simp
      ring
  exact e ▸ hc hb hc' (sub_nonneg.mpr ht') ht (by ring)

lemma seg {C : Set Plane} (hc : Convex ℝ C) {x y z l r : ℝ}
    (hx : pt x (h l r x) ∈ C) (hy : pt y (h l r y) ∈ C)
    (hxz : x ≤ z) (hzy : z ≤ y) :
    pt z (h l r z) ∈ C := by
  by_cases hxy : x = y
  · rwa [show z = x by linarith]
  have hp : 0 < y-x := sub_pos.mpr ((hxz.trans hzy).lt_of_ne hxy)
  let t := (z-x)/(y-x)
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have e : (1-t) • pt x (h l r x) + t • pt y (h l r y) = pt z (h l r z) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change (1-t)*x+t*y=z
      unfold t
      field_simp
      ring
    · change (1-t)*h l r x+t*h l r y=h l r z
      unfold t h
      field_simp
      ring
  exact e ▸ hc hx hy (sub_nonneg.mpr ht') ht (by ring)

/-- A common dual point gives an entire segment inside C. -/
lemma common {C : Set Plane} (hc : Convex ℝ C) {x y z a b l r L R l' r' : ℝ}
    (base : ∀ w, 0 ≤ w → w ≤ 1 → pt w (h a b w) ∈ C)
    (hx : pt x (h l r x) ∈ C) (hy : pt y (h L R y) ∈ C)
    (h0 : 0 ≤ x) (hxz : x ≤ z) (hzy : z ≤ y) (h1 : y ≤ 1)
    (ha : a ≤ l') (hb : b ≤ r') (hl : l' ≤ l) (hr : r' ≤ r)
    (hL : l' ≤ L) (hR : r' ≤ R) :
    pt z (h l' r' z) ∈ C := by
  have h0' : 0 ≤ y := h0.trans (hxz.trans hzy)
  have h1' : x ≤ 1 := hxz.trans (hzy.trans h1)
  exact seg hc (vmid hc (base _ h0 h1') hx (h_mono ha hb h0 h1') (h_mono hl hr h0 h1'))
    (vmid hc (base _ h0' h1) hy (h_mono ha hb h0' h1) (h_mono hL hR h0' h1)) hxz hzy

/-- Two marks which do not obstruct one another have ordered endpoint heights. -/
lemma order {l r L R x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1)
    (hu : h l r x ≤ h L R x) (hv : h L R y ≤ h l r y) :
    l ≤ L ∧ R ≤ r := by
  unfold h at hu hv
  constructor
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
    linarith only [mul_le_mul_of_nonneg_left hu (hx.trans hxy.le),
      mul_le_mul_of_nonneg_left hv hx]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hxy)
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hxy.le.trans hy))]

def toRight (x u r : ℝ) := (u - x*r)/(1-x)
def toLeft (y v l : ℝ) := (v - (1-y)*l)/y

lemma right_ray {x y u v a b L R w : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (hu : h a b x ≤ u) (hu' : u ≤ h L R x)
    (hv : v = h L R y) (hb : b ≤ w) (hw : w ≤ R) :
    h (toRight x u w) w x = u ∧ h a b y ≤ h (toRight x u w) w y ∧
    h (toRight x u w) w y ≤ v := by
  have hp : 0 < 1-x := by linarith
  unfold h toRight at *
  refine ⟨by field_simp; ring,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy.le)]
  · rw [hv]
    apply le_of_mul_le_mul_left _ hp
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr hy),
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hxy.le)]

lemma left_ray {x y u v a b l r w : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) (hv : h a b y ≤ v) (hv' : v ≤ h l r y)
    (hu : u = h l r x) (ha : a ≤ w) (hw : w ≤ l) :
    h w (toLeft y v w) y = v ∧ h a b x ≤ h w (toLeft y v w) x ∧
    h w (toLeft y v w) x ≤ u := by
  have hp : 0 < y := hx.trans_lt hxy
  unfold h toLeft at *
  refine ⟨by field_simp; ring,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv hx,
      mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hxy.le)]
  · rw [hu]
    apply le_of_mul_le_mul_left _ hp
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hv' hx,
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hxy.le)]


/-- The two families of rays can be used with the first boundary hit rule. -/
lemma meet {x y l r L R : ℝ} (hxy : x ≤ y)
    (hu : h L R x ≤ h l r x) (hv : h l r y ≤ h L R y) :
    ∃ z ∈ Set.Icc x y, h l r z = h L R z := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxy
    (f := fun q => h L R q - h l r q)
    (by unfold h; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (h L R x - h l r x) (h L R y - h l r y) from
      ⟨sub_nonpos.mpr hu,sub_nonneg.mpr hv⟩)
  exact ⟨z,hz,(sub_eq_zero.mp he).symm⟩

/-- One dyadic class suffices for both ordered ranks. -/
lemma both {l₁ r₁ l₂ r₂ : ℝ} (hl : 0 < l₁) (hr : 0 < r₂)
    (hL : l₁ ≤ l₂) (hR : r₂ ≤ r₁) (hcl : l₂/r₂ ≤ 2*(l₁/r₁)) :
    l₂ ≤ 2*l₁ ∧ r₁ ≤ 2*r₂ := by
  have h : l₂*r₁ ≤ 2*l₁*r₂ := by
    rwa [← mul_div_assoc,div_le_div_iff₀ hr (hr.trans_le hR)] at hcl
  constructor
  · exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hR (hl.le.trans hL)).trans h) hr
  · apply le_of_mul_le_mul_left _ hl
    linarith only [h,mul_le_mul_of_nonneg_right hL (hr.le.trans hR)]

variable {ι : Type*}
def cnt (X : Finset ι) (f : ι → ℝ) (a b : ℝ) : ℝ :=
  ((X.filter (fun i => a ≤ f i ∧ f i ≤ b)).card : ℝ)

/-- inclusive rank costs of a right or left family, in the orientation toward smaller heights -/
def cost (X : Finset ι) (f : ι → ℝ) (H upper : ℝ) (i : ι) :=
  (max H (cnt X f (f i) upper))⁻¹

lemma half {X : Finset ι} {f : ι → ℝ} {a b c g H : ℝ}
    (hb : b ≤ c) (hg : g ≤ c)
    (hh : 0 < H) (hH : H ≤ cnt X f a c)
    (h2 : cnt X f a c ≤ 2*cnt X f a b) :
    1/2 ≤ ∑ i ∈ X.filter (fun i => a ≤ f i ∧ f i ≤ b), cost X f H g i := by
  have hpos : 0 < cnt X f a c := hh.trans_le hH
  calc
    1/2 ≤ cnt X f a b * (cnt X f a c)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ hpos]
      linarith
    _ = ∑ _i ∈ X.filter (fun i => a ≤ f i ∧ f i ≤ b), (cnt X f a c)⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      refine inv_anti₀ (lt_of_lt_of_le hh (le_max_left _ _)) (max_le hH ?_)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro j hj
      obtain ⟨hj,hij,hjg⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,(mem_filter.mp hi).2.1.trans hij,hjg.trans hg⟩

end
end P.Endpoint


-- ===== Barrier =====

/-!
Numerical probability bounds for the shuffle argument.
T denotes the coarse population bound and F the spacing of ancestor levels.
The exponential estimates use 1/9 in place of the sharper 1/4.
-/
namespace P.Shuffle
open Classical Finset Real
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1300000

variable {ι : Type*}

def wt (s t : Finset ι) (p : ℝ) := (∏ _i ∈ t, p)*(∏ _i ∈ s \ t, (1-p))

lemma norm_wt (s : Finset ι) (p : ℝ) : ∑ t ∈ s.powerset, wt s t p = 1 := by
  unfold wt
  rw [← prod_add (fun _ => p) (fun _ => 1-p)]
  simp

lemma zero_wt (s : Finset ι) (p : ℝ) : wt s ∅ p = (1-p)^s.card := by
  simp [wt]

lemma singleton_wt {i : ι} {s : Finset ι} (hi : i ∈ s) (p : ℝ) :
    wt s {i} p = p * (1-p)^(s.card-1) := by
  simp [wt,sdiff_singleton_eq_erase,card_erase_of_mem hi]

lemma no_barrier {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : (m:ℝ) ≤ T) :
    1/9 ≤ (1-1/T)^m := by
  have ht : 0 < T := by linarith
  have hp : 0 < 1-1/T := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ ht).mpr (by linarith)
  have ha : exp (-(2/T)) ≤ 1-1/T := by
    rw [exp_neg]
    apply (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (2/T)) hp.le
    have h2 : 1 ≤ (2/T+1)*(1-1/T) := by
      field_simp
      linarith
    linarith only [h1,h2]
  have hE : 1/9 ≤ exp (-2) := by
    rw [exp_neg,one_div]
    apply inv_anti₀ (exp_pos _)
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  exact hE.trans ((exp_le_exp.mpr (show -(2:ℝ) ≤ m * -(2/T) by
    field_simp; linarith)).trans ((exp_nat_mul _ _).trans_le
    (pow_le_pow_left₀ (exp_pos _).le ha m)))

lemma some_barrier {T : ℝ} (hT : 2 ≤ T) {m : ℕ} :
    (m:ℝ)/(T+m) ≤ 1-(1-1/T)^m := by
  have ht : 0 < T := by linarith
  have hp : 0 ≤ 1-1/T := sub_nonneg.mpr ((div_le_iff₀ ht).mpr (by linarith))
  have ha : 1-1/T ≤ exp (-(1/T)) := by linarith only [add_one_le_exp (-(1/T))]
  have h1 := pow_le_pow_left₀ hp ha m
  rw [← exp_nat_mul,mul_neg,exp_neg] at h1
  have h2 : 0 < (m:ℝ)*(1/T)+1 := by positivity
  have h3 := h1.trans (inv_anti₀ h2 (add_one_le_exp _))
  have he : (m:ℝ)/(T+m) = 1-((m:ℝ)*(1/T)+1)⁻¹ := by
    field_simp
    ring
  linarith only [h3,he]

lemma tail_barrier {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : T ≤ m) :
    1/2 ≤ 1-(1-1/T)^m := by
  apply le_trans _ (some_barrier hT)
  rw [le_div_iff₀ (by linarith : 0 < T+(m:ℝ))]
  linarith

lemma lower_barrier {T s : ℝ} {m k : ℕ} (hT : 2 ≤ T) (hm : (m:ℝ) ≤ T)
    (hk : s/9 ≤ k) :
    s/(81*T) ≤ (k:ℝ) * (1/T) * (1-1/T)^(m-1) := by
  have ht : 0 < T := by linarith
  have hv := no_barrier hT (m := m-1)
    ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hm)
  have h1 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (k:ℝ)*(1/T))
  apply le_trans _ h1
  field_simp
  linarith

lemma upper_barrier {T s : ℝ} {k : ℕ} (hT : 2 ≤ T)
    (hk : s/2000 ≤ k) (hk' : (k:ℝ) ≤ T) :
    s/(4000*T) ≤ 1-(1-1/T)^k := by
  have ht : 0 < T := by linarith
  apply le_trans _ (some_barrier hT)
  apply le_trans (b := (k:ℝ)/(2*T))
  · field_simp
    linarith
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

lemma activation {F : ℝ} (hF : 2 ≤ F) {m : ℕ} (hm : (m:ℝ) ≤ F) :
    1/(9*F) ≤ 1/F * (1-1/F)^m := by
  have hf : 0 < F := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (no_barrier hF hm) (by positivity : 0 ≤ 1/F))
  exact le_of_eq (by ring_nf)

lemma gain {T s : ℝ} {g k h : ℕ} (ht : 0 < T) (hs : 0 < s)
    (hg : 0 < g) (hg' : (g:ℝ) ≤ 5*T) (hk : s / 2 ≤ k) (hh : s / 15 ≤ h) :
    s^2/(150*T) ≤ (k:ℝ)*h/g := by
  apply le_trans (b := s/2*(s/15)/(5*T))
  · exact le_of_eq (by field_simp; ring)
  gcongr

lemma final_bound {T s F p₁ p₂ p₃ p₄ E : ℝ}
    (ht : 0 < T) (hs : 0 < s) (hf : 0 < F)
    (h₁ : s/(81*T) ≤ p₁) (h₂ : 1/2 ≤ p₂) (h₃ : s/(4000*T) ≤ p₃)
    (h₄ : 1/(81*F) ≤ p₄) (hE : s^2/(150*T) ≤ E) :
    1e-15*s^4/(F*T^3) ≤ p₁*p₂*p₃*p₄*E := by
  have a : 0 < p₁ := lt_of_lt_of_le (by positivity) h₁
  have b : 0 < p₂ := by linarith
  have c : 0 < p₃ := lt_of_lt_of_le (by positivity) h₃
  have d : 0 < p₄ := lt_of_lt_of_le (by positivity) h₄
  apply le_trans (b := s/(81*T) * (1/2) * (s/(4000*T)) * (1/(81*F)) * (s^2/(150*T)))
  · field_simp
    norm_num
  gcongr

end
end P.Shuffle


-- ===== Bridge =====

namespace P.Strict
open Classical Finset Real
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1200000

/-- The endpoints of an admissible marked line dominate the base throughout the strip. -/
lemma dominates {j : Bool} {p q u v : Plane} (h : OK j p q u v)
    (bu : Band j p q u) {t : ℝ} (hl : p 0 ≤ t) (hr : t ≤ q 0) :
    Y j (onGraph (line p q) t) ≤ Y j (onGraph (line u v) t) := by
  have endpt (i : Bool) :
      Y j (far i p q) ≤ Y j (onGraph (line u v) (far i p q 0)) := by
    rw [line_value i j]
    have hs := slope_value i j u (far i p q) (bu.after i).ne
    change _ ≤ Y j u + slope i j u v * (X i (far i p q) - X i u)
    linarith only [hs,mul_le_mul_of_nonneg_right (h.2 i) (sub_nonneg.mpr (bu.after i).le)]
  have ha : Y j p ≤ Y j (onGraph (line u v) (p 0)) := endpt true
  have hb : Y j q ≤ Y j (onGraph (line u v) (q 0)) := endpt false
  rw [line_value false j] at ha hb
  rw [line_value false j,line_value false j]
  have hs := slope_value false j p q (show X false p ≠ X false q from (bu.1.trans bu.2.1).ne)
  simp only [X,flipR, Bool.false_eq_true,↓reduceIte] at ha hb hs ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (bu.1.trans bu.2.1))
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl),
    congrArg (fun z => (t-p 0)*z) hs]

lemma between {g g' : Graph} {j : Bool} {a b t : ℝ} (hab : a < b)
    (ha : Y j (onGraph g a) ≤ Y j (onGraph g' a))
    (hb : Y j (onGraph g b) ≤ Y j (onGraph g' b))
    (ha' : a ≤ t) (hb' : t ≤ b) :
    Y j (onGraph g t) ≤ Y j (onGraph g' t) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hb')
  have h2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ha')
  cases j <;> simp only [Y,flipR,onGraph,point,height,Bool.false_eq_true,↓reduceIte] at h1 h2 ⊢
  all_goals
    change _ at h1
    dsimp at *
    linarith only [h1,h2]

/-- A probe is usable at a marked apex under the two scalar order constraints. -/
lemma probe {C : Set Plane} (hc : Convex ℝ C) {p q u v : Plane}
    (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C)
    {a b : ℝ} {j : Bool} (hab : a < b) (hl : p 0 ≤ a) (hr : b ≤ q 0)
    (ha : a ≤ u 0) (hb : u 0 ≤ b) (g : Graph)
    (lb : Y j (onGraph (line p q) a) ≤ Y j (onGraph g a))
    (rb : Y j (onGraph (line p q) b) ≤ Y j (onGraph g b))
    (lt : Y j (onGraph g a) ≤ Y j (onGraph (line u v) a))
    (rt : Y j (onGraph g b) ≤ Y j (onGraph (line u v) b)) :
    onGraph g (u 0) ∈ C := by
  have h1 := between hab lb rb ha hb
  have h2 := between hab lt rt ha hb
  rw [line_value false j] at h2
  simp only [show flipR false (u 0) = X false u by rfl, sub_self,mul_zero,add_zero] at h2
  exact v_inside j hc (on_line _ (hl.trans_lt (hab.trans_le hr))
    (hl.trans ha) (hb.trans hr) hc hp hq) hu rfl rfl h1 h2

/-- A quantitative choice that avoids any nested logarithms in the parameters. -/
theorem target_of_budget {K b : ℝ} (hK : 1 ≤ K) (hb : 0 ≤ b) (hb' : b < 1)
    (budget : ∀ (S : Finset Plane) (y : ℝ), 1 ≤ y →
      Net S (num S/y^2) (K*y^3*(10 + log (y^2))^b)) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 3 ≤ k →
    Works k (c * (Real.log k) ^ (b*(2/3)) * (k : ℝ) ^ (-((2 : ℝ) / 3))) := by
  have kp : 0 < K := zero_lt_one.trans_le hK
  let F := K * 20^b
  have hf : 1 ≤ F := one_le_mul_of_one_le_of_one_le hK
    (Real.one_le_rpow (by norm_num) hb)
  have fp : 0 < F := zero_lt_one.trans_le hf
  refine ⟨F^((2:ℝ)/3), by positivity, ?_⟩
  intro k hk
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hl : 1 ≤ log k := by
    rw [Real.le_log_iff_exp_le hk0]
    linarith [Real.exp_one_lt_d9]
  let u := (log k)^b
  have hu : 1 ≤ u := Real.one_le_rpow hl hb
  have hfu : 1 ≤ F*u := one_le_mul_of_one_le_of_one_le hf hu
  have up : 0 < u := zero_lt_one.trans_le hu
  let x := (k:ℝ)/(F*u)
  have hx : 0 < x := by unfold x; positivity
  let y := x^((1:ℝ)/3)
  have hy : 0 < y := by unfold y; positivity
  have he : y^3*(F*u) = (k:ℝ) := by
    unfold y
    rw [← Real.rpow_mul_natCast hx.le,show (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    exact div_mul_cancel₀ _ (by positivity)
  have eq : (y^2)⁻¹ = F^((2:ℝ)/3) * (log k)^(b*(2/3)) * (k:ℝ)^(-((2:ℝ)/3)) := by
    unfold y
    rw [← Real.rpow_mul_natCast hx.le,show (1:ℝ)/3 * (↑(2:ℕ):ℝ) = 2/3 by norm_num]
    unfold x
    rw [Real.div_rpow hk0.le (by positivity),Real.mul_rpow fp.le up.le,
      Real.rpow_neg hk0.le,inv_div,div_eq_mul_inv,
      Real.rpow_mul (by linarith : 0 ≤ log k) b (2/3)]
  rw [← eq]
  intro S
  have hn : Net S (num S/y^2) k := by
    rcases le_total 1 y with h|h
    · have h2 : y^2 ≤ (k:ℝ) := calc
        _ ≤ y^3 := pow_le_pow_right₀ h (by norm_num)
        _ ≤ _ := he ▸ le_mul_of_one_le_right (by positivity) hfu
      have h3 : 10 + log (y^2) ≤ 20*log k := by
        linarith [log_le_log (by positivity : 0 < y^2) h2]
      have h4 : 0 ≤ 10 + log (y^2) := by
        linarith [log_nonneg (one_le_pow₀ (n := 2) h)]
      apply (budget S y h).mono le_rfl
      calc
        _ ≤ K*y^3*(20*log k)^b := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow h4 h3 hb) (by positivity)
        _ = y^3*(F*u) := by
          unfold F u
          rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ log k)]
          ring
        _ = _ := he
    apply Net.trivial _ (by positivity)
    change num S ≤ num S/y^2
    exact (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right (nnonneg _) (by nlinarith))
  obtain ⟨Q,hQ,H⟩ := hn
  refine ⟨Q,Nat.cast_le.mp hQ,?_⟩
  intro C hc h
  exact H C hc (by rw [div_eq_mul_inv,mul_comm]; exact h)

end
end P.Strict


-- ===== Projection =====

namespace P.Strict
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1300000

def probeLine (a b : ℝ) (j : Bool) (z : ℝ × ℝ) : Graph :=
  line (point a (flipR j z.1)) (point b (flipR j z.2))

lemma endpoints {a b : ℝ} (hab : a < b) (j : Bool) (z : ℝ × ℝ) :
    Y j (onGraph (probeLine a b j z) a) = z.1 ∧
    Y j (onGraph (probeLine a b j z) b) = z.2 := by
  let m := point a (flipR j z.1)
  let n := point b (flipR j z.2)
  change flipR j (height (line m n) (m 0)) = z.1 ∧
    flipR j (height (line m n) (n 0)) = z.2
  rw [line_fst,line_snd (show m 0 ≠ n 0 from hab.ne)]
  cases j <;> simp [m,n,point,flipR]

lemma ongraph_between {C : Set Plane} (hc : Convex ℝ C) {g : Graph}
    {x y t : ℝ} (hu : onGraph g x ∈ C) (hv : onGraph g y ∈ C)
    (hx : x ≤ t) (hy : t ≤ y) : onGraph g t ∈ C := by
  obtain ⟨u,v,hu',hv',hs,he⟩ := interp hx hy
  let z := u • onGraph g x + v • onGraph g y
  have hz : z 0 = t := he
  have eq : val (.graph g) z = 0 := by
    unfold z
    rw [val_add _ _ _ hs]
    simp [val,onGraph,point]
  simp only [val,sub_eq_zero,hz] at eq
  exact (show z = onGraph g t from point_eq hz eq) ▸
    (show z ∈ C from hc hu hv hu' hv' hs)

def covered (a b : ℝ) (j : Bool) (p q u v : Plane) (z : ℝ × ℝ) : Prop :=
  Y j (onGraph (line p q) a) ≤ z.1 ∧ Y j (onGraph (line p q) b) ≤ z.2 ∧
  z.1 ≤ Y j (onGraph (line u v) a) ∧ z.2 ≤ Y j (onGraph (line u v) b)

lemma covered.mem {a b : ℝ} {j : Bool} {p q u v : Plane} {z : ℝ × ℝ}
    {C : Set Plane} (h : covered a b j p q u v z)
    (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C)
    (hab : a < b) (hl : p 0 ≤ a) (hr : b ≤ q 0) (ha : a ≤ u 0) (hb : u 0 ≤ b) :
    onGraph (probeLine a b j z) (u 0) ∈ C := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨e₁,e₂⟩ := endpoints hab j z
  exact probe hc hp hq hu hab hl hr ha hb _ (h₁.trans_eq e₁.symm)
    (h₂.trans_eq e₂.symm) (e₁.trans_le h₃) (e₂.trans_le h₄)

/-- One application works for all convex queries and pairs of marked apices.
    The weight can be the expected multiplicity over all shuffles. -/
theorem projected {ι : Type*} (S : Finset ι) (z : ι → ℝ × ℝ) (w : ι → ℝ)
    (a b t μ : ℝ) (j : Bool) (hab : a < b) (hμ : 0 < μ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ Q : Finset Plane, num Q * μ ≤ ∑ i ∈ S, w i ∧
    ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) →
    ∀ p q u v u' v' : Plane, p ∈ C → q ∈ C → u ∈ C → u' ∈ C →
      p 0 ≤ a → b ≤ q 0 → a ≤ u 0 → u 0 ≤ t → t ≤ u' 0 → u' 0 ≤ b →
      (∑ i ∈ S with covered a b j p q u v (z i) ∧
        covered a b j p q u' v' (z i), w i) < μ := by
  obtain ⟨Q,hQ,H⟩ := pick S (fun i => onGraph (probeLine a b j (z i)) t) w t μ hμ hw
    (fun _ _ => rfl)
  refine ⟨Q,hQ,?_⟩
  intro C hc hm p q u v u' v' hp hq hu hu' hl hr ha hx hy hb
  by_contra! h
  have hw' : ∀ i ∈ S.filter (fun i => onGraph (probeLine a b j (z i)) t ∈ C),
      0 ≤ w i := fun i hi => hw i (mem_filter.mp hi).1
  apply (show ¬∃ x ∈ Q, x ∈ C from fun ⟨x,hx',hc'⟩ => hm x hx' hc')
  apply H C hc
  apply h.trans
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hw' _ hi)
  intro i hi
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, ongraph_between hc
    (h1.mem hc hp hq hu hab hl hr ha (hx.trans (hy.trans hb)))
    (h2.mem hc hp hq hu' hab hl hr (ha.trans (hx.trans hy)) hb) hx hy⟩

/-- Only the active occurrences count against the leaf capacity. -/
lemma cap_per_apex {ι : Type*} {S : Finset ι} {D : Finset Plane}
    (src : ι → Plane) (J : ℝ) (hs : ∀ i ∈ S, src i ∈ D)
    (hc : ∀ u ∈ D, num (S.filter fun i => src i = u) ≤ J) :
    num S ≤ num D * J := by
  have eq : (∑ u ∈ D, num (S.filter fun i => src i = u)) = num S := by
    simpa [num] using sum_fiberwise_of_maps_to hs (fun _ => (1:ℝ))
  rw [← eq]
  exact nsum _ _ hc

end
end P.Strict

-- ===== Base2 =====
-- ===== Enf =====

namespace P.Walk
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

/-! ## Enforcement calculus -/
def Enf {Ω : Type*} (C : Ω → Set Plane) (c : ℝ) (Φ : Ω → Prop) : Prop :=
  ∃ Q : Finset Plane, num Q ≤ c ∧ ∀ ω, (∀ x ∈ Q, x ∉ C ω) → Φ ω

section
variable {Ω : Type*} {C : Ω → Set Plane}

lemma Enf.mono {c c' : ℝ} {Φ Ψ : Ω → Prop} (h : Enf C c Φ) (hc : c ≤ c')
    (hΦ : ∀ ω, Φ ω → Ψ ω) : Enf C c' Ψ := by
  obtain ⟨Q,hQ,H⟩ := h
  exact ⟨Q,hQ.trans hc,fun ω h => hΦ ω (H ω h)⟩

lemma Enf.triv {Φ : Ω → Prop} (h : ∀ ω, Φ ω) : Enf C 0 Φ :=
  ⟨∅,by simp [num],fun ω _ => h ω⟩

lemma Enf.and {c c' : ℝ} {Φ Ψ : Ω → Prop} (h : Enf C c Φ) (h' : Enf C c' Ψ) :
    Enf C (c+c') (fun ω => Φ ω ∧ Ψ ω) := by
  obtain ⟨Q,hQ,H⟩ := h
  obtain ⟨Q',hQ',H'⟩ := h'
  exact ⟨Q ∪ Q',(nunion _ _).trans (add_le_add hQ hQ'),fun ω h =>
    ⟨H ω fun x hx => h x (mem_union_left _ hx),H' ω fun x hx => h x (mem_union_right _ hx)⟩⟩

lemma Enf.all {α : Type*} (s : Finset α) (c : α → ℝ) (Φ : α → Ω → Prop)
    (h : ∀ i ∈ s, Enf C (c i) (Φ i)) : Enf C (∑ i ∈ s, c i) (fun ω => ∀ i ∈ s, Φ i ω) := by
  induction s using Finset.induction_on with
  | empty => exact (Enf.triv (fun ω i hi => by simp at hi)).mono (by simp) (fun _ h => h)
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine ((h a (mem_insert_self _ _)).and (ih fun i hi => h i (mem_insert_of_mem hi))).mono le_rfl ?_
    intro ω hω i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hω.1
    · exact hω.2 i hi
end

/-! ## Ranks -/
section
variable {ι : Type*}

def rk (A : Finset ι) (R : ι → ℕ) (k : ι) : ℕ := (A.filter fun i => R i < R k).card

lemma rk_mono {A : Finset ι} {R : ι → ℕ} {i j : ι} (h : R i ≤ R j) : rk A R i ≤ rk A R j :=
  card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le h⟩

lemma rk_lt {A : Finset ι} {R : ι → ℕ} {i j : ι} (hi : i ∈ A) (h : R i < R j) :
    rk A R i < rk A R j := by
  apply card_lt_card
  refine ⟨fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans h⟩,fun hs => ?_⟩
  exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨hi,h⟩))).2

lemma rk_le_iff {A : Finset ι} {R : ι → ℕ} {i j : ι} (hj : j ∈ A) :
    rk A R i ≤ rk A R j ↔ R i ≤ R j :=
  ⟨fun h => by by_contra! hn; exact absurd (rk_lt hj hn) (by omega),rk_mono⟩

lemma rk_inj {A : Finset ι} {R : ι → ℕ} (hR : Function.Injective R) : Set.InjOn (rk A R) A := by
  intro i hi j hj h
  exact hR (le_antisymm ((rk_le_iff hj).mp h.le) ((rk_le_iff hi).mp h.ge))

lemma rk_lt_card {A : Finset ι} {R : ι → ℕ} {i : ι} (hi : i ∈ A) : rk A R i < A.card :=
  card_lt_card (filter_ssubset.mpr ⟨i,hi,lt_irrefl _⟩)

lemma nth {A : Finset ι} {R : ι → ℕ} (hR : Function.Injective R) {n : ℕ} (hn : n < A.card) :
    ∃ k ∈ A, rk A R k = n := by
  have h : A.image (rk A R) = range A.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (rk_lt_card hp)
    rw [card_image_of_injOn (rk_inj hR),card_range]
  have h2 : n ∈ A.image (rk A R) := by rw [h]; exact mem_range.mpr hn
  exact mem_image.mp h2

/-- number of elements whose rank lies in an interval -/
lemma rk_window {A : Finset ι} {R : ι → ℕ} (hR : Function.Injective R) (x y : ℕ) :
    (A.filter fun i => x ≤ rk A R i ∧ rk A R i < y).card ≤ y - x := by
  have := card_le_card_of_injOn (s := A.filter fun i => x ≤ rk A R i ∧ rk A R i < y)
    (t := Ico x y) (rk A R) (fun i hi => mem_coe.mpr (mem_Ico.mpr (mem_filter.mp hi).2))
    ((rk_inj hR).mono (filter_subset _ _))
  simpa using this

lemma cnt_ge (A : Finset ι) (R : ι → ℕ) (k : ι) :
    rk A R k + (A.filter fun i => R k ≤ R i).card = A.card := by
  have := card_filter_add_card_filter_not (s := A) (fun i => R i < R k)
  simpa [rk,not_lt] using this

lemma cnt_between (A : Finset ι) {R : ι → ℕ} {j k : ι} (h : R j ≤ R k) :
    rk A R j + (A.filter fun i => R j ≤ R i ∧ R i < R k).card = rk A R k := by
  unfold rk
  rw [← card_union_of_disjoint]
  · congr 1
    ext x
    simp only [mem_union,mem_filter]
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨a,by omega⟩
      · exact ⟨a,c⟩
    · rintro ⟨a,b⟩
      by_cases h : R x < R j
      · exact Or.inl ⟨a,h⟩
      · exact Or.inr ⟨a,by omega,b⟩
  · rw [disjoint_left]
    intro x hx hx'
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hx').2.1
    omega

/-- Quantile list. -/
def sel (A : Finset ι) (R : ι → ℕ) (σ : ℕ) : Finset ι := A.filter fun k => σ ∣ rk A R k + 1

lemma sel_card {A : Finset ι} {R : ι → ℕ} (hR : Function.Injective R) {σ : ℕ} (hσ : 0 < σ) :
    (sel A R σ).card * σ ≤ A.card := by
  have h : (sel A R σ).card ≤ A.card/σ := by
    have := card_le_card_of_injOn (s := sel A R σ) (t := Ioc 0 (A.card/σ))
      (fun k => (rk A R k + 1)/σ) (fun k hk => ?_) ?_
    · simpa using this
    · obtain ⟨hk,hd⟩ := mem_filter.mp hk
      have := rk_lt_card (R := R) hk
      exact mem_coe.mpr (mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hσ,
        Nat.div_le_div_right (by omega)⟩)
    · intro i hi j hj h
      obtain ⟨hi,hd⟩ := mem_filter.mp hi
      obtain ⟨hj,hd'⟩ := mem_filter.mp hj
      have h1 := Nat.div_mul_cancel hd
      have h2 := Nat.div_mul_cancel hd'
      simp only at h
      rw [h] at h1
      exact rk_inj hR hi hj (by omega)
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)

lemma quant {A : Finset ι} {R : ι → ℕ} (hR : Function.Injective R) {σ : ℕ} (hσ : 0 < σ)
    (up : ι → Prop) (hup : ∀ i j, up i → R i ≤ R j → up j) :
    (∃ k ∈ sel A R σ, up k ∧ (A.filter fun i => up i ∧ R i < R k).card < σ) ∨
      (A.filter fun i => up i).card < σ := by
  let N := A.filter fun i => ¬ up i
  let u := N.card
  have hsum : (A.filter fun i => up i).card + u = A.card := card_filter_add_card_filter_not _
  have hd := Nat.div_add_mod u σ
  have hm := Nat.mod_lt u hσ
  have hq : σ * (u/σ+1) = σ*(u/σ) + σ := by ring
  by_cases h : σ*(u/σ+1) ≤ A.card
  · left
    obtain ⟨k,hk,hr⟩ := nth (A := A) hR (n := σ*(u/σ+1)-1) (by omega)
    have hk' : up k := by
      by_contra hn
      have : (insert k (A.filter fun i => R i < R k)).card ≤ N.card := by
        apply card_le_card
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact mem_filter.mpr ⟨hk,hn⟩
        · obtain ⟨a,b⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨a,fun h => hn (hup _ _ h b.le)⟩
      rw [card_insert_of_notMem (by simp)] at this
      change rk A R k + 1 ≤ u at this
      omega
    refine ⟨k,mem_filter.mpr ⟨hk,?_⟩,hk',?_⟩
    · rw [hr,Nat.sub_add_cancel (by omega)]
      exact dvd_mul_right _ _
    have : ((A.filter fun i => up i ∧ R i < R k) ∪ N).card ≤ rk A R k := by
      apply card_le_card
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩
      · obtain ⟨a,b⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨a,?_⟩
        by_contra! hn
        exact b (hup _ _ hk' hn)
    rw [card_union_of_disjoint (by
      rw [disjoint_left]
      exact fun x hx hx' => (mem_filter.mp hx').2 (mem_filter.mp hx).2.1)] at this
    omega
  · right
    omega
end
end
end P.Walk
namespace P.Walk
open Classical Finset P.Shuffle
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

variable {ι : Type*}

lemma wt_card (s t : Finset ι) (p : ℝ) : wt s t p = p^t.card * (1-p)^(s \ t).card := by
  simp [wt]

lemma wt_nn {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s t : Finset ι) : 0 ≤ wt s t p := by
  rw [wt_card]
  have : 0 ≤ 1-p := by linarith
  positivity

lemma wt_split {S A : Finset ι} (hA : A ⊆ S) (t : Finset ι) (p : ℝ) :
    wt S t p = wt A (t ∩ A) p * wt (S \ A) (t \ A) p := by
  simp only [wt_card]
  have h1 : t.card = (t ∩ A).card + (t \ A).card := (card_inter_add_card_sdiff t A).symm
  have h2 : (S \ t).card = (A \ (t ∩ A)).card + ((S \ A) \ (t \ A)).card := by
    rw [← card_inter_add_card_sdiff (S \ t) A]
    congr 2
    · ext x
      simp only [mem_inter,mem_sdiff]
      constructor
      · rintro ⟨⟨a,b⟩,c⟩; exact ⟨c,fun h => b h.1⟩
      · rintro ⟨a,b⟩; exact ⟨⟨hA a,fun h => b ⟨h,a⟩⟩,a⟩
    · ext x
      simp only [mem_sdiff]
      tauto
  rw [h1,h2,pow_add,pow_add]
  ring

lemma indep {S A : Finset ι} (hA : A ⊆ S) (p : ℝ) (f G : Finset ι → ℝ) :
    ∑ t ∈ S.powerset, wt S t p * (f (t ∩ A) * G (t \ A)) =
    (∑ t ∈ A.powerset, wt A t p * f t) * (∑ t ∈ (S \ A).powerset, wt (S \ A) t p * G t) := by
  rw [sum_mul_sum,← sum_product']
  refine sum_nbij' (fun t => (t ∩ A, t \ A)) (fun u => u.1 ∪ u.2) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have ht := mem_powerset.mp ht
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff ht le_rfl)⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp h1).trans hA)
      ((mem_powerset.mp h2).trans sdiff_subset))
  · intro t _
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · rintro ⟨a,b⟩ h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    have h1 := mem_powerset.mp h1
    have h2 := mem_powerset.mp h2
    have h2' : ∀ x ∈ b, x ∉ A := fun x hx => (mem_sdiff.mp (h2 hx)).2
    simp only [Prod.mk.injEq]
    constructor
    · ext x
      simp only [mem_union,mem_inter]
      constructor
      · rintro ⟨a|b,c⟩
        · exact a
        · exact (h2' x b c).elim
      · exact fun h => ⟨Or.inl h,h1 h⟩
    · ext x
      simp only [mem_union,mem_sdiff]
      constructor
      · rintro ⟨a|b,c⟩
        · exact (c (h1 a)).elim
        · exact b
      · exact fun h => ⟨Or.inr h,h2' x h⟩
  · intro t _
    simp only
    rw [wt_split hA]
    ring

lemma one_exact {Y Low : Finset ι} (hL : Low ⊆ Y) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (Low.card:ℝ) * p * (1-p)^(Y.card-1) ≤
      ∑ t ∈ Y.powerset, wt Y t p * (if ∃ lo ∈ Low, t = {lo} then 1 else 0) := by
  have e1 : ∑ t ∈ Low.image (fun x => ({x} : Finset ι)), wt Y t p = Low.card * p * (1-p)^(Y.card-1) := by
    rw [sum_image (fun a _ b _ h => singleton_injective h),
      sum_congr rfl (fun x hx => singleton_wt (hL hx) p)]
    simp
    ring
  rw [← e1]
  simp only [mul_ite,mul_one,mul_zero]
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (hL hx)),x,hx,rfl⟩
  · exact fun t _ _ => wt_nn h0 h1 _ _

lemma some_hit (A : Finset ι) (p : ℝ) :
    ∑ t ∈ A.powerset, wt A t p * (if t.Nonempty then 1 else 0) = 1 - (1-p)^A.card := by
  have h1 := norm_wt A p
  rw [← add_sum_erase _ _ (empty_mem_powerset A),zero_wt] at h1
  rw [← add_sum_erase _ _ (empty_mem_powerset A)]
  have h2 : ∑ t ∈ A.powerset.erase ∅, wt A t p * (if t.Nonempty then 1 else 0) =
      ∑ t ∈ A.powerset.erase ∅, wt A t p := by
    apply sum_congr rfl
    intro t ht
    rw [if_pos (nonempty_iff_ne_empty.mpr (mem_erase.mp ht).1),mul_one]
  rw [h2,if_neg Finset.not_nonempty_empty]
  linarith only [h1]
end
end P.Walk

namespace P.Walk
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1600000

variable {ι : Type}

def cov (l r : ι → ℝ) (a b : ℝ) (u v : ι) (z : ℝ × ℝ) : Prop :=
  a ≤ z.1 ∧ b ≤ z.2 ∧ (z.1 ≤ l u ∧ z.2 ≤ r u) ∧ (z.1 ≤ l v ∧ z.2 ≤ r v)

def Q1 (S : Finset ι) (R : ι → ℕ) (blk : ℕ → ι → ℕ) (l r : ι → ℝ) (T E : ℕ)
    (Z : Finset (ℝ × ℝ)) : Prop :=
  ∀ e ≤ E, ∀ c, (S.filter fun i => blk e i = c).Nonempty →
    ∃ i0, blk e i0 = c ∧ (∀ i ∈ S, blk e i = c → l i0 ≤ l i) ∧
      ∀ k ∈ sel (S.filter fun i => blk e i = c) R T, (l i0, r k) ∈ Z

/-- selected elements in every fibre of `f` -/
def selBy (S : Finset ι) (f : ι → ℕ) (R : ι → ℕ) (σ : ℕ) : Finset ι :=
  S.filter fun k => k ∈ sel (S.filter fun i => f i = f k) R σ

lemma fib_card (S A : Finset ι) (f : ι → ℕ) (hA : A ⊆ S) (m n : ℕ)
    (h : ∀ c, (A.filter fun i => f i = c).card * m ≤ n * (S.filter fun i => f i = c).card) :
    A.card * m ≤ n * S.card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := S.image f)
    (fun x hx => mem_coe.mpr (mem_image_of_mem _ (hA hx))),
    card_eq_sum_card_fiberwise (s := S) (f := f) (t := S.image f)
    (fun x hx => mem_coe.mpr (mem_image_of_mem _ hx)),sum_mul,mul_sum]
  exact sum_le_sum fun c _ => h c

lemma selBy_card (S : Finset ι) (f : ι → ℕ) {R : ι → ℕ} (hR : Function.Injective R) {σ : ℕ}
    (hσ : 0 < σ) : (selBy S f R σ).card * σ ≤ S.card := by
  have := fib_card S (selBy S f R σ) f (filter_subset _ _) σ 1 (fun c => by
    rw [one_mul]
    refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (sel_card hR hσ)
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    have := (mem_filter.mp hx).2
    rwa [hc] at this)
  omega

lemma mem_selBy {S : Finset ι} {f : ι → ℕ} {R : ι → ℕ} {σ c : ℕ} {k : ι}
    (h : k ∈ sel (S.filter fun i => f i = c) R σ) : k ∈ selBy S f R σ ∧ f k = c := by
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  obtain ⟨h1,h3⟩ := mem_filter.mp h1
  refine ⟨mem_filter.mpr ⟨h1,?_⟩,h3⟩
  rw [h3]; exact h
/-! ## Projection and cuts -/
variable {Ω : Type*} (C : Ω → Set Plane) (V : Ω → Finset ι) (α β : Ω → ℝ)
  (sp : ι → ℕ) (l r : ι → ℝ)

def Proj : Prop := ∀ (κ : Type) (S : Finset κ) (z : κ → ℝ × ℝ) (w : κ → ℝ) (μ : ℝ) (τ : ℕ),
  0 < μ → (∀ i ∈ S, 0 ≤ w i) → Enf C ((∑ i ∈ S, w i)/μ) (fun ω => ∀ u ∈ V ω, ∀ v ∈ V ω,
    sp u < τ → τ ≤ sp v → ¬ μ ≤ ∑ i ∈ S with cov l r (α ω) (β ω) u v (z i), w i)

variable {C V α β sp l r}

lemma Proj.one (h : Proj C V α β sp l r) (z : ℝ × ℝ) (τ : ℕ) :
    Enf C 1 (fun ω => ∀ u ∈ V ω, ∀ v ∈ V ω, sp u < τ → τ ≤ sp v →
      ¬ cov l r (α ω) (β ω) u v z) := by
  refine (h Unit {()} (fun _ => z) (fun _ => 1) 1 τ one_pos (by simp)).mono (by simp) ?_
  intro ω h u hu v hv h1 h2 h3
  apply h u hu v hv h1 h2
  rw [filter_true_of_mem (fun _ _ => h3)]
  simp
end
end P.Walk

namespace P.Walk
open Classical Finset P.Strict
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1600000

lemma ranking {ι : Type} [Fintype ι] (f : ι → ℝ) : ∃ pos : ι → ℕ, Function.Injective pos ∧
    (∀ i, pos i < Fintype.card ι) ∧ ∀ i j, pos i ≤ pos j → f i ≤ f j := by
  let e := Fintype.equivFin ι
  let g : Fin (Fintype.card ι) → ℝ := f ∘ e.symm
  let σ := Tuple.sort g
  have hm : Monotone (g ∘ σ) := Tuple.monotone_sort g
  refine ⟨fun i => (σ.symm (e i)).val,?_,fun i => Fin.isLt _,?_⟩
  · intro i j h
    exact e.injective (σ.symm.injective (Fin.val_injective h))
  · intro i j h
    have := hm (Fin.le_def.mpr h)
    simpa [g] using this

def sp0 (P : Finset Plane) (p : Plane) : ℕ := idx P (fun q => q 0) p

lemma sp0_mono {P : Finset Plane} {p q : Plane} (h : p 0 ≤ q 0) : sp0 P p ≤ sp0 P q :=
  idx_mono (f := fun q : Plane => q 0) h

lemma sp0_lt {P : Finset Plane} {p q : Plane} (h : sp0 P p < sp0 P q) : p 0 < q 0 := by
  by_contra! hn
  exact absurd (sp0_mono (P := P) hn) (not_le.mpr h)

lemma sp0_card {P : Finset Plane} {p : Plane} (hp : p ∈ P) : sp0 P p < P.card :=
  card_lt_card (filter_ssubset.mpr ⟨p,hp,lt_irrefl _⟩)

lemma sp0_inj {P : Finset Plane} (hx : Xsep P) : Set.InjOn (sp0 P) P :=
  idx_inj (f := fun q : Plane => q 0) (fun x hx' y hy h => hx x hx' y hy h)

/-- abscissa of the first point of rank at least τ -/
lemma sepL (P : Finset Plane) (τ : ℕ) : ∃ t : ℝ, (∀ u ∈ P, τ ≤ sp0 P u → t ≤ u 0) ∧
    ∀ p : Plane, sp0 P p < τ → (∃ u ∈ P, τ ≤ sp0 P u) → p 0 ≤ t := by
  by_cases h : (P.filter fun u => τ ≤ sp0 P u).Nonempty
  · obtain ⟨v,hv,hv'⟩ := exists_min_image _ (fun u : Plane => u 0) h
    refine ⟨v 0,fun u hu h => hv' u (mem_filter.mpr ⟨hu,h⟩),fun p hp _ => ?_⟩
    exact (sp0_lt (hp.trans_le (mem_filter.mp hv).2)).le
  · refine ⟨0,fun u hu h' => (h ⟨u,mem_filter.mpr ⟨hu,h'⟩⟩).elim,?_⟩
    rintro p _ ⟨u,hu,h'⟩
    exact (h ⟨u,mem_filter.mpr ⟨hu,h'⟩⟩).elim

lemma sepR (P : Finset Plane) (τ : ℕ) : ∃ t : ℝ, (∀ u ∈ P, sp0 P u < τ → u 0 ≤ t) ∧
    ∀ p : Plane, τ ≤ sp0 P p → (∃ u ∈ P, sp0 P u < τ) → t ≤ p 0 := by
  by_cases h : (P.filter fun u => sp0 P u < τ).Nonempty
  · obtain ⟨v,hv,hv'⟩ := exists_max_image _ (fun u : Plane => u 0) h
    refine ⟨v 0,fun u hu h => hv' u (mem_filter.mpr ⟨hu,h⟩),fun p hp _ => ?_⟩
    exact (sp0_lt ((mem_filter.mp hv).2.trans_le hp)).le
  · refine ⟨0,fun u hu h' => (h ⟨u,mem_filter.mpr ⟨hu,h'⟩⟩).elim,?_⟩
    rintro p _ ⟨u,hu,h'⟩
    exact (h ⟨u,mem_filter.mpr ⟨hu,h'⟩⟩).elim

abbrev Occ {J : ℕ} (P : Finset Plane) (m : Bag J) := {x // x ∈ P.sigma fun u => m u}

structure Sit {J : ℕ} (P : Finset Plane) (m : Bag J) (j : Bool) (a0 b0 : ℝ) where
  C : Set Plane
  hc : Convex ℝ C
  p : Plane
  q : Plane
  hp : p ∈ C
  hq : q ∈ C
  hl : p 0 ≤ a0
  hr : b0 ≤ q 0
  V : Finset (Occ P m)
  hV : ∀ i ∈ V, i.1.1 ∈ C ∧ (a0 ≤ i.1.1 0 ∧ i.1.1 0 ≤ b0) ∧ Band j p q i.1.1 ∧ OK j p q i.1.1 i.1.2.2

/-- Nets inside rank cells. -/
lemma cells {P : Finset Plane} (hx : Xsep P) {lam D : ℕ} {θ B : ℝ}
    (hn : ∀ S ⊆ P, S.card ≤ 2^lam → Net S θ B) (hP : P.card ≤ 2^(lam+D)) (hθ : 0 ≤ θ) :
    ∃ Q : Finset Plane, num Q ≤ (2:ℝ)^D * B ∧ ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) →
      ∀ c, num ((P.filter (· ∈ C)).filter fun u => sp0 P u/2^lam = c) ≤ θ := by
  have hs : ∀ c, (P.filter fun u => sp0 P u/2^lam = c).card ≤ 2^lam := by
    intro c
    have := card_le_card_of_injOn (s := P.filter fun u => sp0 P u/2^lam = c)
      (t := Ico (c*2^lam) (c*2^lam+2^lam)) (sp0 P) (fun i hi => ?_)
      ((sp0_inj hx).mono (filter_subset _ _))
    · simpa using this
    · have hi := (mem_filter.mp hi).2
      have p2 : 0 < 2^lam := by positivity
      have q1 := Nat.div_add_mod (sp0 P i) (2^lam)
      have q2 := Nat.mod_lt (sp0 P i) p2
      rw [hi,mul_comm] at q1
      exact mem_coe.mpr (mem_Ico.mpr ⟨by omega,by omega⟩)
  choose Q hQ H using fun c => hn (P.filter fun u => sp0 P u/2^lam = c) (filter_subset _ _) (hs c)
  refine ⟨(range (2^D)).biUnion Q,?_,?_⟩
  · refine (nbiUnion _ _).trans ((nsum _ _ (fun c _ => hQ c)).trans ?_)
    simp [num]
  intro C hc hmiss c
  by_cases hcD : c < 2^D
  · by_contra! hh
    obtain ⟨q,hq,hq'⟩ := H c C hc (by
      refine hh.trans_le (Nat.cast_le.mpr (card_le_card fun x hx => ?_))
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      obtain ⟨h1,h3⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨h1,h2⟩,h3⟩)
    exact hmiss q (mem_biUnion.mpr ⟨c,mem_range.mpr hcD,hq⟩) hq'
  · have : (P.filter (· ∈ C)).filter (fun u => sp0 P u/2^lam = c) = ∅ := by
      by_contra! hne
      obtain ⟨x,hx⟩ := hne
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      have h3 := (sp0_card (mem_filter.mp h1).1).trans_le hP
      apply hcD
      rw [← h2]
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rwa [mul_comm,← pow_add]
    rw [this]
    simpa [num] using hθ

end
end P.Walk

-- ===== Num =====

namespace P.Walk
open Classical Finset Real
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

lemma exp20 : (4e8:ℝ) ≤ exp 20 := by
  have h := Real.exp_one_gt_d9
  have h2 : exp 20 = (exp 1)^20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc
    (4e8:ℝ) ≤ (2.7:ℝ)^20 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _

lemma herr_ok {n k y L Y : ℝ} {ν z : ℕ} (hy : 1 ≤ y) (hL : L = 10+log (y^2)) (hk : 0 < k)
    (hn : n = k*y^2) (hν : 1000*L ≤ ν) (hν' : (ν:ℝ) ≤ 1001*L) (hY : L ≤ Y)
    (hz : 160000*y^2*Y ≤ z) :
    exp (-(ν:ℝ)/50)*n^2 + exp (16*Y - z*(0.01*k/(8*n)))*(n^2*(4*ν)) ≤ 0.0001*k^2 := by
  have y0 : 0 < y := by linarith
  have L10 : 10 ≤ L := by rw [hL]; linarith [log_nonneg (one_le_pow₀ (n := 2) hy)]
  have y2 : y^2 = exp (L-10) := by
    rw [hL,add_sub_cancel_left,exp_log (by positivity)]
  have n2 : n^2 = k^2*exp (2*L-20) := by
    rw [hn,mul_pow,y2,← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have e1 : exp (-(ν:ℝ)/50) ≤ exp (-(20*L)) := by
    apply exp_le_exp.mpr; linarith
  have e2 : 200*Y ≤ z*(0.01*k/(8*n)) := by
    have h : 0.01*k/(8*n) = 0.01/(8*y^2) := by rw [hn]; field_simp
    rw [h]
    calc
      200*Y = (160000*y^2*Y)*(0.01/(8*y^2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have e3 : exp (16*Y - z*(0.01*k/(8*n))) ≤ exp (-(184*L)) := by
    apply exp_le_exp.mpr; linarith
  have e4 : 4*(ν:ℝ) ≤ 4004*exp L := by linarith [add_one_le_exp L]
  have e5 : exp (-20) ≤ 2.5e-9 := by
    rw [exp_neg]
    calc
      _ ≤ (4e8:ℝ)⁻¹ := inv_anti₀ (by norm_num) exp20
      _ = _ := by norm_num
  have f1 : exp (-(20*L))*exp (2*L-20) ≤ exp (-20) := by
    rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have f2 : exp (-(184*L))*(exp (2*L-20)*exp L) ≤ exp (-20) := by
    rw [← exp_add,← exp_add]; apply exp_le_exp.mpr; linarith
  rw [n2]
  calc
    _ ≤ exp (-(20*L))*(k^2*exp (2*L-20)) + exp (-(184*L))*(k^2*exp (2*L-20)*(4004*exp L)) := by
      gcongr
    _ = k^2*(exp (-(20*L))*exp (2*L-20)) + 4004*k^2*(exp (-(184*L))*(exp (2*L-20)*exp L)) := by ring
    _ ≤ k^2*exp (-20) + 4004*k^2*exp (-20) := by gcongr
    _ = 4005*k^2*exp (-20) := by ring
    _ ≤ 4005*k^2*2.5e-9 := by gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg k]

/-- the net for a smaller set given by the induction hypothesis -/
lemma child {P : Finset Plane} {K β y : ℝ} (hK : 0 ≤ K) (hβ : 0 ≤ β) (hy : 1 ≤ y)
    (ih : ∀ S : Finset Plane, S.card < P.card → Xsep S → ∀ y : ℝ, 1 ≤ y →
      Net S (num S/y^2) (K*y^3*(10+log (y^2))^β))
    {S : Finset Plane} (hS : S.card < P.card) (hx : Xsep S) {X θ ε : ℝ} (hSX : num S ≤ X)
    (hθ : 0 < θ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hX : X ≤ θ*(ε*y)^2) :
    Net S θ (K*ε^3*(y^3*(10+log (y^2))^β)) := by
  have y0 : 0 < y := by linarith
  have L0 : 0 ≤ 10+log (y^2) := by linarith [log_nonneg (one_le_pow₀ (n := 2) hy)]
  by_cases h : num S ≤ θ
  · exact Net.trivial h (by positivity)
  push Not at h
  let ρ := Real.sqrt (num S/θ)
  have hρ2 : ρ^2 = num S/θ := Real.sq_sqrt (div_nonneg (nnonneg _) hθ.le)
  have hρ1 : 1 ≤ ρ := Real.one_le_sqrt.mpr ((one_le_div hθ).mpr h.le)
  have hρy : ρ ≤ ε*y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ hθ).mpr ?_⟩
    linarith
  have hρy' : ρ ≤ y := hρy.trans (mul_le_of_le_one_left y0.le hε1)
  have h1 := ih S hS hx ρ hρ1
  have e : num S/ρ^2 = θ := by
    rw [hρ2]
    have : 0 < num S := hθ.trans h
    field_simp
  rw [e] at h1
  refine h1.mono le_rfl ?_
  have h2 : 0 ≤ 10+log (ρ^2) := by linarith [log_nonneg (one_le_pow₀ (n := 2) hρ1)]
  have h3 : log (ρ^2) ≤ log (y^2) := log_le_log (by positivity) (by gcongr)
  have h4 : (10+log (ρ^2))^β ≤ (10+log (y^2))^β := rpow_le_rpow h2 (by linarith) hβ
  have h5 : ρ^3 ≤ (ε*y)^3 := by gcongr
  calc
    _ ≤ K*(ε*y)^3*(10+log (y^2))^β := by gcongr
    _ = _ := by ring

/-- cost of the children: if ε² = c/G with G large then G ε³ is small -/
lemma eps_ok {c G : ℝ} (hc : 0 < c) (hG : 400*c^3 ≤ G) (hG1 : 0 < G) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε^2 = c/G ∧ G*ε^3 ≤ 1/10 := by
  refine ⟨Real.sqrt (c/G),Real.sqrt_nonneg _,Real.sq_sqrt (by positivity),?_⟩
  have h2 : (Real.sqrt (c/G))^2 = c/G := Real.sq_sqrt (by positivity)
  have h3 : Real.sqrt (c/G) ≤ 1/(20*c) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,div_le_div_iff₀ hG1 (by positivity)]
    calc
      _ = 400*c^3 := by ring
      _ ≤ _ := by linarith
  calc
    _ = G*((Real.sqrt (c/G))^2*Real.sqrt (c/G)) := by ring
    _ = c*Real.sqrt (c/G) := by rw [h2]; field_simp
    _ ≤ c*(1/(20*c)) := by gcongr
    _ ≤ _ := by field_simp; norm_num

/-- choice of a dyadic cell height -/
lemma height {n : ℕ} {G : ℕ} (hG : 0 < G) (hn : G ≤ n) (D : ℕ) (hD : G = 2^D) :
    ∃ lam : ℕ, n ≤ 2^(lam+D) ∧ (2:ℝ)^lam ≤ 2*n/G := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  obtain ⟨m,h1,h2⟩ := exists_nat_pow_near (x := (n:ℝ)/G) (y := 2)
    ((one_le_div hG').mpr (by exact_mod_cast hn)) (by norm_num)
  refine ⟨m+1,?_,?_⟩
  · rw [div_lt_iff₀ hG'] at h2
    have : (n:ℝ) ≤ (2:ℝ)^(m+1+D) := by
      rw [pow_add _ (m+1) D]
      rw [hD] at h2
      push_cast at h2
      exact h2.le
    exact_mod_cast this
  · rw [pow_succ]
    calc
      _ ≤ (n:ℝ)/G*2 := by gcongr
      _ = _ := by ring

end
end P.Walk

-- ===== Col =====
namespace P.Col
open Classical Finset P
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

def Pal : ℕ → Type
  | 0 => Unit
  | d+1 => Bool × Pal d × Pal d

@[instance_reducible] def palFin : (d : ℕ) → Fintype (Pal d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => by
    letI := palFin d
    exact inferInstanceAs (Fintype (Bool × Pal d × Pal d))
instance (d : ℕ) : Fintype (Pal d) := palFin d
def palDef : (d : ℕ) → Pal d
  | 0 => ()
  | d+1 => (false,palDef d,palDef d)

variable {ι κ : Type*}

/-- weighted mass -/
def ms (μ : ι → ℝ) (V : Finset ι) : ℝ := ∑ i ∈ V, μ i
lemma ms_nn {μ : ι → ℝ} (h : ∀ i, 0 ≤ μ i) (V : Finset ι) : 0 ≤ ms μ V := sum_nonneg fun i _ => h i
lemma ms_mono {μ : ι → ℝ} (h : ∀ i, 0 ≤ μ i) {V W : Finset ι} (hs : V ⊆ W) : ms μ V ≤ ms μ W :=
  sum_le_sum_of_subset_of_nonneg hs fun i _ _ => h i

/-- weighted quantiles -/
lemma cuts (V : Finset ι) (f μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (B : ℕ) (hB : 1 ≤ B) :
    ∃ A : Finset ℝ, A.card ≤ B-1 ∧ ∀ G ⊆ V,
      (∀ i ∈ G, ∀ j ∈ G, ∀ c ∈ A, f i ≤ c → c ≤ f j → False) → ms μ G ≤ ms μ V/B := by
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  let W := ms μ V
  have hW : 0 ≤ W := ms_nn hμ V
  let lo (x : ℝ) := ms μ (V.filter fun i => f i ≤ x)
  have hq : ∀ j : ℕ, ∃ q : ℝ, (∃ i ∈ V, (j:ℝ)*W/B ≤ lo (f i)) →
      ((∃ i ∈ V, f i = q) ∧ (j:ℝ)*W/B ≤ lo q ∧ ∀ i ∈ V, (j:ℝ)*W/B ≤ lo (f i) → q ≤ f i) := by
    intro j
    by_cases h : (V.filter fun i => (j:ℝ)*W/B ≤ lo (f i)).Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image _ f h
      exact ⟨f i,fun _ => ⟨⟨i,(mem_filter.mp hi).1,rfl⟩,(mem_filter.mp hi).2,
        fun k hk hk' => hm k (mem_filter.mpr ⟨hk,hk'⟩)⟩⟩
    · exact ⟨0,fun ⟨i,hi,hi'⟩ => (h ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩).elim⟩
  choose q hq using hq
  refine ⟨(Ico 1 B).image q,card_image_le.trans (by simp),?_⟩
  intro G hG hno
  by_contra! hlt
  have hne : G.Nonempty := by
    by_contra! h0
    rw [h0] at hlt
    simp only [ms,sum_empty] at hlt
    exact absurd hlt (not_lt.mpr (div_nonneg (ms_nn hμ V) hB'.le))
  obtain ⟨a,ha,hamin⟩ := exists_min_image G f hne
  obtain ⟨z,hz,hzmax⟩ := exists_max_image G f hne
  let F0 := ms μ (V.filter fun i => f i < f a)
  have hF0 : 0 ≤ F0 := ms_nn hμ _
  have hF : F0 + ms μ G ≤ lo (f z) := by
    have hd : Disjoint (V.filter fun i => f i < f a) G := by
      rw [disjoint_left]
      intro i hi hi'
      exact absurd (mem_filter.mp hi).2 (not_lt.mpr (hamin i hi'))
    have := sum_union hd (f := μ)
    change ms μ _ + ms μ G ≤ _
    unfold ms at *
    rw [← this]
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,((mem_filter.mp h).2.le).trans (hamin z hz)⟩
    · exact mem_filter.mpr ⟨hG h,hzmax i h⟩
  have hloW : lo (f z) ≤ W := ms_mono hμ (filter_subset _ _)
  have hlt' : W/B < ms μ G := hlt
  have hWpos : 0 < W := by
    rcases hW.eq_or_lt with h|h
    · exfalso
      rw [← h] at hlt' hloW
      simp at hlt'
      linarith
    · exact h
  let j := ⌊F0*B/W⌋₊+1
  have j1 : F0 < (j:ℝ)*W/B := by
    have := Nat.lt_floor_add_one (F0*B/W)
    rw [div_lt_iff₀ hWpos] at this
    rw [lt_div_iff₀ hB']
    unfold j
    push_cast
    exact this
  have j2 : (j:ℝ)*W/B ≤ F0 + W/B := by
    have := Nat.floor_le (show 0 ≤ F0*B/W by positivity)
    rw [le_div_iff₀ hWpos] at this
    rw [div_le_iff₀ hB']
    unfold j
    push_cast
    have e : (F0+W/B)*B = F0*B+W := by field_simp
    rw [e]
    linarith
  have j3 : (j:ℝ)*W/B < lo (f z) := by linarith
  have j4 : j < B := by
    have h : (j:ℝ)*W/B < W := j3.trans_le hloW
    rw [div_lt_iff₀ hB',mul_comm W] at h
    exact_mod_cast lt_of_mul_lt_mul_right h hWpos.le
  obtain ⟨⟨i0,hi0,he⟩,h2,h3⟩ := hq j ⟨z,hG hz,j3.le⟩
  refine hno a ha z hz (q j) (mem_image.mpr ⟨j,mem_Ico.mpr ⟨by unfold j; omega,j4⟩,rfl⟩) ?_
    (h3 z (hG hz) j3.le)
  by_contra! h
  have : lo (q j) ≤ F0 := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_lt h⟩
  linarith

/-- `i` lies up-left ... : the two lines cross at a parameter in [t,u] -/
def cr (a b : ι → ℝ) (t u : ℝ) (i j : ι) : Prop :=
  a i < a j ∧ b j < b i ∧ t*(b i - b j) ≤ a j - a i ∧ a j - a i ≤ u*(b i - b j)

def near (A F : Finset ℝ) (a b : ι → ℝ) (t u : ℝ) (e : ι) : Prop :=
  ∃ x ∈ A, ∃ f ∈ F, b e ≠ f ∧ t/2 ≤ |a e - x|/|b e - f| ∧ |a e - x|/|b e - f| ≤ 2*u

lemma near_count (K : Finset κ) (t u : κ → ℝ)
    (H4 : ∀ r : ℝ, num (K.filter fun k => t k/2 ≤ r ∧ r ≤ 2*u k) ≤ 4)
    (A F : Finset ℝ) (a b : ι → ℝ) (e : ι) :
    num (K.filter fun k => near A F a b (t k) (u k) e) ≤ 4*(num A*num F) := by
  have hs : (K.filter fun k => near A F a b (t k) (u k) e) ⊆ (A ×ˢ F).biUnion fun z =>
      K.filter fun k => t k/2 ≤ |a e - z.1|/|b e - z.2| ∧ |a e - z.1|/|b e - z.2| ≤ 2*u k := by
    intro k hk
    obtain ⟨hk,x,hx,f,hf,_,h1,h2⟩ := mem_filter.mp hk
    exact mem_biUnion.mpr ⟨(x,f),mem_product.mpr ⟨hx,hf⟩,mem_filter.mpr ⟨hk,h1,h2⟩⟩
  refine (nmono hs).trans ((nbiUnion _ _).trans ((nsum _ 4 fun z _ => H4 _).trans ?_))
  rw [nprod]; linarith

/-- the order used inside one node -/
def pre (A F : Finset ℝ) (a b : ι → ℝ) (t u : ℝ) (i j : ι) : Prop :=
  cr a b t u i j ∧ (∃ x ∈ A, a i ≤ x ∧ x ≤ a j) ∧ ∃ f ∈ F, b j ≤ f ∧ f ≤ b i

lemma no_chain {A F : Finset ℝ} {a b : ι → ℝ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u) {i j k : ι}
    (h1 : pre A F a b t u i j) (h2 : pre A F a b t u j k)
    (hi : ¬near A F a b t u i) (hk : ¬near A F a b t u k) : False := by
  obtain ⟨⟨a1,b1,l1,r1⟩,⟨x,hx,x1,x2⟩,f,hf,f1,f2⟩ := h1
  obtain ⟨⟨a2,b2,l2,r2⟩,⟨x',hx',x1',x2'⟩,f',hf',f1',f2'⟩ := h2
  rcases le_total (b j - b k) (b i - b j) with h|h
  · apply hi
    have hp : 0 < b i - f' := by linarith
    refine ⟨x',hx',f',hf',by intro e; linarith,?_⟩
    rw [abs_of_nonpos (by linarith : a i - x' ≤ 0),abs_of_pos hp]
    constructor
    · rw [le_div_iff₀ hp]
      have : t*(b i - f') ≤ t*(2*(b i - b j)) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      linarith
    · rw [div_le_iff₀ hp]
      have : u*(b i - b j) ≤ u*(b i - f') := mul_le_mul_of_nonneg_left (by linarith) hu.le
      have : u*(b j - b k) ≤ u*(b i - f') := mul_le_mul_of_nonneg_left (by linarith) hu.le
      linarith
  · apply hk
    have hp : 0 < f - b k := by linarith
    refine ⟨x,hx,f,hf,by intro e; linarith,?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ a k - x),abs_of_neg (by linarith : b k - f < 0)]
    have hp' : 0 < -(b k - f) := by linarith
    constructor
    · rw [le_div_iff₀ hp']
      have : t*(-(b k - f)) ≤ t*(2*(b j - b k)) := mul_le_mul_of_nonneg_left (by linarith) ht.le
      linarith
    · rw [div_le_iff₀ hp']
      have : u*(b j - b k) ≤ u*(-(b k - f)) := mul_le_mul_of_nonneg_left (by linarith) hu.le
      have : u*(b i - b j) ≤ u*(-(b k - f)) := mul_le_mul_of_nonneg_left (by linarith) hu.le
      linarith

/-- index of a gap -/
def gi (A : Finset ℝ) (x : ℝ) : ℕ := (A.filter fun c => c < x).card
lemma gi_eq {A : Finset ℝ} {x y : ℝ} (hxy : x ≤ y) (h : ∀ c ∈ A, x ≤ c → c ≤ y → False) :
    gi A x = gi A y := by
  unfold gi
  congr 1
  apply filter_congr
  intro c hc
  exact ⟨fun h' => h'.trans_le hxy,fun h' => by
    by_contra! h''
    exact h c hc h'' h'.le⟩
lemma gi_gap {A : Finset ℝ} {x y : ℝ} (hx : x ∉ A) (hy : y ∉ A) (he : gi A x = gi A y)
    (c : ℝ) (hc : c ∈ A) (h1 : x ≤ c) (h2 : c ≤ y) : False := by
  have h1' : x < c := h1.lt_of_ne fun e => hx (e ▸ hc)
  have h2' : c < y := h2.lt_of_ne fun e => hy (e ▸ hc)
  have : gi A x < gi A y := by
    apply card_lt_card
    refine ⟨fun d hd => mem_filter.mpr ⟨(mem_filter.mp hd).1,((mem_filter.mp hd).2.trans h1').trans h2'⟩,?_⟩
    intro hs
    exact absurd (mem_filter.mp (hs (mem_filter.mpr ⟨hc,h2'⟩))).2 (not_lt.mpr h1)
  omega

def kid (V : Finset ι) (f : ι → ℝ) (A : Finset ℝ) (g : ℕ) : Finset ι :=
  V.filter fun i => f i ∉ A ∧ gi A (f i) = g

lemma kid_small {V : Finset ι} {f μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {A : Finset ℝ} {w : ℝ}
    (h : ∀ G ⊆ V, (∀ i ∈ G, ∀ j ∈ G, ∀ c ∈ A, f i ≤ c → c ≤ f j → False) → ms μ G ≤ w) (g : ℕ) :
    ms μ (kid V f A g) ≤ w := by
  apply h _ (filter_subset _ _)
  intro i hi j hj c hc h1 h2
  obtain ⟨_,i1,i2⟩ := mem_filter.mp hi
  obtain ⟨_,j1,j2⟩ := mem_filter.mp hj
  exact gi_gap i1 j1 (i2.trans j2.symm) c hc h1 h2

/-- the pair-sum of a relation -/
def pairs (μ : ι → ℝ) (V : Finset ι) (sh : ι → ι → Prop) : ℝ :=
  ∑ i ∈ V, ∑ j ∈ V, if sh i j then μ i*μ j else 0

lemma pairs_kids {V : Finset ι} {f μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {A : Finset ℝ} {w c : ℝ}
    (hc : 0 ≤ c) (hw : ∀ g, ms μ (kid V f A g) ≤ w)
    (sh : ℕ → ι → ι → Prop) (h : ∀ g, pairs μ (kid V f A g) (sh g) ≤ c*(ms μ (kid V f A g))^2) :
    pairs μ V (fun i j => (f i ∉ A ∧ f j ∉ A ∧ gi A (f i) = gi A (f j)) ∧ sh (gi A (f i)) i j) ≤
      c*(w*ms μ V) := by
  let U := V.filter fun i => f i ∉ A
  let R := U.image fun i => gi A (f i)
  have hk : ∀ g, kid V f A g = U.filter fun i => gi A (f i) = g := by
    intro g; unfold kid U; rw [filter_filter]
  obtain ⟨Q,hQ⟩ : ∃ Q : ι → ι → Prop, ∀ i j, Q i j ↔
      (f i ∉ A ∧ f j ∉ A ∧ gi A (f i) = gi A (f j)) ∧ sh (gi A (f i)) i j := ⟨_,fun _ _ => Iff.rfl⟩
  have eQ : (fun i j => (f i ∉ A ∧ f j ∉ A ∧ gi A (f i) = gi A (f j)) ∧ sh (gi A (f i)) i j) = Q := by
    funext i j; exact (propext (hQ i j)).symm
  rw [eQ]
  have e : pairs μ V Q =
      ∑ g ∈ R, pairs μ (kid V f A g) (sh g) := by
    unfold pairs
    have hR : ∀ i ∈ U, gi A (f i) ∈ R := fun i hi => mem_image_of_mem _ hi
    calc
      _ = ∑ i ∈ U, ∑ j ∈ V, (if Q i j then μ i*μ j else 0) := by
        have hUV : U ⊆ V := filter_subset _ _
        symm
        refine sum_subset hUV ?_
        intro i hi hi'
        apply sum_eq_zero
        intro j _
        rw [if_neg]
        rw [hQ]
        rintro ⟨⟨h1,_⟩,_⟩
        exact hi' (mem_filter.mpr ⟨hi,h1⟩)
      _ = ∑ g ∈ R, ∑ i ∈ U with gi A (f i) = g, ∑ j ∈ V,
          (if Q i j then μ i*μ j else 0) := (sum_fiberwise_of_maps_to hR _).symm
      _ = _ := by
        apply sum_congr rfl
        intro g _
        rw [hk g]
        apply sum_congr rfl
        intro i hi
        obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
        obtain ⟨hi1,hi3⟩ := mem_filter.mp hi1
        symm
        apply sum_subset_zero_on_sdiff
        · exact (filter_subset _ _).trans (filter_subset _ _)
        · intro j hj
          obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
          rw [if_neg]
          rw [hQ]
          rintro ⟨⟨_,h1,h2⟩,_⟩
          exact hj' (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,h1⟩,h2.symm.trans hi2⟩)
        · intro j hj
          obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
          obtain ⟨hj1,hj3⟩ := mem_filter.mp hj1
          simp only [hQ,hi2,hj2,hi3,hj3,not_false_eq_true,true_and]
  rw [e]
  have hsum : ∑ g ∈ R, ms μ (kid V f A g) ≤ ms μ V := by
    have : ∑ g ∈ R, ms μ (kid V f A g) = ms μ U := by
      unfold ms
      simp only [hk]
      exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem _ hi) _
    rw [this]
    exact ms_mono hμ (filter_subset _ _)
  calc
    _ ≤ ∑ g ∈ R, c*(w*ms μ (kid V f A g)) := by
      apply sum_le_sum
      intro g _
      refine (h g).trans (mul_le_mul_of_nonneg_left ?_ hc)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hw g) (ms_nn hμ _)
    _ = c*(w*∑ g ∈ R, ms μ (kid V f A g)) := by rw [mul_sum,mul_sum]
    _ ≤ _ := by
      have hw0 : 0 ≤ w := (ms_nn hμ _).trans (hw 0)
      gcongr

theorem color (K : Finset κ) (t u : κ → ℝ) (ht : ∀ k ∈ K, 0 < t k) (hu : ∀ k ∈ K, 0 < u k)
    (H4 : ∀ r : ℝ, num (K.filter fun k => t k/2 ≤ r ∧ r ≤ 2*u k) ≤ 4)
    (a b μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (B : ℕ) (hB : 1 ≤ B) (d : ℕ) :
    ∀ V : Finset ι, ∃ (ex : κ → ι → Prop) (col : κ → ι → Pal d) (sh : ι → ι → Prop),
      (∀ e, num (K.filter fun k => ex k e) ≤ 4*(2^d-1)*((B:ℝ)-1)^2) ∧
      (∀ k ∈ K, ∀ i ∈ V, ∀ j ∈ V, ¬ex k i → ¬ex k j → col k i = col k j →
        cr a b (t k) (u k) i j → sh i j) ∧
      pairs μ V sh ≤ (2/B)^d*(ms μ V)^2 := by
  have hB1 : (1:ℝ) ≤ B := by exact_mod_cast hB
  induction d with
  | zero =>
    intro V
    refine ⟨fun _ _ => False,fun _ _ => (),fun _ _ => True,?_,?_,?_⟩
    · intro e; simp [num]
    · intros; trivial
    · simp [pairs,ms,sq,sum_mul_sum]
  | succ d ih =>
    intro V
    obtain ⟨A,hA,HA⟩ := cuts V a μ hμ B hB
    obtain ⟨F,hF,HF⟩ := cuts V b μ hμ B hB
    choose exa cola sha ha1 ha2 ha3 using fun g => ih (kid V a A g)
    choose exb colb shb hb1 hb2 hb3 using fun g => ih (kid V b F g)
    let nr := fun k e => near A F a b (t k) (u k) e
    let bit := fun k e => decide (∃ i ∈ V, ¬nr k i ∧ pre A F a b (t k) (u k) i e)
    obtain ⟨ex,hex⟩ : ∃ ex : κ → ι → Prop, ∀ k e, ex k e ↔
        (nr k e ∨ (exa (gi A (a e)) k e) ∨ (exb (gi F (b e)) k e)) := ⟨_,fun _ _ => Iff.rfl⟩
    let col : κ → ι → Pal (d+1) := fun k e =>
      (bit k e,cola (gi A (a e)) k e,colb (gi F (b e)) k e)
    let s1 := fun i j => (a i ∉ A ∧ a j ∉ A ∧ gi A (a i) = gi A (a j)) ∧ sha (gi A (a i)) i j
    let s2 := fun i j => (b i ∉ F ∧ b j ∉ F ∧ gi F (b i) = gi F (b j)) ∧ shb (gi F (b i)) i j
    refine ⟨ex,col,fun i j => s1 i j ∨ s2 i j,?_,?_,?_⟩
    · intro e
      refine (nmono (t := (K.filter fun k => near A F a b (t k) (u k) e) ∪
          ((K.filter fun k => exa (gi A (a e)) k e) ∪ K.filter fun k => exb (gi F (b e)) k e)) ?_).trans ?_
      · intro k hk
        obtain ⟨hk,h⟩ := mem_filter.mp hk
        rw [hex] at h
        simp only [mem_union,mem_filter]
        rcases h with h|h|h
        · exact Or.inl ⟨hk,h⟩
        · exact Or.inr (Or.inl ⟨hk,h⟩)
        · exact Or.inr (Or.inr ⟨hk,h⟩)
      have h3 := near_count K t u H4 A F a b e
      have h4 := ha1 (gi A (a e)) e
      have h5 := hb1 (gi F (b e)) e
      have hA' : num A ≤ (B:ℝ)-1 := by
        have : (A.card:ℝ) ≤ ((B-1:ℕ):ℝ) := Nat.cast_le.mpr hA
        rwa [Nat.cast_sub hB,Nat.cast_one] at this
      have hF' : num F ≤ (B:ℝ)-1 := by
        have : (F.card:ℝ) ≤ ((B-1:ℕ):ℝ) := Nat.cast_le.mpr hF
        rwa [Nat.cast_sub hB,Nat.cast_one] at this
      have h6 : num A*num F ≤ ((B:ℝ)-1)^2 := by
        rw [sq]; exact mul_le_mul hA' hF' (nnonneg _) (by linarith)
      rw [pow_succ]
      have h7 := nunion (K.filter fun k => near A F a b (t k) (u k) e)
          ((K.filter fun k => exa (gi A (a e)) k e) ∪ K.filter fun k => exb (gi F (b e)) k e)
      have h8 := nunion (K.filter fun k => exa (gi A (a e)) k e) (K.filter fun k => exb (gi F (b e)) k e)
      nlinarith only [h3,h4,h5,h6,h7,h8]
    · intro k hk i hi j hj hei hej hc hcr
      have hei' : ¬nr k i := fun h => hei ((hex _ _).mpr (Or.inl h))
      have hej' : ¬nr k j := fun h => hej ((hex _ _).mpr (Or.inl h))
      have c1 : bit k i = bit k j := congrArg Prod.fst hc
      have c2 : cola (gi A (a i)) k i = cola (gi A (a j)) k j := congrArg (fun z => z.2.1) hc
      have c3 : colb (gi F (b i)) k i = colb (gi F (b j)) k j := congrArg (fun z => z.2.2) hc
      have hnp : ¬pre A F a b (t k) (u k) i j := by
        intro hp
        have hj1 : bit k j = true := decide_eq_true ⟨i,hi,hei',hp⟩
        rw [← c1] at hj1
        obtain ⟨l,hl,hl',hp'⟩ := of_decide_eq_true hj1
        exact no_chain (ht k hk) (hu k hk) hp' hp hl' hej'
      by_cases hx : ∃ x ∈ A, a i ≤ x ∧ x ≤ a j
      · have hf : ¬∃ f ∈ F, b j ≤ f ∧ f ≤ b i := fun h => hnp ⟨hcr,hx,h⟩
        have hnc : ∀ c ∈ F, b j ≤ c → c ≤ b i → False := fun c hc h1 h2 => hf ⟨c,hc,h1,h2⟩
        have g1 : gi F (b j) = gi F (b i) := gi_eq hcr.2.1.le hnc
        have m1 : b i ∉ F := fun h => hnc _ h hcr.2.1.le le_rfl
        have m2 : b j ∉ F := fun h => hnc _ h le_rfl hcr.2.1.le
        refine Or.inr ⟨⟨m1,m2,g1.symm⟩,?_⟩
        refine hb2 _ k hk i (mem_filter.mpr ⟨hi,m1,rfl⟩) j (mem_filter.mpr ⟨hj,m2,g1⟩)
          (fun h => hei ((hex _ _).mpr (Or.inr (Or.inr h)))) (fun h => hej ((hex _ _).mpr (Or.inr (Or.inr ?_)))) ?_ hcr
        · rw [g1]; exact h
        · rw [c3,g1]
      · have hnc : ∀ c ∈ A, a i ≤ c → c ≤ a j → False := fun c hc h1 h2 => hx ⟨c,hc,h1,h2⟩
        have g1 : gi A (a i) = gi A (a j) := gi_eq hcr.1.le hnc
        have m1 : a i ∉ A := fun h => hnc _ h le_rfl hcr.1.le
        have m2 : a j ∉ A := fun h => hnc _ h hcr.1.le le_rfl
        refine Or.inl ⟨⟨m1,m2,g1⟩,?_⟩
        refine ha2 _ k hk i (mem_filter.mpr ⟨hi,m1,rfl⟩) j (mem_filter.mpr ⟨hj,m2,g1.symm⟩)
          (fun h => hei ((hex _ _).mpr (Or.inr (Or.inl h)))) (fun h => hej ((hex _ _).mpr (Or.inr (Or.inl ?_)))) ?_ hcr
        · rw [← g1]; exact h
        · rw [c2,← g1]
    · have p0 : (0:ℝ) ≤ (2/B)^d := by positivity
      have q1 := pairs_kids hμ p0 (kid_small hμ HA) sha ha3
      have q2 := pairs_kids hμ p0 (kid_small hμ HF) shb hb3
      have q3 : pairs μ V (fun i j => s1 i j ∨ s2 i j) ≤ pairs μ V s1 + pairs μ V s2 := by
        unfold pairs
        rw [← sum_add_distrib]
        apply sum_le_sum; intro i _
        rw [← sum_add_distrib]
        apply sum_le_sum; intro j _
        have := mul_nonneg (hμ i) (hμ j)
        by_cases h1 : s1 i j <;> by_cases h2 : s2 i j <;> simp [h1,h2,this]
      refine q3.trans ((add_le_add q1 q2).trans (le_of_eq ?_))
      rw [pow_succ]
      ring

end
end P.Col

-- ===== Sel =====
namespace P.Sel
open Classical Finset P
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

variable {ι : Type*}

/-- one-dimensional thresholds, covering active members only -/
lemma thr (S : Finset ι) (r : ι → ℝ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ R : Finset ℝ, num R*τ ≤ num S ∧ ∀ β : ℝ, ∀ A ⊆ S, (∀ i ∈ A, β ≤ r i) → 2*τ ≤ num A →
      ∃ ρ ∈ R, β ≤ ρ ∧ τ ≤ num (A.filter fun i => ρ ≤ r i) := by
  obtain ⟨Q,hQ,H⟩ := pick S (fun i => point 0 (r i)) (fun _ => 1) 0 τ hτ (fun _ _ => by norm_num)
    (fun _ _ => rfl)
  refine ⟨Q.image fun q => q 1,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (nimage _ _) hτ.le).trans (hQ.trans (by simp [num]))
  intro β A hA hβ hn
  have hne : (A.filter fun i => τ ≤ num (A.filter fun k => r i ≤ r k)).Nonempty := by
    have h0 : A.Nonempty := by
      by_contra! h; rw [h] at hn; simp [num] at hn; linarith
    obtain ⟨i,hi,hm⟩ := exists_min_image A r h0
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [filter_true_of_mem hm]; linarith
  obtain ⟨i,hi,hm⟩ := exists_max_image _ r hne
  obtain ⟨hiA,hi'⟩ := mem_filter.mp hi
  -- few members above r i
  have hab : num (A.filter fun k => r i < r k) < τ := by
    by_cases h0 : (A.filter fun k => r i < r k).Nonempty
    · obtain ⟨k,hk,hkm⟩ := exists_min_image _ r h0
      obtain ⟨hkA,hk'⟩ := mem_filter.mp hk
      by_contra! hc
      have : k ∈ A.filter fun i => τ ≤ num (A.filter fun k => r i ≤ r k) := by
        refine mem_filter.mpr ⟨hkA,hc.trans (nmono fun x hx => ?_)⟩
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hkm x hx⟩
      exact absurd (hm k this) (not_le.mpr hk')
    · rw [not_nonempty_iff_eq_empty.mp h0]; simpa [num] using hτ
  obtain ⟨C,hCm⟩ : ∃ C : Set Plane, ∀ p, p ∈ C ↔ β ≤ p 1 ∧ p 1 ≤ r i :=
    ⟨{p | β ≤ p 1 ∧ p 1 ≤ r i},fun _ => Iff.rfl⟩
  have hC : Convex ℝ C := by
    intro p hp q hq u v hu hv hs
    have e : (u • p + v • q) 1 = u*p 1 + v*q 1 := by simp
    rw [hCm] at hp hq ⊢
    have p1 := hp.1; have p2 := hp.2; have q1 := hq.1; have q2 := hq.2
    constructor
    · rw [e]
      calc β = u*β+v*β := by rw [← add_mul,hs,one_mul]
        _ ≤ _ := by gcongr
    · rw [e]
      calc _ ≤ u*r i+v*r i := by gcongr
        _ = _ := by rw [← add_mul,hs,one_mul]
  obtain ⟨q,hq,hqC⟩ := H C hC (by
    have h1 := nsplit A (fun k => r i < r k)
    refine le_trans (show τ ≤ num (A.filter fun k => ¬r i < r k) by linarith) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    apply nmono
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hA hk,(hCm _).mpr ⟨hβ k hk,not_lt.mp hk'⟩⟩)
  obtain ⟨hq1,hq2⟩ := (hCm _).mp hqC
  refine ⟨q 1,mem_image_of_mem _ hq,hq1,hi'.trans (nmono fun k hk => ?_)⟩
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk,hq2.trans hk'⟩

/-- two-dimensional domination, with logarithmic loss -/
lemma dom (l r : ι → ℝ) (q : ℕ) (τ : ℝ) (hτ : 0 < τ) (E : ℕ) :
    ∀ S : Finset ι, S.card ≤ 2^E*q → ∃ Z : Finset (ℝ × ℝ), num Z*τ ≤ E*num S ∧
      ∀ α β : ℝ, ∀ A ⊆ S, (∀ i ∈ A, α ≤ l i ∧ β ≤ r i) → (q:ℝ)+2*E*τ < num A →
        ∃ z ∈ Z, α ≤ z.1 ∧ β ≤ z.2 ∧ τ ≤ num (A.filter fun i => z.1 ≤ l i ∧ z.2 ≤ r i) := by
  induction E with
  | zero =>
    intro S hS
    refine ⟨∅,by simp [num],?_⟩
    intro α β A hA _ hn
    have : num A ≤ q := (nmono hA).trans (by unfold num; exact_mod_cast (by simpa using hS))
    simp at hn
    linarith
  | succ E ih =>
    intro S hS
    obtain ⟨L,H,he,hd,hL,hLH⟩ := by_rank l S (S.card/2) (by omega)
    have hc := card_union_of_disjoint hd
    rw [he] at hc
    have hSe : S.card ≤ 2*(2^E*q) := by rw [← mul_assoc,← pow_succ']; exact hS
    obtain ⟨Z1,h1,G1⟩ := ih L (by omega)
    obtain ⟨Z2,h2,G2⟩ := ih H (by omega)
    obtain ⟨R,h3,G3⟩ := thr H r τ hτ
    have hLS : L ⊆ S := he ▸ subset_union_left
    have hHS : H ⊆ S := he ▸ subset_union_right
    have hsum : num L + num H = num S := by unfold num; exact_mod_cast hc.symm
    -- the minimal l on H
    obtain ⟨m,hm⟩ : ∃ m : ℝ, (∀ i ∈ H, m ≤ l i) ∧ (H.Nonempty → ∃ i ∈ H, l i = m) := by
      by_cases h0 : H.Nonempty
      · obtain ⟨i,hi,hmin⟩ := exists_min_image H l h0
        exact ⟨l i,hmin,fun _ => ⟨i,hi,rfl⟩⟩
      · exact ⟨0,fun i hi => (h0 ⟨i,hi⟩).elim,fun h => (h0 h).elim⟩
    refine ⟨Z1 ∪ Z2 ∪ R.image fun x => (m,x),?_,?_⟩
    · have e1 := nunion (Z1 ∪ Z2) (R.image fun x => (m,x))
      have e2 := nunion Z1 Z2
      have e3 := nimage R (fun x => (m,x))
      have e4 : num (Z1 ∪ Z2 ∪ R.image fun x => (m,x))*τ ≤ (num Z1+num Z2+num R)*τ :=
        mul_le_mul_of_nonneg_right (by linarith) hτ.le
      push_cast
      nlinarith only [e4,h1,h2,h3,hsum,nnonneg L]
    intro α β A hA hd' hn
    have hAs : num A ≤ num (A.filter (· ∈ L)) + num (A.filter (· ∈ H)) := by
      refine (nmono fun i hi => ?_).trans (nunion _ _)
      have : i ∈ L ∪ H := he ▸ hA hi
      rcases mem_union.mp this with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    push_cast at hn
    have up {B : Finset ι} (hB : B ⊆ A) {z : ℝ × ℝ} (h : τ ≤ num (B.filter fun i => z.1 ≤ l i ∧ z.2 ≤ r i)) :
        τ ≤ num (A.filter fun i => z.1 ≤ l i ∧ z.2 ≤ r i) := h.trans (nmono (filter_subset_filter _ hB))
    by_cases hα : ∃ i ∈ A, i ∈ L
    · obtain ⟨i0,hi0,hi0'⟩ := hα
      by_cases h2 : 2*τ ≤ num (A.filter (· ∈ H))
      · have hne : (A.filter (· ∈ H)).Nonempty := by
          by_contra! h; rw [h] at h2; simp [num] at h2; linarith
        obtain ⟨i1,hi1⟩ := hne
        obtain ⟨i2,hi2,e2⟩ := hm.2 ⟨i1,(mem_filter.mp hi1).2⟩
        obtain ⟨ρ,hρ,hρ',hρ''⟩ := G3 β (A.filter (· ∈ H)) (fun i hi => (mem_filter.mp hi).2)
          (fun i hi => (hd' i (mem_filter.mp hi).1).2) h2
        refine ⟨(m,ρ),mem_union_right _ (mem_image_of_mem _ hρ),?_,hρ',?_⟩
        · exact (hd' i0 hi0).1.trans ((hLH i0 hi0' i2 hi2).trans e2.le)
        · apply up (filter_subset (· ∈ H) A)
          refine hρ''.trans (nmono fun i hi => ?_)
          obtain ⟨hi,hi'⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨hi,hm.1 i (mem_filter.mp hi).2,hi'⟩
      · push Not at h2
        obtain ⟨z,hz,hz1,hz2,hz3⟩ := G1 α β (A.filter (· ∈ L)) (fun i hi => (mem_filter.mp hi).2)
          (fun i hi => hd' i (mem_filter.mp hi).1) (by linarith)
        exact ⟨z,by simp [hz],hz1,hz2,up (filter_subset _ _) hz3⟩
    · push Not at hα
      have hAH : A ⊆ H := by
        intro i hi
        have : i ∈ L ∪ H := he ▸ hA hi
        exact (mem_union.mp this).resolve_left (hα i hi)
      obtain ⟨z,hz,hz1,hz2,hz3⟩ := G2 α β A hAH hd' (by linarith)
      exact ⟨z,by simp [hz],hz1,hz2,hz3⟩

/-- sparse sub-family of a laminar family -/
lemma laminar (τ : ℝ) (hτ : 0 < τ) (n : ℕ) : ∀ 𝓕 : Finset (Finset ι), 𝓕.card = n →
    (∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) →
    ∃ 𝒢 R : Finset (Finset ι), 𝒢 ⊆ 𝓕 ∧ R ⊆ 𝒢 ∧ (∀ X ∈ R, ∀ Y ∈ R, X ≠ Y → Disjoint X Y) ∧
      (∀ Y ∈ 𝒢, ∃ Z ∈ R, Y ⊆ Z) ∧ (num 𝒢 + num R)*τ ≤ 2*∑ Z ∈ R, num Z ∧
      ∀ X ∈ 𝓕, ∀ A : Finset ι, A ⊆ X → 2*τ ≤ num A → ∃ Y ∈ 𝒢, Y ⊆ X ∧ τ ≤ num (A.filter (· ∈ Y)) := by
  induction n with
  | zero =>
    intro 𝓕 h _
    have : 𝓕 = ∅ := card_eq_zero.mp h
    subst this
    exact ⟨∅,∅,by simp,by simp,by simp,by simp,by simp [num],by simp⟩
  | succ n ih =>
    intro 𝓕 hn hlam
    obtain ⟨X,hX,hmax⟩ := exists_max_image 𝓕 card (card_pos.mp (by omega))
    have hmax' : ∀ Y ∈ 𝓕, Y ⊆ X ∨ Disjoint Y X := by
      intro Y hY
      rcases hlam Y hY X hX with h|h|h
      · exact Or.inl h
      · exact Or.inl (eq_of_subset_of_card_le h (hmax Y hY)).ge
      · exact Or.inr h
    obtain ⟨𝒢,R,h1,h2,h3,h4,h5,h6⟩ := ih (𝓕.erase X) (by rw [card_erase_of_mem hX]; omega)
      (fun Y hY Z hZ => hlam Y (mem_of_mem_erase hY) Z (mem_of_mem_erase hZ))
    have h1' : 𝒢 ⊆ 𝓕 := h1.trans (erase_subset _ _)
    have hXG : X ∉ 𝒢 := fun h => (notMem_erase X 𝓕) (h1 h)
    let RX := R.filter (· ⊆ X)
    let RO := R.filter fun Y => ¬Y ⊆ X
    have sp : ∑ Z ∈ RX, num Z + ∑ Z ∈ RO, num Z = ∑ Z ∈ R, num Z := sum_filter_add_sum_filter_not ..
    have cp : num RX + num RO = num R := nsplit R _
    have un : num (RX.biUnion id) = ∑ Z ∈ RX, num Z := by
      unfold num
      rw [card_biUnion]
      · push_cast; rfl
      · intro Y hY Z hZ hYZ
        exact h3 Y (mem_filter.mp hY).1 Z (mem_filter.mp hZ).1 hYZ
    have unX : RX.biUnion id ⊆ X := by
      intro i hi
      obtain ⟨Y,hY,hi⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp hY).2 hi
    have le := nmono unX
    rw [un] at le
    by_cases hadd : (∑ Z ∈ RX, num Z) + τ ≤ num X ∨ 2 ≤ num RX
    · refine ⟨insert X 𝒢,insert X RO,?_,?_,?_,?_,?_,?_⟩
      · intro Y hY
        rcases mem_insert.mp hY with rfl|h
        · exact hX
        · exact h1' h
      · intro Y hY
        rcases mem_insert.mp hY with rfl|h
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (h2 (mem_filter.mp h).1)
      · have aux : ∀ Y ∈ RO, Disjoint Y X := fun Y hY =>
          (hmax' Y (h1' (h2 (mem_filter.mp hY).1))).resolve_left (mem_filter.mp hY).2
        intro Y hY Z hZ hne
        rcases mem_insert.mp hY with rfl|h <;> rcases mem_insert.mp hZ with rfl|h'
        · exact (hne rfl).elim
        · exact (aux Z h').symm
        · exact aux Y h
        · exact h3 Y (mem_filter.mp h).1 Z (mem_filter.mp h').1 hne
      · intro Y hY
        rcases mem_insert.mp hY with rfl|h
        · exact ⟨_,mem_insert_self _ _,Subset.rfl⟩
        · obtain ⟨Z,hZ,hYZ⟩ := h4 Y h
          by_cases hZX : Z ⊆ X
          · exact ⟨X,mem_insert_self _ _,hYZ.trans hZX⟩
          · exact ⟨Z,mem_insert_of_mem (mem_filter.mpr ⟨hZ,hZX⟩),hYZ⟩
      · have hXO : X ∉ RO := fun h => (mem_filter.mp h).2 Subset.rfl
        rw [sum_insert hXO]
        have e1 : num (insert X 𝒢) = num 𝒢 + 1 := by unfold num; rw [card_insert_of_notMem hXG]; push_cast; rfl
        have e2 : num (insert X RO) = num RO + 1 := by unfold num; rw [card_insert_of_notMem hXO]; push_cast; rfl
        rw [e1,e2]
        have := nnonneg RX
        rcases hadd with h|h <;> nlinarith
      · intro Y hY A hA hn
        by_cases hYX : Y = X
        · subst hYX
          refine ⟨Y,mem_insert_self _ _,Subset.rfl,?_⟩
          rw [filter_true_of_mem hA]; linarith
        · obtain ⟨Z,hZ,hZ',hZ''⟩ := h6 Y (mem_erase.mpr ⟨hYX,hY⟩) A hA hn
          exact ⟨Z,mem_insert_of_mem hZ,hZ',hZ''⟩
    · push Not at hadd
      obtain ⟨ha1,ha2⟩ := hadd
      refine ⟨𝒢,R,h1',h2,h3,h4,h5,?_⟩
      intro Y hY A hA hn
      by_cases hYX : Y = X
      swap
      · obtain ⟨Z,hZ,hZ',hZ''⟩ := h6 Y (mem_erase.mpr ⟨hYX,hY⟩) A hA hn
        exact ⟨Z,hZ,hZ',hZ''⟩
      subst hYX
      have hc : RX.card < 2 := by unfold num at ha2; exact_mod_cast ha2
      rcases RX.eq_empty_or_nonempty with h0|⟨Z,hZ⟩
      · rw [h0,sum_empty] at ha1
        have := nmono hA
        linarith
      have hRX : RX = {Z} := by
        apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hZ) _).symm
        rw [card_singleton]; omega
      rw [hRX,sum_singleton] at ha1
      refine ⟨Z,h2 (mem_filter.mp hZ).1,(mem_filter.mp hZ).2,?_⟩
      have e1 := nsplit A (· ∈ Z)
      have e2 : num (A.filter fun i => ¬i ∈ Z) ≤ num (Y \ Z) := nmono fun i hi =>
        mem_sdiff.mpr ⟨hA (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
      have e3 : num (Y \ Z) + num Z = num Y := by
        unfold num; exact_mod_cast card_sdiff_add_card_eq_card (mem_filter.mp hZ).2
      linarith

lemma laminar_net (τ : ℝ) (hτ : 0 < τ) (S : Finset ι) (𝓕 : Finset (Finset ι)) (hS : ∀ X ∈ 𝓕, X ⊆ S)
    (hlam : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y) :
    ∃ 𝒢 ⊆ 𝓕, num 𝒢*τ ≤ 2*num S ∧
      ∀ X ∈ 𝓕, ∀ A : Finset ι, A ⊆ X → 2*τ ≤ num A → ∃ Y ∈ 𝒢, Y ⊆ X ∧ τ ≤ num (A.filter (· ∈ Y)) := by
  obtain ⟨𝒢,R,h1,h2,h3,h4,h5,h6⟩ := laminar τ hτ _ 𝓕 rfl hlam
  refine ⟨𝒢,h1,?_,h6⟩
  have un : num (R.biUnion id) = ∑ Z ∈ R, num Z := by
    unfold num
    rw [card_biUnion]
    · push_cast; rfl
    · intro Y hY Z hZ hYZ
      exact h3 Y hY Z hZ hYZ
  have : num (R.biUnion id) ≤ num S := nmono fun i hi => by
    obtain ⟨Y,hY,hi⟩ := mem_biUnion.mp hi
    exact hS Y (h1 (h2 hY)) hi
  have := mul_nonneg (nnonneg R) hτ.le
  nlinarith

/-- coarsening of dyadic floors -/
lemma floor_half {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : ⌊x/2⌋ = ⌊y/2⌋ := by
  have aux {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : ⌊x/2⌋ ≤ ⌊y/2⌋ := by
    apply Int.le_floor.mpr
    have h1 : ((2*⌊x/2⌋ : ℤ):ℝ) ≤ x := by
      push_cast; linarith [Int.floor_le (x/2)]
    have h2 : 2*⌊x/2⌋ ≤ ⌊y⌋ := h ▸ Int.le_floor.mpr h1
    have h3 : ((2*⌊x/2⌋ : ℤ):ℝ) ≤ y := Int.le_floor.mp h2
    push_cast at h3
    linarith
  exact le_antisymm (aux h) (aux h.symm)

lemma floor_up {x y : ℝ} {n m : ℤ} (hnm : n ≤ m) (h : ⌊x/2^n⌋ = ⌊y/2^n⌋) :
    ⌊x/2^m⌋ = ⌊y/2^m⌋ := by
  obtain ⟨k,rfl⟩ := Int.le.dest hnm
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := floor_half (ih (by omega))
    have e : ∀ z : ℝ, z/2^(n+((k+1:ℕ):ℤ)) = z/2^(n+(k:ℤ))/2 := by
      intro z
      rw [div_div]
      congr 1
      push_cast
      rw [← add_assoc,zpow_add_one₀ (by norm_num)]
    rw [e,e]; exact this

def sqr (S : Finset ι) (U V : ι → ℝ) (n x y : ℤ) : Finset ι :=
  S.filter fun i => ⌊U i/2^n⌋ = x ∧ ⌊V i/2^n⌋ = y

lemma sqr_lam (S : Finset ι) (U V : ι → ℝ) {n x y n' x' y' : ℤ} (h : n ≤ n') :
    sqr S U V n x y ⊆ sqr S U V n' x' y' ∨ Disjoint (sqr S U V n x y) (sqr S U V n' x' y') := by
  by_cases hd : Disjoint (sqr S U V n x y) (sqr S U V n' x' y')
  · exact Or.inr hd
  left
  obtain ⟨i,hi,hi'⟩ := not_disjoint_iff.mp hd
  obtain ⟨_,i1,i2⟩ := mem_filter.mp hi
  obtain ⟨_,i3,i4⟩ := mem_filter.mp hi'
  intro k hk
  obtain ⟨hk,k1,k2⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hk,(floor_up h (k1.trans i1.symm)).trans i3,(floor_up h (k2.trans i2.symm)).trans i4⟩

/-- probes for the shell estimate -/
lemma tiles (S : Finset ι) (U V : ι → ℝ) (h : ℝ) (hh : 0 < h) :
    ∃ Z : Finset (ℝ × ℝ), num Z*h ≤ 8000*num S ∧
      ∀ u0 v0 D : ℝ, 0 < D → ∀ A ⊆ S,
        (∀ i ∈ A, u0+D/4 < U i ∧ U i ≤ u0+D ∧ v0+D/8 ≤ V i ∧ V i ≤ v0+2*D) → h ≤ num A →
        ∃ z ∈ Z, u0 ≤ z.1 ∧ v0 ≤ z.2 ∧ h/4000 ≤ num (A.filter fun i => z.1 ≤ U i ∧ z.2 ≤ V i) := by
  let 𝓕 := S.powerset.filter fun X => ∃ n x y : ℤ, X = sqr S U V n x y
  have hlam : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y := by
    intro X hX Y hY
    obtain ⟨_,n,x,y,rfl⟩ := mem_filter.mp hX
    obtain ⟨_,n',x',y',rfl⟩ := mem_filter.mp hY
    rcases le_total n n' with h|h
    · rcases sqr_lam S U V (x := x) (y := y) (x' := x') (y' := y') h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases sqr_lam S U V (x := x') (y := y') (x' := x) (y' := y) h with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
  obtain ⟨𝒢,hG,hGc,H⟩ := laminar_net (h/4000) (by positivity) S 𝓕
    (fun X hX => mem_powerset.mp (mem_filter.mp hX).1) hlam
  have hmin : ∀ (f : ι → ℝ) (Y : Finset ι), ∃ m : ℝ, (∀ i ∈ Y, m ≤ f i) ∧ (Y.Nonempty → ∃ i ∈ Y, f i = m) := by
    intro f Y
    by_cases h0 : Y.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_min_image Y f h0
      exact ⟨f i,hm,fun _ => ⟨i,hi,rfl⟩⟩
    · exact ⟨0,fun i hi => (h0 ⟨i,hi⟩).elim,fun h => (h0 h).elim⟩
  choose m1 a1 a2 using hmin U
  choose m2 b1 b2 using hmin V
  refine ⟨𝒢.image fun Y => (m1 Y,m2 Y),?_,?_⟩
  · have := nimage 𝒢 (fun Y => (m1 Y,m2 Y))
    nlinarith
  intro u0 v0 D hD A hA hb hn
  obtain ⟨n,hn1,hn2⟩ := exists_mem_Ioc_zpow (x := D/16) (y := (2:ℝ)) (by positivity) (by norm_num)
  -- side σ = 2^n with σ < D/16 ≤ 2σ
  have s0 : (0:ℝ) < 2^n := by positivity
  have hs2 : D/16 ≤ 2*2^n := by rw [zpow_add_one₀ (by norm_num)] at hn2; linarith
  let f : ι → ℤ × ℤ := fun i => (⌊U i/2^n⌋,⌊V i/2^n⌋)
  let I := Icc ⌊(u0+D/4)/2^n⌋ ⌊(u0+D)/2^n⌋ ×ˢ Icc ⌊(v0+D/8)/2^n⌋ ⌊(v0+2*D)/2^n⌋
  have hmap : ∀ i ∈ A, f i ∈ I := by
    intro i hi
    obtain ⟨i1,i2,i3,i4⟩ := hb i hi
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_Icc.mpr ⟨?_,?_⟩⟩ <;> apply Int.floor_le_floor <;> gcongr
  have cI : ∀ x y : ℝ, x ≤ y → ((Icc ⌊x/2^n⌋ ⌊y/2^n⌋).card : ℝ) ≤ (y-x)/2^n+2 := by
    intro x y hxy
    have h1 : ⌊x/2^n⌋ ≤ ⌊y/2^n⌋ := Int.floor_le_floor (by gcongr)
    rw [Int.card_Icc]
    have h2 : (((⌊y/2^n⌋+1-⌊x/2^n⌋).toNat : ℤ):ℝ) = ((⌊y/2^n⌋+1-⌊x/2^n⌋ : ℤ):ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h3 : (((⌊y/2^n⌋+1-⌊x/2^n⌋).toNat : ℕ):ℝ) = ((⌊y/2^n⌋+1-⌊x/2^n⌋ : ℤ):ℝ) := by
      rw [← h2]; norm_cast
    rw [h3]
    push_cast
    have := Int.floor_le (y/2^n)
    have := Int.lt_floor_add_one (x/2^n)
    rw [sub_div]
    linarith
  have hI : num I ≤ 2000 := by
    unfold num
    rw [card_product]
    push_cast
    have c1 := cI (u0+D/4) (u0+D) (by linarith)
    have c2 := cI (v0+D/8) (v0+2*D) (by linarith)
    have d1 : (u0+D-(u0+D/4))/2^n ≤ 24 := by rw [div_le_iff₀ s0]; linarith
    have d2 : (v0+2*D-(v0+D/8))/2^n ≤ 60 := by rw [div_le_iff₀ s0]; linarith
    calc _ ≤ (26:ℝ)*62 := mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  obtain ⟨c,hc,hc'⟩ : ∃ c ∈ I, h/2000 ≤ num (A.filter fun i => f i = c) := by
    by_contra! hcon
    have e : ∑ c ∈ I, num (A.filter fun i => f i = c) = num A := by
      simpa [num] using sum_fiberwise_of_maps_to hmap (fun _ => (1:ℝ))
    have hIne : I.Nonempty := by
      by_contra! h0
      rw [h0,sum_empty] at e
      linarith
    have : ∑ c ∈ I, num (A.filter fun i => f i = c) < ∑ c ∈ I, h/2000 := sum_lt_sum_of_nonempty hIne hcon
    rw [e,sum_const,nsmul_eq_mul] at this
    have h5 : num I*(h/2000) ≤ 2000*(h/2000) := by gcongr
    change num A < num I*_ at this
    linarith
  let X := sqr S U V n c.1 c.2
  have hX : X ∈ 𝓕 := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),n,c.1,c.2,rfl⟩
  have hAX : (A.filter fun i => f i = c) ⊆ X := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hA hi,congrArg Prod.fst hi',congrArg Prod.snd hi'⟩
  obtain ⟨Y,hY,hYX,hYn⟩ := H X hX _ hAX (by linarith)
  have hne : ((A.filter fun i => f i = c).filter (· ∈ Y)).Nonempty := by
    by_contra! h0; rw [h0] at hYn; simp [num] at hYn; linarith
  obtain ⟨i0,hi0⟩ := hne
  obtain ⟨hi0,hi0Y⟩ := mem_filter.mp hi0
  have hi0A := (mem_filter.mp hi0).1
  have fl : ∀ {x y : ℝ}, ⌊x/2^n⌋ = ⌊y/2^n⌋ → y - 2^n < x := by
    intro x y h
    have h1 := Int.lt_floor_add_one (y/2^n)
    have h2 := Int.floor_le (x/2^n)
    rw [h] at h2
    have h3 : y/2^n < x/2^n+1 := by linarith
    rw [← sub_pos] at h3
    have h4 := mul_pos h3 s0
    have h5 : (x/2^n+1-y/2^n)*2^n = x+2^n-y := by field_simp
    linarith
  obtain ⟨_,j1,j2⟩ := mem_filter.mp (hAX hi0)
  obtain ⟨p1,p2,p3,p4⟩ := hb i0 hi0A
  refine ⟨(m1 Y,m2 Y),mem_image_of_mem _ hY,?_,?_,?_⟩
  · obtain ⟨k,hk,e⟩ := a2 Y ⟨i0,hi0Y⟩
    obtain ⟨_,k1,k2⟩ := mem_filter.mp (hYX hk)
    change u0 ≤ m1 Y
    rw [← e]
    linarith [fl (k1.trans j1.symm)]
  · obtain ⟨k,hk,e⟩ := b2 Y ⟨i0,hi0Y⟩
    obtain ⟨_,k1,k2⟩ := mem_filter.mp (hYX hk)
    change v0 ≤ m2 Y
    rw [← e]
    linarith [fl (k2.trans j2.symm)]
  · refine hYn.trans (nmono fun i hi => ?_)
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,a1 Y i hi',b1 Y i hi'⟩

end
end P.Sel

-- ===== Gate =====
namespace P.Gate
open Classical Finset P P.Strict
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

/-- sampled lines different from the base and meeting it over [lo,hi] -/
def hits (p q : Plane) (lo hi : ℝ) (l : Graph) : Prop :=
  l ≠ line p q ∧ ∃ x, lo ≤ x ∧ x ≤ hi ∧ height l x = height (line p q) x

lemma onGraph_eq {l : Graph} {b : Plane} (h : val (.graph l) b = 0) : b = onGraph l (b 0) :=
  point_eq rfl (sub_eq_zero.mp h)

def ends (F : Finset Graph) (lo hi : ℝ) : Finset Plane :=
  F.image (fun l => onGraph l lo) ∪ F.image fun l => onGraph l hi

/-- the unmatched failures use only lines hitting the base in the bin -/
lemma canonical {F : Finset Graph} {W Q S : Finset Plane} {j : Bool} {p q : Plane} {lo hi : ℝ}
    (hs : testQ F W ⊆ Q) (he : ends F lo hi ⊆ Q)
    (hf : ∀ u ∈ S, (fails F Q j p q u ∧ unmatched F p q u) ∧ lo ≤ u 0 ∧ u 0 ≤ hi) :
    num (S.image (block (graphCuts F) W)) ≤ num (F.filter (hits p q lo hi)) := by
  have h (u) (hu : u ∈ S) := guide hs (hf u hu).1.1 (hf u hu).1.2 rfl
  have hit : ∀ u ∈ S, topG F j u ∈ F.filter (hits p q lo hi) := by
    intro u hu
    obtain ⟨⟨⟨⟨C,hc,hm,hp,hq,hcu⟩,bu,hno⟩,hun⟩,hu1,hu2⟩ := hf u hu
    have h' := top_prop (F := F) (u := u) (j := j) (r := onGraph (line p q) (u 0)) rfl bu.2.2 hun
    dsimp only at h'
    obtain ⟨hl,ha,h1,h2,-⟩ := h'
    set l := topG F j u with hldef
    have hcu' : onGraph l (u 0) ∈ C := v_inside j hc
      (on_line (u 0) (bu.1.trans bu.2.1) bu.1.le bu.2.1.le hc hp hq) hcu rfl rfl h1 h2
    obtain ⟨hne,b,hb,hbl,hbb⟩ := base_meet bu h1 h2 hno hc hp hq
    refine mem_filter.mpr ⟨hl,hne,b 0,?_,?_,?_⟩
    · by_contra! hlt
      refine hm _ (he (mem_union_left _ (mem_image_of_mem _ hl))) (?_ : onGraph l lo ∈ C)
      exact ongraph_between hc ((onGraph_eq hbl) ▸ hb) hcu' hlt.le hu1
    · by_contra! hlt
      refine hm _ (he (mem_union_right _ (mem_image_of_mem _ hl))) (?_ : onGraph l hi ∈ C)
      exact ongraph_between hc hcu' ((onGraph_eq hbl) ▸ hb) hu2 hlt.le
    · have e1 := sub_eq_zero.mp hbl
      have e2 := sub_eq_zero.mp hbb
      exact e1.symm.trans e2
  apply le_trans _ (nmono (show S.image (topG F j) ⊆ F.filter (hits p q lo hi) from
    image_subset_iff.mpr hit))
  apply Nat.cast_le.mpr
  apply image_cost
  intro u hu v hv he
  obtain ⟨hl,hn,ha,b,hb,hb',st,sw⟩ := h u hu
  obtain ⟨_,_,ha',c,hc,hc',st',sw'⟩ := guide hs (hf v hv).1.1 (hf v hv).1.2 he.symm
  have eq : c = b := meet_unique (by simpa using hn) hc hb hc' hb'
  subst c
  have hec : cell (graphCuts F) u = cell (graphCuts F) v := by
    apply cell_eq.mpr
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    by_cases h' : k = topG F j u
    · subst k; exact ha.trans (Iff.symm ha')
    exact (st k hk h').trans (st' k hk h').symm
  exact block_eq.mpr ⟨hec,fun w hw he' =>
    (sw w hw he').trans (sw' w hw (he'.trans hec)).symm⟩

/-- cells along the base over [lo,hi] -/
lemma base_cells (F : Finset Graph) (S : Finset Plane) {C : Set Plane} (hc : Convex ℝ C)
    {p q : Plane} {lo hi : ℝ} (hv : ∀ z ∈ vertices (graphCuts F), z ∉ C)
    (hS : ∀ u ∈ S, u ∈ C ∧ val (.graph (line p q)) u = 0 ∧ lo ≤ u 0 ∧ u 0 ≤ hi) :
    (S.image (cell (graphCuts F))).card ≤ (F.filter (hits p q lo hi)).card + 1 := by
  let F' := F.filter (hits p q lo hi)
  have hsub : graphCuts F' ⊆ graphCuts F := image_subset_image (filter_subset _ _)
  have h1 := cell_count (graphCuts F') S hc (fun u hu => (hS u hu).1) (fun z hz =>
    hv z (image_subset_image (product_subset_product hsub hsub) hz))
  refine le_trans ?_ (h1.trans (Nat.add_le_add_right card_image_le _))
  apply image_cost
  intro u hu v hv' he
  apply cell_eq.mpr
  intro b hb
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
  by_cases hl' : hits p q lo hi l
  · exact cell_eq.mp he _ (mem_image_of_mem _ (mem_filter.mpr ⟨hl,hl'⟩))
  have aux {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (h : 0 ≤ val (.graph l) x) : 0 ≤ val (.graph l) y := by
    obtain ⟨x1,x2,x3,x4⟩ := hS x hx
    obtain ⟨y1,y2,y3,y4⟩ := hS y hy
    by_cases hne : l = line p q
    · rw [hne]; exact y2.ge
    by_contra! h'
    apply hl'
    obtain ⟨a,b,ha,hb,hs,ht⟩ := interp h'.le h
    have e1 : val (.graph l) (a • y + b • x) = 0 := by rw [val_add _ _ _ hs]; exact ht
    have e2 : val (.graph (line p q)) (a • y + b • x) = 0 := by rw [val_add _ _ _ hs,x2,y2]; ring
    have e3 : (a • y + b • x) 0 = a*y 0+b*x 0 := by simp
    refine ⟨hne,(a • y + b • x) 0,?_,?_,(sub_eq_zero.mp e1).symm.trans (sub_eq_zero.mp e2)⟩
    · rw [e3]
      calc lo = a*lo+b*lo := by rw [← add_mul,hs,one_mul]
        _ ≤ _ := by gcongr
    · rw [e3]
      calc _ ≤ a*hi+b*hi := by gcongr
        _ = _ := by rw [← add_mul,hs,one_mul]
  exact ⟨aux hu hv',aux hv' hu⟩

lemma wall_net (F : Finset Graph) (W : Finset Plane) (lo hi : ℝ) :
    ∃ Q : Finset Plane, num Q ≤ num F^2 + 2*num W ∧ vertices (graphCuts F) ⊆ Q ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
      ∀ p ∈ C, ∀ q ∈ C, p 0 < q 0 →
      ∀ S : Finset Plane, (∀ u ∈ S, u ∈ C ∧ (p 0 ≤ u 0 ∧ u 0 ≤ q 0) ∧
          val (.graph (line p q)) u = 0 ∧ lo ≤ u 0 ∧ u 0 ≤ hi) →
      num (S.image (block (graphCuts F) W)) ≤ num (F.filter (hits p q lo hi)) + 1 +
        num (W.filter (passes F (p,q))) := by
  choose Z hz H using wall_ends F
  let L := graphCuts F
  refine ⟨vertices L ∪ W.biUnion Z, ?_, subset_union_left, ?_⟩
  · refine (nunion ..).trans (add_le_add ?_ ?_)
    · have : num (vertices L) ≤ num L^2 := (nimage ..).trans_eq (by rw [nprod,sq])
      exact this.trans (pow_le_pow_left₀ (nnonneg _) (nimage ..) 2)
    · rw [mul_comm]
      exact (nbiUnion ..).trans (nsum _ _ (fun _ _ => hz _))
  intro C hc hQ p hp q hq h S hs
  have hc' := base_cells F S hc (p := p) (q := q) (lo := lo) (hi := hi)
    (fun u hu => hQ u (mem_union_left _ hu)) (fun u hu => ⟨(hs u hu).1,(hs u hu).2.2⟩)
  let A := W.filter (passes F (p,q))
  have ha (i : Plane) (hi : i ∈ S) (j : Plane) (hj : j ∈ S)
      (eq : block L A i = block L A j) (u : Plane) (hu : u ∈ W)
      (he : cell L u = cell L i) (hx : u 0 ≤ i 0) : u 0 ≤ j 0 := by
    by_contra! hj'
    obtain ⟨he',hh⟩ := block_eq.mp eq
    have hm : u ∈ A := by
      apply mem_filter.mpr
      refine ⟨hu,?_⟩
      obtain ⟨r,hr,hx',hr'⟩ := val_meet hc (hs i hi).1 (hs j hj).1 (.vert (u 0))
        (sub_nonneg.mpr hx) (sub_nonpos.mpr hj'.le)
      have ex : r 0 = u 0 := sub_eq_zero.mp hx'
      have eqr : cell L u = cell L r := he.trans (cell_eq.mpr
        fun b hb => hr' b (cell_eq.mp he' b hb))
      have ee (l : Graph) (hl' : l ∈ F) :
          height l (u 0) ≤ u 1 ↔ height l (u 0) ≤ r 1 := by
        simpa [val,ex] using cell_eq.mp eqr _ (mem_image_of_mem Cut.graph hl')
      have hu' := on_line (u 0) h ((hs j hj).2.1.1.trans hj'.le) (hx.trans (hs i hi).2.1.2)
        hc hp hq
      exact H u C hc (fun z hz => hQ z (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hz⟩)))
        r hr ex ee _ hu' rfl
    exact hj'.not_ge ((hh u hm he).mp hx)
  have hi : (S.image (block L W)).card ≤ (S.image (block L A)).card := by
    apply image_cost
    intro i hi j hj eq
    have hh := (block_eq.mp eq).1
    exact block_eq.mpr ⟨hh,fun u hu he =>
      ⟨ha i hi j hj eq u hu he,ha j hj i hi eq.symm u hu (he.trans hh)⟩⟩
  unfold num
  exact_mod_cast hi.trans ((block_count S L A).trans (Nat.add_le_add_right hc' _))

/-- the localized gate estimate -/
theorem gate (F : Finset Graph) (W : Finset Plane) (lo hi : ℝ) :
    ∃ Q : Finset Plane, num Q ≤ 2*num F^2 + 4*num W + 2*num F ∧
    ∀ p q j (S : Finset Plane), (∀ u ∈ S, fails F Q j p q u ∧ lo ≤ u 0 ∧ u 0 ≤ hi) →
      num (S.image (block (graphCuts F) W)) ≤
        2*num (F.filter (hits p q lo hi)) + 1 + num (W.filter (passes F (p,q))) := by
  obtain ⟨Q,hQ,-,H⟩ := wall_net F W lo hi
  have hl : num (graphCuts F) ≤ num F := nimage ..
  refine ⟨testQ F W ∪ Q ∪ ends F lo hi,?_,?_⟩
  · have hv : num (vertices (graphCuts F)) ≤ num F^2 :=
      ((nimage ..).trans_eq (by rw [nprod,sq])).trans (pow_le_pow_left₀ (nnonneg _) hl 2)
    have ht : num (testQ F W) ≤ num F^2 + num W + num W :=
      (nunion ..).trans (add_le_add ((nunion ..).trans (add_le_add hv (nimage ..))) (nimage ..))
    have he : num (ends F lo hi) ≤ num F + num F :=
      (nunion ..).trans (add_le_add (nimage ..) (nimage ..))
    linarith only [nunion (testQ F W ∪ Q) (ends F lo hi),nunion (testQ F W) Q,ht,hQ,he]
  intro p q j S hs
  let A := S.filter (unmatched F p q)
  let B := S.filter (fun u => ¬unmatched F p q u)
  let f := block (graphCuts F) W
  have ha : num (A.image f) ≤ num (F.filter (hits p q lo hi)) :=
    canonical (Q := testQ F W ∪ Q ∪ ends F lo hi) (j := j) (p := p) (q := q)
      (subset_union_left.trans subset_union_left) subset_union_right
      (fun u hu => ⟨⟨(hs u (mem_filter.mp hu).1).1,(mem_filter.mp hu).2⟩,(hs u (mem_filter.mp hu).1).2⟩)
  have hb : num (B.image f) ≤ num (F.filter (hits p q lo hi)) + 1 + num (W.filter (passes F (p,q))) := by
    rcases B.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,image_empty]; simp [num]; positivity
    obtain ⟨⟨C,hc,hm,hp,hq,_⟩,bx,-⟩ := (hs x (mem_filter.mp hx).1).1
    let g := fun u : Plane => onGraph (line p q) (u 0)
    have hsub : B.image f ⊆ (B.image g).image f := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨g u,mem_image_of_mem _ hu,Eq.symm (block_eq.mpr ⟨?_,fun _ _ _ => Iff.rfl⟩)⟩
      exact not_not.mp (mem_filter.mp hu).2
    refine (nmono hsub).trans (H C hc (fun z hz => hm z (mem_union_left _ (mem_union_right _ hz)))
      p hp q hq (bx.1.trans bx.2.1) (B.image g) ?_)
    intro r hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    have b := (hs u (mem_filter.mp hu).1).1.2.1
    exact ⟨on_line _ (b.1.trans b.2.1) b.1.le b.2.1.le hc hp hq,⟨b.1.le,b.2.1.le⟩,onG _ _,
      (hs u (mem_filter.mp hu).1).2⟩
  have he : S = A ∪ B := (filter_union_filter_not_eq _ _).symm
  rw [he,image_union]
  apply (nunion ..).trans
  change num (A.image f) + num (B.image f) ≤ _
  linarith

end
end P.Gate

-- ===== Samp =====
namespace P.Samp
open Classical Finset P
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

variable {E I : Type*} {s : ℕ}

def iso (G : E → Prop) (Φ : E → E → Prop) (R : Fin (s+1) → E) (j : Fin (s+1)) : Prop :=
  G (R j) ∧ ∀ k, k ≠ j → Φ (R j) (R k)

lemma iso_symm [Fintype E] (w : E → ℝ) (G : E → Prop) (Φ : E → E → Prop) (i j : Fin (s+1)) :
    (∑ R : Fin (s+1) → E, likelihood w R * (if iso G Φ R i then 1 else 0)) =
    (∑ R : Fin (s+1) → E, likelihood w R * (if iso G Φ R j then 1 else 0)) := by
  let e := Equiv.swap i j
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl E))
  intro R
  have hi : e i = j := Equiv.swap_apply_left ..
  have h : iso G Φ R i ↔ iso G Φ (R ∘ e.symm) j := by
    have hj : e.symm j = i := by rw [← hi,Equiv.symm_apply_apply]
    simp only [iso,Function.comp_apply,hj]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · exact fun H k hk => H _ (by intro h; apply hk; rw [← hi,← h,e.apply_symm_apply])
    · intro H k hk
      have := H (e k) (by intro h; exact hk (e.injective (h.trans hi.symm)))
      simpa using this
  have h' : likelihood w (R ∘ e.symm) = likelihood w R :=
    Equiv.prod_comp e.symm (fun k => w (R k))
  change _ = likelihood w (R ∘ e.symm) * (if iso G Φ (R ∘ e.symm) j then 1 else 0)
  simp only [h,h']

lemma iso_sum [Fintype E] (s : ℕ) (w : E → ℝ) (hw : ∀ i, 0 < w i) (G : E → Prop) (Φ : E → E → Prop)
    (two : ∀ R : Fin (s+1) → E, ∑ j, (if iso G Φ R j then (1:ℝ) else 0) ≤ 2) :
    (s+1:ℝ) * (∑ R : Fin (s+1) → E, likelihood w R * (if iso G Φ R 0 then 1 else 0))
     ≤ ∑ R : Fin (s+1) → E, likelihood w R * 2 := by
  calc
    _ = ∑ j : Fin (s+1), ∑ R : Fin (s+1) → E, likelihood w R *
        (if iso G Φ R j then 1 else 0) := by
      simp_rw [fun j => iso_symm w G Φ j (0 : Fin (s+1))]
      simp
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun R _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (two R) (prod_pos (fun _ _ => hw _)).le

lemma iso_cons (G : E → Prop) (Φ : E → E → Prop) (T : Fin s → E) (e : E) :
    iso G Φ (Fin.cons e T : Fin (s+1) → E) 0 ↔ G e ∧ ∀ k, Φ e (T k) := by
  unfold iso
  refine and_congr (by simp) ⟨?_,?_⟩
  · intro h k
    simpa using h k.succ k.succ_ne_zero
  · intro h j hj
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simpa using h k

lemma marginal [Fintype E] (w ψ : E → ℝ) (k : Fin s) :
    (∑ e, w e) * ∑ T : Fin s → E, likelihood w T*ψ (T k) =
      (∑ T : Fin s → E, likelihood w T) * ∑ e, w e*ψ e := by
  have h (g : Fin s → E → ℝ) : ∑ T : Fin s → E, ∏ j, g j (T j) = ∏ j, ∑ e, g j e := by
    rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  have h1 : ∑ T : Fin s → E, likelihood w T = ∏ _j : Fin s, ∑ e, w e := h (fun _ => w)
  have h2 : ∑ T : Fin s → E, likelihood w T*ψ (T k) =
      ∏ j : Fin s, ∑ e, (if j = k then w e*ψ e else w e) := by
    rw [← h (fun j e => if j = k then w e*ψ e else w e)]
    apply sum_congr rfl
    intro T _
    have : ∀ j, (if j = k then w (T j)*ψ (T j) else w (T j)) = w (T j)*(if j = k then ψ (T j) else 1) := by
      intro j; split <;> simp
    simp only [this]
    rw [prod_mul_distrib]
    unfold likelihood
    congr 1
    simp
  rw [h1,h2,← mul_prod_erase univ _ (mem_univ k),← mul_prod_erase univ (fun _ => ∑ e, w e) (mem_univ k)]
  have h3 : ∏ j ∈ univ.erase k, ∑ e, (if j = k then w e*ψ e else w e) = ∏ j ∈ univ.erase k, ∑ e, w e :=
    prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  rw [h3]
  simp only [if_true]
  ring

/-- indicator, with a fixed decision procedure -/
def bi (p : Prop) : ℝ := if p then 1 else 0

theorem draw [Fintype E] [Nonempty E] (s : ℕ) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    (S : Finset I) (G : I → E → Prop) (Φ : I → E → E → Prop)
    (two : ∀ i ∈ S, ∀ R : Fin (s+1) → E, ∑ j, (if iso (G i) (Φ i) R j then (1:ℝ) else 0) ≤ 2)
    (φ : E → E → ℝ) (c α : ℝ) (hα : 0 ≤ α)
    (hφ : ∑ e, w e * ∑ f, w f*φ f e ≤ c*(∑ e, w e)^2) :
    ∃ T : Fin s → E, α*(∑ e, w e*∑ k, φ (T k) e) + (s+1:ℝ) * (∑ i ∈ S, ∑ e, w e *
      bi (G i e ∧ ∀ k, Φ i e (T k))) ≤ (α*(s*c)+2*num S)*∑ e, w e := by
  let W := ∑ e, w e
  have hW : 0 < W := sum_pos (fun i _ => hw i) univ_nonempty
  let l := likelihood (n := s) w
  have hl : ∀ T, 0 < l T := fun T => prod_pos fun _ _ => hw _
  let Λ := ∑ T, l T
  have hΛ : 0 ≤ Λ := sum_nonneg fun T _ => (hl T).le
  have p1 : ∑ T, l T*(∑ e, w e*∑ k, φ (T k) e) ≤ Λ*(s*c*W) := by
    apply le_of_mul_le_mul_left _ hW
    have e1 : W*∑ T, l T*(∑ e, w e*∑ k, φ (T k) e) = ∑ k : Fin s, ∑ e, w e*(Λ*∑ f, w f*φ f e) := by
      have : ∀ k e, Λ*∑ f, w f*φ f e = W*∑ T, l T*φ (T k) e := fun k e => (marginal w (φ · e) k).symm
      have e4 : ∑ k : Fin s, ∑ e, w e*(Λ*∑ f, w f*φ f e) =
          ∑ k : Fin s, ∑ e, w e*(W*∑ T, l T*φ (T k) e) :=
        sum_congr rfl fun k _ => sum_congr rfl fun e _ => by rw [this k e]
      rw [e4]
      have e2 : ∑ T, l T*(∑ e, w e*∑ k, φ (T k) e) = ∑ k : Fin s, ∑ e, w e*∑ T, l T*φ (T k) e := by
        simp_rw [mul_sum]
        rw [sum_comm]
        rw [sum_comm (s := (univ : Finset (Fin s)))]
        refine sum_congr rfl fun e _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun T _ => by ring
      rw [e2,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun e _ => by ring
    rw [e1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have e3 : ∑ e, w e*(Λ*∑ f, w f*φ f e) = Λ*∑ e, w e*∑ f, w f*φ f e := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    rw [e3]
    calc (s:ℝ)*(Λ*∑ e, w e*∑ f, w f*φ f e) ≤ s*(Λ*(c*W^2)) := by gcongr
      _ = _ := by ring
  let v (i : I) (T : Fin s → E) := ∑ e, w e * bi (G i e ∧ ∀ k, Φ i e (T k))
  have step : ∀ i ∈ S, (s+1:ℝ) * (∑ T, l T * v i T) ≤ Λ*(W*2) := by
    intro i hi
    have h := iso_sum s w hw (G i) (Φ i) (two i hi)
    rw [break_draw,break_draw] at h
    have e0 : ∀ (T : Fin s → E) (e : E), (if iso (G i) (Φ i) (Fin.cons e T : Fin (s+1) → E) 0 then (1:ℝ) else 0) =
        bi (G i e ∧ ∀ k, Φ i e (T k)) := by
      intro T e
      unfold bi
      by_cases hh : iso (G i) (Φ i) (Fin.cons e T : Fin (s+1) → E) 0
      · rw [if_pos hh,if_pos ((iso_cons _ _ _ _).mp hh)]
      · rw [if_neg hh,if_neg (fun h => hh ((iso_cons _ _ _ _).mpr h))]
    simp only [e0,← sum_mul] at h
    exact h
  have p2 : (s+1:ℝ)*∑ T, l T*(∑ i ∈ S, v i T) ≤ Λ*(num S*(W*2)) := by
    have e1 : (s+1:ℝ)*∑ T, l T*(∑ i ∈ S, v i T) = ∑ i ∈ S, (s+1:ℝ)*∑ T, l T*v i T := by
      rw [← mul_sum]
      congr 1
      simp_rw [mul_sum]
      rw [sum_comm]
    rw [e1]
    refine (nsum _ _ step).trans (le_of_eq (by ring))
  have hsum : ∑ T, l T*(α*(∑ e, w e*∑ k, φ (T k) e) + (s+1:ℝ)*(∑ i ∈ S, v i T)) ≤
      ∑ T, l T*((α*(s*c)+2*num S)*W) := by
    have e1 : ∑ T, l T*(α*(∑ e, w e*∑ k, φ (T k) e) + (s+1:ℝ)*(∑ i ∈ S, v i T)) =
        α*∑ T, l T*(∑ e, w e*∑ k, φ (T k) e) + (s+1:ℝ)*∑ T, l T*(∑ i ∈ S, v i T) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun T _ => by ring
    rw [e1,← sum_mul]
    change _ ≤ Λ*_
    have := mul_le_mul_of_nonneg_left p1 hα
    linarith
  obtain ⟨T,_,hT⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨T,le_of_mul_le_mul_left hT (hl T)⟩

/-- at most two members of a class are extreme around x -/
lemma two_class (cls : E → Prop) (f : E → ℝ) (x : ℝ) (R : Fin (s+1) → E) :
    ∑ j, (if iso cls (fun e g => cls g → openGap x (f e) (f g)) R j then (1:ℝ) else 0) ≤ 2 := by
  let A := univ.filter (iso cls (fun e g => cls g → openGap x (f e) (f g)) R)
  let p := fun j => f (R j) ≤ x
  have one (t : Finset (Fin (s+1))) (ht : t ⊆ A)
      (hp : ∀ i ∈ t, ∀ j ∈ t, p i ↔ p j) : num t ≤ 1 := by
    unfold num
    norm_cast
    apply card_le_one.mpr
    intro i hi j hj
    by_contra h
    have g1 := (mem_filter.mp (ht hi)).2
    have g2 := (mem_filter.mp (ht hj)).2
    have h1 := g1.2 j (Ne.symm h) g2.1
    have h2 := g2.2 i h g1.1
    have h3 := hp i hi j hj
    unfold openGap at h1 h2
    unfold p at h3
    grind
  rw [← nfilter]
  change num A ≤ 2
  rw [← nsplit A p]
  have h1 := one (A.filter p) (filter_subset ..) (fun i hi j hj =>
    iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h2 := one (A.filter fun j => ¬p j) (filter_subset ..) (fun i hi j hj =>
    iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  linarith

end
end P.Samp

-- ===== Generic trials =====
namespace P.Gen
open Classical Finset P
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

structure Trial (Λ : Type) (P : Finset Plane) (T : ℝ) where
  S : Finset Plane
  sub : S ⊆ P
  f : Plane → Λ
  g : Plane → ℝ
  cost : num (S.image f) ≤ T

namespace Trial
variable {Λ : Type} {P : Finset Plane} {T b : ℝ} (a : Trial Λ P T)

def lost (Z : Finset Plane) : Finset Plane :=
  a.S.filter fun u => ¬∃ v ∈ Z, v ∈ a.S ∧ a.f v = a.f u ∧ a.g v ≤ a.g u

lemma drop (Z : Finset Plane) (p : Plane) : a.lost (insert p Z) ⊆ a.lost Z := by
  simp only [lost,mem_insert,exists_eq_or_imp]
  intro v hv
  simp at hv ⊢
  grind

lemma many (Z : Finset Plane) (ht : 0 < T) :
    num (a.lost Z)/2 ≤ num (P.filter fun p =>
      num (a.lost (insert p Z)) + num (a.lost Z)/(2*T) ≤ num (a.lost Z)) := by
  let D := a.lost Z
  let h := num D/(2*T)
  let B := D.filter fun p => num D < num (a.lost (insert p Z)) + h
  have ds : D ⊆ a.S := filter_subset ..
  have bs : B ⊆ D := filter_subset ..
  have hB : num B ≤ num D/2 := by
    rw [← fiber_card B a.f]
    apply (nsum _ h ?_).trans
    · have hh : 0 ≤ h := div_nonneg (nnonneg _) (by positivity)
      refine (mul_le_mul_of_nonneg_right ((nmono (image_subset_image (bs.trans ds))).trans a.cost) hh).trans ?_
      unfold h
      field_simp <;> nlinarith
    intro l hl
    obtain ⟨u,hu,he⟩ := mem_image.mp hl
    let E := B.filter fun p => a.f p = l
    obtain ⟨v,hv,hmin⟩ := exists_min_image E a.g ⟨u,mem_filter.mpr ⟨hu,he⟩⟩
    obtain ⟨hvB,hev⟩ := mem_filter.mp hv
    have he' : a.lost (insert v Z) ⊆ D \ E := by
      intro w hw
      refine mem_sdiff.mpr ⟨a.drop Z v hw,fun hwE => (mem_filter.mp hw).2 ?_⟩
      exact ⟨v,mem_insert_self ..,ds (bs hvB),hev.trans (mem_filter.mp hwE).2.symm,hmin w hwE⟩
    have hsum : num (D \ E) + num E = num D := by
      have sub : E ⊆ D := (filter_subset ..).trans bs
      unfold num
      exact_mod_cast card_sdiff_add_card_eq_card sub
    change num E ≤ h
    linarith only [hsum,nmono he',(mem_filter.mp hvB).2]
  apply le_trans _ (nmono (s := D \ B) ?_)
  · change num D / 2 ≤ _
    linarith [ndiff D B]
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  exact mem_filter.mpr ⟨a.sub (ds hp),le_of_not_gt fun h => hp' (mem_filter.mpr ⟨hp,h⟩)⟩

def pot (b : ℝ) (Z : Finset Plane) :=
  if b ≤ num (a.lost Z) then Real.exp (-(b*T)/num (a.lost Z)) else 0

lemma pot_nn (b : ℝ) (Z : Finset Plane) : 0 ≤ a.pot b Z := by unfold pot; split <;> positivity

lemma pot_step (hb : 0 < b) (ht : 0 < T) (Z : Finset Plane) :
    (∑ p ∈ P, a.pot b (insert p Z)) ≤ (num P - b/8)*a.pot b Z := by
  let U := num (a.lost Z)
  let f := fun p => num (a.lost (insert p Z))
  have hm (p) : f p ≤ U := nmono (a.drop Z p)
  by_cases hU : b ≤ U
  case neg =>
    have h (p) : ¬b ≤ f p := fun h => hU (h.trans (hm p))
    unfold pot
    simp only [show ∀ p, ¬b ≤ num (a.lost (insert p Z)) from h,
      show ¬b ≤ num (a.lost Z) from hU,if_false,sum_const_zero,mul_zero,le_refl]
  have hu := hb.trans_le hU
  let G := P.filter fun p => f p + U/(2*T) ≤ U
  let c := b/(4*U)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1/4 := by unfold c; rw [div_le_iff₀ (by positivity)]; linarith
  have step (p) : a.pot b (insert p Z) ≤
      a.pot b Z - (if p ∈ G then c*a.pot b Z else 0) := by
    rw [pot, pot, if_pos (show b ≤ num (a.lost Z) from hU)]
    change (if b ≤ f p then Real.exp _ else 0) ≤ _
    by_cases hp : b ≤ f p
    case neg =>
      rw [if_neg hp]
      split <;> nlinarith [Real.exp_pos (-(b*T)/num (a.lost Z))]
    have hv := hb.trans_le hp
    rw [if_pos hp]
    change Real.exp (-(b*T)/f p) ≤ Real.exp (-(b*T)/U) - (if p ∈ G then c*Real.exp (-(b*T)/U) else 0)
    by_cases hg : p ∈ G
    case neg =>
      rw [if_neg hg,sub_zero,Real.exp_le_exp,div_le_div_iff₀ hv hu]
      nlinarith only [mul_le_mul_of_nonneg_left (hm p) (mul_pos hb ht).le]
    have hi : U ≤ 2*T*(U-f p) := by
      have h := (mem_filter.mp hg).2
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (by linarith)
    have he : 2*c ≤ -(b*T)/U - -(b*T)/f p := by
      unfold c
      field_simp
      nlinarith only [hi,hm p,mul_le_mul_of_nonneg_left hi hb.le,
        mul_le_mul_of_nonneg_left (hm p) hb.le]
    have he' : (2*c+1)*Real.exp (-(b*T)/f p) ≤ Real.exp (-(b*T)/U) := by
      rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
      exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr he)
    rw [if_pos hg]
    nlinarith only [mul_le_mul_of_nonneg_left he' (by linarith : 0 ≤ 1-c),
      mul_nonneg (show 0 ≤ c-2*c^2 by nlinarith) (Real.exp_pos (-(b*T)/f p)).le]
  apply (sum_le_sum (s := P) (fun p _ => step p)).trans
  rw [sum_sub_distrib,← sum_filter,show P.filter (· ∈ G) = G from
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))]
  simp only [sum_const,nsmul_eq_mul]
  change num P * _ - num G * _ ≤ _
  have he : b/8 ≤ num G*c := by
    have hg : U/2 ≤ num G := a.many Z ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hg hc.le)
    unfold c
    field_simp <;> nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right he (a.pot_nn b Z)]

lemma rare {ι : Type*} (A : Finset ι) (F : ι → Trial Λ P T) (hne : P.Nonempty)
    (ht : 0 < T) (hb : 0 < b) (z : ℕ) :
    ∃ Z ⊆ P, Z.card ≤ z ∧ num (A.filter fun i => b ≤ num ((F i).lost Z)) ≤
      Real.exp (T-z*(b/(8*num P))) * num A := by
  have hn : 0 < num P := Nat.cast_pos.mpr hne.card_pos
  let q := b/(8*num P)
  have main (k : ℕ) : ∃ Z ⊆ P, Z.card ≤ k ∧
      (∑ i ∈ A, (F i).pot b Z) ≤ Real.exp (-(k:ℝ)*q)*num A := by
    induction k with
    | zero =>
      refine ⟨∅,empty_subset _,le_rfl,?_⟩
      simp only [Nat.cast_zero, neg_zero, zero_mul,Real.exp_zero,one_mul]
      refine (nsum _ 1 ?_).trans (by simp)
      intro i _
      unfold pot
      split
      · rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by have := mul_pos hb ht; linarith) (nnonneg _)
      · norm_num
    | succ k ih =>
      obtain ⟨Z,hz,hk,h⟩ := ih
      have hs : (∑ p ∈ P, ∑ i ∈ A, (F i).pot b (insert p Z)) ≤
          ∑ _p ∈ P, Real.exp (-q)*(∑ i ∈ A, (F i).pot b Z) := by
        rw [sum_comm,sum_const,nsmul_eq_mul,← mul_assoc,mul_sum]
        refine sum_le_sum fun i _ => ((F i).pot_step hb ht Z).trans
          (mul_le_mul_of_nonneg_right ?_ ((F i).pot_nn b Z))
        change num P - b/8 ≤ num P * _
        have he : num P - b/8 = num P*(-q+1) := by unfold q; field_simp; ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hn.le
      obtain ⟨p,hp,hs'⟩ := exists_le_of_sum_le hne hs
      refine ⟨insert p Z,insert_subset hp hz,(card_insert_le ..).trans (by omega),hs'.trans ?_⟩
      rw [Nat.cast_succ,show -((k:ℝ)+1)*q = -q+ -(k:ℝ)*q by ring,Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  obtain ⟨Z,hz,hk,h⟩ := main z
  refine ⟨Z,hz,hk,?_⟩
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-T))
  rw [mul_right_comm,← Real.exp_add,show T-z*(b/(8*num P)) + -T = -(z:ℝ)*q by unfold q; ring]
  apply le_trans _ h
  rw [show ∀ s : Finset ι, num s * Real.exp (-T) = ∑ _ ∈ s, Real.exp (-T) by intro s; simp [num]]
  refine le_trans (sum_le_sum ?_) (sum_sub (filter_subset ..) (fun i _ => (F i).pot_nn b Z))
  intro i hi
  have hi' := (mem_filter.mp hi).2
  rw [pot,if_pos hi', Real.exp_le_exp,le_div_iff₀ (hb.trans_le hi')]
  nlinarith only [mul_le_mul_of_nonneg_right hi' ht.le]

lemma mem_lost {Z : Finset Plane} {u : Plane} (h : u ∈ a.S)
    (h' : ¬∃ v ∈ Z, v ∈ a.S ∧ a.f v = a.f u ∧ a.g v ≤ a.g u) : u ∈ a.lost Z := mem_filter.mpr ⟨h,h'⟩
end Trial
end
end P.Gen

-- ===== Lay =====
namespace P.Lay
open Classical Finset P P.Col P.Gate P.Samp
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

abbrev Bin := ℤ × ℤ
/-- abscissa with ratio s between a0 and b0 -/
def ab (a0 b0 s : ℝ) : ℝ := (a0+s*b0)/(1+s)
def tl (k : Bin) : ℝ := (2:ℝ)^k.1
def tr (k : Bin) : ℝ := (2:ℝ)^k.2
lemma tl_pos (k : Bin) : 0 < tl k := by unfold tl; positivity
lemma tr_pos (k : Bin) : 0 < tr k := by unfold tr; positivity

structure Bins (PS : Finset Plane) (a0 b0 : ℝ) where
  K : Finset Bin
  bn : Plane → Bin
  lt : ∀ k ∈ K, k.1 < k.2
  dis : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → k.2 ≤ k'.1 ∨ k'.2 ≤ k.1
  mem : ∀ u ∈ PS, bn u ∈ K ∧ ab a0 b0 (tl (bn u)) ≤ u 0 ∧ u 0 ≤ ab a0 b0 (tr (bn u))

lemma Bins.four {PS : Finset Plane} {a0 b0 : ℝ} (β : Bins PS a0 b0) (r : ℝ) :
    num (β.K.filter fun k => tl k/2 ≤ r ∧ r ≤ 2*tr k) ≤ 4 := by
  by_cases hr : 0 < r
  swap
  · rw [filter_false_of_mem]
    · simp [num]
    · rintro k _ ⟨h1,_⟩
      have := tl_pos k
      linarith
  obtain ⟨n,hn1,hn2⟩ := exists_mem_Ico_zpow (x := r) (y := (2:ℝ)) hr (by norm_num)
  let f : Bin → ℤ := fun k => max k.1 (n-2)
  have key : ∀ k ∈ β.K.filter (fun k => tl k/2 ≤ r ∧ r ≤ 2*tr k), f k ∈ Icc (n-2) (n+1) ∧ k.1 ≤ f k ∧ f k + 1 ≤ k.2 := by
    intro k hk
    obtain ⟨hk,h1,h2⟩ := mem_filter.mp hk
    have hlt := β.lt k hk
    have g1 : k.1 < n+2 := by
      apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      have : (2:ℝ)^(n+2) = 2*2^(n+1) := by
        rw [show n+2 = (n+1)+1 by ring,zpow_add_one₀ (by norm_num) (n+1)]; ring
      rw [this]
      unfold tl at h1
      linarith
    have g2 : n ≤ k.2+1 := by
      apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      rw [zpow_add_one₀ (by norm_num)]
      unfold tr at h2
      linarith
    refine ⟨mem_Icc.mpr ⟨le_max_right _ _,?_⟩,le_max_left _ _,?_⟩
    · change max k.1 (n-2) ≤ n+1; omega
    · change max k.1 (n-2) + 1 ≤ k.2; omega
  have inj : Set.InjOn f (β.K.filter (fun k => tl k/2 ≤ r ∧ r ≤ 2*tr k)) := by
    intro k hk k' hk' he
    obtain ⟨_,a1,a2⟩ := key k hk
    obtain ⟨_,b1,b2⟩ := key k' hk'
    by_contra hne
    rcases β.dis k (mem_filter.mp hk).1 k' (mem_filter.mp hk').1 hne with h|h <;> omega
  unfold num
  have := card_le_card_of_injOn f (fun k hk => (key k hk).1) inj
  rw [Int.card_Icc] at this
  have h4 : (n+1+1-(n-2)).toNat = 4 := by
    rw [show n+1+1-(n-2) = 4 by ring]; rfl
  rw [h4] at this
  exact_mod_cast this

/-- a crossing over a bin is seen in the endpoint heights -/
lemma cross_cr {a0 b0 : ℝ} (h : a0 < b0) {l g : Graph} (hne : l ≠ g) {t u x : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (h1 : ab a0 b0 t ≤ x) (h2 : x ≤ ab a0 b0 u) (he : height l x = height g x) :
    (height l a0 < height g a0 ∧ height g b0 < height l b0 ∧
      t*(height l b0 - height g b0) ≤ height g a0 - height l a0 ∧
      height g a0 - height l a0 ≤ u*(height l b0 - height g b0)) ∨
    (height g a0 < height l a0 ∧ height l b0 < height g b0 ∧
      t*(height g b0 - height l b0) ≤ height l a0 - height g a0 ∧
      height l a0 - height g a0 ≤ u*(height g b0 - height l b0)) := by
  have hu : 0 < u := ht.trans_le htu
  unfold ab at h1 h2
  rw [div_le_iff₀ (by linarith)] at h1
  rw [le_div_iff₀ (by linarith)] at h2
  -- t (b0 - x) ≤ x - a0 ≤ u (b0 - x)
  have k1 : t*(b0-x) ≤ x-a0 := by linarith
  have k2 : x-a0 ≤ u*(b0-x) := by linarith
  have k3 : 0 < b0-x := by
    by_contra! hc
    have : u*(b0-x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le hc
    linarith
  have k4 : 0 < x-a0 := lt_of_lt_of_le (mul_pos ht k3) k1
  let m := l.1-g.1
  have hm : m ≠ 0 := by
    intro h0
    apply hne
    have e1 : l.1 = g.1 := sub_eq_zero.mp h0
    apply Prod.ext e1
    unfold height at he
    rw [e1] at he
    linarith
  have ea : height g a0 - height l a0 = m*(x-a0) := by unfold height at *; unfold m; linarith
  have eb : height l b0 - height g b0 = m*(b0-x) := by unfold height at *; unfold m; linarith
  rcases lt_or_gt_of_ne hm with hm|hm
  · right
    have hm' : 0 < -m := by linarith
    have p1 := mul_pos hm' k3
    have p2 := mul_pos hm' k4
    have p3 := mul_le_mul_of_nonneg_left k1 hm'.le
    have p4 := mul_le_mul_of_nonneg_left k2 hm'.le
    refine ⟨by linarith,by linarith,?_,?_⟩
    · have : height g b0 - height l b0 = -m*(b0-x) := by linarith
      rw [this]; linarith
    · have : height g b0 - height l b0 = -m*(b0-x) := by linarith
      rw [this]; linarith
  · left
    have p1 := mul_pos hm k3
    have p2 := mul_pos hm k4
    have p3 := mul_le_mul_of_nonneg_left k1 hm.le
    have p4 := mul_le_mul_of_nonneg_left k2 hm.le
    refine ⟨by linarith,by linarith,?_,?_⟩
    · rw [eb]; linarith
    · rw [eb]; linarith

abbrev Lbl := Bin × Label
def lab {d : ℕ} (F : Bin → Pal d → Finset Graph) (W : Bin → Pal d → Finset Plane) (bn : Plane → Bin)
    (c : Pal d) (u : Plane) : Lbl := (bn u,block (graphCuts (F (bn u) c)) (W (bn u) c) u)

structure Lay {PS : Finset Plane} {a0 b0 : ℝ} (β : Bins PS a0 b0) (E : Finset Edge) (d M : ℕ)
    (T Bq Dx : ℝ) where
  ex : Bin → Edge → Prop
  col : Bin → Edge → Pal d
  F : Bin → Pal d → Finset Graph
  W : Bin → Pal d → Finset Plane
  Q : Finset Plane
  bad : Edge → Prop
  cost : num Q ≤ Bq
  exc : ∀ e, num (β.K.filter fun k => ex k e) ≤ Dx
  small : ∀ c u, (PS.filter fun p => lab F W β.bn c p = lab F W β.bn c u).card ≤ M
  cover : ∀ e ∈ E, ¬bad e → ∀ j, ∀ S ⊆ PS, (∀ u ∈ S, ¬ex (β.bn u) e ∧
      fails (F (β.bn u) (col (β.bn u) e)) Q j e.1 e.2 u) →
    num (S.image fun u => lab F W β.bn (col (β.bn u) e) u) ≤ T

/-- number of sampled lines of the right class hitting the base in the bin -/
def Xe {PS : Finset Plane} {a0 b0 : ℝ} {d : ℕ} (β : Bins PS a0 b0) (ex : Bin → Edge → Prop)
    (col : Bin → Edge → Pal d) (F : Bin → Pal d → Finset Graph) (e : Edge) : ℝ :=
  ∑ k ∈ β.K, if ex k e then 0 else
    num ((F k (col k e)).filter (hits e.1 e.2 (ab a0 b0 (tl k)) (ab a0 b0 (tr k))))
def Ve {PS : Finset Plane} {a0 b0 : ℝ} {d : ℕ} (β : Bins PS a0 b0) (ex : Bin → Edge → Prop)
    (col : Bin → Edge → Pal d) (F : Bin → Pal d → Finset Graph) (W : Bin → Pal d → Finset Plane) (e : Edge) : ℝ :=
  ∑ k ∈ β.K, if ex k e then 0 else num ((W k (col k e)).filter (passes (F k (col k e)) e))

/-- pairs of independent draws rarely cross inside a bin in the same colour -/
lemma cross_mass {PS : Finset Plane} {a0 b0 : ℝ} (β : Bins PS a0 b0) (E : Finset Edge) (d B : ℕ) (hB : 1 ≤ B)
    (w : Edge → ℝ) (hw : ∀ e, 0 < w e) :
    ∃ (ex : Bin → Edge → Prop) (col : Bin → Edge → Pal d),
      (∀ e, num (β.K.filter fun k => ex k e) ≤ 4*(2^d-1)*((B:ℝ)-1)^2) ∧
      let a := fun e : Edge => height (line e.1 e.2) a0
      let b := fun e : Edge => height (line e.1 e.2) b0
      ∑ e ∈ E, w e*∑ f ∈ E, w f*num (β.K.filter fun k => ¬ex k e ∧ ¬ex k f ∧ col k f = col k e ∧
        (cr a b (tl k) (tr k) f e ∨ cr a b (tl k) (tr k) e f)) ≤ (8*(2/B)^d)*(∑ e ∈ E, w e)^2 := by
  let a := fun e : Edge => height (line e.1 e.2) a0
  let b := fun e : Edge => height (line e.1 e.2) b0
  obtain ⟨ex,col,sh,h1,h2,h3⟩ := color β.K tl tr (fun k _ => tl_pos k) (fun k _ => tr_pos k) β.four a b w
    (fun e => (hw e).le) B hB d E
  refine ⟨ex,col,h1,?_⟩
  intro a' b'
  let φ : Edge → Edge → ℝ := fun f e => num (β.K.filter fun k => ¬ex k e ∧ ¬ex k f ∧ col k f = col k e ∧
        (cr a b (tl k) (tr k) f e ∨ cr a b (tl k) (tr k) e f))
  have h4 : ∀ e ∈ E, ∀ f ∈ E, φ f e ≤ 4*((if sh f e then 1 else 0) + if sh e f then 1 else 0) := by
    intro e he f hf
    have hle : φ f e ≤ 4 := by
      refine le_trans (nmono ?_) (β.four ((a f-a e)/(b e-b f)))
      intro k hk
      obtain ⟨hk,_,_,_,hc⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hk,?_⟩
      have t0 := tl_pos k
      have u0 := tr_pos k
      rcases hc with ⟨c1,c2,c3,c4⟩|⟨c1,c2,c3,c4⟩
      · have e1 : (a f-a e)/(b e-b f) = (a e-a f)/(b f-b e) := by rw [← neg_div_neg_eq]; ring_nf
        have p : 0 < b f-b e := by linarith
        rw [e1,le_div_iff₀ p,div_le_iff₀ p]
        have := mul_pos t0 p
        have := mul_pos u0 p
        constructor <;> linarith
      · have p : 0 < b e-b f := by linarith
        rw [le_div_iff₀ p,div_le_iff₀ p]
        have := mul_pos t0 p
        have := mul_pos u0 p
        constructor <;> linarith
    by_cases hs1 : sh f e
    · simp only [hs1,if_true]
      split <;> linarith
    by_cases hs2 : sh e f
    · simp only [hs2,if_true]
      split <;> linarith
    have : φ f e = 0 := by
      change num (β.K.filter _) = 0
      rw [filter_false_of_mem]
      · simp [num]
      · rintro k hk ⟨c1,c2,c3,c4|c4⟩
        · exact hs1 (h2 k hk f hf e he c2 c1 c3 c4)
        · exact hs2 (h2 k hk e he f hf c1 c2 c3.symm c4)
    rw [this]; simp [hs1,hs2]
  calc
    _ ≤ ∑ e ∈ E, w e*∑ f ∈ E, w f*(4*((if sh f e then 1 else 0) + if sh e f then 1 else 0)) := by
      apply sum_le_sum; intro e he
      apply mul_le_mul_of_nonneg_left _ (hw e).le
      apply sum_le_sum; intro f hf
      exact mul_le_mul_of_nonneg_left (h4 e he f hf) (hw f).le
    _ = 4*(pairs w E sh + pairs w E sh) := by
      have q1 : pairs w E sh = ∑ e ∈ E, ∑ f ∈ E, if sh f e then w e*w f else 0 := by
        unfold pairs; rw [sum_comm]
        exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by split <;> ring
      nth_rw 1 [q1]
      unfold pairs
      rw [← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_add_distrib,mul_sum,mul_sum]
      refine sum_congr rfl fun f _ => ?_
      split <;> split <;> ring
    _ ≤ _ := by unfold ms at h3; linarith

end
end P.Lay

-- ===== Lay2 =====
namespace P.Lay
open Classical Finset P P.Col P.Gate P.Samp
noncomputable section
set_option linter.all false
set_option maxHeartbeats 2000000

theorem lay_exists {PS : Finset Plane} (hx : Xsep PS) {a0 b0 : ℝ} (hab : a0 < b0) (β : Bins PS a0 b0)
    (E : Finset Edge) (hE : E.Nonempty) (d B M s : ℕ) (hB : 1 ≤ B) (hs : 1 ≤ s) (N H A : ℝ) (hM : 0 < M)
    (hN : num PS ≤ M*N) (hH : H = Fintype.card (Pal d))
    (hA : A = (s+1)*(s*(8*(2/B)^d)) + 3*(H*N)) (w : Edge → ℝ) (hw : ∀ e, 0 < w e) :
    ∃ L : Lay β E d M (num β.K + 5*A/(s+1)) (num β.K*H*(2*s^2+2*s)+4*A) (4*(2^d-1)*((B:ℝ)-1)^2),
      ∑ e ∈ E with L.bad e, w e ≤ 0.4*∑ e ∈ E, w e := by
  letI : Nonempty ↥E := hE.to_subtype
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hH0 : 0 ≤ H := by rw [hH]; exact Nat.cast_nonneg _
  have hN0 : 0 ≤ N := by
    by_contra! h
    have : (M:ℝ)*N < 0 := mul_neg_of_pos_of_neg hM' h
    linarith [nnonneg PS]
  have hA0 : 0 < A := by
    rw [hA]
    have : 0 < ((s:ℝ)+1)*(s*(8*(2/B)^d)) := by positivity
    have : 0 ≤ 3*(H*N) := by positivity
    linarith
  obtain ⟨ex,col,h1,h2⟩ := cross_mass β E d B hB w hw
  dsimp only at h2
  let a := fun e : Edge => height (line e.1 e.2) a0
  let b := fun e : Edge => height (line e.1 e.2) b0
  let W0 := ∑ e ∈ E, w e
  have hW0 : 0 < W0 := sum_pos (fun e _ => hw e) hE
  obtain ⟨cls,hcls⟩ : ∃ cls : Bin → Pal d → Edge → Prop, ∀ k c e, cls k c e ↔ ¬ex k e ∧ col k e = c :=
    ⟨_,fun _ _ _ => Iff.rfl⟩
  let φ : Edge → Edge → ℝ := fun f e => num (β.K.filter fun k => ¬ex k e ∧ ¬ex k f ∧ col k f = col k e ∧
        (cr a b (tl k) (tr k) f e ∨ cr a b (tl k) (tr k) e f))
  let S : Finset (Plane × Pal d) := PS ×ˢ univ
  let G : Plane × Pal d → ↥E → Prop := fun i e => cls (β.bn i.1) i.2 e.1
  let gap : Plane → Edge → Edge → Prop := fun u e f =>
    openGap (u 1) (height (line e.1 e.2) (u 0)) (height (line f.1 f.2) (u 0))
  let Φ : Plane × Pal d → ↥E → ↥E → Prop := fun i e f => cls (β.bn i.1) i.2 f.1 → gap i.1 e.1 f.1
  obtain ⟨T,hT⟩ := draw s (fun e : ↥E => w e.1) (fun e => hw e.1) S G Φ
    (fun i _ R => two_class (fun e : ↥E => cls (β.bn i.1) i.2 e.1)
      (fun e : ↥E => height (line e.1.1 e.1.2) (i.1 0)) (i.1 1) R)
    (fun f e => φ f.1 e.1) (8*(2/B)^d) (M*(s+1)) (by positivity) (by
      have e1 : ∀ e : ↥E, ∑ f : ↥E, w f.1*φ f.1 e.1 = ∑ f ∈ E, w f*φ f e.1 := fun e =>
        sum_coe_sort E (fun f => w f*φ f e.1)
      simp only [e1]
      rw [sum_coe_sort E (fun e => w e*∑ f ∈ E, w f*φ f e),sum_coe_sort E w]
      exact h2)
  rw [sum_coe_sort E w,sum_coe_sort E (fun e => w e*∑ k, φ (T k).1 e)] at hT
  let F : Bin → Pal d → Finset Graph := fun k c =>
    (univ.filter fun i : Fin s => cls k c (T i).1).image fun i => line (T i).1.1 (T i).1.2
  have hFs : ∀ k c, num (F k c) ≤ s := fun k c => (nimage _ _).trans
    ((nmono (filter_subset _ _)).trans (by simp [num]))
  -- crossings
  have hX : ∀ e ∈ E, Xe β ex col F e ≤ ∑ i, φ (T i).1 e := by
    intro e he
    obtain ⟨p,hp⟩ : ∃ p : Bin → Fin s → Prop, ∀ k i, p k i ↔ (¬ex k e ∧ ¬ex k (T i).1 ∧ col k (T i).1 = col k e ∧
        (cr a b (tl k) (tr k) (T i).1 e ∨ cr a b (tl k) (tr k) e (T i).1)) := ⟨_,fun _ _ => Iff.rfl⟩
    have e0 : ∑ i, φ (T i).1 e = ∑ i, num (β.K.filter fun k => p k i) :=
      sum_congr rfl fun i _ => congrArg num (filter_congr fun k _ => (hp k i).symm)
    rw [e0,← incidence β.K (univ : Finset (Fin s)) p]
    apply sum_le_sum
    intro k hk
    split
    · exact nnonneg _
    rename_i hex
    refine le_trans (nmono (t := (univ.filter (p k)).image fun i => line (T i).1.1 (T i).1.2) ?_) (nimage _ _)
    intro l hl
    obtain ⟨hl,hne,x,x1,x2,hx'⟩ := mem_filter.mp hl
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    have hi' := (hcls _ _ _).mp (mem_filter.mp hi).2
    refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(hp _ _).mpr ⟨hex,hi'.1,hi'.2,?_⟩⟩,rfl⟩
    have htu : tl k ≤ tr k := by
      unfold tl tr
      exact zpow_le_zpow_right₀ (by norm_num) (β.lt k hk).le
    exact cross_cr hab hne (tl_pos k) htu x1 x2 hx'
  -- walls
  let PK : Bin → Finset Plane := fun k => PS.filter fun u => β.bn u = k
  let ps : Bin → Pal d → Plane → ℝ := fun k c u =>
    ∑ e ∈ E, w e*(if cls k c e ∧ passes (F k c) e u then 1 else 0)
  let cst : Bin → Pal d → Plane → ℝ := fun k c u => (s+1)*ps k c u + W0
  choose r hr hsum using fun x : Bin × Pal d => choose_walls (PK x.1) (graphCuts (F x.1 x.2)) M hM (cst x.1 x.2)
  let W : Bin → Pal d → Finset Plane := fun k c => walls (PK k) (graphCuts (F k c)) M (r (k,c))
  let KC : Finset (Bin × Pal d) := β.K ×ˢ univ
  let v := ∑ i ∈ S, ∑ e : ↥E, w e.1*bi (G i e ∧ ∀ k, Φ i e (T k))
  have hv : v = ∑ x ∈ KC, ∑ u ∈ PK x.1, ps x.1 x.2 u := by
    have e1 : ∀ i ∈ S, (∑ e : ↥E, w e.1*bi (G i e ∧ ∀ k, Φ i e (T k))) =
        ps (β.bn i.1) i.2 i.1 := by
      intro i _
      unfold ps
      rw [← sum_coe_sort E]
      apply sum_congr rfl
      intro e _
      congr 1
      have : (G i e ∧ ∀ k, Φ i e (T k)) ↔ (cls (β.bn i.1) i.2 e.1 ∧ passes (F (β.bn i.1) i.2) e.1 i.1) := by
        refine and_congr Iff.rfl ⟨?_,?_⟩
        · intro h l hl
          obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
          exact h k (mem_filter.mp hk).2
        · intro h k hk
          exact h _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩)
      unfold bi
      by_cases hh : (cls (β.bn i.1) i.2 e.1 ∧ passes (F (β.bn i.1) i.2) e.1 i.1)
      · rw [if_pos hh,if_pos (this.mpr hh)]
      · rw [if_neg hh,if_neg (fun h => hh (this.mp h))]
    unfold v
    rw [sum_congr rfl e1]
    unfold S KC
    rw [sum_product,sum_product]
    have e2 : ∀ k ∈ β.K, (∑ c, ∑ u ∈ PK k, ps k c u) = ∑ u ∈ PK k, ∑ c, ps (β.bn u) c u := by
      intro k _
      rw [sum_comm]
      apply sum_congr rfl
      intro u hu
      rw [(mem_filter.mp hu).2]
    rw [sum_congr rfl e2]
    exact (sum_fiberwise_of_maps_to (fun u hu => (β.mem u hu).1) (fun u => ∑ c, ps (β.bn u) c u)).symm
  let nw := ∑ x ∈ KC, num (W x.1 x.2)
  have cardS : ∑ x ∈ KC, num (PK x.1) = num PS*H := by
    unfold KC
    rw [sum_product]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_sum,← hH]
    have : ∑ k ∈ β.K, num (PK k) = num PS := by
      simpa [num] using sum_fiberwise_of_maps_to (fun u hu => (β.mem u hu).1) (fun _ : Plane => (1:ℝ))
    rw [this]; ring
  have hVV : ∑ x ∈ KC, ∑ u ∈ W x.1 x.2, ps x.1 x.2 u = ∑ e ∈ E, w e*Ve β ex col F W e := by
    unfold KC
    rw [sum_product]
    unfold ps Ve
    simp_rw [mul_sum]
    rw [sum_comm (s := E)]
    apply sum_congr rfl
    intro k _
    have : ∀ c, ∑ u ∈ W k c, ∑ e ∈ E, w e*(if cls k c e ∧ passes (F k c) e u then (1:ℝ) else 0) =
        ∑ e ∈ E, w e*(if cls k c e then num ((W k c).filter (passes (F k c) e)) else 0) := by
      intro c
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← mul_sum]
      congr 1
      by_cases h : cls k c e
      · simp only [h,true_and,if_true]; exact (nfilter _ _).symm
      · simp [h]
    simp only [this]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← mul_sum]
    congr 1
    by_cases h : ex k e
    · rw [if_pos h]
      apply sum_eq_zero
      intro c _
      rw [if_neg]
      intro h'
      exact ((hcls _ _ _).mp h').1 h
    · rw [if_neg h,sum_eq_single (col k e)]
      · rw [if_pos ((hcls _ _ _).mpr ⟨h,rfl⟩)]
      · intro c _ hc
        rw [if_neg]
        intro h'
        exact hc ((hcls _ _ _).mp h').2.symm
      · intro h; exact (h (mem_univ _)).elim
  have tot : M*((s+1)*(∑ e ∈ E, w e*Ve β ex col F W e) + W0*nw) ≤ (s+1)*v + num PS*H*W0 := by
    have e1 := sum_le_sum (fun x (_ : x ∈ KC) => hsum x)
    have e2 : ∑ x ∈ KC, (M:ℝ)*∑ u ∈ walls (PK x.1) (graphCuts (F x.1 x.2)) M (r x), cst x.1 x.2 u =
        M*((s+1)*(∑ e ∈ E, w e*Ve β ex col F W e) + W0*nw) := by
      rw [← hVV,← mul_sum]
      congr 1
      unfold nw cst
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      change _ + num (W x.1 x.2)*W0 = _
      ring
    have e3 : ∑ x ∈ KC, ∑ u ∈ PK x.1, cst x.1 x.2 u = (s+1)*v + num PS*H*W0 := by
      rw [hv,← cardS]
      unfold cst
      rw [mul_sum,sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      rfl
    rw [e2,e3] at e1
    exact e1
  have cS : num S = num PS*H := by
    unfold S
    rw [nprod,hH]
    congr 1
  have fin : (s+1)*(∑ e ∈ E, w e*Xe β ex col F e + ∑ e ∈ E, w e*Ve β ex col F W e) + W0*nw ≤ A*W0 := by
    apply le_of_mul_le_mul_left _ hM'
    have e1 : ∑ e ∈ E, w e*Xe β ex col F e ≤ ∑ e ∈ E, w e*∑ k, φ (T k).1 e :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hX e he) (hw e).le
    have e2 := mul_le_mul_of_nonneg_left e1 (show (0:ℝ) ≤ M*(s+1) by positivity)
    rw [cS] at hT
    change _ + (s+1)*v ≤ _ at hT
    have e3 : num PS*H*W0 ≤ M*N*H*W0 := by gcongr
    rw [hA]
    change _ ≤ _*W0 at hT
    nlinarith only [e2,hT,tot,e3]
  have hXn : ∀ e, 0 ≤ Xe β ex col F e := fun e => sum_nonneg fun k _ => by
    split
    · exact le_rfl
    · exact nnonneg _
  have hVn : ∀ e, 0 ≤ Ve β ex col F W e := fun e => sum_nonneg fun k _ => by
    split
    · exact le_rfl
    · exact nnonneg _
  have hnw : nw ≤ A := by
    apply le_of_mul_le_mul_left _ hW0
    have : 0 ≤ (s+1)*(∑ e ∈ E, w e*Xe β ex col F e + ∑ e ∈ E, w e*Ve β ex col F W e) := by
      apply mul_nonneg (by positivity)
      apply add_nonneg <;> exact sum_nonneg fun e _ => mul_nonneg (hw e).le (by first | exact hXn e | exact hVn e)
    linarith
  -- gates
  choose Qk hQ1 hQ2 using fun x : Bin × Pal d =>
    gate (F x.1 x.2) (W x.1 x.2) (ab a0 b0 (tl x.1)) (ab a0 b0 (tr x.1))
  let Q := KC.biUnion Qk
  refine ⟨⟨ex,col,F,W,Q,fun e => 2.5*A/(s+1) ≤ Xe β ex col F e + Ve β ex col F W e,?_,h1,?_,?_⟩,?_⟩
  · refine (nbiUnion _ _).trans ((sum_le_sum fun x _ => hQ1 x).trans ?_)
    have e1 : ∀ x ∈ KC, 2*num (F x.1 x.2)^2+4*num (W x.1 x.2)+2*num (F x.1 x.2) ≤
        (2*s^2+2*s) + 4*num (W x.1 x.2) := by
      intro x _
      have := pow_le_pow_left₀ (nnonneg _) (hFs x.1 x.2) 2
      have := hFs x.1 x.2
      linarith
    refine (sum_le_sum e1).trans ?_
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    have e2 : (KC.card:ℝ) = num β.K*H := by
      unfold KC num; rw [card_product,hH]; push_cast; rfl
    rw [e2]
    change _ + 4*nw ≤ _
    linarith
  · intro c u
    refine le_trans (card_le_card ?_) (block_small (P := PK (β.bn u)) (hx.sub (filter_subset _ _))
      (graphCuts (F (β.bn u) c)) (hr (β.bn u,c)) u)
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have he1 : β.bn p = β.bn u := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    simp only [lab] at he2
    rw [he1] at he2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,he1⟩,he2⟩
  · intro e he hbad j S' hS' hf
    push Not at hbad
    let SK : Bin → Finset Plane := fun k => S'.filter fun u => β.bn u = k
    have hsub : (S'.image fun u => lab F W β.bn (col (β.bn u) e) u) ⊆ β.K.biUnion fun k =>
        ((SK k).image (block (graphCuts (F k (col k e))) (W k (col k e)))).image fun z => (k,z) := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨β.bn u,(β.mem u (hS' hu)).1,mem_image.mpr
        ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hu,rfl⟩),rfl⟩⟩
    refine (nmono hsub).trans ((nbiUnion _ _).trans ?_)
    have each : ∀ k ∈ β.K, num (((SK k).image (block (graphCuts (F k (col k e))) (W k (col k e)))).image
        fun z => (k,z)) ≤ 1 + 2*((if ex k e then 0 else
          num ((F k (col k e)).filter (hits e.1 e.2 (ab a0 b0 (tl k)) (ab a0 b0 (tr k)))))) +
          (if ex k e then 0 else num ((W k (col k e)).filter (passes (F k (col k e)) e))) := by
      intro k hk
      refine (nimage _ _).trans ?_
      by_cases hex : ex k e
      · have : SK k = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro u hu hk'
          exact (hf u hu).1 (hk' ▸ hex)
        rw [this,if_pos hex,if_pos hex]; simp [num]
      · rw [if_neg hex,if_neg hex]
        have := hQ2 (k,col k e) e.1 e.2 j (SK k) (by
          intro u hu
          obtain ⟨hu,hk'⟩ := mem_filter.mp hu
          obtain ⟨_,h3⟩ := hf u hu
          obtain ⟨_,m1,m2⟩ := β.mem u (hS' hu)
          rw [hk'] at h3 m1 m2
          refine ⟨⟨?_,h3.2⟩,m1,m2⟩
          obtain ⟨C,c1,c2,c3⟩ := h3.1
          exact ⟨C,c1,fun z hz => c2 z (mem_biUnion.mpr ⟨(k,col k e),mem_product.mpr ⟨hk,mem_univ _⟩,hz⟩),c3⟩)
        linarith
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
    change num β.K + 2*Xe β ex col F e + Ve β ex col F W e ≤ _
    have e1 : 5*A/(s+1) = 2*(2.5*A/(s+1)) := by ring
    rw [e1]
    linarith [hVn e]
  · -- weighted Markov
    let θ := 2.5*A/((s:ℝ)+1)
    have hθ : 0 < θ := by positivity
    apply le_of_mul_le_mul_right _ hθ
    have e1 : (∑ e ∈ E with θ ≤ Xe β ex col F e + Ve β ex col F W e, w e)*θ ≤
        ∑ e ∈ E, w e*(Xe β ex col F e + Ve β ex col F W e) := by
      rw [sum_mul]
      refine (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (mem_filter.mp he).2 (hw e).le).trans
        (sum_sub (filter_subset _ _) fun e _ => mul_nonneg (hw e).le (add_nonneg (hXn e) (hVn e)))
    refine e1.trans ?_
    have hnw0 : 0 ≤ W0*nw := mul_nonneg hW0.le (sum_nonneg fun _ _ => nnonneg _)
    have e2 : 0.4*W0*θ = A*W0/(s+1) := by unfold θ; ring
    change _ ≤ 0.4*W0*θ
    rw [e2,le_div_iff₀ (by positivity)]
    simp only [mul_add,sum_add_distrib]
    linarith

end
end P.Lay

-- ===== MkBins =====
namespace P.Lay
open Classical Finset P P.Walk
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

def rat (a0 b0 x : ℝ) : ℝ := (x-a0)/(b0-x)
def she (a0 b0 : ℝ) (u : Plane) : ℤ := Int.log 2 (rat a0 b0 (u 0))

lemma rat_pos {a0 b0 x : ℝ} (h1 : a0 < x) (h2 : x < b0) : 0 < rat a0 b0 x :=
  div_pos (by linarith) (by linarith)
lemma rat_mono {a0 b0 x y : ℝ} (h1 : a0 < x) (hxy : x ≤ y) (h2 : y < b0) : rat a0 b0 x ≤ rat a0 b0 y := by
  unfold rat
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
lemma she_mono {a0 b0 : ℝ} {u v : Plane} (h1 : a0 < u 0) (hxy : u 0 ≤ v 0) (h2 : v 0 < b0) :
    she a0 b0 u ≤ she a0 b0 v :=
  Int.log_mono_right (rat_pos h1 (hxy.trans_lt h2)) (rat_mono h1 hxy h2)
lemma ab_le {a0 b0 s x : ℝ} (hs : 0 < s) (h1 : a0 < x) (h2 : x < b0) (h : s ≤ rat a0 b0 x) : ab a0 b0 s ≤ x := by
  unfold rat at h; unfold ab
  rw [le_div_iff₀ (by linarith)] at h
  rw [div_le_iff₀ (by linarith)]
  linarith
lemma le_ab {a0 b0 s x : ℝ} (hs : 0 < s) (h1 : a0 < x) (h2 : x < b0) (h : rat a0 b0 x ≤ s) : x ≤ ab a0 b0 s := by
  unfold rat at h; unfold ab
  rw [div_le_iff₀ (by linarith)] at h
  rw [le_div_iff₀ (by linarith)]
  linarith
lemma she_spec {a0 b0 : ℝ} {u : Plane} (h1 : a0 < u 0) (h2 : u 0 < b0) :
    (2:ℝ)^(she a0 b0 u) ≤ rat a0 b0 (u 0) ∧ rat a0 b0 (u 0) < (2:ℝ)^(she a0 b0 u+1) := by
  have h := rat_pos h1 h2
  constructor
  · have := Int.zpow_log_le_self (b := 2) (by norm_num) h
    exact_mod_cast this
  · have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (rat a0 b0 (u 0))
    exact_mod_cast this

/-- a shell [2^n,2^(n+1)] has bounded distortion at both ends of the strip -/
lemma shell_ab {a0 b0 : ℝ} (hab : a0 < b0) {t : ℝ} (ht : 0 < t) :
    a0 < ab a0 b0 t ∧ ab a0 b0 t < ab a0 b0 (2*t) ∧ ab a0 b0 (2*t) < b0 ∧
      ab a0 b0 (2*t)-a0 ≤ 2*(ab a0 b0 t-a0) ∧ b0-ab a0 b0 t ≤ 2*(b0-ab a0 b0 (2*t)) := by
  have p1 : 0 < 1+t := by linarith
  have p2 : 0 < 1+2*t := by linarith
  have h : 0 < b0-a0 := by linarith
  have e1 : ab a0 b0 t - a0 = t*(b0-a0)/(1+t) := by unfold ab; field_simp; ring
  have e2 : ab a0 b0 (2*t) - a0 = 2*t*(b0-a0)/(1+2*t) := by unfold ab; field_simp; ring
  have e3 : b0 - ab a0 b0 t = (b0-a0)/(1+t) := by unfold ab; field_simp; ring
  have e4 : b0 - ab a0 b0 (2*t) = (b0-a0)/(1+2*t) := by unfold ab; field_simp; ring
  refine ⟨?_,?_,?_,?_,?_⟩
  · have : 0 < t*(b0-a0)/(1+t) := by positivity
    linarith
  · have : (b0-a0)/(1+2*t) < (b0-a0)/(1+t) := by
      apply div_lt_div_of_pos_left h p1; linarith
    linarith
  · have : 0 < (b0-a0)/(1+2*t) := by positivity
    linarith
  · rw [e1,e2]
    rw [show 2*(t*(b0-a0)/(1+t)) = 2*t*(b0-a0)/(1+t) by ring]
    apply div_le_div_of_nonneg_left (by positivity) p1; linarith
  · rw [e3,e4,show 2*((b0-a0)/(1+2*t)) = 2*(b0-a0)/(1+2*t) by ring]
    rw [div_le_div_iff₀ p1 p2]
    nlinarith

/-- bins adapted to a monotone cell index τ with values below G -/
theorem mk_bins (PS : Finset Plane) {a0 b0 : ℝ} (hin : ∀ u ∈ PS, a0 < u 0 ∧ u 0 < b0)
    (τ : Plane → ℕ) (hτ : ∀ u v : Plane, u 0 ≤ v 0 → τ u ≤ τ v) (G : ℕ) (hG : ∀ u ∈ PS, τ u < G) :
    ∃ β : Bins PS a0 b0, num β.K ≤ 2*G ∧ ∀ k ∈ β.K, k.2 = k.1+1 ∨
      ∃ c, ∀ u ∈ PS, β.bn u = k → τ u = c := by
  let σ := she a0 b0
  have hσ : ∀ u ∈ PS, ∀ v ∈ PS, u 0 ≤ v 0 → σ u ≤ σ v := fun u hu v hv h =>
    she_mono (hin u hu).1 h (hin v hv).2
  have ord : ∀ u ∈ PS, ∀ v ∈ PS, τ u < τ v → u 0 < v 0 := by
    intro u _ v _ h
    by_contra! h'
    exact absurd (hτ v u h') (not_le.mpr h)
  have ord2 : ∀ u ∈ PS, ∀ v ∈ PS, σ u < σ v → u 0 < v 0 := by
    intro u hu v hv h
    by_contra! h'
    exact absurd (hσ v hv u hu h') (not_le.mpr h)
  let spec : ℤ → Prop := fun n => ∃ u ∈ PS, ∃ v ∈ PS, σ u = n ∧ σ v = n ∧ τ u ≠ τ v
  let R := PS.filter fun u => ¬spec (σ u)
  have hlo : ∀ c, ∃ z : ℤ, (∀ u ∈ R, τ u = c → z ≤ σ u) ∧ ((∃ u ∈ R, τ u = c) → ∃ u ∈ R, τ u = c ∧ σ u = z) := by
    intro c
    by_cases h : (R.filter fun u => τ u = c).Nonempty
    · obtain ⟨u,hu,hm⟩ := exists_min_image _ σ h
      obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
      exact ⟨σ u,fun v hv hv' => hm v (mem_filter.mpr ⟨hv,hv'⟩),fun _ => ⟨u,hu1,hu2,rfl⟩⟩
    · exact ⟨0,fun u hu hu' => (h ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩).elim,
        fun ⟨u,hu,hu'⟩ => (h ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩).elim⟩
  have hhi : ∀ c, ∃ z : ℤ, (∀ u ∈ R, τ u = c → σ u ≤ z) ∧ ((∃ u ∈ R, τ u = c) → ∃ u ∈ R, τ u = c ∧ σ u = z) := by
    intro c
    by_cases h : (R.filter fun u => τ u = c).Nonempty
    · obtain ⟨u,hu,hm⟩ := exists_max_image _ σ h
      obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
      exact ⟨σ u,fun v hv hv' => hm v (mem_filter.mpr ⟨hv,hv'⟩),fun _ => ⟨u,hu1,hu2,rfl⟩⟩
    · exact ⟨0,fun u hu hu' => (h ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩).elim,
        fun ⟨u,hu,hu'⟩ => (h ⟨u,mem_filter.mpr ⟨hu,hu'⟩⟩).elim⟩
  choose lo lo1 lo2 using hlo
  choose hi hi1 hi2 using hhi
  let bn : Plane → Bin := fun u => if spec (σ u) then (σ u,σ u+1) else (lo (τ u),hi (τ u)+1)
  have b1 : ∀ u, spec (σ u) → bn u = (σ u,σ u+1) := fun u h => if_pos h
  have b2 : ∀ u, ¬spec (σ u) → bn u = (lo (τ u),hi (τ u)+1) := fun u h => if_neg h
  have inR : ∀ u ∈ PS, ¬spec (σ u) → u ∈ R := fun u hu h => mem_filter.mpr ⟨hu,h⟩
  -- points of one regular cell class fill an interval of shells of that cell only
  have fill : ∀ c, ∀ u ∈ R, τ u = c → ∀ v ∈ R, τ v = c → ∀ w ∈ PS, σ u ≤ σ w → σ w ≤ σ v → ¬spec (σ w) ∧ τ w = c := by
    intro c u hu hu' v hv hv' w hw h1 h2
    have hu0 := (mem_filter.mp hu).1
    have hv0 := (mem_filter.mp hv).1
    have cell : ∀ x ∈ PS, σ x = σ w → τ x = c := by
      intro x hx hxw
      rcases h1.eq_or_lt with e|e
      · by_contra hne
        exact (mem_filter.mp hu).2 ⟨u,hu0,x,hx,rfl,by rw [hxw,← e],by rw [hu']; exact fun h => hne h.symm⟩
      rcases h2.eq_or_lt with e'|e'
      · by_contra hne
        exact (mem_filter.mp hv).2 ⟨v,hv0,x,hx,rfl,by rw [hxw,e'],by rw [hv']; exact fun h => hne h.symm⟩
      have g1 := hτ u x (ord2 u hu0 x hx (by rw [hxw]; exact e)).le
      have g2 := hτ x v (ord2 x hx v hv0 (by rw [hxw]; exact e')).le
      omega
    refine ⟨?_,cell w hw rfl⟩
    rintro ⟨x,hx,y,hy,hx',hy',hne⟩
    exact hne ((cell x hx hx').trans (cell y hy hy').symm)
  have half : ∀ u ∈ PS, ∀ v ∈ PS, bn u ≠ bn v → u 0 ≤ v 0 → (bn u).2 ≤ (bn v).1 := by
    intro u hu v hv hne huv
    have hs := hσ u hu v hv huv
    have ht := hτ u v huv
    by_cases su : spec (σ u) <;> by_cases sv : spec (σ v)
    · rw [b1 u su,b1 v sv] at hne ⊢
      have : σ u ≠ σ v := fun h => hne (by rw [h])
      change σ u+1 ≤ σ v; omega
    · rw [b1 u su,b2 v sv]
      change σ u + 1 ≤ lo (τ v)
      obtain ⟨x,hx,hx',hx''⟩ := lo2 (τ v) ⟨v,inR v hv sv,rfl⟩
      by_contra! hc
      exact (fill (τ v) x hx hx' v (inR v hv sv) rfl u hu (by omega) hs).1 su
    · rw [b2 u su,b1 v sv]
      change hi (τ u) + 1 ≤ σ v
      obtain ⟨x,hx,hx',hx''⟩ := hi2 (τ u) ⟨u,inR u hu su,rfl⟩
      by_contra! hc
      exact (fill (τ u) u (inR u hu su) rfl x hx hx' v hv hs (by omega)).1 sv
    · rw [b2 u su,b2 v sv] at hne ⊢
      have hlt : τ u < τ v := ht.lt_of_ne fun h => hne (by rw [h])
      obtain ⟨x,hx,hx',hx''⟩ := hi2 (τ u) ⟨u,inR u hu su,rfl⟩
      obtain ⟨y,hy,hy',hy''⟩ := lo2 (τ v) ⟨v,inR v hv sv,rfl⟩
      change hi (τ u)+1 ≤ lo (τ v)
      have hx0 := (mem_filter.mp hx).1
      have hy0 := (mem_filter.mp hy).1
      have g := hσ x hx0 y hy0 (ord x hx0 y hy0 (by omega)).le
      have : σ x ≠ σ y := fun h => (mem_filter.mp hx).2 ⟨x,hx0,y,hy0,rfl,h.symm,by omega⟩
      omega
  refine ⟨⟨PS.image bn,bn,?_,?_,?_⟩,?_,?_⟩
  · intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    by_cases su : spec (σ u)
    · rw [b1 u su]; change σ u < σ u+1; omega
    · rw [b2 u su]
      have := lo1 _ u (inR u hu su) rfl
      have := hi1 _ u (inR u hu su) rfl
      change lo _ < hi _ + 1; omega
  · intro k hk k' hk' hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hk'
    rcases le_total (u 0) (v 0) with h|h
    · exact Or.inl (half u hu v hv hne h)
    · exact Or.inr (half v hv u hu hne.symm h)
  · intro u hu
    refine ⟨mem_image_of_mem _ hu,?_⟩
    obtain ⟨h1,h2⟩ := hin u hu
    obtain ⟨g1,g2⟩ := she_spec h1 h2
    have bd : (bn u).1 ≤ σ u ∧ σ u + 1 ≤ (bn u).2 := by
      by_cases su : spec (σ u)
      · rw [b1 u su]; exact ⟨le_rfl,le_rfl⟩
      · rw [b2 u su]
        have := lo1 _ u (inR u hu su) rfl
        have := hi1 _ u (inR u hu su) rfl
        change lo _ ≤ _ ∧ _ ≤ hi _ + 1; omega
    refine ⟨ab_le (tl_pos _) h1 h2 (le_trans ?_ g1),le_ab (tr_pos _) h1 h2 (g2.le.trans ?_)⟩
    · exact zpow_le_zpow_right₀ (by norm_num) bd.1
    · exact zpow_le_zpow_right₀ (by norm_num) bd.2
  · -- the number of bins
    let I1 := (PS.filter fun u => spec (σ u)).image bn
    let I2 := R.image bn
    have hsub : PS.image bn ⊆ I1 ∪ I2 := by
      intro k hk
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
      by_cases su : spec (σ u)
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hu,su⟩))
      · exact mem_union_right _ (mem_image_of_mem _ (inR u hu su))
    have c2 : num I2 ≤ G := by
      have : I2 ⊆ (range G).image fun c => (lo c,hi c+1) := by
        intro k hk
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
        rw [b2 u (mem_filter.mp hu).2]
        exact mem_image.mpr ⟨τ u,mem_range.mpr (hG u (mem_filter.mp hu).1),rfl⟩
      exact (nmono this).trans ((nimage _ _).trans (by simp [num]))
    have c1 : num I1 ≤ G := by
      -- smallest cell index inside the shell
      have hm : ∀ k : Bin, ∃ c : ℕ, k ∈ I1 → c < G ∧ (∃ u ∈ PS, σ u = k.1 ∧ τ u = c) ∧
          (∃ v ∈ PS, σ v = k.1 ∧ c < τ v) ∧ k = (k.1,k.1+1) := by
        intro k
        by_cases hk : k ∈ I1
        swap
        · exact ⟨0,fun h => (hk h).elim⟩
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
        obtain ⟨hw,sw⟩ := mem_filter.mp hw
        obtain ⟨u,hu,v,hv,hu',hv',hne⟩ := sw
        have e : bn w = (σ w,σ w+1) := b1 w ⟨u,hu,v,hv,hu',hv',hne⟩
        rcases lt_or_gt_of_ne hne with h|h
        · exact ⟨τ u,fun _ => by rw [e]; exact ⟨hG u hu,⟨u,hu,hu',rfl⟩,⟨v,hv,hv',h⟩,rfl⟩⟩
        · exact ⟨τ v,fun _ => by rw [e]; exact ⟨hG v hv,⟨v,hv,hv',rfl⟩,⟨u,hu,hu',h⟩,rfl⟩⟩
      choose f hf using hm
      have inj : Set.InjOn f I1 := by
        intro k hk k' hk' he
        obtain ⟨_,⟨u,hu,u1,u2⟩,⟨v,hv,v1,v2⟩,e⟩ := hf k hk
        obtain ⟨_,⟨u',hu',u1',u2'⟩,⟨v',hv',v1',v2'⟩,e'⟩ := hf k' hk'
        have : k.1 = k'.1 := by
          rcases lt_trichotomy k.1 k'.1 with h|h|h
          · have := hτ v u' (ord2 v hv u' hu' (by omega)).le
            omega
          · exact h
          · have := hτ v' u (ord2 v' hv' u hu (by omega)).le
            omega
        rw [e,e',this]
      have := card_le_card_of_injOn (t := range G) f (fun k hk => mem_coe.mpr (mem_range.mpr (hf k hk).1)) inj
      rw [card_range] at this
      unfold num; exact_mod_cast this
    exact (nmono hsub).trans ((nunion _ _).trans (by linarith))
  · intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    by_cases su : spec (σ u)
    · left; rw [b1 u su]
    right
    refine ⟨τ u,?_⟩
    intro v hv he
    change bn v = bn u at he
    by_contra hne
    by_cases sv : spec (σ v)
    · rw [b1 v sv,b2 u su] at he
      have e1 : σ v = lo (τ u) := congrArg Prod.fst he
      obtain ⟨x,hx,hx',hx''⟩ := lo2 (τ u) ⟨u,inR u hu su,rfl⟩
      exact (fill (τ u) x hx hx' x hx hx' v hv (by omega) (by omega)).1 sv
    · have e0 := he
      rw [b2 v sv,b2 u su] at e0
      have e1 : lo (τ v) = lo (τ u) := congrArg Prod.fst e0
      obtain ⟨x,hx,hx',hx''⟩ := lo2 (τ u) ⟨u,inR u hu su,rfl⟩
      obtain ⟨y,hy,hy',hy''⟩ := lo2 (τ v) ⟨v,inR v hv sv,rfl⟩
      have hx0 := (mem_filter.mp hx).1
      have hy0 := (mem_filter.mp hy).1
      exact (mem_filter.mp hx).2 ⟨x,hx0,y,hy0,rfl,by omega,by omega⟩

end
end P.Lay

-- ===== Geo =====
namespace P.Geo
open Classical Finset P P.Strict P.Walk P.Sel
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1600000

/-- all cuts at once, for a finite list of probes -/
lemma probing (Z : Finset (ℝ × ℝ)) (cuts : Finset ℝ) {a b : ℝ} (hab : a < b) (j : Bool) :
    ∃ Q : Finset Plane, num Q ≤ num Z*num cuts ∧
    ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) → ∀ p ∈ C, ∀ q ∈ C, p 0 ≤ a → b ≤ q 0 →
      ∀ z ∈ Z, ∀ u ∈ C, ∀ u' ∈ C, ∀ v v' : Plane, a ≤ u 0 → u' 0 ≤ b →
        covered a b j p q u v z → covered a b j p q u' v' z → ∀ t ∈ cuts, u 0 ≤ t → t ≤ u' 0 → False := by
  refine ⟨(Z ×ˢ cuts).image fun x => onGraph (probeLine a b j x.1) x.2,(nimage _ _).trans (nprod _ _).le,?_⟩
  intro C hc hm p hp q hq hpa hqb z hz u hu u' hu' v v' hau hub h1 h2 t ht h3 h4
  refine hm _ (mem_image.mpr ⟨(z,t),mem_product.mpr ⟨hz,ht⟩,rfl⟩) ?_
  exact ongraph_between hc (h1.mem hc hp hq hu hab hpa hqb hau (h3.trans (h4.trans hub)))
    (h2.mem hc hp hq hu' hab hpa hqb (hau.trans (h3.trans h4)) hub) h3 h4

/-- boundaries between the rank cells -/
lemma cell_cuts (P : Finset Plane) (lam D : ℕ) (hP : P.card ≤ 2^(lam+D)) :
    ∃ cuts : Finset ℝ, num cuts ≤ (2:ℝ)^D ∧ ∀ u ∈ P, ∀ u' ∈ P, sp0 P u/2^lam < sp0 P u'/2^lam →
      ∃ t ∈ cuts, u 0 ≤ t ∧ t ≤ u' 0 := by
  choose t h1 h2 using fun c : ℕ => sepL P (c*2^lam)
  have p2 : 0 < 2^lam := by positivity
  refine ⟨(range (2^D)).image t,(nimage _ _).trans (by simp [num]),?_⟩
  intro u hu u' hu' hlt
  let c := sp0 P u'/2^lam
  have hc : c < 2^D := by
    apply (Nat.div_lt_iff_lt_mul p2).mpr
    rw [mul_comm,← pow_add]
    exact (sp0_card hu').trans_le hP
  have g1 : c*2^lam ≤ sp0 P u' := Nat.div_mul_le_self _ _
  have g2 : sp0 P u < c*2^lam := (Nat.div_lt_iff_lt_mul p2).mp hlt
  exact ⟨t c,mem_image_of_mem _ (mem_range.mpr hc),h2 c u g2 ⟨u',hu',g1⟩,h1 c u' hu' g1⟩

/-- combinatorial core: from a probe family to the score bound -/
lemma score_net {P : Finset Plane} {J : ℕ} (m : Bag J) {a b : ℝ} (hab : a < b) (j : Bool) {lam D : ℕ}
    (hP : P.card ≤ 2^(lam+D)) {cap θ : ℝ} (hcap : 0 ≤ cap) (hθ : cap < θ)
    (Z : Finset (ℝ × ℝ)) :
    ∃ Q : Finset Plane, num Q ≤ num Z*(2:ℝ)^D ∧
    ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) → ∀ p ∈ C, ∀ q ∈ C, p 0 ≤ a → b ≤ q 0 →
      ∀ V : Finset (Σ _ : Plane, Fin J × Plane),
        (∀ i ∈ V, i.1 ∈ P ∧ i.1 ∈ C ∧ a ≤ i.1 0 ∧ i.1 0 ≤ b) →
        (∀ c, num (V.filter fun i => sp0 P i.1/2^lam = c) ≤ cap) →
        ∀ z ∈ Z, θ ≤ num (V.filter fun i => covered a b j p q i.1 i.2.2 z) → False := by
  obtain ⟨cuts,hc1,hc2⟩ := cell_cuts P lam D hP
  obtain ⟨Q,hQ,H⟩ := probing Z cuts hab j
  refine ⟨Q,hQ.trans (mul_le_mul_of_nonneg_left hc1 (nnonneg _)),?_⟩
  intro C hc hm p hp q hq hpa hqb V hV hcV z hz hn
  let V' := V.filter fun i => covered a b j p q i.1 i.2.2 z
  have hne : V'.Nonempty := by
    by_contra! h
    change θ ≤ num V' at hn
    rw [h] at hn; simp [num] at hn; linarith
  obtain ⟨i0,hi0⟩ := hne
  have hall : V' ⊆ V.filter fun i => sp0 P i.1/2^lam = sp0 P i0.1/2^lam := by
    intro i hi
    obtain ⟨hiV,hic⟩ := mem_filter.mp hi
    obtain ⟨hiV0,hic0⟩ := mem_filter.mp hi0
    obtain ⟨a1,a2,a3,a4⟩ := hV i hiV
    obtain ⟨b1,b2,b3,b4⟩ := hV i0 hiV0
    refine mem_filter.mpr ⟨hiV,?_⟩
    rcases lt_trichotomy (sp0 P i.1/2^lam) (sp0 P i0.1/2^lam) with h|h|h
    · obtain ⟨t,ht,t1,t2⟩ := hc2 _ a1 _ b1 h
      exact (H C hc hm p hp q hq hpa hqb z hz _ a2 _ b2 _ _ a3 b4 hic hic0 t ht t1 t2).elim
    · exact h
    · obtain ⟨t,ht,t1,t2⟩ := hc2 _ b1 _ a1 h
      exact (H C hc hm p hp q hq hpa hqb z hz _ b2 _ a2 _ _ b3 a4 hic0 hic t ht t1 t2).elim
  have := (nmono hall).trans (hcV _)
  change θ ≤ num V' at hn
  linarith

/-- choosing the active marks behind a score -/
lemma active {P : Finset Plane} {J : ℕ} (m : Bag J) (j : Bool) (p q : Plane) (D : Finset Plane) (hD : D ⊆ P) :
    ∃ V : Finset (Σ _ : Plane, Fin J × Plane), V ⊆ P.sigma (fun u => m u) ∧
      (∀ i ∈ V, i.1 ∈ D ∧ OK j p q i.1 i.2.2) ∧ ∑ u ∈ D, score m j p q u = num V ∧
      ∀ A : ℕ → Prop, ∀ f : Plane → ℕ, ∀ c, num (V.filter fun i => f i.1 = c) ≤
        num (D.filter fun u => f u = c)*J := by
  choose G hG hGc using fun u : Plane => exists_subset_card_eq
    (min_le_right J ((m u).filter fun v => OK j p q u v.2).card)
  refine ⟨D.sigma G,?_,?_,?_,?_⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨hD h1,(mem_filter.mp (hG u h2)).1⟩
  · rintro ⟨u,v⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    exact ⟨h1,(mem_filter.mp (hG u h2)).2⟩
  · unfold num
    rw [card_sigma]
    push_cast
    apply sum_congr rfl
    intro u _
    rw [hGc]
    unfold score num
    push_cast
    rfl
  · intro _ f c
    have : (D.sigma G).filter (fun i => f i.1 = c) = (D.filter fun u => f u = c).sigma G := by
      ext ⟨u,v⟩
      simp only [mem_filter,mem_sigma]
      tauto
    rw [this]
    unfold num
    rw [card_sigma]
    push_cast
    refine (sum_le_sum fun u _ => ?_ : _ ≤ ∑ u ∈ D.filter (fun u => f u = c), (J:ℝ)).trans (by simp)
    rw [hGc]
    exact_mod_cast min_le_left _ _

/-- global estimate: logarithmic loss -/
theorem global {P : Finset Plane} {J : ℕ} (m : Bag J) {a b : ℝ} (hab : a < b) (j : Bool) {lam D : ℕ}
    (hP : P.card ≤ 2^(lam+D)) {q E : ℕ} {τ cap : ℝ} (hτ : 0 < τ) (hcap : 0 ≤ cap) (hc' : cap < τ)
    (PB : Finset Plane) (hPB : PB ⊆ P) {N : ℝ} (hN : ∑ u ∈ PB, num (m u) ≤ N) (hN' : N ≤ 2^E*q) :
    ∃ Q : Finset Plane, num Q ≤ E*N/τ*(2:ℝ)^D ∧
    ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) → ∀ p ∈ C, ∀ q' ∈ C, p 0 ≤ a → b ≤ q' 0 →
      ∀ D' ⊆ PB, (∀ u ∈ D', u ∈ C ∧ (a ≤ u 0 ∧ u 0 ≤ b) ∧ Band j p q' u) →
        (∀ c, num (D'.filter fun u => sp0 P u/2^lam = c)*J ≤ cap) →
        ∑ u ∈ D', score m j p q' u ≤ q+2*E*τ := by
  let S := PB.sigma fun u => m u
  let l : (Σ _ : Plane, Fin J × Plane) → ℝ := fun i => Y j (onGraph (line i.1 i.2.2) a)
  let r : (Σ _ : Plane, Fin J × Plane) → ℝ := fun i => Y j (onGraph (line i.1 i.2.2) b)
  have hS : num S ≤ N := by
    unfold num S; rw [card_sigma]; push_cast; exact hN
  obtain ⟨Z,hZ,HZ⟩ := dom l r q τ hτ E S (by
    have := hS.trans hN'; unfold num at this; exact_mod_cast this)
  obtain ⟨Q,hQ,HQ⟩ := score_net (P := P) m hab j hP hcap hc' Z
  refine ⟨Q,hQ.trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hτ]
    exact hZ.trans (by gcongr)
  intro C hc hm p hp q' hq hpa hqb D' hD' hDp hcD
  obtain ⟨V,hV1,hV2,hV3,hV4⟩ := active (P := PB) m j p q' D' hD'
  rw [hV3]
  by_contra! hlt
  have hd : ∀ i ∈ V, Y j (onGraph (line p q') a) ≤ l i ∧ Y j (onGraph (line p q') b) ≤ r i := by
    intro i hi
    obtain ⟨h1,h2⟩ := hV2 i hi
    obtain ⟨g1,g2,g3⟩ := hDp _ h1
    exact ⟨dominates h2 g3 hpa (hab.le.trans hqb),dominates h2 g3 (hpa.trans hab.le) hqb⟩
  obtain ⟨z,hz,z1,z2,z3⟩ := HZ _ _ V hV1 hd hlt
  refine HQ C hc hm p hp q' hq hpa hqb V (fun i hi => ?_) (fun c => ?_) z hz (z3.trans (nmono fun i hi => ?_))
  · obtain ⟨h1,h2⟩ := hV2 i hi
    obtain ⟨g1,g2,g3⟩ := hDp _ h1
    exact ⟨hPB (hD' h1),g1,g2.1,g2.2⟩
  · exact (hV4 (fun _ => True) (fun u => sp0 P u/2^lam) c).trans (hcD c)
  · obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,z1,z2,h1,h2⟩

/-- estimate over one shell: no logarithm. The shell [x1,x2] lies in (a0,b0). -/
theorem shell {P : Finset Plane} {J : ℕ} (m : Bag J) {a0 b0 x1 x2 : ℝ} (h01 : a0 < x1) (h12 : x1 < x2)
    (h20 : x2 < b0) (hl : x2-a0 ≤ 2*(x1-a0)) (hr : b0-x1 ≤ 2*(b0-x2)) (j : Bool) {lam D : ℕ}
    (hP : P.card ≤ 2^(lam+D)) {h cap : ℝ} (hh : 0 < h) (hcap : 0 ≤ cap) (hc' : cap < h/8000)
    (PB : Finset Plane) (hPB : PB ⊆ P) {N : ℝ} (hN : ∑ u ∈ PB, num (m u) ≤ N) :
    ∃ Q : Finset Plane, num Q ≤ 16002*N/h*(2:ℝ)^D ∧
    ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) → ∀ p ∈ C, ∀ q ∈ C, p 0 ≤ a0 → b0 ≤ q 0 →
      ∀ D' ⊆ PB, (∀ u ∈ D', u ∈ C ∧ (x1 ≤ u 0 ∧ u 0 ≤ x2) ∧ Band j p q u) →
        (∀ c, num (D'.filter fun u => sp0 P u/2^lam = c)*J ≤ cap) →
        ∑ u ∈ D', score m j p q u < h := by
  let S := PB.sigma fun u => m u
  let U : (Σ _ : Plane, Fin J × Plane) → ℝ := fun i => Y j (onGraph (line i.1 i.2.2) x1)
  let V : (Σ _ : Plane, Fin J × Plane) → ℝ := fun i => Y j (onGraph (line i.1 i.2.2) x2)
  have hS : num S ≤ N := by
    unfold num S; rw [card_sigma]; push_cast; exact hN
  have hN0 : 0 ≤ N := (nnonneg _).trans hS
  obtain ⟨Z,hZ,HZ⟩ := tiles S U V (h/2) (by positivity)
  obtain ⟨Q1,hQ1,HQ1⟩ := score_net (P := P) m h12 j hP hcap (θ := h/8000) hc' Z
  obtain ⟨Q2,hQ2,HQ2⟩ := pick S (fun i => onGraph (line i.1 i.2.2) x1) (fun _ => 1) x1 (h/2) (by positivity)
    (fun _ _ => by norm_num) (fun _ _ => rfl)
  refine ⟨Q1 ∪ Q2,?_,?_⟩
  · have e1 : num Z ≤ 16000*N/h := by
      rw [le_div_iff₀ hh]; nlinarith only [hZ,hS]
    have e2 : num Q2 ≤ 2*N/h := by
      rw [le_div_iff₀ hh]
      have : ∑ i ∈ S, (1:ℝ) = num S := by simp [num]
      rw [this] at hQ2
      change num Q2*(h/2) ≤ _ at hQ2
      linarith
    have e3 : (1:ℝ) ≤ 2^D := one_le_pow₀ (by norm_num)
    have e4 : 0 ≤ 2*N/h := by positivity
    calc _ ≤ num Q1 + num Q2 := nunion _ _
      _ ≤ 16000*N/h*2^D + 2*N/h*2^D := add_le_add (hQ1.trans (by gcongr))
          (e2.trans (le_mul_of_one_le_right e4 e3))
      _ = _ := by ring
  intro C hc hm p hp q hq hpa hqb D' hD' hDp hcD
  obtain ⟨A,hA1,hA2,hA3,hA4⟩ := active (P := PB) m j p q D' hD'
  rw [hA3]
  by_contra! hge
  let g := line p q
  let u0 := Y j (onGraph g x1)
  let v0 := Y j (onGraph g x2)
  -- residuals at the four abscissas
  have lin : ∀ (l : Graph) (x : ℝ), Y j (onGraph l x) = flipR j l.1*x+flipR j l.2 := by
    intro l x; cases j <;> simp [Y,flipR,onGraph,point,height] <;> ring
  have res : ∀ i ∈ A, 0 ≤ U i - u0 ∧ U i - u0 ≤ 2*(V i - v0) ∧ V i - v0 ≤ 2*(U i - u0) := by
    intro i hi
    obtain ⟨h1,h2⟩ := hA2 i hi
    obtain ⟨g1,g2,g3⟩ := hDp _ h1
    have d1 := dominates h2 g3 hpa ((h01.trans (h12.trans h20)).le.trans hqb)
    have d2 := dominates h2 g3 (hpa.trans (h01.trans (h12.trans h20)).le) hqb
    simp only [U,V,u0,v0,g]
    rw [lin,lin] at d1 d2
    rw [lin,lin,lin,lin]
    set α := flipR j (line i.1 i.2.2).1 - flipR j (line p q).1 with hα
    set γ := flipR j (line i.1 i.2.2).2 - flipR j (line p q).2 with hγ
    have f0 : 0 ≤ α*a0+γ := by rw [hα,hγ]; linarith
    have f1 : 0 ≤ α*b0+γ := by rw [hα,hγ]; linarith
    have e1 : flipR j (line i.1 i.2.2).1*x1+flipR j (line i.1 i.2.2).2 -
      (flipR j (line p q).1*x1+flipR j (line p q).2) = α*x1+γ := by rw [hα,hγ]; ring
    have e2 : flipR j (line i.1 i.2.2).1*x2+flipR j (line i.1 i.2.2).2 -
      (flipR j (line p q).1*x2+flipR j (line p q).2) = α*x2+γ := by rw [hα,hγ]; ring
    rw [e1,e2]
    refine ⟨?_,?_,?_⟩
    · rcases le_total 0 α with h|h
      · have := mul_le_mul_of_nonneg_left h01.le h; linarith
      · have := mul_le_mul_of_nonpos_left (h12.trans h20).le h; linarith
    · rcases le_total 0 α with h|h
      · have := mul_le_mul_of_nonneg_left h12.le h
        have := mul_le_mul_of_nonneg_left (h01.trans h12).le h
        linarith
      · have := mul_le_mul_of_nonpos_left (show b0-x1 ≤ 2*(b0-x2) from hr) h
        linarith
    · rcases le_total 0 α with h|h
      · have := mul_le_mul_of_nonneg_left hl h
        linarith
      · have := mul_le_mul_of_nonpos_left h12.le h
        have := mul_le_mul_of_nonpos_left (h12.trans h20).le h
        linarith
  have hAne : A.Nonempty := by
    by_contra! h0; rw [h0] at hge; simp [num] at hge; linarith
  obtain ⟨i0,hi0,hmax⟩ := exists_max_image A U hAne
  let Δ := U i0 - u0
  have hΔ : 0 ≤ Δ := (res i0 hi0).1
  have hbase : onGraph g x1 ∈ C := on_line x1 ((hpa.trans_lt (h01.trans (h12.trans h20))).trans_le hqb)
    (hpa.trans h01.le) ((h12.trans h20).le.trans hqb) hc hp hq
  -- a high point of C over x1
  obtain ⟨top,htop,ht0,ht1⟩ : ∃ z ∈ C, z 0 = x1 ∧ u0+Δ/4 ≤ Y j z := by
    obtain ⟨h1,h2⟩ := hA2 i0 hi0
    obtain ⟨g1,g2,g3⟩ := hDp _ h1
    have hba : onGraph g a0 ∈ C := on_line a0 ((hpa.trans_lt (h01.trans (h12.trans h20))).trans_le hqb)
      hpa ((h01.trans (h12.trans h20)).le.trans hqb) hc hp hq
    let w := i0.1
    let l := line i0.1 i0.2.2
    have hw0 : 0 < w 0 - a0 := by linarith [g2.1]
    let t := (x1-a0)/(w 0-a0)
    have t0 : 0 ≤ t := div_nonneg (by linarith) hw0.le
    have t1 : t ≤ 1 := (div_le_one hw0).mpr (by linarith [g2.1])
    have t2 : 1/2 ≤ t := by rw [le_div_iff₀ hw0]; linarith [g2.2]
    have hte : t*(w 0-a0) = x1-a0 := div_mul_cancel₀ _ hw0.ne'
    refine ⟨(1-t) • onGraph g a0 + t • w,hc hba g1 (by linarith) t0 (by ring),?_,?_⟩
    · have : ((1-t) • onGraph g a0 + t • w) 0 = (1-t)*a0+t*w 0 := by simp [onGraph,point]
      rw [this]; linarith
    · have hY : Y j ((1-t) • onGraph g a0 + t • w) = (1-t)*Y j (onGraph g a0)+t*Y j w := by
        cases j <;> simp [Y,flipR] <;> ring
      have hl' : Y j w = Y j (onGraph l (w 0)) := by
        have := line_value false j w i0.2.2 (w 0)
        simp only [show flipR false (w 0) = X false w by rfl,sub_self,mul_zero,add_zero] at this
        exact this.symm
      rw [hY,hl',lin,lin]
      have r1 := (res i0 hi0).2.1
      change U i0 - u0 ≤ _ at r1
      have hU : U i0 = flipR j l.1*x1+flipR j l.2 := lin _ _
      have hV : V i0 = flipR j l.1*x2+flipR j l.2 := lin _ _
      have hu0 : u0 = flipR j g.1*x1+flipR j g.2 := lin _ _
      have hv0 : v0 = flipR j g.1*x2+flipR j g.2 := lin _ _
      set α := flipR j l.1 - flipR j g.1 with hα
      set γ := flipR j l.2 - flipR j g.2 with hγ
      have q1 : Δ = α*x1+γ := by unfold Δ; rw [hU,hu0,hα,hγ]; ring
      have q2 : V i0 - v0 = α*x2+γ := by rw [hV,hv0,hα,hγ]; ring
      rw [q2] at r1
      change Δ ≤ _ at r1
      have q3 : Δ/2 ≤ α*w 0+γ := by
        rcases le_total 0 α with h|h
        · have := mul_le_mul_of_nonneg_left g2.1 h
          change α*x1 ≤ α*w 0 at this
          linarith
        · have := mul_le_mul_of_nonpos_left g2.2 h
          change α*x2 ≤ α*w 0 at this
          linarith
      have q4 : (1-t)*(flipR j g.1*a0+flipR j g.2)+t*(flipR j l.1*w 0+flipR j l.2) =
          u0 + t*(α*w 0+γ) := by
        rw [hu0,hα,hγ]
        have : t*w 0 = x1-a0+t*a0 := by linarith
        linear_combination flipR j g.1*this
      rw [q4]
      have : (1/2)*(Δ/2) ≤ t*(α*w 0+γ) := mul_le_mul t2 q3 (by linarith) t0
      linarith
  have vert : ∀ i ∈ A, U i ≤ u0+Δ/4 → onGraph (line i.1 i.2.2) x1 ∈ C := by
    intro i hi hle
    have r := (res i hi).1
    exact v_inside j hc hbase htop rfl ht0 (by change u0 ≤ U i; linarith) (by change U i ≤ _; linarith)
  by_cases hlow : h/2 ≤ num (A.filter fun i => U i ≤ u0+Δ/4)
  · obtain ⟨x,hx,hxC⟩ := HQ2 C hc (by
      rw [sum_const,nsmul_eq_mul,mul_one]
      refine hlow.trans (nmono fun i hi => ?_)
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hA1 hi,vert i hi hi'⟩)
    exact hm x (mem_union_right _ hx) hxC
  push Not at hlow
  let A' := A.filter fun i => ¬U i ≤ u0+Δ/4
  have hA' : h/2 ≤ num A' := by have := nsplit A (fun i => U i ≤ u0+Δ/4); change _ + num A' = _ at this; linarith
  have hΔ' : 0 < Δ := by
    have hne : A'.Nonempty := by
      by_contra! h0; rw [h0] at hA'; simp [num] at hA'; linarith
    obtain ⟨i,hi⟩ := hne
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    have := hmax i hi
    push Not at hi'
    have : U i - u0 ≤ Δ := by unfold Δ; linarith
    linarith
  obtain ⟨z,hz,z1,z2,z3⟩ := HZ u0 v0 Δ hΔ' A' ((filter_subset _ _).trans hA1) (by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    push Not at hi'
    obtain ⟨r1,r2,r3⟩ := res i hi
    have r4 : U i - u0 ≤ Δ := by have := hmax i hi; unfold Δ; linarith
    exact ⟨hi',by linarith,by linarith,by linarith⟩) hA'
  refine HQ1 C hc (fun x hx => hm x (mem_union_left _ hx)) p hp q hq (hpa.trans h01.le) (h20.le.trans hqb)
    A (fun i hi => ?_) (fun c => ?_) z hz ?_
  · obtain ⟨h1,h2⟩ := hA2 i hi
    obtain ⟨g1,g2,g3⟩ := hDp _ h1
    exact ⟨hPB (hD' h1),g1,g2.1,g2.2⟩
  · exact (hA4 (fun _ => True) (fun u => sp0 P u/2^lam) c).trans (hcD c)
  · rw [show h/8000 = h/2/4000 by ring]
    refine z3.trans (nmono fun i hi => ?_)
    obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,z1,z2,h1,h2⟩

end
end P.Geo

-- ===== Stage =====
namespace P.Lay
open Classical Finset P P.Col P.Gate
noncomputable section
set_option linter.all false
set_option maxHeartbeats 600000

/-- the decision procedure for equality of labels does not matter -/
lemma num_image {α γ : Type*} (i1 i2 : DecidableEq γ) (f : α → γ) (S : Finset α) :
    num (@Finset.image α γ i1 f S) = num (@Finset.image α γ i2 f S) := by
  rw [Subsingleton.elim i1 i2]

section
variable {PS : Finset Plane} {a0 b0 : ℝ} {β : Bins PS a0 b0} {E : Finset Edge} {d M : ℕ} {T Bq Dx : ℝ}

def Lay.lb (L : Lay β E d M T Bq Dx) (c : Pal d) (u : Plane) : Lbl := lab L.F L.W β.bn c u

def Lay.trial (L : Lay β E d M T Bq Dx) (hT : 0 < T) (e : Edge) (j : Bool) : Gen.Trial Lbl PS T where
  S := PS.filter fun u => (e ∈ E ∧ ¬L.bad e) ∧ ¬L.ex (β.bn u) e ∧
    fails (L.F (β.bn u) (L.col (β.bn u) e)) L.Q j e.1 e.2 u
  sub := filter_subset ..
  f := fun u => L.lb (L.col (β.bn u) e) u
  g := residual j e.1 e.2
  cost := by
    by_cases h : e ∈ E ∧ ¬L.bad e
    · exact (num_image _ _ _ _).trans_le
        (L.cover e h.1 h.2 j _ (filter_subset _ _) fun u hu => (mem_filter.mp hu).2.2)
    · rw [filter_false_of_mem fun u _ h' => h h'.1]
      simpa [num] using hT.le

def Lay.pool (L : Lay β E d M T Bq Dx) (Z : Finset Plane) (u : Plane) : Finset Plane :=
  univ.biUnion fun c : Pal d => {pivot (topG (L.F (β.bn u) c) false u) u,pivot (topG (L.F (β.bn u) c) true u) u} ∪
    Z.filter fun v => L.lb c u = L.lb c v

lemma Lay.pool_cost (L : Lay β E d M T Bq Dx) (Z : Finset Plane) :
    ∑ u ∈ PS, num (L.pool Z u) ≤ Fintype.card (Pal d)*(2*num PS+num Z*M) := by
  have h1 : ∀ c : Pal d, ∑ u ∈ PS, num (({pivot (topG (L.F (β.bn u) c) false u) u,
      pivot (topG (L.F (β.bn u) c) true u) u} : Finset Plane) ∪ Z.filter fun v => L.lb c u = L.lb c v) ≤
      2*num PS+num Z*M := by
    intro c
    apply le_trans (b := ∑ u ∈ PS, (2 + num (Z.filter fun v => L.lb c u = L.lb c v)))
    · refine sum_le_sum fun u _ => (nunion ..).trans (add_le_add ?_ le_rfl)
      apply le_trans (nunion {_} {_}) (by simp [num]; norm_num)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add (by simp [num,mul_comm])
    apply le_trans (b := ∑ v ∈ Z, num (PS.filter fun u => L.lb c u = L.lb c v))
    · simp only [nfilter]; rw [sum_comm]
    exact nsum _ _ (fun v _ => Nat.cast_le.mpr (L.small c v))
  refine (sum_le_sum fun u _ => nbiUnion _ _).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun c _ => h1 c).trans (le_of_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]

lemma Lay.successful (L : Lay β E d M T Bq Dx) {Z : Finset Plane} (hT : 0 < T) {e : Edge} {u : Plane} {j : Bool}
    {C : Set Plane} (hx : Xsep PS) (hc : Convex ℝ C) (he : e ∈ E)
    (hp : e.1 ∈ C) (hq : e.2 ∈ C) (hu : u ∈ C) (hu' : u ∈ PS) (bu : Band j e.1 e.2 u)
    (hm : ∀ v ∈ L.Q, v ∉ C) (hz : ∀ v ∈ Z, v ∉ C)
    (hgood : ¬L.bad e) (hex : ¬L.ex (β.bn u) e) (hn : u ∉ (L.trial hT e j).lost Z) :
    ∃ v ∈ L.pool Z u, OK j e.1 e.2 u v := by
  let c := L.col (β.bn u) e
  by_cases ho : OK j e.1 e.2 u (pivot (topG (L.F (β.bn u) c) j u) u)
  · exact ⟨_,mem_biUnion.mpr ⟨c,mem_univ _,mem_union_left _ (by cases j <;> simp)⟩,ho⟩
  let a := L.trial hT e j
  have hs : u ∈ a.S := mem_filter.mpr ⟨hu',⟨he,hgood⟩,hex,⟨C,hc,hm,hp,hq,hu⟩,bu,ho⟩
  obtain ⟨v,hv,hv',hef,hg⟩ : ∃ v ∈ Z, v ∈ a.S ∧ a.f v = a.f u ∧ a.g v ≤ a.g u :=
    by_contra fun h => hn (a.mem_lost hs h)
  have hne : u 0 ≠ v 0 := fun h => hz v hv ((hx u hu' v (a.sub hv') h) ▸ hu)
  have bv : Band j e.1 e.2 v := (mem_filter.mp hv').2.2.2.2.1
  have hbn : β.bn v = β.bn u := congrArg Prod.fst hef
  have hef' : L.lb c v = L.lb c u := by
    have : L.lb (L.col (β.bn v) e) v = L.lb c u := hef
    rwa [hbn] at this
  exact ⟨v,mem_biUnion.mpr ⟨c,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨hv,hef'.symm⟩)⟩,
    sample_ok hc hp hq hu (hz v hv) hne bu bv hg⟩

end

theorem stage {PS : Finset Plane} (hx : Xsep PS) (hne : PS.Nonempty) {a0 b0 : ℝ} (hab : a0 < b0) (β : Bins PS a0 b0)
    (E : Finset Edge) (hE : E.Nonempty) (d B M s ν z : ℕ) (hB : 1 ≤ B) (hs : 1 ≤ s) (N H A : ℝ) (hM : 0 < M)
    (hN : num PS ≤ M*N) (hH : H = Fintype.card (Pal d))
    (hA : A = (s+1)*(s*(8*(2/B)^d)) + 3*(H*N)) {b : ℝ} (hb : 0 < b) :
    ∃ (Q : Finset Plane) (m : Bag (2*ν)) (EX : Finset Edge) (ex : Fin (2*ν) → Bin → Edge → Prop),
      num Q ≤ (2*ν:ℕ)*(num β.K*H*(2*s^2+2*s)+4*A) + z ∧
      ∑ u ∈ PS, num (m u) ≤ (2*ν:ℕ)*(H*(2*num PS+z*M)) ∧
      num EX ≤ Real.exp (-(ν:ℝ)/50)*num E +
        Real.exp (num β.K + 5*A/(s+1) - z*(b/(8*num PS)))*(num E*(4*ν)) ∧
      (∀ i e, num (β.K.filter fun k => ex i k e) ≤ 4*(2^d-1)*((B:ℝ)-1)^2) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) → ∀ e ∈ E, e ∉ EX → e.1 ∈ C → e.2 ∈ C → ∀ j : Bool,
        ∃ good : Finset (Fin (2*ν)), (ν:ℝ) ≤ num good ∧
          ∀ D ⊆ PS, (∀ u ∈ D, u ∈ C ∧ Band j e.1 e.2 u) →
            ∑ i ∈ good, num (D.filter fun u => ¬ex i (β.bn u) e) ≤ ∑ u ∈ D, score m j e.1 e.2 u + (2*ν:ℕ)*b := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hH0 : 0 ≤ H := by rw [hH]; exact Nat.cast_nonneg _
  have hN0 : 0 ≤ N := by
    by_contra! h
    have : (M:ℝ)*N < 0 := mul_neg_of_pos_of_neg hM' h
    linarith [nnonneg PS]
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hA0 : 0 < A := by
    rw [hA]
    have : 0 < ((s:ℝ)+1)*(s*(8*(2/B)^d)) := by positivity
    have : 0 ≤ 3*(H*N) := by positivity
    linarith
  let T := num β.K + 5*A/(s+1)
  have hT : 0 < T := by have := nnonneg β.K; positivity
  let Bq := num β.K*H*(2*s^2+2*s)+4*A
  let Dx := 4*(2^d-1)*((B:ℝ)-1)^2
  obtain ⟨R,hR⟩ := boost E (Lay.bad (β := β) (E := E) (d := d) (M := M) (T := T) (Bq := Bq) (Dx := Dx))
    (fun w hw => lay_exists hx hab β E hE d B M s hB hs N H A hM hN hH hA (fun e => (w e:ℝ))
      (fun e => Nat.cast_pos.mpr (hw e))) ν
  let I := E ×ˢ (univ : Finset (Fin (2*ν) × Bool))
  let f := fun a : Edge × Fin (2*ν) × Bool => (R a.2.1).trial hT a.1 a.2.2
  obtain ⟨Z,hZ,hz,hrare⟩ := Gen.Trial.rare I f hne hT hb z
  let V := (I.filter fun i => b ≤ num ((f i).lost Z)).image Prod.fst
  let m : Bag (2*ν) := fun u => univ.biUnion fun i => {i} ×ˢ (R i).pool Z u
  refine ⟨(univ.biUnion fun i => (R i).Q) ∪ Z,m,
    (E.filter fun e => ν ≤ misses Lay.bad R e) ∪ V,fun i => (R i).ex,?_,?_,?_,fun i => (R i).exc,?_⟩
  · have hW : num (univ.biUnion fun i => (R i).Q) ≤ (2*ν:ℕ)*Bq :=
      (nbiUnion ..).trans ((nsum _ _ (fun i _ => (R i).cost)).trans (by simp [num]))
    exact (nunion ..).trans (add_le_add hW (Nat.cast_le.mpr hz))
  · refine (sum_le_sum fun u _ => nbiUnion univ (fun i => {i} ×ˢ (R i).pool Z u)).trans ?_
    simp only [nprod, show ∀ i : Fin (2*ν), num {i} = 1 by simp [num],one_mul]
    rw [sum_comm]
    have he : num Z ≤ z := Nat.cast_le.mpr hz
    refine (nsum (s := univ) _ (H*(2*num PS+z*M)) (fun i _ => ((R i).pool_cost Z).trans ?_)).trans (by simp [num])
    rw [hH]
    gcongr
  · refine (nunion _ _).trans (add_le_add hR ((nimage _ _).trans (hrare.trans (le_of_eq ?_))))
    have : num I = num E*(4*ν) := by
      unfold num I
      rw [card_product,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
      push_cast; ring
    rw [this]
  intro C hc hm e he hEX hp hq j
  have hE1 : ¬ν ≤ misses Lay.bad R e := fun h => hEX (mem_union_left _ (mem_filter.mpr ⟨he,h⟩))
  let good := univ.filter fun i => ¬(R i).bad e
  let exc := fun i => ((R i).trial hT e j).lost Z
  have hexc : ∀ i, num (exc i) ≤ b := by
    intro i
    by_contra! h
    exact hEX (mem_union_right _ (mem_image.mpr ⟨(e,i,j),mem_filter.mpr
      ⟨mem_product.mpr ⟨he,mem_univ _⟩,h.le⟩,rfl⟩))
  refine ⟨good,?_,?_⟩
  · have h := card_filter_add_card_filter_not (s := univ) (fun i => (R i).bad e)
    rw [card_univ,Fintype.card_fin] at h
    unfold misses at hE1
    unfold good num
    norm_cast
    omega
  intro D hD hDC
  have h1 : ∑ i ∈ good, num (D.filter fun u => ¬(R i).ex (β.bn u) e) ≤
      ∑ i ∈ good, num (D.filter fun u => ¬(R i).ex (β.bn u) e ∧ u ∉ exc i) + (2*ν:ℕ)*b := by
    have h2 : ∑ i ∈ good, b ≤ (2*ν:ℕ)*b := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hb.le
      have := card_le_univ good
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    refine le_trans ?_ (add_le_add_right h2 _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    refine le_trans (nmono (t := (D.filter fun u => ¬(R i).ex (β.bn u) e ∧ u ∉ exc i) ∪ exc i) ?_)
      ((nunion _ _).trans (add_le_add_right (hexc i) _))
    intro u hu
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    by_cases h : u ∈ exc i
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hu',h⟩)
  refine h1.trans (add_le_add_left ?_ _)
  apply le_trans (b := ∑ u ∈ D, num (good.filter fun i => ¬(R i).ex (β.bn u) e ∧ u ∉ exc i))
  · simp only [nfilter]; rw [sum_comm]
  apply sum_le_sum
  intro u hu
  apply le_min
  · simpa [num] using nmono (subset_univ (good.filter fun i => ¬(R i).ex (β.bn u) e ∧ u ∉ exc i))
  apply le_trans _ (nimage _ Prod.fst)
  apply nmono
  intro i hi
  obtain ⟨hi,hn1,hn2⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hv'⟩ := (R i).successful hT hx hc he hp hq (hDC u hu).1 (hD hu) (hDC u hu).2
    (fun v hv => hm v (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)))
    (fun v hv => hm v (mem_union_right _ hv)) (mem_filter.mp hi).2 hn1 hn2
  exact mem_image.mpr ⟨(i,v),mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨i,mem_univ _,mem_product.mpr ⟨mem_singleton_self _,hv⟩⟩,hv'⟩,rfl⟩

end
end P.Lay

-- ===== Strip =====
namespace P.Lay
open Classical Finset P P.Col P.Walk
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

lemma half_sum (n : ℕ) : ∑ β ∈ range n, (1:ℝ)/2^β = 2-2/2^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ,ih,pow_succ]; field_simp; ring

theorem strip {P PS : Finset Plane} (hxP : Xsep P) (hPS : PS ⊆ P) (hne : PS.Nonempty) {a0 b0 : ℝ} (hab : a0 < b0)
    (hin : ∀ u ∈ PS, a0 < u 0 ∧ u 0 < b0) (E : Finset Edge) (hE : E.Nonempty)
    (hEs : ∀ e ∈ E, e.1 0 ≤ a0 ∧ b0 ≤ e.2 0) (d h ν : ℕ) (hν : 1 ≤ ν) {k c0 : ℝ} (hk : 0 < k)
    (hc0 : c0 = 1/(2e7*2^d)) (s M z lam D : ℕ → ℕ) (hs : ∀ β, 1 ≤ s β) (hM : ∀ β, 0 < M β)
    (hP : ∀ β, P.card ≤ 2^(lam β+D β)) (H : ℝ) (hH : H = Fintype.card (Pal d)) (A N Nm : ℕ → ℝ)
    (hN : ∀ β, num P ≤ M β*N β)
    (hA : ∀ β, A β = (s β+1)*(s β*(8*(2/((2^β:ℕ):ℝ))^d)) + 3*(H*N β))
    (hNm : ∀ β, Nm β = (2*ν:ℕ)*(H*(2*num P+z β*M β)))
    (q Eh : ℕ) {τ : ℝ} (hτ : 0 < τ) (hq : (q:ℝ)+2*Eh*τ < ν*k/(25*2^h))
    (hcT : (2*ν:ℕ)*(c0*k/8^h) < τ) (hNq : Nm h ≤ 2^Eh*q) :
    ∃ (Q : Finset Plane) (EX : Finset Edge),
      num Q ≤ ∑ β ∈ range (h+1), ((2*ν:ℕ)*(2*2^(D h)*H*(2*(s β)^2+2*s β)+4*A β) + z β) +
        ∑ β ∈ range h, 2*(16002*Nm β/(ν*k/(800*2^d*8^β))*2^(D β)) + 2*(Eh*Nm h/τ*2^(D h)) ∧
      num EX ≤ ∑ β ∈ range (h+1), (Real.exp (-(ν:ℝ)/50)*num E +
        Real.exp (2*2^(D h) + 5*A β/(s β+1) - z β*(k/(1000*2^β)/(8*num P)))*(num E*(4*ν))) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) →
        (∀ β ≤ h, ∀ c, num ((P.filter (· ∈ C)).filter fun u => sp0 P u/2^(lam β) = c) ≤ c0*k/8^β) →
        ∀ e ∈ E, e ∉ EX → e.1 ∈ C → e.2 ∈ C → ∀ j : Bool, ∀ D' ⊆ PS,
          (∀ u ∈ D', u ∈ C ∧ Band j e.1 e.2 u) → num D' < k/4 := by
  have hν' : (1:ℝ) ≤ ν := by exact_mod_cast hν
  have hH0 : 0 ≤ H := by rw [hH]; exact Nat.cast_nonneg _
  have hc0' : 0 < c0 := by rw [hc0]; positivity
  have hPSn := nmono hPS
  have hn0 : 0 < num PS := Nat.cast_pos.mpr hne.card_pos
  have hnP : 0 < num P := hn0.trans_le hPSn
  have hN0 : ∀ β, 0 ≤ N β := by
    intro β
    by_contra! h'
    have : (M β:ℝ)*N β < 0 := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (hM β)) h'
    linarith [hN β]
  have hA0 : ∀ β, 0 ≤ A β := by
    intro β; rw [hA]; have := hN0 β; positivity
  obtain ⟨bs,hK,hspec⟩ := mk_bins PS hin (fun u => sp0 P u/2^(lam h))
    (fun u v huv => Nat.div_le_div_right (sp0_mono huv)) (2^(D h)) (by
      intro u hu
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [mul_comm,← pow_add]
      exact (sp0_card (hPS hu)).trans_le (hP h))
  push_cast at hK
  choose QS m EX ex g1 g2 g3 g4 g5 using fun β : ℕ => stage (hxP.sub hPS) hne hab bs E hE d (2^β) (M β) (s β) ν (z β)
    Nat.one_le_two_pow (hs β) (N β) H (A β) (hM β) (hPSn.trans (hN β)) hH (hA β)
    (b := k/(1000*2^β)) (by positivity)
  have mN : ∀ β, ∑ u ∈ PS, num (m β u) ≤ Nm β := by
    intro β
    refine (g2 β).trans ?_
    rw [hNm]
    gcongr
  let hb : ℕ → ℝ := fun β => ν*k/(800*2^d*8^β)
  have hb0 : ∀ β, 0 < hb β := fun β => by unfold hb; positivity
  have capL : ∀ β, (2*ν:ℕ)*(c0*k/8^β) < hb β/8000 := by
    intro β
    unfold hb
    rw [hc0]
    push_cast
    have : 0 < (ν:ℝ)*k/(2^d*8^β) := by positivity
    have e1 : (2*(ν:ℝ))*(1/(2e7*2^d)*k/8^β) = (ν:ℝ)*k/(2^d*8^β)*(1/1e7) := by field_simp; norm_num
    have e2 : (ν:ℝ)*k/(800*2^d*8^β)/8000 = (ν:ℝ)*k/(2^d*8^β)*(1/6.4e6) := by field_simp; norm_num
    rw [e1,e2]
    apply mul_lt_mul_of_pos_left _ this
    norm_num
  let PB : Bin → Finset Plane := fun k => PS.filter fun u => bs.bn u = k
  -- the shell nets
  have hsh : ∀ x : ℕ × Bin × Bool, ∃ Q : Finset Plane,
      num Q ≤ 16002*(∑ u ∈ PB x.2.1, num (m x.1 u))/hb x.1*2^(D x.1) ∧
      (x.2.1.2 = x.2.1.1+1 → ∀ C : Set Plane, Convex ℝ C → (∀ y ∈ Q, y ∉ C) → ∀ p ∈ C, ∀ q ∈ C, p 0 ≤ a0 → b0 ≤ q 0 →
        ∀ D' ⊆ PB x.2.1, (∀ u ∈ D', u ∈ C ∧ (ab a0 b0 (tl x.2.1) ≤ u 0 ∧ u 0 ≤ ab a0 b0 (tr x.2.1)) ∧ Band x.2.2 p q u) →
        (∀ c, num (D'.filter fun u => sp0 P u/2^(lam x.1) = c)*(2*ν:ℕ) ≤ (2*ν:ℕ)*(c0*k/8^x.1)) →
        ∑ u ∈ D', score (m x.1) x.2.2 p q u < hb x.1) := by
    rintro ⟨β,κ,j⟩
    by_cases hκ : κ.2 = κ.1+1
    · have e : tr κ = 2*tl κ := by unfold tr tl; rw [hκ,zpow_add_one₀ (by norm_num)]; ring
      obtain ⟨s1,s2,s3,s4,s5⟩ := shell_ab hab (tl_pos κ)
      obtain ⟨Q,hQ,HQ⟩ := Geo.shell (P := P) (m β) (a0 := a0) (b0 := b0) s1 s2 s3 s4 s5 j (hP β) (hb0 β)
        (cap := (2*ν:ℕ)*(c0*k/8^β)) (by positivity) (capL β) (PB κ) ((filter_subset _ _).trans hPS) le_rfl
      refine ⟨Q,hQ,fun _ => ?_⟩
      simp only [e]
      exact HQ
    · refine ⟨∅,?_,fun h' => (hκ h').elim⟩
      have : 0 ≤ ∑ u ∈ PB κ, num (m β u) := sum_nonneg fun _ _ => nnonneg _
      have := hb0 β
      simp only [num,card_empty,Nat.cast_zero]
      positivity
  choose QL l1 l2 using hsh
  -- the global nets
  choose QG G1 G2 using fun j : Bool => Geo.global (P := P) (m h) hab j (hP h) (q := q) (E := Eh) (τ := τ)
    (cap := (2*ν:ℕ)*(c0*k/8^h)) hτ (by positivity) hcT PS hPS (mN h) hNq
  let IL := range h ×ˢ bs.K ×ˢ (univ : Finset Bool)
  refine ⟨(range (h+1)).biUnion QS ∪ IL.biUnion QL ∪ univ.biUnion QG,(range (h+1)).biUnion EX,?_,?_,?_⟩
  · have c1 : num ((range (h+1)).biUnion QS) ≤
        ∑ β ∈ range (h+1), ((2*ν:ℕ)*(2*2^(D h)*H*(2*(s β)^2+2*s β)+4*A β) + z β) := by
      refine (nbiUnion _ _).trans (sum_le_sum fun β _ => (g1 β).trans ?_)
      gcongr
    have c2 : num (IL.biUnion QL) ≤ ∑ β ∈ range h, 2*(16002*Nm β/(ν*k/(800*2^d*8^β))*2^(D β)) := by
      refine (nbiUnion _ _).trans ((sum_le_sum fun x _ => l1 x).trans ?_)
      unfold IL
      rw [sum_product]
      apply sum_le_sum
      intro β _
      rw [sum_product]
      simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
      rw [← mul_sum]
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
      rw [← sum_mul,← sum_div,← mul_sum]
      have : ∑ κ ∈ bs.K, ∑ u ∈ PB κ, num (m β u) = ∑ u ∈ PS, num (m β u) :=
        sum_fiberwise_of_maps_to (fun u hu => (bs.mem u hu).1) _
      rw [this]
      have := mN β
      have := hb0 β
      change _ ≤ 16002*Nm β/hb β*2^(D β)
      gcongr
    have c3 : num ((univ : Finset Bool).biUnion QG) ≤ 2*(Eh*Nm h/τ*2^(D h)) := by
      refine (nbiUnion _ _).trans ((sum_le_sum fun j _ => G1 j).trans (le_of_eq ?_))
      simp
    linarith [nunion ((range (h+1)).biUnion QS ∪ IL.biUnion QL) (univ.biUnion QG),
      nunion ((range (h+1)).biUnion QS) (IL.biUnion QL)]
  · refine (nbiUnion _ _).trans (sum_le_sum fun β _ => (g3 β).trans ?_)
    have e1 : (z β:ℝ)*(k/(1000*2^β)/(8*num P)) ≤ z β*(k/(1000*2^β)/(8*num PS)) := by gcongr
    have := nnonneg E
    gcongr
  intro C hc hmiss hcap e he heX hp hq' j D' hD' hDC
  by_contra! hbig
  obtain ⟨ea,eb⟩ := hEs e he
  have hgood : ∀ β ∈ range (h+1), ∃ good : Finset (Fin (2*ν)), (ν:ℝ) ≤ num good ∧
      ∀ D ⊆ PS, (∀ u ∈ D, u ∈ C ∧ Band j e.1 e.2 u) →
        ∑ i ∈ good, num (D.filter fun u => ¬ex β i (bs.bn u) e) ≤
          ∑ u ∈ D, score (m β) j e.1 e.2 u + (2*ν:ℕ)*(k/(1000*2^β)) := fun β hβ =>
    g5 β C hc (fun x hx => hmiss x (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨β,hβ,hx⟩))))
      e he (fun h' => heX (mem_biUnion.mpr ⟨β,hβ,h'⟩)) hp hq' j
  choose! good o1 o2 using hgood
  let nx : ℕ → Plane → ℝ := fun β u => num ((good β).filter fun i => ¬ex β i (bs.bn u) e)
  have capU : ∀ β ≤ h, ∀ D'' ⊆ D', ∀ c, num (D''.filter fun u => sp0 P u/2^(lam β) = c)*(2*ν:ℕ) ≤
      (2*ν:ℕ)*(c0*k/8^β) := by
    intro β hβ D'' hD'' c
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (nmono fun u hu => ?_) (hcap β hβ c)) (Nat.cast_nonneg _)
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hPS (hD' (hD'' hu)),(hDC u (hD'' hu)).1⟩,hu'⟩
  have z0 : (0:ℕ) ∈ range (h+1) := mem_range.mpr (by omega)
  have el0 : ∀ u ∈ D', (ν:ℝ)/2 ≤ nx 0 u := by
    intro u hu
    have : (good 0).filter (fun i => ¬ex 0 i (bs.bn u) e) = good 0 := by
      apply filter_true_of_mem
      intro i _ h'
      have h2 := g4 0 i e
      have h3 : bs.bn u ∈ bs.K.filter (fun k => ex 0 i k e) := mem_filter.mpr ⟨(bs.mem u (hD' hu)).1,h'⟩
      have h4 : (1:ℝ) ≤ num (bs.K.filter fun k => ex 0 i k e) := by
        unfold num; exact_mod_cast card_pos.mpr ⟨_,h3⟩
      norm_num at h2
      linarith
    change _ ≤ num _
    rw [this]
    linarith [o1 0 z0]
  have hlev : ∀ u ∈ D', ∃ β ∈ range (h+1), (ν:ℝ)/2 ≤ nx β u ∧ ∀ γ ∈ range (h+1), (ν:ℝ)/2 ≤ nx γ u → γ ≤ β := by
    intro u hu
    obtain ⟨β,hβ,hm⟩ := exists_max_image ((range (h+1)).filter fun β => (ν:ℝ)/2 ≤ nx β u) id
      ⟨0,mem_filter.mpr ⟨z0,el0 u hu⟩⟩
    exact ⟨β,(mem_filter.mp hβ).1,(mem_filter.mp hβ).2,fun γ hγ hγ' => hm γ (mem_filter.mpr ⟨hγ,hγ'⟩)⟩
  choose! lev v1 v2 v3 using hlev
  let AA : ℕ → Finset Plane := fun β => D'.filter fun u => lev u = β
  obtain ⟨β,hβ,hAA⟩ : ∃ β ∈ range (h+1), k/(10*2^β) ≤ num (AA β) := by
    by_contra! hcon
    have e1 : ∑ β ∈ range (h+1), num (AA β) = num D' := by
      simpa [num] using sum_fiberwise_of_maps_to (fun u hu => v1 u hu) (fun _ : Plane => (1:ℝ))
    have e2 : ∑ β ∈ range (h+1), num (AA β) < ∑ β ∈ range (h+1), k/(10*2^β) :=
      sum_lt_sum_of_nonempty ⟨0,z0⟩ hcon
    have e3 : ∑ β ∈ range (h+1), k/(10*2^β) = k/10*∑ β ∈ range (h+1), (1:ℝ)/2^β := by
      rw [mul_sum]; exact sum_congr rfl fun β _ => by field_simp
    rw [e1,e3,half_sum] at e2
    have : 0 < (2:ℝ)/2^(h+1) := by positivity
    have : k/10*(2-2/2^(h+1)) ≤ k/10*2 := by gcongr; linarith
    linarith
  have hAD : AA β ⊆ D' := filter_subset _ _
  have hβh : β ≤ h := by have := mem_range.mp hβ; omega
  let y : Plane → ℝ := fun u => score (m β) j e.1 e.2 u
  have y0 : ∀ u, 0 ≤ y u := fun u => le_min (Nat.cast_nonneg _) (nnonneg _)
  have yJ : ∀ u, y u ≤ (2*ν:ℕ) := fun u => min_le_left _ _
  have hY : ν*k/(25*2^β) ≤ ∑ u ∈ AA β, y u := by
    have e1 := o2 β hβ (AA β) (hAD.trans hD') (fun u hu => hDC u (hAD hu))
    have inc : ∑ i ∈ good β, num ((AA β).filter fun u => ¬ex β i (bs.bn u) e) =
        ∑ u ∈ AA β, num ((good β).filter fun i => ¬ex β i (bs.bn u) e) := by
      simp only [nfilter]; rw [sum_comm]
    rw [inc] at e1
    have e2 : num (AA β)*((ν:ℝ)/2) ≤ ∑ u ∈ AA β, num ((good β).filter fun i => ¬ex β i (bs.bn u) e) := by
      have : num (AA β)*((ν:ℝ)/2) = ∑ u ∈ AA β, (ν:ℝ)/2 := by simp [num]
      rw [this]
      apply sum_le_sum
      intro u hu
      have := v2 u (hAD hu)
      rw [(mem_filter.mp hu).2] at this
      exact this
    have e3 : k/(10*2^β)*((ν:ℝ)/2) ≤ num (AA β)*((ν:ℝ)/2) := by gcongr
    have e4 : ν*k/(25*2^β) = k/(10*2^β)*((ν:ℝ)/2) - ν*k/2^β*(1/100) := by field_simp; norm_num
    have e5 : ((2*ν:ℕ):ℝ)*(k/(1000*2^β)) = ν*k/2^β*(1/500) := by push_cast; field_simp; norm_num
    have e6 : 0 < ν*k/2^β := by positivity
    rw [e5] at e1
    change _ ≤ ∑ u ∈ AA β, score (m β) j e.1 e.2 u
    linarith
  have inS : ∀ u ∈ D', a0 ≤ u 0 ∧ u 0 ≤ b0 := fun u hu => ⟨(hin u (hD' hu)).1.le,(hin u (hD' hu)).2.le⟩
  rcases hβh.eq_or_lt with rfl|hlt
  · -- top stage
    have := G2 j C hc (fun x hx => hmiss x (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)))
      e.1 hp e.2 hq' ea eb (AA β) (hAD.trans hD') (fun u hu => ⟨(hDC u (hAD hu)).1,inS u (hAD hu),(hDC u (hAD hu)).2⟩)
      (capU β le_rfl _ hAD)
    change ∑ u ∈ AA β, y u ≤ _ at this
    linarith
  -- lower stage: excluded one step higher
  have hγ : β+1 ∈ range (h+1) := mem_range.mpr (by omega)
  let Gd := good (β+1)
  have hGd : (ν:ℝ) ≤ num Gd := o1 _ hγ
  have exc : ∀ u ∈ AA β, num Gd/2 ≤ num (Gd.filter fun i => ex (β+1) i (bs.bn u) e) := by
    intro u hu
    have h1 : ¬(ν:ℝ)/2 ≤ nx (β+1) u := by
      intro h'
      have := v3 u (hAD hu) _ hγ h'
      rw [(mem_filter.mp hu).2] at this
      omega
    push Not at h1
    have h2 := nsplit Gd (fun i => ex (β+1) i (bs.bn u) e)
    change num (Gd.filter fun i => ¬ex (β+1) i (bs.bn u) e) < _ at h1
    linarith
  obtain ⟨i,hi,hi'⟩ : ∃ i ∈ Gd, (∑ u ∈ AA β, y u)/2 ≤ ∑ u ∈ AA β with ex (β+1) i (bs.bn u) e, y u := by
    apply exists_le_of_sum_le
    · apply card_pos.mp
      have : (0:ℝ) < num Gd := by linarith
      exact Nat.cast_pos.mp this
    have e1 : ∑ i ∈ Gd, ∑ u ∈ AA β with ex (β+1) i (bs.bn u) e, y u =
        ∑ u ∈ AA β, y u*num (Gd.filter fun i => ex (β+1) i (bs.bn u) e) := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [nfilter,mul_sum]
      exact sum_congr rfl fun i _ => by split <;> simp
    rw [e1,sum_const,nsmul_eq_mul]
    change num Gd*_ ≤ _
    rw [show num Gd*((∑ u ∈ AA β, y u)/2) = ∑ u ∈ AA β, y u*(num Gd/2) by rw [← sum_mul]; ring]
    exact sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (exc u hu) (y0 u)
  let KX := bs.K.filter fun κ => ex (β+1) i κ e
  have hKX : num KX < 16*2^d*4^β := by
    refine (g4 (β+1) i e).trans_lt ?_
    push_cast
    have t1 : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    have t2 : (1:ℝ) ≤ 2^β := one_le_pow₀ (by norm_num)
    have t3 : (4:ℝ)^β = 2^β*2^β := by rw [← mul_pow]; norm_num
    rw [pow_succ,t3]
    have t4 : ((2:ℝ)^β*2-1)^2 ≤ 4*(2^β*2^β) := by nlinarith
    have t5 : 0 < (2:ℝ)^β*2^β := by positivity
    calc _ ≤ 4*((2:ℝ)^d-1)*(4*(2^β*2^β)) := by
          apply mul_le_mul_of_nonneg_left t4; linarith
      _ < _ := by nlinarith
  have hfib : ∑ u ∈ AA β with ex (β+1) i (bs.bn u) e, y u =
      ∑ κ ∈ KX, ∑ u ∈ (AA β).filter (fun u => ex (β+1) i (bs.bn u) e) with bs.bn u = κ, y u := by
    symm
    apply sum_fiberwise_of_maps_to
    intro u hu
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(bs.mem u (hD' (hAD hu))).1,hu'⟩
  have each : ∀ κ ∈ KX, ∑ u ∈ (AA β).filter (fun u => ex (β+1) i (bs.bn u) e) with bs.bn u = κ, y u ≤ hb β := by
    intro κ hκ
    have hκK := (mem_filter.mp hκ).1
    let B' := ((AA β).filter (fun u => ex (β+1) i (bs.bn u) e)).filter fun u => bs.bn u = κ
    have hB' : B' ⊆ D' := (filter_subset _ _).trans ((filter_subset _ _).trans hAD)
    have hBk : ∀ u ∈ B', bs.bn u = κ := fun u hu => (mem_filter.mp hu).2
    change ∑ u ∈ B', y u ≤ _
    rcases hspec κ hκK with hsp|⟨c,hc'⟩
    · have := l2 (β,κ,j) hsp C hc (fun x hx => hmiss x (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨(β,κ,j),mem_product.mpr ⟨mem_range.mpr hlt,mem_product.mpr ⟨hκK,mem_univ _⟩⟩,hx⟩))))
        e.1 hp e.2 hq' ea eb B' (fun u hu => mem_filter.mpr ⟨hD' (hB' hu),hBk u hu⟩)
        (fun u hu => by
          obtain ⟨_,m1,m2⟩ := bs.mem u (hD' (hB' hu))
          rw [hBk u hu] at m1 m2
          exact ⟨(hDC u (hB' hu)).1,⟨m1,m2⟩,(hDC u (hB' hu)).2⟩) (capU β hβh _ hB')
      exact this.le
    · have h1 : ∑ u ∈ B', y u ≤ num B'*(2*ν:ℕ) := nsum _ _ fun u _ => yJ u
      have h2 : B' = B'.filter fun u => sp0 P u/2^(lam h) = c :=
        (filter_true_of_mem fun u hu => hc' u (hD' (hB' hu)) (hBk u hu)).symm
      have h3 := capU h le_rfl B' hB' c
      rw [← h2] at h3
      have h4 := capL β
      have h5 : (2*ν:ℕ)*(c0*k/8^h) ≤ (2*ν:ℕ)*(c0*k/8^β) := by
        have : (8:ℝ)^β ≤ 8^h := pow_le_pow_right₀ (by norm_num) hβh
        gcongr
      linarith [hb0 β]
  have e1' : ∑ κ ∈ KX, ∑ u ∈ (AA β).filter (fun u => ex (β+1) i (bs.bn u) e) with bs.bn u = κ, y u ≤ num KX*hb β :=
    nsum _ _ each
  rw [← hfib] at e1'
  have e2 : num KX*hb β < 16*2^d*4^β*hb β := mul_lt_mul_of_pos_right hKX (hb0 β)
  have e3 : 16*2^d*4^β*hb β = ν*k/(25*2^β)/2 := by
    unfold hb
    have : (8:ℝ)^β = 4^β*2^β := by rw [← mul_pow]; norm_num
    rw [this]
    field_simp; norm_num
  linarith

end
end P.Lay

-- ===== Asm =====
namespace P.Lay
open Classical Finset P P.Col P.Walk
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

theorem asm {P : Finset Plane} (hxP : Xsep P) {k c0 : ℝ} (hk : 1000 ≤ k) (d h ν : ℕ) (hν : 1 ≤ ν)
    (hc0 : c0 = 1/(2e7*2^d)) (s M z lam D : ℕ → ℕ) (hs : ∀ β, 1 ≤ s β) (hM : ∀ β, 0 < M β)
    (hP : ∀ β, P.card ≤ 2^(lam β+D β)) (H : ℝ) (hH : H = Fintype.card (Pal d)) (A N Nm : ℕ → ℝ)
    (hN : ∀ β, num P ≤ M β*N β)
    (hA : ∀ β, A β = (s β+1)*(s β*(8*(2/((2^β:ℕ):ℝ))^d)) + 3*(H*N β))
    (hNm : ∀ β, Nm β = (2*ν:ℕ)*(H*(2*num P+z β*M β)))
    (q Eh : ℕ) {τ : ℝ} (hτ : 0 < τ) (hq : (q:ℝ)+2*Eh*τ < ν*k/(25*2^h))
    (hcT : (2*ν:ℕ)*(c0*k/8^h) < τ) (hNq : Nm h ≤ 2^Eh*q)
    {hh g : ℕ} (hPc : P.card ≤ 2^(hh+g)) {B2 : ℝ} {B1 : ℕ → ℝ}
    (coarse : ∀ S ⊆ P, S.card ≤ 2^hh → Net S (0.01*k) B2)
    (fine : ∀ β, ∀ S ⊆ P, S.card ≤ 2^(lam β) → Net S (c0*k/8^β) (B1 β))
    {SCt EXt : ℝ} (hSC0 : 0 ≤ SCt) (hEX0 : 0 ≤ EXt)
    (hSC : ∑ β ∈ range (h+1), ((2*ν:ℕ)*(2*2^(D h)*H*(2*(s β)^2+2*s β)+4*A β) + z β) +
        ∑ β ∈ range h, 2*(16002*Nm β/(ν*k/(800*2^d*8^β))*2^(D β)) + 2*(Eh*Nm h/τ*2^(D h)) ≤ SCt)
    (hEX : ∑ β ∈ range (h+1), (Real.exp (-(ν:ℝ)/50)*(num P)^2 +
        Real.exp (2*2^(D h) + 5*A β/(s β+1) - z β*(k/(1000*2^β)/(8*num P)))*((num P)^2*(4*ν))) ≤ EXt)
    (hfin : ((2:ℝ)^g+1)^2*EXt ≤ 0.0001*k^2) :
    Net P k (∑ β ∈ range (h+1), (2:ℝ)^(D β)*B1 β + (2:ℝ)^g*B2 + ((2:ℝ)^g+1)^2*SCt) := by
  have hk0 : 0 < k := by linarith
  have hc0' : 0 < c0 := by rw [hc0]; positivity
  let ce : Plane → ℕ := fun u => sp0 P u/2^hh
  have cem : ∀ u v : Plane, ce u < ce v → u 0 < v 0 := by
    intro u v h
    by_contra! h'
    exact absurd (Nat.div_le_div_right (c := 2^hh) (sp0_mono (P := P) h')) (not_le.mpr h)
  -- one strip
  have one : ∀ x : ℕ × ℕ, ∃ (Q : Finset Plane) (EX : Finset Edge), num Q ≤ SCt ∧ num EX ≤ EXt ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ y ∈ Q, y ∉ C) →
        (∀ β ≤ h, ∀ c, num ((P.filter (· ∈ C)).filter fun u => sp0 P u/2^(lam β) = c) ≤ c0*k/8^β) →
        ∀ p ∈ P, ∀ q' ∈ P, ce p = x.1 → ce q' = x.2 → (p,q') ∉ EX → p ∈ C → q' ∈ C → ∀ j : Bool, ∀ D' ⊆ P,
          (∀ u ∈ D', x.1 < ce u ∧ ce u < x.2) → (∀ u ∈ D', u ∈ C ∧ Band j p q' u) → num D' < k/4 := by
    rintro ⟨c,c'⟩
    let PS := P.filter fun u => c < ce u ∧ ce u < c'
    by_cases hall : PS.Nonempty ∧ (P.filter fun u => ce u ≤ c).Nonempty ∧ (P.filter fun u => c' ≤ ce u).Nonempty
    swap
    · refine ⟨∅,∅,by simpa [num] using hSC0,by simpa [num] using hEX0,?_⟩
      intro C _ _ _ p hp q' hq' h1 h2 _ _ _ j D' hD' hin _
      have : D' = ∅ := by
        by_contra hne
        obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hne
        exact hall ⟨⟨u,mem_filter.mpr ⟨hD' hu,hin u hu⟩⟩,⟨p,mem_filter.mpr ⟨hp,h1.le⟩⟩,⟨q',mem_filter.mpr ⟨hq',h2.ge⟩⟩⟩
      rw [this]
      simp [num]; linarith
    obtain ⟨hne,hl,hr⟩ := hall
    obtain ⟨pl,hpl,hpl'⟩ := exists_max_image _ (fun u : Plane => u 0) hl
    obtain ⟨pr,hpr,hpr'⟩ := exists_min_image _ (fun u : Plane => u 0) hr
    obtain ⟨hpl1,hpl2⟩ := mem_filter.mp hpl
    obtain ⟨hpr1,hpr2⟩ := mem_filter.mp hpr
    have hin : ∀ u ∈ PS, pl 0 < u 0 ∧ u 0 < pr 0 := by
      intro u hu
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hu
      exact ⟨cem _ _ (by omega),cem _ _ (by omega)⟩
    have hab : pl 0 < pr 0 := by obtain ⟨u,hu⟩ := hne; exact (hin u hu).1.trans (hin u hu).2
    let E := (P ×ˢ P).filter fun e : Edge => e.1 0 ≤ pl 0 ∧ pr 0 ≤ e.2 0
    have hE : E.Nonempty := ⟨(pl,pr),mem_filter.mpr ⟨mem_product.mpr ⟨hpl1,hpr1⟩,le_rfl,le_rfl⟩⟩
    have hEn : num E ≤ (num P)^2 := by rw [sq,← nprod]; exact nmono (filter_subset _ _)
    obtain ⟨Q,EX,h1,h2,h3⟩ := strip hxP (filter_subset _ _ : PS ⊆ P) hne hab hin E hE (fun e he => (mem_filter.mp he).2)
      d h ν hν hk0 hc0 s M z lam D hs hM hP H hH A N Nm hN hA hNm q Eh hτ hq hcT hNq
    refine ⟨Q,EX,h1.trans hSC,h2.trans (le_trans (sum_le_sum fun β _ => ?_) hEX),?_⟩
    · have : (0:ℝ) ≤ ν := Nat.cast_nonneg _
      gcongr
    intro C hc hm hcap p hp q' hq' e1 e2 hn hpC hqC j D' hD' hDin hDC
    exact h3 C hc hm hcap (p,q') (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq'⟩,
      hpl' p (mem_filter.mpr ⟨hp,e1.le⟩),hpr' q' (mem_filter.mpr ⟨hq',e2.ge⟩)⟩) hn hpC hqC j D'
      (fun u hu => mem_filter.mpr ⟨hD' hu,hDin u hu⟩) hDC
  choose QS EXS s1 s2 s3 using one
  choose QF f1 f2 using fun β => cells hxP (fine β) (hP β) (by positivity : 0 ≤ c0*k/8^β)
  obtain ⟨QC,c1,c2⟩ := cells hxP coarse hPc (by positivity)
  let I := range (2^g+1) ×ˢ range (2^g+1)
  have cI : num I = ((2:ℝ)^g+1)^2 := by simp [I,num,card_product]; ring
  let EXA := I.biUnion EXS
  have hEXA : num EXA ≤ 0.0001*k^2 := by
    refine (nbiUnion _ _).trans ((nsum _ _ fun x _ => s2 x).trans ?_)
    rw [cI]; exact hfin
  refine ⟨(range (h+1)).biUnion QF ∪ QC ∪ I.biUnion QS,?_,?_⟩
  · change num _ ≤ _
    have q1 := nunion ((range (h+1)).biUnion QF ∪ QC) (I.biUnion QS)
    have q2 := nunion ((range (h+1)).biUnion QF) QC
    have q3 : num ((range (h+1)).biUnion QF) ≤ ∑ β ∈ range (h+1), (2:ℝ)^(D β)*B1 β :=
      (nbiUnion _ _).trans (sum_le_sum fun β _ => f1 β)
    have q4 : num (I.biUnion QS) ≤ ((2:ℝ)^g+1)^2*SCt := by
      refine (nbiUnion _ _).trans ((nsum _ _ fun x _ => s1 x).trans ?_)
      rw [cI]
    linarith
  intro C hc hmass
  by_contra! hmiss
  obtain ⟨S,hs1,hs2,hs3,hs4⟩ := heavy_subset hk hmass
  obtain ⟨A',B',D0,hA1,hB1,hD1,ha,hb',hd,H1⟩ := anchor_sets (hxP.sub hs1) hk hs3
  obtain ⟨p,hp,q',hq',hgood,_⟩ := choose_anchors (hA1.trans hs1) (hB1.trans hs1) hk0
    (by norm_num : (0:ℝ) < 1) ha hb' (fun e => e ∈ EXA) (fun _ => 0) (by simp)
    ((nmono fun e he => (mem_filter.mp he).2 : _ ≤ num EXA).trans hEXA) (by simp; positivity)
  obtain ⟨hpq,hu⟩ := H1 p hp q' hq'
  obtain ⟨j,hj⟩ := band_half hd hu
  let D1 := D0.filter (Band j p q')
  have hD1S : D1 ⊆ S := (filter_subset ..).trans hD1
  let D2 := D1.filter fun u => ce u ≠ ce p ∧ ce u ≠ ce q'
  have cc := c2 C hc (fun x hx => hmiss x (by simp [hx]))
  have hD2 : 0.46*k ≤ num D2 := by
    have hsub : D1 ⊆ D2 ∪ (((P.filter (· ∈ C)).filter fun u => sp0 P u/2^hh = ce p) ∪
        ((P.filter (· ∈ C)).filter fun u => sp0 P u/2^hh = ce q')) := by
      intro u hu
      have h3 : u ∈ P.filter (· ∈ C) := mem_filter.mpr ⟨hs1 (hD1S hu),hs2 u (hD1S hu)⟩
      by_cases h4 : ce u = ce p
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h3,h4⟩))
      by_cases h5 : ce u = ce q'
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h3,h5⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hu,h4,h5⟩)
    have := (nmono hsub).trans ((nunion _ _).trans (add_le_add_right (nunion _ _) _))
    have := cc (ce p)
    have := cc (ce q')
    change 0.482*k ≤ num D1 at hj
    linarith
  have p2 : 0 < 2^hh := by positivity
  have cb : ∀ x : Plane, ce x < 2^g+1 := by
    intro x
    have : sp0 P x ≤ P.card := card_filter_le _ _
    apply Nat.lt_succ_of_le
    apply Nat.div_le_of_le_mul
    rw [← pow_add]
    exact this.trans hPc
  have hI : (ce p,ce q') ∈ I := mem_product.mpr ⟨mem_range.mpr (cb p),mem_range.mpr (cb q')⟩
  have := s3 (ce p,ce q') C hc
    (fun x hx => hmiss x (mem_union_right _ (mem_biUnion.mpr ⟨_,hI,hx⟩)))
    (fun β hβ c => f2 β C hc (fun x hx => hmiss x (mem_union_left _ (mem_union_left _
      (mem_biUnion.mpr ⟨β,mem_range.mpr (by omega),hx⟩)))) c)
    p (hs1 (hA1 hp)) q' (hs1 (hB1 hq')) rfl rfl
    (fun h' => hgood (mem_biUnion.mpr ⟨_,hI,h'⟩)) (hs2 p (hA1 hp)) (hs2 q' (hB1 hq')) j D2
    ((filter_subset _ _).trans (hD1S.trans hs1)) (by
      intro u hu
      obtain ⟨hu,h1,h2⟩ := mem_filter.mp hu
      obtain ⟨b1,b2,_⟩ := (mem_filter.mp hu).2
      have m1 : ce p ≤ ce u := Nat.div_le_div_right (sp0_mono b1.le)
      have m2 : ce u ≤ ce q' := Nat.div_le_div_right (sp0_mono b2.le)
      exact ⟨by omega,by omega⟩)
    (fun u hu => ⟨hs2 u (hD1S (filter_subset _ _ hu)),(mem_filter.mp (filter_subset _ _ hu)).2⟩)
  linarith

end
end P.Lay

-- ===== Num =====
namespace P.Fin
open Classical Finset Real P P.Walk
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

lemma big (C : ℝ) (m : ℕ) : ∃ y0 : ℝ, 1 ≤ y0 ∧ ∀ y ≥ y0, C*(2*(10+log (y^2)))^m ≤ y := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := m)).bound (show (0:ℝ) < 1/((abs C)*6^m+1) by positivity)
  obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp h1
  refine ⟨max 1 (max a (exp 10)),le_max_left _ _,?_⟩
  intro y hy
  have y1 : 1 ≤ y := (le_max_left _ _).trans hy
  have y2 : a ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have y3 : exp 10 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hl : 10 ≤ log y := (Real.le_log_iff_exp_le (by linarith)).mpr y3
  have h2 := ha y y2
  simp only [id,Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ log y) m),abs_of_nonneg (show 0 ≤ y by linarith)] at h2
  have h3 : 2*(10+log (y^2)) ≤ 6*log y := by rw [Real.log_pow]; push_cast; linarith
  have h4 : 0 ≤ 2*(10+log (y^2)) := by rw [Real.log_pow]; push_cast; linarith
  have h5 : (2*(10+log (y^2)))^m ≤ 6^m*log y^m := by rw [← mul_pow]; exact pow_le_pow_left₀ h4 h3 m
  have h6 : (abs C)*(6^m*log y^m) ≤ y := by
    calc _ ≤ (abs C)*(6^m*(1/((abs C)*6^m+1)*y)) := by gcongr
      _ = ((abs C)*6^m)/((abs C)*6^m+1)*y := by ring
      _ ≤ 1*y := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [div_le_one (by positivity)]; linarith
      _ = y := one_mul y
  calc _ ≤ (abs C)*(2*(10+log (y^2)))^m := mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h4 m)
    _ ≤ (abs C)*(6^m*log y^m) := by gcongr
    _ ≤ y := h6

lemma A_le {y B s H A : ℝ} (hy : 1 ≤ y) (hB : 1 ≤ B) (h1 : y*B^18 ≤ s) (h2 : s ≤ 2*(y*B^18)) (hH : 0 ≤ H)
    (hA : A = (s+1)*(s*(8*(2/B)^20))+3*(H*(y^2*B^16))) :
    A ≤ (6*2^23+3*H)*(y^2*B^16) ∧ A/(s+1) ≤ (6*2^23+3*H)*(y/B^2) := by
  have B0 : 0 < B := by linarith
  have y0 : 0 < y := by linarith
  have e0 : 1 ≤ y*B^18 := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ hB)
  have s0 : 0 < s := by linarith
  have h3 : A ≤ (6*2^23+3*H)*(y^2*B^16) := by
    rw [hA]
    have : (s+1)*(s*(8*(2/B)^20)) ≤ (3*(y*B^18))*((2*(y*B^18))*(8*(2/B)^20)) := by
      gcongr
      linarith
    have e : (3*(y*B^18))*((2*(y*B^18))*(8*(2/B)^20)) = 6*2^23*(y^2*B^16) := by field_simp; norm_num
    rw [e] at this
    linarith
  refine ⟨h3,?_⟩
  calc A/(s+1) ≤ (6*2^23+3*H)*(y^2*B^16)/(y*B^18) := by
        apply div_le_div₀ (by positivity) h3 (by positivity) (by linarith)
    _ = _ := by field_simp

lemma N_le {n y B Z0 z M ν H Nm : ℝ} (hn : 0 ≤ n) (hy : 1 ≤ y) (hB : 1 ≤ B) (hBy : B^17 ≤ y) (hZ : 0 ≤ Z0) (hν : 0 ≤ ν)
    (hH : 0 ≤ H) (hM0 : 0 ≤ M) (hz : z ≤ 2*(Z0*y^3/B)) (hM : M ≤ 2*(n/(y^2*B^16)))
    (hN : Nm = 2*ν*(H*(2*n+z*M))) : Nm ≤ ν*(2*H*(2+4*Z0))*(n*y/B^17) := by
  have B0 : 0 < B := by linarith
  have y0 : 0 < y := by linarith
  have h1 : z*M ≤ 4*Z0*(n*y/B^17) := by
    calc _ ≤ (2*(Z0*y^3/B))*(2*(n/(y^2*B^16))) := mul_le_mul hz hM hM0 (by positivity)
      _ = _ := by field_simp; ring
  have h2 : n ≤ n*y/B^17 := by rw [le_div_iff₀ (by positivity)]; gcongr
  rw [hN]
  calc _ ≤ 2*ν*(H*(2*(n*y/B^17)+4*Z0*(n*y/B^17))) := by gcongr
    _ = _ := by ring

lemma shell_le {n k y B ν CN Nm G : ℝ} (hk : 0 < k) (hn : n = k*y^2) (hy : 1 ≤ y) (hB : 1 ≤ B) (hν : 0 < ν)
    (hG : 0 ≤ G) (hN : Nm ≤ ν*CN*(n*y/B^17)) :
    16002*Nm/(ν*k/(800*2^20*B^3))*(G*B^11) ≤ 16002*800*2^20*CN*G*y^3*(1/B^3) := by
  have B0 : 0 < B := by linarith
  have y0 : 0 < y := by linarith
  calc _ ≤ 16002*(ν*CN*(n*y/B^17))/(ν*k/(800*2^20*B^3))*(G*B^11) := by gcongr
    _ = _ := by rw [hn]; field_simp

lemma top_le {n k y B ν CN Nm G Eh τ : ℝ} (hk : 0 < k) (hn : n = k*y^2) (hy : 1 ≤ y) (hB : 1 ≤ B) (hν : 0 < ν)
    (hG : 0 ≤ G) (hCN : 0 ≤ CN) (hE : 0 < Eh) (hE' : Eh ≤ 5*B) (hτ : τ = ν*k/(200*B*Eh)) (hN : Nm ≤ ν*CN*(n*y/B^17)) :
    2*(Eh*Nm/τ*(G*B^11)) ≤ 10000*CN*G*y^3 := by
  have B0 : 0 < B := by linarith
  have y0 : 0 < y := by linarith
  have τ0 : 0 < τ := by rw [hτ]; positivity
  calc _ ≤ 2*(Eh*(ν*CN*(n*y/B^17))/τ*(G*B^11)) := by gcongr
    _ = 400*CN*G*y^3*(Eh^2/B^5) := by rw [hτ,hn]; field_simp; ring
    _ ≤ 400*CN*G*y^3*25 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      calc Eh^2 ≤ (5*B)^2 := by gcongr
        _ = 25*B^2 := by ring
        _ ≤ 25*B^5 := by gcongr <;> norm_num
    _ = _ := by ring

lemma gate_le {y B Bs ν H G A CA s h1 : ℝ} (hy : 1 ≤ y) (hB : 1 ≤ B) (hBs : B ≤ Bs) (hν0 : 0 ≤ ν) (hν : ν ≤ 1001*Bs)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hCA : 0 ≤ CA) (hs0 : 1 ≤ s) (hs : s ≤ 2*(y*B^18)) (hA : A ≤ CA*(y^2*B^16))
    (hA0 : 0 ≤ A) (hh : 0 ≤ h1) (hh1 : h1 ≤ Bs) (hbig : 2002*(32*G*H+4*CA)*Bs^49 ≤ y) :
    h1*(2*ν*(2*(G*Bs^11)*H*(2*s^2+2*s)+4*A)) ≤ y^3 := by
  have b1 : 1 ≤ Bs := hB.trans hBs
  have b0 : 0 < Bs := by linarith
  have B0 : 0 < B := by linarith
  have y0 : 0 < y := by linarith
  have e1 : 2*s^2+2*s ≤ 16*(y^2*Bs^36) := by
    have : s ≤ s^2 := by nlinarith
    have h2 : s^2 ≤ (2*(y*Bs^18))^2 := by gcongr; exact hs.trans (by gcongr)
    have : (2*(y*Bs^18))^2 = 4*(y^2*Bs^36) := by ring
    linarith
  have e2 : A ≤ CA*(y^2*Bs^47) := hA.trans (by
    have : B^16 ≤ Bs^47 := (pow_le_pow_left₀ B0.le hBs 16).trans (pow_le_pow_right₀ b1 (by norm_num))
    gcongr)
  calc _ ≤ Bs*(2*(1001*Bs)*(2*(G*Bs^11)*H*(16*(y^2*Bs^36))+4*(CA*(y^2*Bs^47)))) := by gcongr
    _ = y^2*(2002*(32*G*H+4*CA)*Bs^49) := by ring
    _ ≤ y^2*y := by gcongr
    _ = y^3 := by ring

/-- the exceptional pairs -/
lemma exc_le {L Bs y ν h1 : ℝ} (hy : 1 ≤ y) (hL : L = 10+log (y^2)) (hLB : L ≤ Bs) (hBL : Bs ≤ 2*L) (hν : 1000*L ≤ ν)
    (hν' : ν ≤ 1001*L) (hh0 : 0 ≤ h1) (hh : h1 ≤ Bs) (hbig : 20*Bs^3 ≤ y) {n k : ℝ} (hk : 0 < k) (hn : n = k*y^2) :
    ((2:ℝ)^32+1)^2*(h1*(exp (-ν/50)*n^2+exp (-(y/Bs^2))*(n^2*(4*ν)))) ≤ 0.0001*k^2 := by
  have y0 : 0 < y := by linarith
  have L10 : 10 ≤ L := by rw [hL]; linarith [log_nonneg (one_le_pow₀ (n := 2) hy)]
  have b0 : 0 < Bs := by linarith
  have y2 : y^2 = exp (L-10) := by rw [hL,add_sub_cancel_left,exp_log (by positivity)]
  have n2 : n^2 = k^2*exp (2*L-20) := by
    rw [hn,mul_pow,y2,← Real.exp_nat_mul]; congr 2; push_cast; ring
  have e1 : exp (-ν/50) ≤ exp (-(20*L)) := by apply exp_le_exp.mpr; linarith
  have e2 : exp (-(y/Bs^2)) ≤ exp (-(20*L)) := by
    apply exp_le_exp.mpr
    apply neg_le_neg
    rw [le_div_iff₀ (by positivity)]
    calc 20*L*Bs^2 ≤ 20*Bs*Bs^2 := by gcongr
      _ = 20*Bs^3 := by ring
      _ ≤ y := hbig
  have hLe : L ≤ exp L := by linarith [add_one_le_exp L]
  have ν0 : 0 ≤ ν := by linarith
  have e3 : h1*(1+4*ν) ≤ 8010*(exp L*exp L) := by
    calc _ ≤ (2*L)*(4005*L) := by
          apply mul_le_mul (hh.trans hBL) (by linarith) (by linarith) (by linarith)
      _ = 8010*(L*L) := by ring
      _ ≤ _ := by gcongr
  have e4 : exp (-(20*L))*(exp (2*L-20)*(exp L*exp L)) ≤ exp (-180) := by
    rw [← exp_add,← exp_add,← exp_add]; apply exp_le_exp.mpr; linarith
  have e5 : exp (-180) ≤ 1e-60 := by
    have h20 := exp20
    have : exp (180:ℝ) = (exp 20)^9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [exp_neg,this]
    calc ((exp 20)^9)⁻¹ ≤ ((4e8:ℝ)^9)⁻¹ := by gcongr
      _ ≤ _ := by norm_num
  have k2 : 0 < k^2 := by positivity
  rw [n2]
  calc _ ≤ ((2:ℝ)^32+1)^2*(h1*(exp (-(20*L))*(k^2*exp (2*L-20))+exp (-(20*L))*(k^2*exp (2*L-20)*(4*ν)))) := by gcongr
    _ = ((2:ℝ)^32+1)^2*(k^2*(exp (-(20*L))*(exp (2*L-20)*(h1*(1+4*ν))))) := by ring
    _ ≤ ((2:ℝ)^32+1)^2*(k^2*(exp (-(20*L))*(exp (2*L-20)*(8010*(exp L*exp L))))) := by gcongr
    _ = ((2:ℝ)^32+1)^2*8010*k^2*(exp (-(20*L))*(exp (2*L-20)*(exp L*exp L))) := by ring
    _ ≤ ((2:ℝ)^32+1)^2*8010*k^2*1e-60 := by gcongr; exact e4.trans e5
    _ ≤ _ := by nlinarith only [k2]

lemma ceil_two {x : ℝ} (hx : 1 ≤ x) : x ≤ (⌈x⌉₊:ℝ) ∧ (⌈x⌉₊:ℝ) ≤ 2*x :=
  ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]⟩

end
end P.Fin

-- ===== Main =====
namespace P.Fin
open Classical Finset Real P P.Walk P.Col P.Lay
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1000000

set_option maxHeartbeats 4000000 in
theorem step : ∃ K0 y0 : ℝ, 1 ≤ K0 ∧ 1 ≤ y0 ∧ ∀ K ≥ K0, ∀ P : Finset Plane, Xsep P → ∀ y ≥ y0,
    (∀ S : Finset Plane, S.card < P.card → Xsep S → ∀ y : ℝ, 1 ≤ y →
      Net S (num S/y^2) (K*y^3*(10+log (y^2))^(0:ℝ))) → K*y^3 < num P →
    Net P (num P/y^2) (K*y^3) := by
  obtain ⟨H,hH⟩ : ∃ H : ℝ, H = Fintype.card (Pal 20) := ⟨_,rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; exact Nat.cast_nonneg _
  obtain ⟨c0,hc0⟩ : ∃ c0 : ℝ, c0 = 1/(2e7*2^20) := ⟨_,rfl⟩
  have c00 : 0 < c0 := by rw [hc0]; positivity
  have c01 : 2000*c0 ≤ 1 := by rw [hc0]; norm_num
  have cc1 : 1 ≤ 2/c0 := by rw [le_div_iff₀ c00]; linarith
  obtain ⟨g0,hg0⟩ := pow_unbounded_of_one_lt (400*(2/c0)^3) (one_lt_two (α := ℝ))
  obtain ⟨G,hG⟩ : ∃ G : ℝ, G = 2^g0 := ⟨_,rfl⟩
  rw [← hG] at hg0
  have G400 : 400 ≤ G := by
    have : 1 ≤ (2/c0)^3 := one_le_pow₀ cc1
    linarith
  have G0 : 0 < G := by linarith
  obtain ⟨e0,e00,e01,e02⟩ := eps_ok (c := 2/c0) (G := G) (by positivity) hg0.le G0
  have e03 : e0 ≤ 1 := by
    by_contra! h
    have : 1 ≤ e0^3 := one_le_pow₀ h.le
    have : 400*1 ≤ G*e0^3 := by gcongr
    linarith
  obtain ⟨f0,f00,f01,f02⟩ := eps_ok (c := 200) (G := (2:ℝ)^32) (by norm_num) (by norm_num) (by norm_num)
  have f03 : f0 ≤ 1 := by
    by_contra! h
    have : 1 ≤ f0^3 := one_le_pow₀ h.le
    have : (2:ℝ)^32*1 ≤ 2^32*f0^3 := by gcongr
    norm_num at this
    linarith
  let CA : ℝ := 6*2^23+3*H
  have CA0 : 0 ≤ CA := by positivity
  let Z0 : ℝ := 16000*(5*CA+1)
  have Z01 : 1 ≤ Z0 := by unfold Z0; linarith
  let CN : ℝ := 2*H*(2+4*Z0)
  have CN0 : 0 ≤ CN := by positivity
  let CS : ℝ := 16002*800*2^20*CN*G
  have CS0 : 0 ≤ CS := by positivity
  let CT : ℝ := 1+4*Z0+4*CS+10000*CN*G
  have CT0 : 0 ≤ CT := by positivity
  let Cb : ℝ := 2002*(32*G*H+4*CA)+2*G+100*CN+2^33
  have Cb1 : 2002*(32*G*H+4*CA) ≤ Cb := by unfold Cb; linarith
  have Cb2 : 2*G ≤ Cb := by
    have : 0 ≤ 2002*(32*G*H+4*CA) := by positivity
    unfold Cb; linarith
  have Cb3 : 100*CN ≤ Cb := by
    have : 0 ≤ 2002*(32*G*H+4*CA) := by positivity
    unfold Cb; linarith
  have Cb4 : 2^33 ≤ Cb := by
    have : 0 ≤ 2002*(32*G*H+4*CA) := by positivity
    unfold Cb; linarith
  obtain ⟨y0,hy0,hbig⟩ := big Cb 49
  refine ⟨2*((2^32+1)^2*CT)+1,y0,by linarith [show 0 ≤ ((2:ℝ)^32+1)^2*CT by positivity],hy0,?_⟩
  intro K hK P hx y hy ih hs
  have hKT : ((2:ℝ)^32+1)^2*CT ≤ K/2 := by linarith
  have K1 : 1 ≤ K := by linarith [show 0 ≤ ((2:ℝ)^32+1)^2*CT by positivity]
  have K0 : 0 < K := by linarith
  have y1 : 1 ≤ y := hy0.trans hy
  have y00 : 0 < y := by linarith
  obtain ⟨L,hL⟩ : ∃ L, L = 10+log (y^2) := ⟨_,rfl⟩
  have L10 : 10 ≤ L := by rw [hL]; linarith [log_nonneg (one_le_pow₀ (n := 2) y1)]
  have hb1 := hbig y hy
  rw [← hL] at hb1
  obtain ⟨h',h1',h2'⟩ := exists_nat_pow_near (x := L) (y := 2) (by linarith) (by norm_num)
  obtain ⟨h,hh⟩ : ∃ h, h = h'+1 := ⟨_,rfl⟩
  rw [← hh] at h2'
  obtain ⟨Bs,hBs⟩ : ∃ Bs : ℝ, Bs = 2^h := ⟨_,rfl⟩
  have B1 : L ≤ Bs := by rw [hBs]; exact h2'.le
  have B2 : Bs ≤ 2*L := by rw [hBs,hh,pow_succ]; linarith
  have B10 : 10 ≤ Bs := by linarith
  have B0 : 0 < Bs := by linarith
  have Bone : 1 ≤ Bs := by linarith
  have hb : ∀ c : ℝ, 0 ≤ c → c ≤ Cb → ∀ m ≤ 49, c*Bs^m ≤ y := by
    intro c c0 hc m hm
    refine le_trans ?_ hb1
    have : Bs^m ≤ (2*L)^49 := (pow_le_pow_right₀ Bone hm).trans (pow_le_pow_left₀ B0.le B2 _)
    exact mul_le_mul hc this (by positivity) (c0.trans hc)
  have hb33 : ∀ m ≤ 49, 2^33*Bs^m ≤ y := fun m hm => hb _ (by norm_num) Cb4 m hm
  have ybig : 2^33 ≤ y := by simpa using hb33 0 (by norm_num)
  have hBy : ∀ m ≤ 49, Bs^m ≤ y := fun m hm => le_trans (by
    have : 0 < Bs^m := by positivity
    linarith) (hb33 m hm)
  -- the threshold
  let n := num P
  obtain ⟨k,hk⟩ : ∃ k, k = n/y^2 := ⟨_,rfl⟩
  have hnk : n = k*y^2 := by rw [hk]; field_simp
  have hny : y^3 ≤ n := by
    have : 1*y^3 ≤ K*y^3 := by gcongr
    linarith
  have hky : y ≤ k := by rw [hk,le_div_iff₀ (by positivity)]; linarith
  have n0 : 0 < n := by linarith [show 0 < y^3 by positivity]
  have k0 : 0 < k := by linarith
  have k1000 : 1000 ≤ k := by linarith
  have ny : y ≤ n := by
    refine le_trans ?_ hny
    calc y = y^1 := (pow_one y).symm
      _ ≤ y^3 := pow_le_pow_right₀ y1 (by norm_num)
  change Net P (n/y^2) _
  rw [← hk]
  -- parameters
  obtain ⟨ν,hν⟩ : ∃ ν : ℕ, ν = ⌈1000*L⌉₊ := ⟨_,rfl⟩
  have v1 : 1000*L ≤ ν := by rw [hν]; exact Nat.le_ceil _
  have v2 : (ν:ℝ) ≤ 1001*L := by rw [hν]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 1000*L)]
  have v0 : (1:ℝ) ≤ ν := by linarith
  have v0' : 1 ≤ ν := by exact_mod_cast v0
  let s : ℕ → ℕ := fun β => ⌈y*((2:ℝ)^β)^18⌉₊
  let M : ℕ → ℕ := fun β => ⌈n/(y^2*((2:ℝ)^β)^16)⌉₊
  let z : ℕ → ℕ := fun β => ⌈Z0*y^3/(2:ℝ)^β⌉₊
  let D : ℕ → ℕ := fun β => g0+11*β
  let N : ℕ → ℝ := fun β => y^2*((2:ℝ)^β)^16
  let A : ℕ → ℝ := fun β => (s β+1)*(s β*(8*(2/((2^β:ℕ):ℝ))^20)) + 3*(H*N β)
  let Nm : ℕ → ℝ := fun β => (2*ν:ℕ)*(H*(2*num P+z β*M β))
  have b1 : ∀ β : ℕ, (1:ℝ) ≤ 2^β := fun β => one_le_pow₀ (by norm_num)
  have bB : ∀ β ≤ h, (2:ℝ)^β ≤ Bs := fun β hβ => by rw [hBs]; exact pow_le_pow_right₀ (by norm_num) hβ
  have D2 : ∀ β, (2:ℝ)^(D β) = G*(2^β)^11 := by
    intro β; rw [hG,← pow_mul,← pow_add]; congr 1; simp only [D]; ring
  have eight : ∀ β : ℕ, (8:ℝ)^β = (2^β)^3 := by intro β; rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have s1 : ∀ β, y*((2:ℝ)^β)^18 ≤ s β ∧ (s β:ℝ) ≤ 2*(y*((2:ℝ)^β)^18) := fun β =>
    ceil_two (one_le_mul_of_one_le_of_one_le y1 (one_le_pow₀ (b1 β)))
  have s2 : ∀ β, 1 ≤ s β := by
    intro β
    have : (1:ℝ) ≤ s β := (one_le_mul_of_one_le_of_one_le y1 (one_le_pow₀ (b1 β))).trans (s1 β).1
    exact_mod_cast this
  have M0 : ∀ β, 0 < M β := fun β => Nat.ceil_pos.mpr (by have := b1 β; positivity)
  have M1 : ∀ β, n ≤ M β*N β := by
    intro β
    have := b1 β
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil (n/(y^2*((2:ℝ)^β)^16)))
  have Bpow : ∀ β ≤ h, ∀ m ≤ 49, ((2:ℝ)^β)^m ≤ y := fun β hβ m hm =>
    (pow_le_pow_left₀ (by positivity) (bB β hβ) m).trans (hBy m hm)
  have M2 : ∀ β ≤ h, (M β:ℝ) ≤ 2*(n/(y^2*((2:ℝ)^β)^16)) := by
    intro β hβ
    apply (ceil_two _).2
    rw [le_div_iff₀ (by have := b1 β; positivity),one_mul]
    calc y^2*((2:ℝ)^β)^16 ≤ y^2*y := by gcongr; exact Bpow β hβ 16 (by norm_num)
      _ = y^3 := by ring
      _ ≤ n := hny
  have z1 : ∀ β, Z0*y^3/(2:ℝ)^β ≤ z β := fun β => Nat.le_ceil _
  have z2 : ∀ β ≤ h, (z β:ℝ) ≤ 2*(Z0*y^3/(2:ℝ)^β) := by
    intro β hβ
    apply (ceil_two _).2
    rw [le_div_iff₀ (by have := b1 β; positivity),one_mul]
    calc (2:ℝ)^β = (2^β)^1 := (pow_one _).symm
      _ ≤ y := Bpow β hβ 1 (by norm_num)
      _ = 1*y^1 := by ring
      _ ≤ Z0*y^3 := by gcongr <;> first | exact y1 | norm_num
  have hAA : ∀ β, A β ≤ CA*(y^2*((2:ℝ)^β)^16) ∧ A β/(s β+1) ≤ CA*(y/((2:ℝ)^β)^2) := by
    intro β
    apply A_le y1 (b1 β) (s1 β).1 (s1 β).2 H0
    simp only [A,N]; push_cast; ring
  have A0 : ∀ β, 0 ≤ A β := by intro β; simp only [A,N]; positivity
  have hNN : ∀ β ≤ h, Nm β ≤ ν*CN*(n*y/((2:ℝ)^β)^17) := by
    intro β hβ
    apply N_le n0.le y1 (b1 β) (Bpow β hβ 17 (by norm_num)) (by linarith) (by linarith) H0 (Nat.cast_nonneg _)
      (z2 β hβ) (M2 β hβ)
    simp only [Nm]; push_cast; ring
  -- cells and inductive nets
  have hP1 : 1 ≤ n := by linarith
  have cardP : (P.card:ℝ) = n := rfl
  have hcell : ∀ β, ∃ lam : ℕ, ∃ b : ℝ, P.card ≤ 2^(lam+D β) ∧
      (∀ S ⊆ P, S.card ≤ 2^lam → Net S (c0*k/8^β) b) ∧ (β ≤ h → (2:ℝ)^(D β)*b ≤ K*y^3*(1/10)*(1/2^β)) := by
    intro β
    have bp := b1 β
    by_cases hβ : β ≤ h
    swap
    · refine ⟨P.card,n,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),?_,fun h' => (hβ h').elim⟩
      intro S hS _
      exact Net.self (by positivity) (nmono hS)
    have hGn : (2:ℝ)^(D β) ≤ n := by
      rw [D2]
      refine le_trans ?_ (((hb (2*G) (by positivity) Cb2 11 (by norm_num))).trans ny)
      have : ((2:ℝ)^β)^11 ≤ Bs^11 := pow_le_pow_left₀ (by positivity) (bB β hβ) 11
      have : G*((2:ℝ)^β)^11 ≤ G*Bs^11 := by gcongr
      have : 0 ≤ G*Bs^11 := by positivity
      linarith
    obtain ⟨lam,l1,l2⟩ := _root_.WeakNets.NoLog.P.Walk.height (n := P.card) (G := 2^(D β)) (by positivity) (by
      have : ((2^(D β) : ℕ):ℝ) ≤ (P.card:ℝ) := by push_cast; exact hGn
      exact_mod_cast this) (D β) rfl
    push_cast at l2
    rw [cardP] at l2
    have ε0 : 0 ≤ e0/((2:ℝ)^β)^4 := by positivity
    have ε1 : e0/((2:ℝ)^β)^4 ≤ 1 := (div_le_self e00 (one_le_pow₀ bp)).trans e03
    refine ⟨lam,K*(e0/((2:ℝ)^β)^4)^3*(y^3*(10+log (y^2))^(0:ℝ)),l1,?_,?_⟩
    · intro S hS hSc
      apply child (X := (2:ℝ)^lam) K0.le le_rfl y1 ih _ (hx.sub hS) _ (by positivity) ε0 ε1 _
      · have h1 : (S.card:ℝ) ≤ 2^lam := by exact_mod_cast hSc
        have h2 : 2*n/2^(D β) < n := by
          rw [div_lt_iff₀ (by positivity),D2]
          have : 1 ≤ ((2:ℝ)^β)^11 := one_le_pow₀ bp
          have : 400*1 ≤ G*((2:ℝ)^β)^11 := by gcongr
          nlinarith only [this,n0]
        have : (S.card:ℝ) < P.card := by rw [cardP]; linarith
        exact_mod_cast this
      · unfold num; exact_mod_cast hSc
      · refine l2.trans (le_of_eq ?_)
        rw [D2,eight,mul_pow,div_pow,e01,hnk]
        field_simp
    · intro _
      rw [Real.rpow_zero,mul_one,D2]
      calc _ = K*y^3*(G*e0^3)*(1/2^β) := by field_simp
        _ ≤ _ := by gcongr
  choose lam B1f w1 w2 w3 using hcell
  have h32 : (2:ℝ)^32 ≤ n := by linarith
  obtain ⟨hh1,t1,t2⟩ := _root_.WeakNets.NoLog.P.Walk.height (n := P.card) (G := 2^32) (by positivity) (by
      have : ((2^32 : ℕ):ℝ) ≤ (P.card:ℝ) := by rw [Nat.cast_pow,Nat.cast_ofNat]; exact h32
      exact Nat.cast_le.mp this) 32 rfl
  rw [cardP,Nat.cast_pow,Nat.cast_ofNat] at t2
  have coarse : ∀ S ⊆ P, S.card ≤ 2^hh1 → Net S (0.01*k) (K*f0^3*(y^3*(10+log (y^2))^(0:ℝ))) := by
    intro S hS hSc
    apply child (X := (2:ℝ)^hh1) K0.le le_rfl y1 ih _ (hx.sub hS) _ (by positivity) f00 f03 _
    · have h1 : (S.card:ℝ) ≤ 2^hh1 := by exact_mod_cast hSc
      have h2 : 2*n/2^32 < n := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      have : (S.card:ℝ) < P.card := by rw [cardP]; linarith
      exact_mod_cast this
    · unfold num; exact_mod_cast hSc
    · refine t2.trans (le_of_eq ?_)
      rw [mul_pow,f01,hnk]
      ring
  -- top stage
  obtain ⟨q,hqd⟩ : ∃ q : ℕ, q = ⌊ν*k/(50*Bs)⌋₊ := ⟨_,rfl⟩
  obtain ⟨Eh,hEh⟩ : ∃ Eh : ℕ, Eh = ⌈4*L⌉₊ := ⟨_,rfl⟩
  have E1 : 4*L ≤ Eh := by rw [hEh]; exact Nat.le_ceil _
  have E2 : (Eh:ℝ) ≤ 5*Bs := by rw [hEh]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*L)]
  have E0 : (0:ℝ) < Eh := by linarith
  let τ : ℝ := ν*k/(200*Bs*Eh)
  have τ0 : 0 < τ := by positivity
  have vk : 0 < (ν:ℝ)*k/Bs := by positivity
  have q1 : (q:ℝ) ≤ ν*k/(50*Bs) := by rw [hqd]; exact Nat.floor_le (by positivity)
  have q2 : ν*k/(100*Bs) ≤ q := by
    have h1 := Nat.lt_floor_add_one (ν*k/(50*Bs))
    have h2 : 1 ≤ ν*k/(100*Bs) := by
      rw [le_div_iff₀ (by positivity),one_mul]
      have h3 := hb33 1 (by norm_num)
      rw [pow_one] at h3
      calc 100*Bs ≤ 2^33*Bs := by gcongr; norm_num
        _ ≤ y := h3
        _ ≤ 1*k := by linarith
        _ ≤ ν*k := by gcongr
    have h3 : ν*k/(50*Bs) = ν*k/(100*Bs)+ν*k/(100*Bs) := by field_simp; norm_num
    rw [← hqd] at h1
    linarith
  have hq : (q:ℝ)+2*Eh*τ < ν*k/(25*2^h) := by
    rw [← hBs]
    have e1 : 2*Eh*τ = ν*k/Bs*(1/100) := by unfold τ; field_simp; norm_num
    have e2 : ν*k/(50*Bs) = ν*k/Bs*(1/50) := by field_simp
    have e3 : ν*k/(25*Bs) = ν*k/Bs*(1/25) := by field_simp
    rw [e1,e3]; rw [e2] at q1
    linarith
  have hcT : (2*ν:ℕ)*(c0*k/8^h) < τ := by
    rw [eight,← hBs]
    unfold τ
    push_cast
    have e1 : 2*(ν:ℝ)*(c0*k/Bs^3) = ν*k/(200*Bs*Eh)*(400*c0*Eh/Bs^2) := by field_simp; ring
    rw [e1]
    have e2 : 400*c0*Eh/Bs^2 < 1 := by
      rw [div_lt_one (by positivity)]
      calc 400*c0*Eh ≤ 400*c0*(5*Bs) := by gcongr
        _ = (2000*c0)*Bs := by ring
        _ ≤ 1*Bs := by gcongr
        _ < Bs^2 := by nlinarith only [B10]
    exact mul_lt_of_lt_one_right τ0 e2
  have hNq : Nm h ≤ 2^Eh*q := by
    have h1 : y^4 ≤ (2:ℝ)^Eh := by
      have e1 : y^2 = exp (L-10) := by rw [hL,add_sub_cancel_left,exp_log (by positivity)]
      have e2 : y^4 = exp (2*(L-10)) := by
        rw [show y^4 = (y^2)^2 by ring,e1,← Real.exp_nat_mul]; norm_num
      have e3 : ∀ m : ℕ, (2:ℝ)^m = exp (m*log 2) := fun m => by rw [Real.exp_nat_mul,exp_log (by norm_num)]
      rw [e2,e3 Eh]
      apply exp_le_exp.mpr
      have := Real.log_two_gt_d9
      have : 4*L*(1/2) ≤ Eh*log 2 := by gcongr; linarith
      linarith
    have h2 := hNN h le_rfl
    rw [← hBs] at h2
    have h3 : 100*CN ≤ y := by simpa using hb (100*CN) (by positivity) Cb3 0 (by norm_num)
    calc Nm h ≤ ν*CN*(n*y/Bs^17) := h2
      _ = (100*CN)*y^3/Bs^16*(ν*k/(100*Bs)) := by rw [hnk]; field_simp
      _ ≤ y*y^3/1*(ν*k/(100*Bs)) := by
        gcongr
        exact one_le_pow₀ Bone
      _ = y^4*(ν*k/(100*Bs)) := by ring
      _ ≤ _ := by gcongr
  -- assembling
  let SCt : ℝ := CT*y^3
  let EXt : ℝ := (h+1:ℕ)*(exp (-(ν:ℝ)/50)*n^2+exp (-(y/Bs^2))*(n^2*(4*ν)))
  have hhB : ((h+1:ℕ):ℝ) ≤ Bs := by
    rw [hBs]
    have : h+1 ≤ 2^h := Nat.lt_two_pow_self
    exact_mod_cast this
  have hSC : ∑ β ∈ range (h+1), ((2*ν:ℕ)*(2*2^(D h)*H*(2*(s β)^2+2*s β)+4*A β) + z β) +
        ∑ β ∈ range h, 2*(16002*Nm β/(ν*k/(800*2^20*8^β))*2^(D β)) + 2*(Eh*Nm h/τ*2^(D h)) ≤ SCt := by
    have p1 : ∀ β ∈ range (h+1), ((2*ν:ℕ)*(2*2^(D h)*H*(2*(s β:ℝ)^2+2*s β)+4*A β) + z β) ≤
        y^3/(h+1:ℕ)+2*Z0*y^3*(1/2^β) := by
      intro β hβ
      have hβ' : β ≤ h := by have := mem_range.mp hβ; omega
      have h1 := gate_le (s := s β) (A := A β) (H := H) (G := G) (CA := CA) (ν := ν) (h1 := (h+1:ℕ)) y1 (b1 β) (bB β hβ')
        (by linarith) (by linarith) H0 G0.le CA0 (by exact_mod_cast s2 β) (s1 β).2 (hAA β).1 (A0 β)
        (Nat.cast_nonneg _) hhB (hb _ (by positivity) Cb1 49 le_rfl)
      apply add_le_add
      · rw [le_div_iff₀ (by positivity),mul_comm]
        refine le_trans (le_of_eq ?_) h1
        rw [D2,← hBs]; push_cast; ring
      · refine (z2 β hβ').trans (le_of_eq (by ring))
    have p2 : ∑ β ∈ range (h+1), (y^3/(h+1:ℕ)+2*Z0*y^3*(1/2^β)) ≤ y^3+4*Z0*y^3 := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,half_sum]
      have e1 : ((h+1:ℕ):ℝ)*(y^3/(h+1:ℕ)) = y^3 := by
        have : ((h+1:ℕ):ℝ) ≠ 0 := by positivity
        field_simp
      rw [e1]
      have : 0 < (2:ℝ)/2^(h+1) := by positivity
      have : 2*Z0*y^3*(2-2/2^(h+1)) ≤ 2*Z0*y^3*2 := by gcongr; linarith
      linarith
    have p3 : ∑ β ∈ range h, 2*(16002*Nm β/(ν*k/(800*2^20*8^β))*2^(D β)) ≤ 4*CS*y^3 := by
      have p4 : ∀ β ∈ range h, 2*(16002*Nm β/(ν*k/(800*2^20*8^β))*2^(D β)) ≤ 2*CS*y^3*(1/2^β) := by
        intro β hβ
        have hβ' : β ≤ h := by have := mem_range.mp hβ; omega
        have h1 := shell_le k0 hnk y1 (b1 β) (by linarith : (0:ℝ) < ν) G0.le (hNN β hβ')
        rw [D2,eight]
        have h2 : (1:ℝ)/(2^β)^3 ≤ 1/2^β := by
          apply one_div_le_one_div_of_le (by positivity)
          calc (2:ℝ)^β = (2^β)^1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ (b1 β) (by norm_num)
        have h3 : CS*y^3*(1/(2^β)^3) ≤ CS*y^3*(1/2^β) := by gcongr
        change _ ≤ CS*y^3*(1/(2^β)^3) at h1
        linarith
      refine (sum_le_sum p4).trans ?_
      rw [← mul_sum,half_sum]
      have : 0 < (2:ℝ)/2^h := by positivity
      have : 2*CS*y^3*(2-2/2^h) ≤ 2*CS*y^3*2 := by gcongr; linarith
      linarith
    have p5 : 2*(Eh*Nm h/τ*2^(D h)) ≤ 10000*CN*G*y^3 := by
      rw [D2,← hBs]
      have h2 := hNN h le_rfl
      rw [← hBs] at h2
      exact top_le k0 hnk y1 Bone (by linarith) G0.le CN0 E0 E2 rfl h2
    have p6 := (sum_le_sum p1).trans p2
    have : SCt = y^3+4*Z0*y^3+4*CS*y^3+10000*CN*G*y^3 := by simp only [SCt,CT]; ring
    rw [this]
    linarith
  have hEX : ∑ β ∈ range (h+1), (Real.exp (-(ν:ℝ)/50)*(num P)^2 +
        Real.exp (2*2^(D h) + 5*A β/(s β+1) - z β*(k/(1000*2^β)/(8*num P)))*((num P)^2*(4*ν))) ≤ EXt := by
    refine (sum_le_card_nsmul _ _ (exp (-(ν:ℝ)/50)*n^2+exp (-(y/Bs^2))*(n^2*(4*ν))) ?_).trans (le_of_eq ?_)
    swap
    · rw [card_range,nsmul_eq_mul]
    intro β hβ
    have hβ' : β ≤ h := by have := mem_range.mp hβ; omega
    have bp := b1 β
    have r1 : 2*(2:ℝ)^(D h) ≤ y/((2:ℝ)^β)^2 := by
      rw [D2,← hBs,le_div_iff₀ (by positivity)]
      calc 2*(G*Bs^11)*((2:ℝ)^β)^2 ≤ 2*(G*Bs^11)*Bs^2 := by gcongr; exact bB β hβ'
        _ = 2*G*Bs^13 := by ring
        _ ≤ y := hb (2*G) (by positivity) Cb2 13 (by norm_num)
    have r2 : 5*A β/(s β+1) ≤ 5*CA*(y/((2:ℝ)^β)^2) := by
      rw [mul_div_assoc]; linarith [(hAA β).2]
    have r3 : 2*(5*CA+1)*(y/((2:ℝ)^β)^2) ≤ z β*(k/(1000*2^β)/(8*n)) := by
      calc _ = Z0*y^3/2^β*(k/(1000*2^β)/(8*n)) := by rw [hnk]; simp only [Z0]; field_simp; norm_num
        _ ≤ _ := by gcongr; exact z1 β
    have r4 : y/Bs^2 ≤ y/((2:ℝ)^β)^2 := by gcongr; exact bB β hβ'
    have r5 : 0 ≤ CA*(y/((2:ℝ)^β)^2) := by positivity
    have r6 : exp (2*2^(D h) + 5*A β/(s β+1) - z β*(k/(1000*2^β)/(8*num P))) ≤ exp (-(y/Bs^2)) := by
      apply exp_le_exp.mpr
      change _ - (z β:ℝ)*(k/(1000*2^β)/(8*n)) ≤ _
      linarith
    change _ ≤ exp (-(ν:ℝ)/50)*(num P)^2+exp (-(y/Bs^2))*((num P)^2*(4*ν))
    gcongr
  have hfin : ((2:ℝ)^32+1)^2*EXt ≤ 0.0001*k^2 := by
    apply exc_le y1 hL B1 B2 v1 v2 (Nat.cast_nonneg _) hhB _ k0 hnk
    refine le_trans ?_ (hb33 3 (by norm_num))
    gcongr; norm_num
  have key := asm hx k1000 20 h ν v0' hc0 s M z lam D s2 M0 w1 H hH A N Nm M1 (fun _ => rfl) (fun _ => rfl)
    q Eh τ0 hq hcT hNq t1 coarse w2 (SCt := SCt) (EXt := EXt) (by positivity) (by positivity) hSC hEX hfin
  refine key.mono le_rfl ?_
  have u1 : ∑ β ∈ range (h+1), (2:ℝ)^(D β)*B1f β ≤ K*y^3*(1/10)*2 := by
    refine (sum_le_sum fun β hβ => w3 β (by have := mem_range.mp hβ; omega)).trans ?_
    rw [← mul_sum,half_sum]
    have : 0 < (2:ℝ)/2^(h+1) := by positivity
    gcongr; linarith
  have u2 : (2:ℝ)^32*(K*f0^3*(y^3*(10+log (y^2))^(0:ℝ))) ≤ K*y^3*(1/10) := by
    rw [Real.rpow_zero,mul_one]
    calc _ = K*y^3*(2^32*f0^3) := by ring
      _ ≤ _ := by gcongr
  have u3 : ((2:ℝ)^32+1)^2*SCt ≤ K/2*y^3 := by
    calc _ = ((2:ℝ)^32+1)^2*CT*y^3 := by simp only [SCt]; ring
      _ ≤ _ := by gcongr
  have : 0 < K*y^3 := by positivity
  linarith

lemma trivial_works {k : ℕ} {ε : ℝ} (h : 1 ≤ ε) : Works k ε := by
  intro S
  refine ⟨∅,by simp,fun C _ hC => ?_⟩
  have h1 : ((S.filter (· ∈ C)).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_filter_le _ _)
  have h2 : (1:ℝ)*S.card ≤ ε*S.card := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
  rw [one_mul] at h2
  exact absurd (hC.trans_le h1) (not_lt.mpr h2)

theorem budget : ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : Finset Plane) (y : ℝ), 1 ≤ y →
    Net S (num S/y^2) (K*y^3*(10+log (y^2))^(0:ℝ)) := by
  obtain ⟨K0,y0,hK0,hy0,st⟩ := step
  let K : ℝ := K0+7*y0
  have hK : K0 ≤ K := by simp only [K]; linarith
  have hK2 : 7*y0 ≤ K := by simp only [K]; linarith
  have K00 : 0 < K := by linarith
  have sepcase : ∀ n : ℕ, ∀ S : Finset Plane, S.card = n → Xsep S → ∀ y : ℝ, 1 ≤ y →
      Net S (num S/y^2) (K*y^3*(10+log (y^2))^(0:ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hx y hy
      have y00 : 0 < y := by linarith
      rw [Real.rpow_zero,mul_one]
      by_cases hs : num S ≤ K*y^3
      · exact Net.self (div_nonneg (nnonneg _) (by positivity)) hs
      push Not at hs
      by_cases hyy : y0 ≤ y
      · exact st K hK S hx y hyy (fun T hT hTx z hz => ih T.card (hS ▸ hT) T rfl hTx z hz) hs
      · push Not at hyy
        have hS0 : 0 < num S := lt_of_le_of_lt (by positivity) hs
        have q := quadratic S (num S/y^2) (by positivity)
        refine q.mono le_rfl ?_
        have e : (S.card:ℝ)/(num S/y^2) = y^2 := by
          change num S/(num S/y^2) = y^2
          field_simp
        rw [e]
        apply max_le (by positivity)
        calc
          _ ≤ 7*(y*y^3) := by nlinarith only [(by positivity : 0 < y^4)]
          _ ≤ 7*(y0*y^3) := by gcongr
          _ = (7*y0)*y^3 := by ring
          _ ≤ _ := by gcongr
  refine ⟨K,by linarith,?_⟩
  intro S y hy
  -- remove equal abscissas by a shear
  obtain ⟨z,hz⟩ := separate S
  have inj : Function.Injective (shear z) := Function.LeftInverse.injective (undo z)
  have hcard : num (S.image (shear z)) = num S := by
    unfold num; rw [card_image_of_injective _ inj]
  obtain ⟨Q,hQ,H⟩ := sepcase _ (S.image (shear z)) rfl hz y hy
  rw [hcard] at H
  refine ⟨Q.image (shear (-z)), (Nat.cast_le.mpr card_image_le).trans hQ,?_⟩
  intro C hc h
  let D : Set Plane := {p | shear (-z) p ∈ C}
  have hd : Convex ℝ D := by
    intro p hp q hq u v hu hv hsum
    have eq : shear (-z) (u • p + v • q) = u • shear (-z) p + v • shear (-z) q := by
      apply point_eq
      · change u*p 0 + v*q 0 + -z*(u*p 1+v*q 1) =
          u*(p 0 + -z*p 1)+v*(q 0 + -z*q 1)
        ring
      · rfl
    change shear (-z) _ ∈ C
    rw [eq]
    exact hc hp hq hu hv hsum
  have hs : (S.filter (· ∈ C)).image (shear z) ⊆ (S.image (shear z)).filter (· ∈ D) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1, by
      change shear (-z) _ ∈ C; rw [undo]; exact (mem_filter.mp hp).2⟩
  obtain ⟨p,hp,hp'⟩ := H D hd (h.trans_le (by
    unfold mass
    rw [← card_image_of_injOn (s := S.filter (· ∈ C)) inj.injOn]
    exact Nat.cast_le.mpr (card_le_card hs)))
  exact ⟨_,mem_image_of_mem _ hp,hp'⟩

end
end P.Fin

theorem P.main : P.Target := by
  obtain ⟨K,hK,h⟩ := P.Fin.budget
  obtain ⟨c,hc,H⟩ := P.Strict.target_of_budget hK le_rfl (by norm_num : (0:ℝ) < 1) h
  refine ⟨max c 2,lt_of_lt_of_le hc (le_max_left _ _),?_⟩
  intro k hk
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  by_cases hk3 : 3 ≤ k
  · refine (H k hk3).mono ?_
    rw [zero_mul,Real.rpow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- k = 1, 2: the ratio is at least 1
    have hk2 : (k:ℝ) ≤ 2 := by
      have : k ≤ 2 := by omega
      exact_mod_cast this
    have h1 : (1:ℝ) ≤ max c 2*(k:ℝ)^(-((2:ℝ)/3)) := by
      have h2 : (2:ℝ)⁻¹ ≤ (k:ℝ)^(-((2:ℝ)/3)) := by
        rw [Real.rpow_neg hk0.le]
        apply inv_anti₀ (by positivity)
        calc (k:ℝ)^((2:ℝ)/3) ≤ 2^((2:ℝ)/3) := Real.rpow_le_rpow hk0.le hk2 (by norm_num)
          _ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      calc (1:ℝ) = 2*2⁻¹ := by norm_num
        _ ≤ _ := mul_le_mul (le_max_right _ _) h2 (by norm_num) (by positivity)
    exact P.Fin.trivial_works h1

end WeakNets.NoLog
