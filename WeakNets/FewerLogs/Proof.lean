import Mathlib
import WeakNets.FewerLogs.Statement

namespace WeakNets.FewerLogs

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

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

section Income
variable {ι : Type*} {d : ℕ} (t : Tree d)
  (R : Plane → Finset ι) (w : ℝ → Plane → ι → ℝ) (z : ι → Plane)

def income (C : Set Plane) (a : ℝ) (u : Plane) :=
  if a ∈ t.path u then
    ∑ v ∈ R u with onGraph (line u (z v)) a ∈ C, w a u v
  else 0

lemma income_nn (hw : ∀ a u v, 0 ≤ w a u v) (C : Set Plane) (a : ℝ) (u : Plane) :
    0 ≤ income t R w z C a u := by
  unfold income
  split
  · exact sum_nonneg fun _ _ => hw ..
  · exact le_rfl

lemma cutNet (P : Finset Plane) (b : ℝ) (hb : 0 < b)
    (hw : ∀ a u v, 0 ≤ w a u v) (M : Plane → ℝ)
    (hM : ∀ a u, ∑ v ∈ R u, w a u v ≤ M u) :
    ∃ Q : Finset Plane, num Q * b ≤ d * (∑ u ∈ P, M u) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) →
        ∀ a ∈ t.V, ∑ u ∈ P, income t R w z C a u ≤ b := by
  let f := fun a u => if a ∈ t.path u then M u else 0
  have one (a : ℝ) : ∃ Q : Finset Plane, num Q * b ≤ ∑ u ∈ P, f a u ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) →
        ∑ u ∈ P, income t R w z C a u ≤ b := by
    let A := P.filter fun u => a ∈ t.path u
    obtain ⟨Q,hQ,H⟩ := pick (A.sigma (fun u => R u))
      (fun e => onGraph (line e.1 (z e.2)) a) (fun e => w a e.1 e.2)
      a b hb (fun _ _ => hw ..) (fun _ _ => rfl)
    refine ⟨Q,?_,?_⟩
    · rw [sum_sigma] at hQ
      unfold f
      rw [← sum_filter]
      exact hQ.trans (sum_le_sum fun u _ => hM a u)
    intro C hc hm
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := H C hc (by
      rw [sum_filter,sum_sigma]
      unfold income at h
      rw [← sum_filter] at h
      simp only [sum_filter,A] at h ⊢
      exact h.le)
    exact hm x hx hx'
  choose Q hQ H using one
  refine ⟨t.V.biUnion Q,?_,fun C hc hm a ha => H a C hc
    (fun p hp => hm p (mem_biUnion.mpr ⟨a,ha,hp⟩))⟩
  apply (mul_le_mul_of_nonneg_right (nbiUnion ..) hb.le).trans
  rw [sum_mul]
  apply (sum_le_sum (s := t.V) (fun a _ => hQ a)).trans
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro u _
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h' : (t.V.filter (· ∈ t.path u)).card ≤ d :=
    (card_le_card (fun i hi => (mem_filter.mp hi).2)).trans (t.width u)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h')
    ((sum_nonneg fun _ _ => hw ..).trans (hM 0 u))

end Income

variable {d J : ℕ} (t : Tree d) (P : Finset Plane) (m : Bag J)

def direct (C : Set Plane) (a : ℝ) (u : Plane) :=
  income t m (fun _ _ _ => 1) Prod.snd C a u

def rate (H a : ℝ) (u w : Plane) :=
  let i := dir a u
  let F := front P i u
  if w ∈ F then
    ∑ v ∈ m u, limited (num P) (fee F (slope i false u) H v.2 w)
  else 0

lemma rate_nn (H a : ℝ) (u w : Plane) : 0 ≤ rate P m H a u w := by
  unfold rate
  dsimp only
  split
  · exact sum_nonneg fun _ _ => limited_nn (fee_nonneg ..)
  · exact le_rfl

def angular (H : ℝ) (C : Set Plane) (a : ℝ) (u : Plane) :=
  income t (fun _ => P) (rate P m H) id C a u

lemma crossings {H L b : ℝ} (hH : 0 < H) (hu : H ≤ num P)
    (hl : 1 + Real.log (num P/H) ≤ L) (hb : 0 < b) :
    ∃ Q : Finset Plane, num Q * b ≤ (1+2*L) * d * (∑ u ∈ P, num (m u)) ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ x ∈ Q, x ∉ C) → ∀ a ∈ t.V,
        (∑ u ∈ P, direct t m C a u) ≤ b ∧
        (∑ u ∈ P, angular t P m H C a u) ≤ b := by
  obtain ⟨Q,hQ,HQ⟩ := cutNet t m (fun _ _ _ => 1) Prod.snd P b hb
    (fun _ _ _ => zero_le_one) (fun u => num (m u)) (by simp [num])
  have hc (a u) : ∑ w ∈ P, rate P m H a u w ≤ 2*L * num (m u) := by
    let i := dir a u
    let F := front P i u
    simp only [rate]
    rw [← sum_filter,show P.filter (fun w => w ∈ F) = F by
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset ..))]
    rw [sum_comm,mul_comm (2*L)]
    apply nsum
    exact fun v _ => (fee_bound F _ H _ hH hu _).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  obtain ⟨A,hA,HA⟩ := cutNet t (fun _ => P) (rate P m H) id P b hb (rate_nn P m H)
    (fun u => 2*L*num (m u)) hc
  refine ⟨Q ∪ A,?_,fun C h hm a ha =>
    ⟨HQ C h (fun x hx => hm x (mem_union_left _ hx)) a ha,
      HA C h (fun x hx => hm x (mem_union_right _ hx)) a ha⟩⟩
  rw [← mul_sum] at hA
  linarith only [hQ,hA,mul_le_mul_of_nonneg_right (nunion Q A) hb.le]
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

def obstruct (path : Path) (j : Bool) (u v e : Plane) :=
  Away path u e ∧ above false j u v e

lemma above_dir (i j : Bool) (u v e : Plane) :
    above i j u v e ↔ above false j u v e := by
  cases i
  · rfl
  · change above (!false) j u v e ↔ _
    simp only [above,slope_flip,X_flip,show ∀ x y : ℝ, -x - -y = -(x-y) by intros; ring,
      neg_mul_neg]

lemma direct_point {path : Path} {j : Bool} {p q u v e : Plane} {C : Set Plane}
    (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) (hu : u ∈ C) (he : e ∈ C)
    (bu : Band j p q u) (be : Band j p q e) (ho : OK j p q u v) (h : obstruct path j u v e) :
    ∃ a ∈ path e, a ∈ path u ∧ onGraph (line u v) a ∈ C := by
  obtain ⟨i,hi⟩ : ∃ i, X i u < X i e := by
    rcases lt_or_gt_of_ne h.1.ne with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,neg_lt_neg h⟩
  obtain ⟨a,ha,ha',_,h1,h2⟩ := h.1.cut hi
  have hf : far i p q ∈ C := by unfold far; split <;> assumption
  refine ⟨a,ha',ha,v_inside j hc (on_segment i a (bu.after i) h1
    (h2.trans (be.after i).le) hc hu hf) (on_segment i a hi h1 h2 hc hu he) rfl rfl ?_ ?_⟩
  · rw [line_value i j,line_value i j]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (ho.2 i) (sub_nonneg.mpr h1)) _
  · rw [line_value i j,line_value i j]
    have ht := (above_iff hi).mp ((above_dir i j u v e).mpr h.2)
    exact add_le_add_right (mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr h1)) _

variable {d J : ℕ} (t : Tree d) (m : Bag J) (D : Finset Plane) (j : Bool) (p q : Plane)

def crowded (s : ℝ) (u : Plane) :=
  (m u).filter fun v => OK j p q u v.2 ∧
    1e-11*s ≤ num (D.filter (obstruct t.path j u v.2))

def tangents (s : ℝ) (i : Bool) (u : Plane) :=
  (m u).filter fun v => OK j p q u v.2 ∧
    num (D.filter (obstruct t.path j u v.2)) < 1e-11*s ∧
    slope i j p q ≤ slope i j u v.2

def gainT (s : ℝ) (i : Bool) (u : Plane) :=
  min (J:ℝ) (num (tangents t m D j p q s i u))

lemma score_decomp (s : ℝ) (u : Plane) :
    score m j p q u ≤ num (crowded t m D j p q s u) +
      gainT t m D j p q s false u + gainT t m D j p q s true u := by
  let A := crowded t m D j p q s u
  let B := tangents t m D j p q s false u
  let E := tangents t m D j p q s true u
  have h : ((m u).filter fun v => OK j p q u v.2) ⊆ A ∪ B ∪ E := by
    intro v hv
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    simp only [A,B,E,crowded,tangents,mem_union,mem_filter,hv,hv',true_and]
    rw [show slope true j p q = -slope false j p q from slope_flip false ..,
      show slope true j u v.2 = -slope false j u v.2 from slope_flip false ..]
    grind
  have h1 := (nmono h).trans ((nunion ..).trans (add_le_add (nunion ..) le_rfl))
  change min (J:ℝ) _ ≤ num A + min (J:ℝ) (num B) + min (J:ℝ) (num E)
  have hn := nnonneg A
  have hb := nnonneg B
  have he := nnonneg E
  have hj : (0:ℝ) ≤ J := by positivity
  grind

lemma direct_bound {P : Finset Plane} {C : Set Plane} {b k s : ℝ}
    (hd : D ⊆ P) (hu : num D ≤ 2*k) (hb : 0 ≤ b)
    (hc : Convex ℝ C) (hp : p ∈ C) (hq : q ∈ C) (hC : ∀ u ∈ D, u ∈ C)
    (hB : ∀ u ∈ D, Band j p q u)
    (hpay : ∀ a ∈ t.V, ∑ u ∈ P, direct t m C a u ≤ b) :
    (∑ u ∈ D, num (crowded t m D j p q s u)) * (1e-11*s) ≤ 2*k * (d*b) := by
  let A := crowded t m D j p q s
  have nn (a u) : 0 ≤ direct t m C a u :=
    income_nn t m _ Prod.snd (fun _ _ _ => zero_le_one) C a u
  have one (u) (hu : u ∈ D) (e) (he : e ∈ D) :
      num ((A u).filter fun v => obstruct t.path j u v.2 e) ≤
        ∑ a ∈ t.path e, direct t m C a u := by
    let F := fun a => if a ∈ t.path u then
      (m u).filter fun v => onGraph (line u v.2) a ∈ C else ∅
    have hs : ((A u).filter fun v => obstruct t.path j u v.2 e) ⊆ (t.path e).biUnion F := by
      intro v hv
      obtain ⟨hv,hob⟩ := mem_filter.mp hv
      obtain ⟨hv,ho,-⟩ := mem_filter.mp hv
      obtain ⟨a,ha,ha',hh⟩ := direct_point hc hp hq (hC u hu) (hC e he)
        (hB u hu) (hB e he) ho hob
      exact mem_biUnion.mpr ⟨a,ha,by simp [F,ha',hv,hh]⟩
    apply ((nmono hs).trans (nbiUnion ..)).trans
    apply sum_le_sum
    intro a _
    by_cases h : a ∈ t.path u <;> simp [F,direct,income,h,num]
  rw [sum_mul]
  apply le_trans (b := ∑ u ∈ D, ∑ e ∈ D, ∑ a ∈ t.path e, direct t m C a u)
  · refine sum_le_sum fun u hu => ?_
    have h : (∑ v ∈ A u, 1e-11*s) ≤ ∑ v ∈ A u, num (D.filter (obstruct t.path j u v.2)) :=
      sum_le_sum fun v hv => (mem_filter.mp hv).2.2
    rw [sum_const,nsmul_eq_mul] at h
    apply h.trans
    rw [incidence (A u) D (fun v => obstruct t.path j u v.2)]
    exact sum_le_sum fun e he => one u hu e he
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (d:ℝ)*b))
  apply nsum
  intro e _
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (t.width e)) hb)
  exact nsum _ _ fun a ha => (sum_sub hd (fun _ _ => nn ..)).trans (hpay a (t.sub _ ha))
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

variable {d J : ℕ} (t : Tree d) (m : Bag J) (D : Finset Plane) (j : Bool) (p q : Plane)

lemma pay_angle {P : Finset Plane} {C : Set Plane} {u : Plane} {i : Bool}
    {s a H : ℝ} {g : Plane → ℝ} {F : Finset Plane}
    (ha : a ∈ t.path u) (hd : dir a u = i) (hh : 0 < H)
    (hb : H ≤ num (cone P i j (slope i j p q) g u))
    (hp : ∀ v ∈ tangents t m D j p q s i u, slope i j p q ≤ slope i j u v.2 ∧
      slope i j u v.2 ≤ g u)
    (hf : ∀ w ∈ F, w ∈ cone P i j (slope i j p q) g u ∧ onGraph (line u w) a ∈ C) :
    gainT t m D j p q s i u / min (num P) (num (cone P i j (slope i j p q) g u)) *
      num F ≤ angular t P m H C a u := by
  let Z := cone P i j (slope i j p q) g u
  let A := front P i u
  have hz : Z ⊆ A := filter_subset ..
  have hz' : A ⊆ P := filter_subset ..
  have hsmall := nmono (hz.trans hz')
  have hh' : 0 < num Z := hh.trans_le hb
  unfold angular income
  rw [if_pos ha,min_eq_right hsmall]
  apply le_trans (b := ∑ w ∈ F, rate P m H a u w) _ (sum_sub
    (fun w hw => mem_filter.mpr ⟨hz' (hz (hf w hw).1),(hf w hw).2⟩) (fun _ _ => rate_nn ..))
  rw [mul_comm,show num F = (F.card : ℝ) by rfl,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w hw
  have hw' := (hf w hw).1
  unfold rate
  dsimp only
  rw [hd,if_pos (hz hw'),div_eq_mul_inv]
  apply le_trans (mul_le_mul_of_nonneg_right
    (min_le_right (J:ℝ) (num (tangents t m D j p q s i u))) (inv_nonneg.mpr hh'.le))
  rw [show ∀ s : Finset (Fin J × Plane), num s * (num Z)⁻¹ = ∑ _ ∈ s, (num Z)⁻¹ by
    intro s; simp [num]]
  apply le_trans _ (sum_sub (show tangents t m D j p q s i u ⊆ m u from filter_subset ..) (fun _ _ => limited_nn (fee_nonneg ..)))
  apply sum_le_sum
  intro v hv
  rw [fee_flip _ _ j]
  have hlo := fee_lower A (slope i j u) H _ (g u) v.2 w (hp v hv)
    (mem_filter.mp hw').2 hh hb
  rw [limited,if_pos (((inv_le_inv₀ (hh'.trans_le hsmall) hh').mpr hsmall).trans hlo)]
  exact hlo

lemma angle_bound {P : Finset Plane} {C : Set Plane} (hc : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (hd : D ⊆ P)
    (hC : ∀ u ∈ D, u ∈ C) (hB : ∀ u ∈ D, Band j p q u)
    {k s b : ℝ} (hk : 0 < k) (hr : 0 < s) (hr' : s ≤ k) (hn : 0.001*k ≤ num P)
    (hh : 0 < (J:ℝ)) (hb : 0 ≤ b) (hu : num D ≤ 2*k)
    (hne : ∀ u, num (NearSet t.path P C u) ≤ 0.0003*s)
    (hpay : ∀ a ∈ t.V, ∑ u ∈ P, angular t P m (0.001*k) C a u ≤ b) (i : Bool) :
    ∑ u ∈ D, gainT t m D j p q s i u ≤
      (d*b + 0.000302*s*J) * (1 + Real.log (num P/(0.001*k))) + 0.00135*k*J := by
  letI : NeZero J := ⟨(Nat.cast_pos.mp hh).ne'⟩
  let A := tangents t m D j p q s i
  let U := D.filter fun u => (A u).Nonempty
  let f := gainT t m D j p q s i
  have hU : U ⊆ D := filter_subset ..
  have hP := hU.trans hd
  have eq : ∑ u ∈ D, f u = ∑ u ∈ U, f u := by
    symm
    refine sum_subset hU ?_
    intro u hu hu'
    have he : A u = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => hu' (mem_filter.mpr ⟨hu,h⟩))
    change min (J:ℝ) (num (A u)) = _
    rw [he]; simp [num]
  have sel (u) (h : u ∈ U) := exists_max_image (A u)
    (fun v => slope i j u v.2) (mem_filter.mp h).2
  choose! v hv hmax using sel
  let g := fun u => slope i j u (v u).2
  let F := cone P i j (slope i j p q) g
  have insideF (u) (hu : u ∈ U) (w) (hw : w ∈ A u) :
      slope i j p q ≤ slope i j u w.2 ∧ slope i j u w.2 ≤ g u :=
    ⟨(mem_filter.mp hw).2.2.2,hmax u hu w hw⟩
  let bad := fun u e => obstruct t.path j u (v u).2 e
  have pay_nn (a u) : 0 ≤ angular t P m (0.001*k) C a u :=
    income_nn t _ _ id (rate_nn P m _) C a u
  rw [eq]
  apply transport i t.path bad F _ (fun a u => angular t P m (0.001*k) C a u) hk hr hr' hn
    hh hb (Nat.cast_nonneg d) ((nmono hU).trans hu)
  · intro u hu
    have hx : num (D.filter (bad u)) < 1e-11*s := (mem_filter.mp (hv u hu)).2.2.1
    exact (nmono (filter_subset_filter _ hU)).trans (by linarith)
  · intro u _
    apply le_trans _ (hne u)
    exact nmono fun w hw => mem_filter.mpr
      ⟨hP (mem_filter.mp hw).1,hC _ (hU (mem_filter.mp hw).1),(mem_filter.mp hw).2⟩
  · exact fun _ _ => ⟨le_min hh.le (nnonneg _),min_le_left ..⟩
  · exact fun u => ⟨t.sub _,Nat.cast_le.mpr (t.width _)⟩
  · exact fun a ha => (sum_sub hP (fun _ _ => pay_nn ..)).trans (hpay a ha)
  · exact pay_nn
  intro u hu e he hx hgood
  obtain ⟨a,ha,ha',hsep⟩ := hgood.1.cut hx
  have h1 : below i j g u e := le_of_not_gt fun h =>
    hgood.2.1 ⟨hgood.1,(above_dir i ..).mp h⟩
  have h2 : below i j g e u := le_of_not_gt fun h =>
    hgood.2.2 ⟨hgood.1.symm,(above_dir i ..).mp h⟩
  refine ⟨?_, fun hD => ⟨a,ha',?_⟩⟩
  · obtain ⟨hl,hr⟩ := slope_bounds hx h1 h2
    have hb' : slope i j p q ≤ g e := (insideF e he _ (hv e he)).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hP he,hx⟩,hb'.trans hl,hr⟩
  exact pay_angle t m D j p q ha hsep.1 (by positivity) hD (insideF u hu)
    (cones hc hp hq (hC _ (hU hu)) (hC _ (hU he)) (hB _ (hU hu))
      (hB _ (hU he)) hx h1 h2 hsep)
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

lemma impossible {d J : ℕ} (t : Tree d) (m : Bag J) (D : Finset Plane) (j : Bool) (p q : Plane)
    {P : Finset Plane} {C : Set Plane} (hc : Convex ℝ C)
    (hp : p ∈ C) (hq : q ∈ C) (hd : D ⊆ P)
    (hC : ∀ u ∈ D, u ∈ C) (hB : ∀ u ∈ D, Band j p q u)
    {k s b L : ℝ} (hk : 0 < k) (hr : 0 < s) (hr' : s ≤ k) (hn : 0.001*k ≤ num P)
    (hh : 0 < (J:ℝ)) (hb : 0 < b) (hu : num D ≤ 2*k)
    (hl : 1 + Real.log (num P/(0.001*k)) ≤ L) (hL : 0 < L)
    (he : L*s = k) (hg : d*b ≤ 1e-15*J*s)
    (hne : ∀ u, num (NearSet t.path P C u) ≤ 0.0003*s)
    (hpay : ∀ a ∈ t.V, (∑ u ∈ P, direct t m C a u) ≤ b ∧
      (∑ u ∈ P, angular t P m (0.001*k) C a u) ≤ b) :
    (∑ u ∈ D, score m j p q u) < 0.2*J*k := by
  have h1 : (∑ u ∈ D, num (crowded t m D j p q s u)) ≤ 0.001*J*k := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1e-11*s)
    apply (direct_bound t m D j p q hd hu hb.le hc hp hq hC hB (fun a ha => (hpay a ha).1)).trans
    nlinarith only [mul_le_mul_of_nonneg_left hg hk.le,mul_pos (mul_pos hh hk) hr]
  have h2 (i) : (∑ u ∈ D, gainT t m D j p q s i u) ≤ 0.01*J*k := by
    apply (angle_bound t m D j p q hc hp hq hd hC hB hk hr hr' hn hh hb.le hu hne
      (fun a ha => (hpay a ha).2) i).trans
    have h0 : 0 ≤ (d:ℝ)*b + 0.000302*s*J := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hl h0, mul_le_mul_of_nonneg_right hg hL.le,
      congrArg (fun x : ℝ => x * J) he,mul_pos hh hk]
  have h3 := sum_le_sum (s := D) fun u _ => score_decomp t m D j p q s u
  simp only [sum_add_distrib] at h3
  linarith only [h1,h2 false,h2 true,h3,mul_pos hh hk]

lemma leaf_net (d : ℕ) (P : Finset Plane) (hp : Xsep P) (A b F : ℝ)
    (leaf : ∀ S, num S ≤ A+1 → Net S b F)
    (hb : 0 < b) (hP : num P ≤ (2:ℝ)^d * A + 1) :
    ∃ (t : Tree d) (Q : Finset Plane),
      num Q ≤ (2:ℝ)^d * F ∧
      ∀ C : Set Plane, Convex ℝ C → (∀ p ∈ Q, p ∉ C) →
        ∀ u, num (NearSet t.path P C u) ≤ b := by
  induction d generalizing P with
  | zero =>
    simp only [pow_zero,one_mul] at hP ⊢
    obtain ⟨Q,hQ,H⟩ := leaf P hP
    refine ⟨⟨∅,fun _ => ∅,by simp [num],by simp,by simp,by simp⟩,Q,hQ,?_⟩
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



structure Recipe (n k b : ℝ) where
  d : ℕ
  M : ℕ
  s : ℕ
  j : ℕ
  z : ℕ
  N : ℝ
  T : ℝ
  A : ℝ
  B : ℝ
  F : ℝ
  L : ℝ
  w : ℝ
  X0 : ℝ
  hk : 1000 ≤ k
  hn : k ≤ n
  hw : 0 < w
  hw' : w ≤ k
  hx : 0 < X0
  hj : 0 < 2*j
  hm : 0 < M
  hN : 0 < N
  hL : 0 < L
  hlog : 1 + Real.log (n/(0.001*k)) ≤ L
  he : L*w = k
  hM : n ≤ M*N
  hA : n ≤ (2:ℝ)^d * A + 1
  hc : 2*(s:ℝ) + 1 + 5.0625*N/(s+1) ≤ T
  hb : 2*(s:ℝ)^2 + 324*N ≤ B
  herr : Real.exp (-(j:ℝ)/50)*n^2 +
      Real.exp (T-z*(0.01*k/(8*n))) * (n^2*(4*j)) ≤ 0.0001*k^2
  hgap : d*X0 ≤ 1e-15*(2*j:ℕ)*w
  leaf : ∀ S, num S ≤ A+1 → Net S (0.0003*w) F
  budget : (2:ℝ)^d * F + ((2*j:ℕ)*B + z) +
    ((1+2*L) * d * ((2*j:ℕ)*(2*n + z*(M:ℝ)))) / X0 ≤ b

lemma Recipe.net {P : Finset Plane} {k b : ℝ} (a : Recipe (num P) k b) (hx : Xsep P) :
    Net P k b := by
  have hk : 0 < k := by linarith [a.hk]
  have hn : 0.001*k ≤ num P := by linarith [a.hn]
  have hP : P.Nonempty := card_pos.mp (Nat.cast_pos.mp (hk.trans_le a.hn))
  have hw := a.hw
  have hl := a.hL
  obtain ⟨t,F,hF,HF⟩ := leaf_net a.d P hx a.A (0.0003*a.w) a.F a.leaf (by positivity) a.hA
  obtain ⟨W,m,hW,hM,HW⟩ := supply hP hx a.hk a.M a.s a.j a.z a.N a.T a.B
    a.hm a.hN a.hM a.hc a.hb a.herr
  obtain ⟨Q,hQ,HQ⟩ := crossings t P m (by positivity) hn a.hlog a.hx
  refine ⟨F ∪ W ∪ Q,?_,?_⟩
  · change num _ ≤ _
    apply (nunion ..).trans
    refine le_trans (add_le_add ((nunion ..).trans (add_le_add hF hW))
      ((le_div_iff₀ a.hx).mpr (hQ.trans (mul_le_mul_of_nonneg_left hM (by positivity))))) a.budget
  intro C hc h
  by_contra! hmiss
  have hf := HF C hc (fun u hu => hmiss u (by simp [hu]))
  have hq := HQ C hc (fun u hu => hmiss u (by simp [hu]))
  obtain ⟨p,q,j,D,hp,hq',hd,hu,hC,hB,hi⟩ := HW C hc (fun u hu => hmiss u (by simp [hu])) h
  have h' := impossible t m D j p q hc hp hq' hd hC hB hk a.hw a.hw' hn
    (Nat.cast_pos.mpr a.hj) a.hx hu a.hlog a.hL a.he a.hgap hf hq
  push_cast at h'
  linarith only [hi,h']
lemma Recipe.general {P : Finset Plane} {k b : ℝ} (a : Recipe (num P) k b) : Net P k b := by
  obtain ⟨z,hz⟩ := separate P
  have inj : Function.Injective (shear z) := Function.LeftInverse.injective (undo z)
  have he : num (P.image (shear z)) = num P := by
    unfold num; rw [card_image_of_injOn inj.injOn]
  obtain ⟨Q,hQ,H⟩ := Recipe.net (P := P.image (shear z)) (k := k) (b := b)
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

end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

structure Large (y L D Z : ℝ) : Prop where
  hy : 1 ≤ y
  hL : L = 10 + Real.log (y^2)
  hD : D = 100*(1 + Real.log L)
  hZ : Z = y*L*D
  hbig : L^5 ≤ y

namespace Large
variable {y L D Z : ℝ} (a : Large y L D Z)
include a

lemma ten : 10 ≤ L := by
  rw [a.hL]; linarith [Real.log_nonneg (one_le_pow₀ (n := 2) a.hy)]
lemma lone : 1 ≤ L := by linarith [a.ten]
lemma done' : 1 ≤ D := by rw [a.hD]; linarith [Real.log_nonneg a.lone]
lemma zone : 1 ≤ Z := by
  rw [a.hZ]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a.hy a.lone) a.done'
lemma yp : 0 < y := zero_lt_one.trans_le a.hy
lemma lp : 0 < L := zero_lt_one.trans_le a.lone
lemma dp : 0 < D := zero_lt_one.trans_le a.done'
lemma zp : 0 < Z := zero_lt_one.trans_le a.zone
lemma yL : y*L ≤ Z := by
  rw [a.hZ]
  exact le_mul_of_one_le_right (mul_pos a.yp a.lp).le a.done'
lemma lz : L ≤ Z :=
  (le_mul_of_one_le_left a.lp.le a.hy).trans a.yL
lemma dl : D ≤ L^3 := by
  have hh : D ≤ 100*L := by rw [a.hD]; linarith [Real.log_le_sub_one_of_pos a.lp]
  have h1 : (10:ℝ)^2 ≤ L^2 := by gcongr; exact a.ten
  nlinarith only [hh,mul_le_mul_of_nonneg_right h1 a.lp.le]
lemma lz_le : L*Z ≤ y^2 := by
  rw [a.hZ]
  calc
    _ ≤ L*(y*L*L^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left a.dl (mul_pos a.yp a.lp).le) a.lp.le
    _ = y*L^5 := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left a.hbig a.yp.le
lemma zy : Z ≤ y^2 := (le_mul_of_one_le_left a.zp.le a.lone).trans a.lz_le
lemma gz : L^11 ≤ y^2*Z := by
  have h := mul_le_mul (pow_le_pow_left₀ (pow_nonneg a.lp.le 5) a.hbig 2) a.lz a.lp.le
    (sq_nonneg y)
  convert h using 1
  ring

lemma depth :
    ∃ d : ℕ, (d:ℝ) ≤ D ∧ L^11 ≤ (2:ℝ)^d ∧ (2:ℝ)^d ≤ 2*L^11 := by
  have hl := a.lp
  have h2 : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2' : 0 < Real.log 2 := by linarith
  let d := ⌈11*Real.log L/Real.log 2⌉₊
  have h1 : 11*Real.log L ≤ d * Real.log 2 := (div_le_iff₀ h2').mp (Nat.le_ceil _)
  have h0 := Real.log_nonneg a.lone
  have h3 : (d:ℝ) < 11*Real.log L/Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4 := (lt_div_iff₀ h2').mp (show (d:ℝ)-1 < 11*Real.log L/Real.log 2 by linarith)
  refine ⟨d,?_,?_,?_⟩
  · have he : 11*Real.log L/Real.log 2 ≤ 16*Real.log L := by
      rw [div_le_iff₀ h2']
      nlinarith
    linarith [a.hD]
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    exact h1
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith

lemma logarithm {n k : ℝ} (hk : 0 < k) (he : n = k*y^2) :
    1 + Real.log (n/(0.001*k)) ≤ L := by
  have hy := a.yp
  rw [he,show k*y^2/(0.001*k) = 10^3*y^2 by field_simp; ring,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith [log10,a.hL]

lemma errors {n k : ℝ} {j z : ℕ} (hk : 0 < k) (he : n = k*y^2)
    (hj : 1000*L ≤ j) (hj' : (j:ℝ) ≤ 1001*L) (hz : 1e4*y^2*(16*Z) ≤ z) :
    Real.exp (-(j:ℝ)/50)*n^2 +
      Real.exp (16*Z-z*(0.01*k/(8*n))) * (n^2*(4*j)) ≤ 0.0001*k^2 := by
  have hy := a.yp
  have hl := a.lp
  have hn : 0 < n := he.symm ▸ mul_pos hk (pow_pos hy _)
  have h1 : Real.exp (-(j:ℝ)/50) ≤ Real.exp (-20*L) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (16*Z-z*(0.01*k/(8*n))) ≤ Real.exp (-20*L) := by
    have h : 200*Z ≤ (z:ℝ)*(0.01*k/(8*n)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 0.01*k/(8*n)))
      rw [he]
      exact le_of_eq (by field_simp; ring)
    exact Real.exp_le_exp.mpr (by linarith [a.lz])
  have h3 : Real.exp (-20*L) * (y^2)^2 * L ≤ (10^8 : ℝ)⁻¹ := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_exp,Real.log_pow,Real.log_inv,Real.log_pow]
    push_cast
    rw [Real.log_pow]; push_cast
    have hL := a.hL
    rw [Real.log_pow] at hL; push_cast at hL
    linarith [log10,a.ten,Real.log_le_sub_one_of_pos hl]
  have h4 : 1+4*(j:ℝ) ≤ 4005*L := by linarith [a.ten]
  apply (add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg n))
    (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ n^2*(4*j)))).trans
  rw [he]
  calc
    _ = Real.exp (-20*L) * (y^2)^2 * (1+4*(j:ℝ)) * k^2 := by ring
    _ ≤ Real.exp (-20*L) * (y^2)^2 * (4005*L) * k^2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h3 (sq_nonneg k),sq_nonneg k]

lemma leaf {n k : ℝ} {d : ℕ} (hk : 0 < k) (he : n = k*y^2)
    (hn : (2:ℝ)^d ≤ n) (hl : L^11 ≤ (2:ℝ)^d)
    (S : Finset Plane) (hs : num S ≤ n/(2:ℝ)^d + 1) :
    Net S (0.0003*(k/L)) (5.184e24*(y/L^5)^3*L^5) := by
  have hL := a.lp
  have hy := a.yp
  have ht : 1 ≤ y/L^5 := (one_le_div (by positivity)).mpr a.hbig
  have ht' : y/L^5 ≤ y^2 := (div_le_self hy.le (one_le_pow₀ a.lone)).trans
    (by nlinarith [a.hy])
  refine (log_net S ht).mono ?_ ?_
  · have h1 : 1 ≤ n/(2:ℝ)^d := (one_le_div (by positivity)).mpr hn
    have h2 : num S ≤ 2*(k*y^2/L^11) := by
      rw [← he]
      exact (show num S ≤ 2*(n/(2:ℝ)^d) by linarith).trans
        (by
          have hnn : 0 ≤ n := by linarith [show 0 < (2:ℝ)^d by positivity]
          gcongr)
    apply le_trans (div_le_div_of_nonneg_right h2 (by positivity))
    field_simp
    <;> nlinarith
  have h3 : Real.sqrt (1+Real.log (y/L^5)/17) ≤ L := by
    rw [Real.sqrt_le_iff]
    refine ⟨hL.le,?_⟩
    nlinarith [Real.log_le_log (by positivity) ht',a.hL,a.ten]
  gcongr

end Large
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

lemma ceil_two {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2*x := by
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]

namespace Large
variable {y L D Z : ℝ} (a : Large y L D Z)
include a

lemma layout_size {s : ℕ} (hs : Z ≤ s) (hs' : (s:ℝ) ≤ 2*Z) :
    2*(s:ℝ)+1+5.0625*Z^2/(s+1) ≤ 16*Z ∧
    2*(s:ℝ)^2 + 324*Z^2 ≤ 400*Z^2 := by
  have hz := a.zp
  have hs1 : 5.0625*Z^2/(s+1) ≤ 5.0625*Z := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · linarith [a.zone]
  · nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg s) hs' 2]

lemma cost_cross {n k b d z M : ℝ}
    (hk : 0 < k) (he : n = k*y^2) (hb : 0 < b) (hd0 : 0 ≤ d) (hd : d ≤ D)
    (hz0 : 0 ≤ z) (hz : z ≤ 320000*(y^2*Z)) (hm : M ≤ 2*(n/Z^2)) :
    ((1+2*L) * d * (b*(2*n + z*M))) / (1e-15*b*(k/L)/D) ≤ 3e21*(y^2*Z) := by
  have hy := a.yp
  have hl := a.lp
  have hp := a.dp
  have hZ := a.zp
  have hn : 0 < n := by rw [he]; positivity
  have h1 : z*M ≤ 640000*(y^2*n/Z) := by
    apply (mul_le_mul_of_nonneg_left hm hz0).trans
    apply (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ 2*(n/Z^2))).trans
    exact le_of_eq (by field_simp; ring)
  have h2 : n ≤ y^2*n/Z := (le_div_iff₀ hZ).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_right a.zy hn.le])
  have h3 : 2*n + z*M ≤ 1e6*(y^2*n/Z) := by linarith
  have h4 : (1+2*L)*d ≤ 3*L*D :=
    mul_le_mul (by linarith [a.lone]) hd hd0 (by positivity)
  apply le_trans (b := (3*L*D*(b*(1e6*(y^2*n/Z)))) / (1e-15*b*(k/L)/D))
  · exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hb.le) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h4 (by positivity))) (by positivity)
  rw [he,a.hZ]
  exact le_of_eq (by field_simp; ring)

lemma costs {n k : ℝ} {d j z M : ℕ}
    (hk : 0 < k) (he : n = k*y^2) (hj : 0 < j) (hj' : (j:ℝ) ≤ 1001*L)
    (hd : (d:ℝ) ≤ D) (hu : (2:ℝ)^d ≤ 2*L^11)
    (hz : (z:ℝ) ≤ 320000*(y^2*Z)) (hm : (M:ℝ) ≤ 2*(n/Z^2)) :
    (2:ℝ)^d * (5.184e24*(y/L^5)^3*L^5) + ((2*j:ℕ)*(400*Z^2) + z) +
    ((1+2*L) * d * ((2*j:ℕ)*(2*n + z*(M:ℝ)))) / (1e-15*(2*j:ℕ)*(k/L)/D) ≤
      1e40*(y^2*Z) := by
  have hy := a.yp
  have hl := a.lp
  have hp := a.dp
  have hZ := a.zp
  have h1 : (2:ℝ)^d * (5.184e24*(y/L^5)^3*L^5) ≤ 1.0368e25*(y^2*Z) := by
    apply (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 5.184e24*(y/L^5)^3*L^5)).trans
    calc
      _ = 1.0368e25*(y^2*(y*L)) := by field_simp; ring
      _ ≤ _ := by gcongr; exact a.yL
  have h2 : ((2*j:ℕ):ℝ)*(400*Z^2) ≤ 800800*(y^2*Z) := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hj' (sq_nonneg Z),
      mul_le_mul_of_nonneg_right a.lz_le hZ.le]
  have h3 := a.cost_cross (b := ((2*j:ℕ):ℝ)) hk he (by positivity) (Nat.cast_nonneg d) hd
    (Nat.cast_nonneg z) hz hm
  linarith only [h1,h2,hz,h3,show 0 ≤ y^2*Z by positivity]

lemma make {n k : ℝ} (hn : 1e40*(y^2*Z) ≤ n) (he : n = k*y^2) :
    Nonempty (Recipe n k (1e40*(y^2*Z))) := by
  have hy := a.yp
  have hl := a.lp
  have hp := a.dp
  have hZ := a.zp
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hk : 1000 ≤ k := by
    apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    nlinarith only [hn,he,mul_le_mul_of_nonneg_left a.zone (sq_nonneg y), sq_nonneg y]
  have hk' : 0 < k := by linarith
  have hnk : k ≤ n := he.symm ▸ le_mul_of_one_le_right hk'.le (one_le_pow₀ a.hy)
  have hnZ : Z^2 ≤ n := by
    nlinarith only [hn,mul_le_mul_of_nonneg_right a.zy hZ.le,sq_nonneg Z]
  obtain ⟨d,hd,hl',hu⟩ := a.depth
  have hdn : (2:ℝ)^d ≤ n := by linarith only [hu,a.gz,hn,show 0 < y^2*Z by positivity]
  let M := ⌈n/Z^2⌉₊
  let s := ⌈Z⌉₊
  let j := ⌈1000*L⌉₊
  let z := ⌈1e4*y^2*(16*Z)⌉₊
  have hm : (M:ℝ) ≤ 2*(n/Z^2) := ceil_two ((one_le_div (by positivity)).mpr hnZ)
  have hj : 1000*L ≤ j := Nat.le_ceil _
  have hj0 : 0 < j := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hj)
  have hj' : (j:ℝ) ≤ 1001*L := by
    have he' : (j:ℝ) < 1000*L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [a.lone]
  have hz : 1e4*y^2*(16*Z) ≤ z := Nat.le_ceil _
  have hz' : (z:ℝ) ≤ 320000*(y^2*Z) := by
    have h : 1 ≤ 1e4*y^2*(16*Z) := by
      have h1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) a.hy) a.zone
      linarith
    exact (ceil_two h).trans_eq (by ring)
  obtain ⟨hc,hb⟩ := a.layout_size (Nat.le_ceil Z) (ceil_two a.zone)
  refine ⟨⟨d,M,s,j,z,Z^2,16*Z,n/2^d,400*Z^2,5.184e24*(y/L^5)^3*L^5,L,k/L,
    1e-15*(2*j:ℕ)*(k/L)/D,hk,hnk,by positivity,div_le_self hk'.le a.lone,
    by positivity,by positivity,Nat.ceil_pos.mpr (by positivity),by positivity,hl,
    a.logarithm hk' he,mul_div_cancel₀ _ hl.ne',(div_le_iff₀ (by positivity)).mp (Nat.le_ceil _),
    ?_,hc,hb,a.errors hk' he hj hj' hz,?_,a.leaf hk' he hdn hl',a.costs hk' he hj0 hj' hd hu hz' hm⟩⟩
  · rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]
    linarith
  · apply (mul_le_mul_of_nonneg_right hd (by positivity :
      0 ≤ 1e-15*(2*j:ℕ)*(k/L)/D)).trans
    rw [mul_div_cancel₀ _ hp.ne']

end Large
end
end P

namespace P
open Classical Finset
noncomputable section
set_option linter.all false
set_option maxHeartbeats 1500000

open Real

lemma bounded_scale {y L : ℝ} (hy : 1 ≤ y) (hl : L = 10+log (y^2))
    (hs : y ≤ L^5) : y ≤ 1e15 := by
  have h1 : 10 ≤ L := by linarith [log_nonneg (one_le_pow₀ (n := 2) hy)]
  have hp : 0 < L := by linarith
  have h2 := log_le_log (zero_lt_one.trans_le hy) hs
  have h3 : log L + 1 - L/10^3 ≤ 3*log 10 := by
    have h := log_tangent hp (show (0:ℝ) < 10^3 by norm_num)
    rw [log_pow] at h
    push_cast at h
    exact h
  rw [log_pow] at hl h2
  push_cast at hl h2
  have hu : L ≤ 1000 := by linarith [log10]
  exact hs.trans ((pow_le_pow_left₀ hp.le hu 5).trans (by norm_num))

/-- The net budget at the density parameter 1/y². -/
theorem double_log_net (P : Finset Plane) {y : ℝ} (hy : 1 ≤ y) :
    let L := 10+log (y^2)
    let D := 100*(1+log L)
    Net P (num P/y^2) (1e40*(y^2*(y*L*D))) := by
  let L := 10+log (y^2)
  let D := 100*(1+log L)
  let Z := y*L*D
  have hL : 1 ≤ L := by unfold L; linarith [log_nonneg (one_le_pow₀ (n := 2) hy)]
  have hD : 1 ≤ D := by unfold D; linarith [log_nonneg hL]
  have hp := zero_lt_one.trans_le hy
  have hz : y ≤ Z := (le_mul_of_one_le_right hp.le hL).trans
    (le_mul_of_one_le_right (by positivity) hD)
  have hz' := hp.trans_le hz
  change Net P _ (1e40*(y^2*Z))
  by_cases hn : num P ≤ 1e40*(y^2*Z)
  · exact Net.self (div_nonneg (nnonneg P) (by positivity)) hn
  rcases le_total (L^5) y with h | h
  · have a : Large y L D Z := ⟨hy,rfl,rfl,rfl,h⟩
    obtain ⟨A⟩ := a.make (k := num P/y^2) (le_of_not_ge hn)
      (div_mul_cancel₀ _ (by positivity)).symm
    exact A.general
  have hsmall := bounded_scale hy (L := L) rfl h
  have hP : 0 < num P := lt_trans (by positivity) (lt_of_not_ge hn)
  apply (quadratic P (num P/y^2) (by positivity)).mono le_rfl
  apply max_le (by positivity)
  change 6.36563*(num P/(num P/y^2))^2 - 1 ≤ _
  rw [show num P/(num P/y^2) = y^2 by field_simp]
  have h2 : 6.36563*y^2 ≤ 1e40*Z := by
    nlinarith only [hsmall,hz,hp,mul_le_mul_of_nonneg_left hsmall hp.le]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg y)]

lemma invert_budget {K y : ℝ} (hK : 2 ≤ K) (hy : 1 ≤ y)
    (he : y^3*(1e48*(log K*(1+log (log K)))) = K) :
    let L := 10 + log (y^2)
    1e40*(y^2*(y*L*(100*(1+log L)))) ≤ K := by
  have ha : 0.69 ≤ log K := by
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hK,log_two_gt_d9]
  have hb : 0.3 ≤ 1+log (log K) := by
    have hv := log_le_log (by norm_num : (0:ℝ) < 2⁻¹) (show (2:ℝ)⁻¹ ≤ log K by linarith)
    rw [log_inv] at hv
    linarith [log_two_lt_d9]
  have h1 : 1 ≤ 1e48*(log K*(1+log (log K))) := by
    nlinarith only [mul_le_mul ha hb (by norm_num) (by linarith)]
  have h2 : y^2 ≤ K := calc
    _ ≤ y^3 := pow_le_pow_right₀ hy (by decide)
    _ ≤ _ := he ▸ le_mul_of_one_le_right (by positivity) h1
  let L := 10+log (y^2)
  have hL : 1 ≤ L := by unfold L; linarith [log_nonneg (one_le_pow₀ (n := 2) hy)]
  have h3 : L ≤ 20*log K := by
    unfold L
    linarith [log_le_log (by positivity : 0 < y^2) h2]
  have h4 : 1+log L ≤ 20*(1+log (log K)) := by
    have ht := log_le_log (zero_lt_one.trans_le hL) h3
    rw [show (20:ℝ) = 2*10 by norm_num,log_mul (by norm_num) (by linarith : log K ≠ 0),
      log_mul (by norm_num) (by norm_num)] at ht
    linarith [log10,log_two_lt_d9]
  have hu : 1e40*(L*(100*(1+log L))) ≤ 1e48*(log K*(1+log (log K))) := by
    nlinarith only [mul_le_mul h3 h4 (by linarith [log_nonneg hL]) (by linarith),
      mul_le_mul ha hb (by norm_num) (by linarith)]
  change 1e40*(y^2*(y*L*(100*(1+log L)))) ≤ K
  linarith only [he,mul_le_mul_of_nonneg_left hu (show 0 ≤ y^3 by positivity)]

lemma final_scale {k : ℕ} {y : ℝ} (hk : 2 ≤ (k:ℝ)) (hy : 0 < y)
    (he : y^3*(1e48*(log k*(1+log (log k)))) = k) :
    Works k ((y^2)⁻¹) := by
  intro P
  have hn : Net P (num P/y^2) k := by
    rcases le_total 1 y with h|h
    · exact (double_log_net P h).mono le_rfl (invert_budget hk h he)
    apply Net.trivial _ (by positivity)
    change num P ≤ num P/y^2
    exact (le_div_iff₀ (by positivity)).mpr
      (mul_le_of_le_one_right (nnonneg _) (by nlinarith))
  obtain ⟨Q,hQ,H⟩ := hn
  refine ⟨Q,Nat.cast_le.mp hQ,?_⟩
  intro C hc h
  exact H C hc (by rw [div_eq_mul_inv,mul_comm]; exact h)

end

theorem main : Target := by
  refine ⟨(1e48:ℝ)^((2:ℝ)/3),by positivity,?_⟩
  intro k hk
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hp : (0:ℝ) < k := by linarith
  have ha : 0.69 ≤ Real.log k := by
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hk',Real.log_two_gt_d9]
  have hb : 0 < 1+Real.log (Real.log k) := by
    have hv := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
      (show (2:ℝ)⁻¹ ≤ Real.log k by linarith)
    rw [Real.log_inv] at hv
    linarith [Real.log_two_lt_d9]
  let u := Real.log k*(1+Real.log (Real.log k))
  have hu : 0 < u := mul_pos (by linarith) hb
  let x := (k:ℝ)/(1e48*u)
  have hx : 0 < x := by unfold x; positivity
  let y := x^((1:ℝ)/3)
  have hy : 0 < y := by unfold y; positivity
  have he : y^3*(1e48*u) = (k:ℝ) := by
    unfold y
    rw [← Real.rpow_mul_natCast hx.le,show (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
    exact div_mul_cancel₀ _ (by positivity)
  have eq : (y^2)⁻¹ = (1e48:ℝ)^((2:ℝ)/3) * u^((2:ℝ)/3) * (k:ℝ)^(-((2:ℝ)/3)) := by
    unfold y
    rw [← Real.rpow_mul_natCast hx.le,show (1:ℝ)/3 * (↑(2:ℕ):ℝ) = 2/3 by norm_num]
    unfold x
    rw [Real.div_rpow hp.le (by positivity),Real.mul_rpow (by norm_num) hu.le,
      Real.rpow_neg hp.le,inv_div,div_eq_mul_inv]
  exact eq ▸ final_scale hk' hy he

end P

end WeakNets.FewerLogs
