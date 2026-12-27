import Mathlib
import WeakNets.QuarticLower.Statement

namespace WeakNets.QuarticLower

/-!
# A quartic family of directions for planar weak epsilon-nets

The abscissa has a different speed on different source lines.
The same integer code enters the leading slope and the quadratic vector.
Subtracting the tangent leaves a separate height scale for every quadruple.

The hull, generic projection, and counting arguments build on accepted_triples.
-/

/-! ## Half-spaces and linear forms -/
noncomputable section
open Finset
open scoped Classical
namespace P.Grow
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


end P.Grow

end


noncomputable section
open Finset
namespace P.Grow

variable {ι : Type*} [Fintype ι]

/- Choosing a generic coefficient vector. -/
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

end P.Grow

end
/-! ## Powers -/

noncomputable section
open Finset
open scoped Classical
namespace P.Quads

structure Quad (m : ℕ) where
  i : Fin m
  j : Fin m
  k : Fin m
  h : Fin m
  deriving Fintype, DecidableEq

variable {m : ℕ}

/-- Base-m rank and the positive integer carried on the two extra slots. -/
def E (a : Quad m) : ℕ := m*(m*(m*a.i.val + a.j.val) + a.k.val) + a.h.val
def code (a : Quad m) := E a + 1

def bExp (i j : Fin m) : ℕ := m*m + m + m*m*(m*i.val + j.val)
def l (h : Fin m) : ℕ := m*m + m - h.val
def v (k : Fin m) : ℕ := m*k.val

lemma digit_bound {n u : ℕ} (hu : u < n) (i : Fin m) : m*u + i.val < m*n := by
  have h := Nat.mul_le_mul_left m (show u+1 ≤ n from hu)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

lemma code_le (a : Quad m) : code a ≤ m^4 := by
  have h := digit_bound (digit_bound (digit_bound a.i.isLt a.j) a.k) a.h
  rw [show m^4 = m*(m*(m*m)) by ring]
  exact h

lemma digit_unique {x y : ℕ} {i j : Fin m} (e : m*x+i.val = m*y+j.val) :
    x = y ∧ i = j := by
  have h : i = j := by
    apply Fin.ext
    have := congrArg (fun z => z % m) e
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this
  rw [h] at e
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt i.isLt) (Nat.add_right_cancel e), h⟩

lemma eqQuad {a b : Quad m} (hi : a.i = b.i) (hj : a.j = b.j) (hk : a.k = b.k)
    (hh : a.h = b.h) : a = b := by
  cases a; cases b
  simp_all only

lemma E_inj : Function.Injective (E (m := m)) := by
  intro a b e
  obtain ⟨e₁,hh⟩ := digit_unique e
  obtain ⟨e₂,hk⟩ := digit_unique e₁
  obtain ⟨hi,hj⟩ := digit_unique e₂
  exact eqQuad (Fin.ext hi) hj hk hh

lemma levels (a : Quad m) : v a.k < l a.h := by
  have h := Nat.mul_le_mul_left m a.k.isLt.le
  unfold v l
  omega

lemma scales (a : Quad m) : bExp a.i a.j + v a.k = E a + l a.h := by
  unfold bExp v E l
  rw [Nat.add_sub_assoc (show a.h.val ≤ m from a.h.isLt.le) (m*m)]
  have he : a.h.val + (m-a.h.val) = m := by omega
  linear_combination (norm := ring) -he

lemma card_quad : Fintype.card (Quad m) = m^4 := by
  let e : Quad m ≃ Fin m × Fin m × Fin m × Fin m :=
    ⟨fun a => (a.i,a.j,a.k,a.h),fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp; ring

variable {R : ℝ}

def H (R : ℝ) (a : Quad m) : ℝ := R^l a.h
def ideal (R : ℝ) (a : Quad m) : ℝ := code a * H R a - R^v a.k
def Close (R : ℝ) (a : Quad m) (s : ℝ) : Prop := |s * H R a - ideal R a| ≤ 1/2

lemma H_one (hR : 100 ≤ R) (a : Quad m) : 1 ≤ H R a :=
  one_le_pow₀ (by linarith)

lemma H_pos (hR : 100 ≤ R) (a : Quad m) : 0 < H R a :=
  lt_of_lt_of_le one_pos (H_one hR a)

lemma jump (hR : 100 ≤ R) {i j : ℕ} (h : i < j) :
    100 * R^i ≤ R^j := by
  have r : 1 ≤ R := by linarith
  calc
    _ ≤ R^i * R := by rw [mul_comm]; gcongr
    _ = R^(i+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ r h

lemma slope_bounds (hR : 100 ≤ R) {a : Quad m} {s : ℝ} (hs : Close R a s) :
    (code a:ℝ) - 1/4 ≤ s ∧ s ≤ code a := by
  have hv := one_le_pow₀ (by linarith : 1 ≤ R) (n := v a.k)
  have hj : 100 * R^v a.k ≤ H R a := jump hR (levels a)
  unfold Close ideal at hs
  rw [abs_le] at hs
  constructor <;> apply le_of_mul_le_mul_right _ (H_pos hR a) <;> linarith

lemma gap (hR : 100 ≤ R) {a b : Quad m} (hne : a ≠ b)
    {s t : ℝ} (hs : Close R a s) (ht : Close R b t) :
    1/2 ≤ |s-t| ∧ |s-t| ≤ 2 * (m:ℝ)^4 := by
  have ha := slope_bounds hR hs
  have hb := slope_bounds hR ht
  constructor
  · have hn : code a ≠ code b := fun e => hne (E_inj (Nat.succ.inj e))
    rcases lt_or_gt_of_ne hn with e|e
    · have h : (code a:ℝ)+1 ≤ code b := by exact_mod_cast e
      linarith [neg_le_abs (s-t)]
    · have h : (code b:ℝ)+1 ≤ code a := by exact_mod_cast e
      linarith [le_abs_self (s-t)]
  · have h₁ : (code a:ℝ) ≤ (m:ℝ)^4 := by exact_mod_cast code_le a
    have h₂ : (code b:ℝ) ≤ (m:ℝ)^4 := by exact_mod_cast code_le b
    have h₃ : 1 ≤ (code a:ℝ) := by exact_mod_cast (show 1 ≤ code a by unfold code; omega)
    have h₄ : 1 ≤ (code b:ℝ) := by exact_mod_cast (show 1 ≤ code b by unfold code; omega)
    rw [abs_le]
    constructor <;> linarith

lemma curv (hR : 100 ≤ R) {a : Quad m} {s : ℝ} (hs : Close R a s) :
    R^E a/2 ≤ R^bExp a.i a.j * code a - s * R^bExp a.i a.j ∧
    R^bExp a.i a.j * code a - s * R^bExp a.i a.j ≤ 2 * R^E a := by
  have hr : 1 ≤ R := by linarith
  have hv := one_le_pow₀ hr (n := v a.k)
  unfold Close ideal at hs
  rw [abs_le] at hs
  have he : R^bExp a.i a.j * R^v a.k = R^E a * H R a := by
    rw [← pow_add, scales, pow_add]; rfl
  have h1 : R^v a.k/2 ≤ code a * H R a - s * H R a := by linarith
  have h2 : code a * H R a - s * H R a ≤ 2 * R^v a.k := by linarith
  have hp := (one_le_pow₀ hr (n := bExp a.i a.j)).trans' (by norm_num : (0:ℝ) ≤ 1)
  constructor <;> apply le_of_mul_le_mul_right _ (H_pos hR a) <;>
    linarith only [he, mul_le_mul_of_nonneg_left h1 hp, mul_le_mul_of_nonneg_left h2 hp]

end P.Quads
end

/-! ## At most two large heights -/

noncomputable section
open Finset
open scoped Classical
namespace P.Quads
variable {m : ℕ} {R : ℝ}

def Big (R Q d h s : ℝ) (a : Quad m) :=
  Close R a s ∧ R^E a/8 ≤ d-s*h ∧ d-s*h ≤ 18*Q^4*R^E a

lemma far {Q : ℝ} (hQ : 1 ≤ Q) (hr : 1000000*Q ≤ R) {i j : ℕ} (h : i < j) :
    1000000*Q*R^i ≤ R^j := by
  have r : 1 ≤ R := by linarith
  calc
    _ ≤ R^i * R := by rw [mul_comm]; gcongr
    _ = R^(i+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ r h

lemma hband {Q : ℝ} (hQ : 1 ≤ Q) (hr : 1000000*Q^5 ≤ R)
    (hq : (m:ℝ)^4 = Q)
    {d h s s₀ : ℝ} {a o : Quad m}
    (ha : Big R Q d h s a) (ho : Big R Q d h s₀ o) (e : E o < E a) :
    R^E a ≤ 32 * (|h| * Q) ∧ |h| ≤ 36*Q^4*R^E a := by
  have h5 : 1 ≤ Q^5 := one_le_pow₀ hQ
  have h4 : 1000000*Q^4 ≤ R := le_trans (by gcongr; norm_num) hr
  have r : 100 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  obtain ⟨gs,gt⟩ := gap r (show a ≠ o by rintro rfl; omega) ha.1 ho.1
  rw [hq] at gt
  have h0 : R^E a/16 ≤ (s₀-s)*h := by
    linarith only [ha.2.1, ho.2.2, far (one_le_pow₀ hQ) h4 e, show 0 ≤ R^E a by positivity]
  have h1 : (s₀-s)*h ≤ 18*Q^4*R^E a := by
    linarith only [ha.2.2, ho.2.1, show 0 ≤ R^E o by positivity]
  have eq : (s₀-s)*h = |h| * |s-s₀| := by
    rw [abs_sub_comm s s₀, mul_comm |h|, ← abs_mul, abs_of_nonneg (by linarith [show 0 ≤ R^E a by positivity] : 0 ≤ (s₀-s)*h)]
  constructor
  · linarith only [h0, eq, mul_le_mul_of_nonneg_left gt (abs_nonneg h)]
  · linarith only [h1, eq, mul_le_mul_of_nonneg_left gs (abs_nonneg h)]

lemma bandUniq {Q H : ℝ} (hQ : 1 ≤ Q) (hr : 1000000*Q^5 ≤ R) {x y : ℕ}
    (h1 : R^x ≤ 32 * (H * Q)) (h2 : H ≤ 36*Q^4*R^y) : x ≤ y := by
  have h5 : 1 ≤ Q^5 := one_le_pow₀ hQ
  have hr0 : 0 < R := by linarith
  by_contra! hh
  have ha := far h5 hr hh
  have hb := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Q)
  linarith only [ha,hb,h1, show 0 < Q^5 * R^y by positivity]

lemma few {α : Type*} (T : Finset α) (a : α → Quad m) (s : α → ℝ)
    {Q d h : ℝ} (hQ : 1 ≤ Q) (hr : 1000000*Q^5 ≤ R) (hq : (m:ℝ)^4 = Q)
    (ha : Set.InjOn a T) (hb : ∀ p ∈ T, Big R Q d h (s p) (a p)) :
    T.card ≤ 2 := by
  by_cases ht : T.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨o,ho,hmin⟩ := T.exists_min_image (fun p => E (a p)) ht
  let U := T.erase o
  have hh : ∀ p ∈ U, R^E (a p) ≤ 32 * (|h| * Q) ∧ |h| ≤ 36*Q^4*R^E (a p) := by
    intro p hp
    obtain ⟨hn,hp'⟩ := mem_erase.mp hp
    exact hband hQ hr hq (hb p hp') (hb o ho) ((hmin p hp').lt_of_ne fun e =>
      hn (ha hp' ho (E_inj e.symm)))
  have : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp p' hp'
    apply ha (mem_of_mem_erase hp) (mem_of_mem_erase hp')
    apply E_inj
    exact Nat.le_antisymm (bandUniq hQ hr (hh p hp).1 (hh p' hp').2)
      (bandUniq hQ hr (hh p' hp').1 (hh p hp).2)
  unfold U at this
  rw [card_erase_of_mem ho] at this
  omega

end P.Quads
end

/-! ## Lines -/

noncomputable section
open Finset
open scoped Classical
namespace P.Quads

/- The first two coordinates are padding and time. The six blocks are I,J,K,H,J',H'. -/
abbrev Ix (m : ℕ) := Unit ⊕ Unit ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m
abbrev Vec (m : ℕ) := Ix m → ℝ
abbrev Row (m : ℕ) := Quad m × Vec m
variable {m : ℕ}
abbrev timeIx : Ix m := .inr (.inl ())
abbrev ai (i : Fin m) : Ix m := .inr (.inr (.inl i))
abbrev aj (i : Fin m) : Ix m := .inr (.inr (.inr (.inl i)))
abbrev ak (i : Fin m) : Ix m := .inr (.inr (.inr (.inr (.inl i))))
abbrev ah (i : Fin m) : Ix m := .inr (.inr (.inr (.inr (.inr (.inl i)))))
abbrev ajp (i : Fin m) : Ix m := .inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))
abbrev ahp (i : Fin m) : Ix m := .inr (.inr (.inr (.inr (.inr (.inr (.inr (i)))))))

def w (a : Quad m) : Vec m
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl i)) => if i = a.i then 1 else 0
  | .inr (.inr (.inr (.inl i))) => if i = a.j then 1 else 0
  | .inr (.inr (.inr (.inr (.inl i)))) => if i = a.k then 1 else 0
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => if i = a.h then 1 else 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => if i = a.j then code a else 0
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (i))))))) => if i = a.h then code a else 0

/-- In one of the four unit-speed blocks, two types select disjoint positions. -/
lemma sep {a b : Quad m} (hne : a ≠ b) : ∃ x : Ix m, ∃ y, w a x = 1 ∧ w b x = 0 ∧
    w a y = 0 ∧ w b y = 1 ∧ (∀ d : Quad m, w d x = 0 ∨ w d y = 0) := by
  by_cases hi : a.i = b.i
  swap
  · refine ⟨ai a.i, ai b.i, by simp [w], by simp [w, hi], by simp [w, Ne.symm hi], by simp [w], ?_⟩
    intro d
    by_cases he : a.i = d.i
    · right; simp [w, ← he, Ne.symm hi]
    · left; simp [w, he]
  by_cases hj : a.j = b.j
  swap
  · refine ⟨aj a.j, aj b.j, by simp [w], by simp [w, hj], by simp [w, Ne.symm hj], by simp [w], ?_⟩
    intro d
    by_cases he : a.j = d.j
    · right; simp [w, ← he, Ne.symm hj]
    · left; simp [w, he]
  by_cases hk : a.k = b.k
  swap
  · refine ⟨ak a.k, ak b.k, by simp [w], by simp [w, hk], by simp [w, Ne.symm hk], by simp [w], ?_⟩
    intro d
    by_cases he : a.k = d.k
    · right; simp [w, ← he, Ne.symm hk]
    · left; simp [w, he]
  have hh : a.h ≠ b.h := fun e => hne (eqQuad hi hj hk e)
  · refine ⟨ah a.h, ah b.h, by simp [w], by simp [w, hh], by simp [w, Ne.symm hh], by simp [w], ?_⟩
    intro d
    by_cases he : a.h = d.h
    · right; simp [w, ← he, Ne.symm hh]
    · left; simp [w, he]

lemma dot (c : Vec m) (a : Quad m) :
    c ⬝ᵥ w a = c timeIx + c (ai a.i) + c (aj a.j) + c (ak a.k) + c (ah a.h)
      + c (ajp a.j) * code a + c (ahp a.h) * code a := by
  simp only [dotProduct, Fintype.sum_sum_type, w]
  simp
  ring

def absc (R : ℝ) : Vec m
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => R^l i
  | _ => 0

lemma Xw (R : ℝ) (a : Quad m) : absc R ⬝ᵥ w a = H R a := by
  rw [dot]
  simp [absc,H]

def center (R : ℝ) : Vec m
  | .inr (.inr (.inr (.inr (.inl i)))) => -R^v i
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (i))))))) => R^l i
  | _ => 0

lemma center_dot (R : ℝ) (a : Quad m) : center R ⬝ᵥ w a = ideal R a := by
  rw [dot]
  simp only [center, ideal, H]
  ring

def width (m : ℕ) : ℝ := 1 / (32 * ((m:ℝ)^4 + 1))

lemma width_pos (m : ℕ) : 0 < width m := by unfold width; positivity

lemma center_bound {c : Vec m} {R : ℝ}
    (hc : ∀ x, c x ∈ Set.Ioo (center R x) (center R x + width m)) (a : Quad m) :
    |c ⬝ᵥ w a - ideal R a| < 1/4 := by
  have hw := width_pos m
  have he : width m * ((m:ℝ)^4 + 1) = 1/32 := by
    unfold width; field_simp
  have he₁ : width m ≤ 1/32 := by
    linarith [show 0 ≤ width m * (m:ℝ)^4 by positivity]
  have hcode : (code a:ℝ) ≤ (m:ℝ)^4 := by exact_mod_cast code_le a
  have he₂ : width m * code a ≤ 1/32 := by
    linarith [mul_le_mul_of_nonneg_left hcode hw.le]
  have hc' : ∀ x, center R x < c x ∧ c x < center R x + 1/32 := by
    intro x
    exact ⟨(hc x).1, (hc x).2.trans_le (by gcongr)⟩
  have hcm : ∀ x, center R x * code a ≤ c x * code a ∧
      c x * code a ≤ center R x * code a + 1/32 := by
    intro x
    have h0 : 0 ≤ (code a:ℝ) := by positivity
    exact ⟨mul_le_mul_of_nonneg_right (hc x).1.le h0,
      by linarith only [mul_le_mul_of_nonneg_right (hc x).2.le h0, he₂]⟩
  rw [← center_dot, dot, dot, abs_lt]
  constructor <;> linarith only [hc' timeIx, hc' (ai a.i), hc' (aj a.j), hc' (ak a.k),
    hc' (ah a.h), hcm (ajp a.j), hcm (ahp a.h)]

def F (R : ℝ) (p : Vec m) := ∑ i : Fin m, ∑ j : Fin m, R^bExp i j * (p (ai i) * p (aj j))
def G (R : ℝ) (p : Vec m) := ∑ i : Fin m, ∑ j : Fin m, R^bExp i j * (p (ai i) * p (ajp j))

def DF (R : ℝ) (p : Vec m) (a : Quad m) :=
  ∑ i : Fin m, ∑ j : Fin m, R^bExp i j * (p (ai i) * w a (aj j) + w a (ai i) * p (aj j))
def DG (R : ℝ) (p : Vec m) (a : Quad m) :=
  ∑ i : Fin m, ∑ j : Fin m, R^bExp i j * (p (ai i) * w a (ajp j) + w a (ai i) * p (ajp j))

lemma Fline (R : ℝ) (p : Vec m) (a : Quad m) (t : ℝ) :
    F R (p + t • w a) = F R p + t * DF R p a + R^bExp a.i a.j * t^2 := by
  have hw : F R (w a) = R^bExp a.i a.j := by simp [F,w]
  rw [← hw]
  unfold F DF
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Gline (R : ℝ) (p : Vec m) (a : Quad m) (t : ℝ) :
    G R (p + t • w a) = G R p + t * DG R p a + R^bExp a.i a.j * code a * t^2 := by
  have hw : G R (w a) = R^bExp a.i a.j * code a := by simp [G,w]
  rw [← hw]
  unfold G DG
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

def pos (p : Row m) (t : ℝ) := p.2 + t • w p.1
def em (c : Vec m) (R δ : ℝ) (x : Vec m) : Plane :=
  Grow.pt (absc R ⬝ᵥ x + δ * F R x) (c ⬝ᵥ x + δ * G R x)
def vert (c : Vec m) (R δ : ℝ) (p : Row m) (t : ℕ) : Plane :=
  em c R δ (pos p t)
def hull (c : Vec m) (R δ : ℝ) (p : Row m) (T : Finset ℕ) :=
  convexHull ℝ ((T.image (vert c R δ p) : Finset Plane) : Set Plane)
def act (c : Vec m) (R δ : ℝ) (q : ℕ) (p : Row m) (z : Plane) :=
  z ∈ hull c R δ p (range q)
lemma subact {c : Vec m} {R δ : ℝ} {q : ℕ} {p : Row m} {T : Finset ℕ} {z : Plane}
    (ht : T ⊆ range q) (hz : z ∈ hull c R δ p T) : act c R δ q p z :=
  convexHull_mono (Finset.coe_subset.mpr (image_mono _ ht)) hz
end P.Quads
end

/-! ## Reparametrizing a row by its unperturbed abscissa -/

noncomputable section
namespace P.Quads
variable {m : ℕ} {R : ℝ}

def wn (R : ℝ) (a : Quad m) := (H R a)⁻¹ • w a
def origin (R : ℝ) (p : Row m) := p.2 - (absc R ⬝ᵥ p.2) • wn R p.1
def timeAt (R : ℝ) (p : Row m) (x : ℝ) := (x - absc R ⬝ᵥ p.2) * (H R p.1)⁻¹

lemma parametrization (R : ℝ) (p : Row m) (x : ℝ) :
    pos p (timeAt R p x) = origin R p + x • wn R p.1 := by
  unfold pos timeAt origin wn
  rw [mul_smul, sub_smul]
  abel

lemma restore (hR : 100 ≤ R) (p : Row m) (t : ℝ) :
    origin R p + (absc R ⬝ᵥ pos p t) • wn R p.1 = pos p t := by
  rw [← parametrization]
  congr 1
  unfold timeAt pos
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, Xw, add_sub_cancel_left,
    mul_assoc, mul_inv_cancel₀ (H_pos hR _).ne', mul_one]

lemma orig_ne {p q : Row m} (hp : p.2 timeIx = 0) (hq : q.2 timeIx = 0)
    (hn : p ≠ q) (he : p.1 = q.1) (R : ℝ) : origin R p ≠ origin R q := by
  intro e
  unfold origin wn at e
  rw [he, ← mul_smul, ← mul_smul] at e
  have et := congrFun e timeIx
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp, hq,
    show w q.1 timeIx = 1 by rfl, mul_one, zero_sub, neg_inj] at et
  rw [et] at e
  exact hn (Prod.ext he (sub_left_inj.mp e))

lemma wn_ne (hR : 100 ≤ R) {a b : Quad m} (hne : a ≠ b) : wn R a ≠ wn R b := by
  obtain ⟨x, _, h1, h2, _⟩ := sep hne
  intro e
  have h := congrFun e x
  simp only [wn, Pi.smul_apply, smul_eq_mul, h1, h2, mul_one, mul_zero] at h
  exact (inv_ne_zero (H_pos hR a).ne') h

lemma ind (hR : 100 ≤ R) (a b d : Quad m) (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d) (r : ℝ) :
    wn R a - wn R d ≠ r • (wn R a - wn R b) := by
  intro he
  obtain ⟨x,y,hx,hx',hy,hy',hd⟩ := sep h1
  rcases hd d with e|e
  · have ee := congrFun he x
    simp only [wn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx, hx', e, mul_zero,
      sub_zero, mul_one] at ee
    have er : r = 1 := mul_right_cancel₀ (inv_ne_zero (H_pos hR a).ne') (by rw [one_mul, ← ee])
    rw [er, one_smul] at he
    exact wn_ne hR h3 (sub_right_inj.mp he.symm)
  · have ee := congrFun he y
    simp only [wn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy, hy', e, mul_zero,
      zero_sub, mul_one, sub_self] at ee
    have er : r = 0 := (mul_eq_zero.mp ee.symm).resolve_right
      (neg_ne_zero.mpr (inv_ne_zero (H_pos hR b).ne'))
    rw [er, zero_smul] at he
    exact wn_ne hR h2 (sub_eq_zero.mp he)

def conc (R : ℝ) (p q r : Row m) : Prop :=
  ∃ u : ℝ, origin R p - origin R q = u • (wn R p.1 - wn R q.1) ∧
    origin R p - origin R r = u • (wn R p.1 - wn R r.1)

/-- The time coordinate converts concurrency at a common abscissa back to
concurrency at a common time, even when the abscissa speeds are different. -/
lemma sync {p q : Row m} {u : ℝ} (hp : p.2 timeIx = 0) (hq : q.2 timeIx = 0)
    (e : origin R p - origin R q = u • (wn R p.1 - wn R q.1)) :
    pos q (timeAt R p (-u)) = pos p (timeAt R p (-u)) := by
  have he : pos q (timeAt R q (-u)) = pos p (timeAt R p (-u)) := by
    rw [parametrization, parametrization, neg_smul, neg_smul]
    rw [smul_sub] at e
    linear_combination (norm := abel) -e
  have et := congrFun he timeIx
  simp only [pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, hq,
    show w q.1 timeIx = 1 by rfl, show w p.1 timeIx = 1 by rfl, mul_one, zero_add] at et
  rw [et] at he
  exact he

end P.Quads
end

/-! ## Generic -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Quads
open P.Grow (lin eval_lin lin_ne_zero common_ratio hull_le hull_lt)
variable {m : ℕ}

lemma generic_box {κ : Type*} (R : ℝ) (K : Finset κ) (p : κ → MvPolynomial (Ix m) ℝ)
    (h : ∀ i ∈ K, p i ≠ 0) :
    ∃ c : Vec m, (∀ x, c x ∈ Set.Ioo (center R x) (center R x + width m)) ∧
      ∀ i ∈ K, MvPolynomial.eval c (p i) ≠ 0 := by
  by_contra! hno
  have : ∏ i ∈ K, p i = 0 := by
    apply MvPolynomial.funext_set (fun x => Set.Ioo (center R x) (center R x + width m))
      (fun _ => Set.Ioo_infinite (by linarith [width_pos m]))
    intro c hc
    obtain ⟨i, hi, h0⟩ := hno c (fun u => hc u (Set.mem_univ u))
    rw [map_prod, map_zero]
    exact prod_eq_zero hi h0
  obtain ⟨i, hi, h0⟩ := prod_eq_zero_iff.mp this
  exact h i hi h0

def distTy (p q r : Row m) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1
def det (R : ℝ) (c : Vec m) (p q r : Row m) : ℝ :=
  (c ⬝ᵥ (origin R p - origin R q)) * (c ⬝ᵥ (wn R p.1 - wn R r.1)) -
  (c ⬝ᵥ (origin R p - origin R r)) * (c ⬝ᵥ (wn R p.1 - wn R q.1))

lemma get_c {R : ℝ} (hR : 100 ≤ R) (I : Finset (Row m))
    (htime : ∀ p ∈ I, p.2 timeIx = 0) :
    ∃ c : Vec m, (∀ a, |c ⬝ᵥ w a - ideal R a| < 1/4) ∧
    (∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.1 = q.1 → c ⬝ᵥ (origin R p - origin R q) ≠ 0) ∧
    (∀ p ∈ I, ∀ q ∈ I, ∀ r ∈ I, distTy p q r → ¬conc R p q r → det R c p q r ≠ 0) := by
  let A := Row m
  let P1 : A × A → MvPolynomial (Ix m) ℝ := fun q =>
    if origin R q.1 ≠ origin R q.2 then lin (origin R q.1 - origin R q.2) else 1
  let P3 : A × A × A → MvPolynomial (Ix m) ℝ := fun q =>
    if distTy q.1 q.2.1 q.2.2 ∧ ¬ conc R q.1 q.2.1 q.2.2 then
      lin (origin R q.1 - origin R q.2.1) * lin (wn R q.1.1 - wn R q.2.2.1) -
        lin (origin R q.1 - origin R q.2.2) * lin (wn R q.1.1 - wn R q.2.1.1) else 1
  have g1 : ∀ q, P1 q ≠ 0 := by
    intro q
    simp only [P1]
    split_ifs with h
    · exact lin_ne_zero (sub_ne_zero.mpr h)
    · exact one_ne_zero
  have g3 : ∀ q, P3 q ≠ 0 := by
    intro q
    simp only [P3]
    split_ifs with h
    · obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
      intro h0
      apply h4
      refine common_ratio (ind hR _ _ _ h1 h2 h3) (ind hR _ _ _ h2 h1 h3.symm) ?_
      intro c
      have := congrArg (MvPolynomial.eval c) h0
      simp only [map_sub, map_mul, eval_lin, map_zero] at this
      linarith
    · exact one_ne_zero
  obtain ⟨c, hcb, hc⟩ := generic_box R ((I ×ˢ I) ×ˢ (I ×ˢ I ×ˢ I)) (fun q => P1 q.1 * P3 q.2)
    (fun q _ => mul_ne_zero (g1 _) (g3 _))
  refine ⟨c, center_bound hcb, ?_, ?_⟩
  · intro p hp q hq ne eq
    have := hc ((p,q),(p,p,p)) (by simp [hp,hq])
    rw [map_mul] at this
    simpa only [P1, ite_eq_left (orig_ne (htime p hp) (htime q hq) ne eq R), eval_lin] using left_ne_zero_of_mul this
  · intro p hp q hq r hr ht hn
    have := hc ((p,p),(p,q,r)) (by simp [hp,hq,hr])
    rw [map_mul] at this
    simpa only [P3, ite_eq_left (And.intro ht hn), map_sub, map_mul, eval_lin, det] using
      right_ne_zero_of_mul this

lemma ev_small {M κ : ℝ} (hM : 0 ≤ M) (hκ : 0 < κ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 ∧ δ * M < κ := by
  have h : Set.Ioo (0:ℝ) (min 1 (κ / (M + 1))) ∈ 𝓝[>] (0:ℝ) :=
    Ioo_mem_nhdsGT (lt_min one_pos (by positivity))
  filter_upwards [h] with δ hδ
  have h1 := hδ.2.trans_le (min_le_left _ _)
  have h2 := hδ.2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  refine ⟨hδ.1, h1.le, ?_⟩
  nlinarith [hδ.1]

lemma strip (c : Vec m) {R : ℝ} (hR : 100 ≤ R) (q : ℕ) (p : Row m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ z, act c R δ q p z →
    |c ⬝ᵥ origin R p + z 0 * (c ⬝ᵥ wn R p.1) - z 1| ≤ δ*M := by
  let f : ℕ → ℝ := fun t => F R (pos p t) * (c ⬝ᵥ wn R p.1) - G R (pos p t)
  let M := ∑ t ∈ range q, |f t|
  refine ⟨M, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro δ hδ z hz
  have h : ∀ x ∈ (↑((range q).image (vert c R δ p)) : Set Plane),
      - (δ*M) ≤ c ⬝ᵥ origin R p + x 0 * (c ⬝ᵥ wn R p.1) - x 1 ∧
      c ⬝ᵥ origin R p + x 0 * (c ⬝ᵥ wn R p.1) - x 1 ≤ δ*M := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    have e : c ⬝ᵥ origin R p + vert c R δ p t 0 * (c ⬝ᵥ wn R p.1) - vert c R δ p t 1 = δ * f t := by
      have et := congrArg (fun x => c ⬝ᵥ x) (restore hR p t)
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at et
      simp only [vert, em, Grow.pt_x, Grow.pt_y, f]
      rw [← et]
      ring
    rw [e, ← abs_le, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun t => |f t|) (fun _ _ => abs_nonneg _) ht) hδ.le
  rw [abs_le]
  unfold act hull at hz
  constructor
  · have hi := hull_le hz (-(c ⬝ᵥ wn R p.1)) 1 (δ*M + c ⬝ᵥ origin R p)
      (fun x hx => by linarith [(h x hx).1])
    linarith
  · have hi := hull_le hz (c ⬝ᵥ wn R p.1) (-1) (δ*M - c ⬝ᵥ origin R p)
      (fun x hx => by linarith [(h x hx).2])
    linarith

lemma pair (c : Vec m) {R : ℝ} (hR : 100 ≤ R) (q : ℕ) (p p' : Row m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ z, act c R δ q p z → act c R δ q p' z →
    |c ⬝ᵥ (origin R p - origin R p') + z 0 * (c ⬝ᵥ (wn R p.1 - wn R p'.1))| ≤ δ*M := by
  obtain ⟨M,hM,h⟩ := strip c hR q p
  obtain ⟨N,hN,h'⟩ := strip c hR q p'
  refine ⟨M+N, by positivity, ?_⟩
  intro δ hδ z a a'
  have hh := abs_le.mp (h δ hδ z a)
  have hh' := abs_le.mp (h' δ hδ z a')
  rw [dotProduct_sub,dotProduct_sub,abs_le]
  constructor <;> linarith

lemma farTriple {c : Vec m} {R : ℝ} (hR : 100 ≤ R) (q : ℕ) (p₁ p₂ p₃ : Row m) (hc : det R c p₁ p₂ p₃ ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z, act c R δ q p₁ z → act c R δ q p₂ z → act c R δ q p₃ z → False := by
  obtain ⟨M,hM,h⟩ := pair c hR q p₁ p₂
  obtain ⟨M',hM',h'⟩ := pair c hR q p₁ p₃
  unfold det at hc
  generalize c ⬝ᵥ (origin R p₁ - origin R p₂) = A at *
  generalize c ⬝ᵥ (origin R p₁ - origin R p₃) = B at *
  generalize c ⬝ᵥ (wn R p₁.1 - wn R p₂.1) = F at *
  generalize c ⬝ᵥ (wn R p₁.1 - wn R p₃.1) = G at *
  filter_upwards [ev_small (M := M * |G| + M' * |F|) (by positivity) (abs_pos.mpr hc)]
    with δ ⟨h0, _, h2⟩ z a1 a2 a3
  have e1 := h δ h0 z a1 a2
  have e2 := h' δ h0 z a1 a3
  have : A * G - B * F = (A + z 0 * F) * G - (B + z 0 * G) * F := by ring
  have h3 : |A * G - B * F| ≤ δ * M * |G| + δ * M' * |F| := by
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  linarith

def Good (I : Finset (Row m)) (c : Vec m) (R δ : ℝ) (q : ℕ) :=
    (∀ p ∈ I, ∀ p' ∈ I, ∀ z, act c R δ q p z → act c R δ q p' z → p.1 = p'.1 → p = p') ∧
    (∀ p ∈ I, ∀ p' ∈ I, ∀ p'' ∈ I, ∀ z, act c R δ q p z → act c R δ q p' z → act c R δ q p'' z →
      distTy p p' p'' → conc R p p' p'')

lemma pick {R : ℝ} (hR : 100 ≤ R) (q : ℕ) (I : Finset (Row m))
    (htime : ∀ p ∈ I, p.2 timeIx = 0) :
    ∃ c : Vec m, (∀ a, |c ⬝ᵥ w a - ideal R a| < 1/4) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), Good I c R δ q := by
  obtain ⟨c,hc,h1,h3⟩ := get_c hR I htime
  refine ⟨c,hc,?_⟩
  unfold Good
  apply Eventually.and
  · refine (eventually_all_finset I).mpr fun p hp => (eventually_all_finset I).mpr fun p' hp' => ?_
    by_cases hn : p ≠ p' ∧ p.1 = p'.1
    · obtain ⟨M,hM,h⟩ := pair c hR q p p'
      filter_upwards [ev_small hM (abs_pos.mpr (h1 p hp p' hp' hn.1 hn.2))] with δ hδ z a a' e
      have := h δ hδ.1 z a a'
      rw [e,sub_self,dotProduct_zero,mul_zero,add_zero] at this
      exact (not_lt_of_ge this hδ.2.2).elim
    · exact Eventually.of_forall fun _ _ _ _ he => Classical.byContradiction fun he' => hn ⟨he', he⟩
  · refine (eventually_all_finset I).mpr fun p hp => (eventually_all_finset I).mpr fun p' hp' =>
      (eventually_all_finset I).mpr fun p'' hp'' => ?_
    by_cases hi : distTy p p' p'' ∧ ¬conc R p p' p''
    · filter_upwards [farTriple hR q p p' p'' (h3 p hp p' hp' p'' hp'' hi.1 hi.2)]
        with δ hδ z a a' a'' _
      exact (hδ z a a' a'').elim
    · exact Eventually.of_forall fun _ _ _ _ _ he => Classical.byContradiction fun he' => hi ⟨he,he'⟩
end P.Quads
end

/-! ## Tangent -/
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Quads
open P.Grow (hull_le hull_lt)
variable {m : ℕ}

def Box (q : ℕ) (p : Row m) : Prop :=
  p.2 timeIx = 0 ∧ ∀ x : Ix m, x ≠ .inl () → 0 ≤ p.2 x ∧ p.2 x ≤ 2*(q:ℝ)^2

def times (I : Finset (Row m)) : Finset ℝ :=
  (I ×ˢ I ×ˢ (univ : Finset (Ix m))).image fun t => t.2.1.2 t.2.2 - t.1.2 t.2.2

lemma common {I A : Finset (Row m)} {q : ℕ} {c : Vec m} {R δ : ℝ} {z : Plane}
    (hbox : ∀ p ∈ I, Box q p) (hg : Good I c R δ q)
    (hs : A ⊆ I) (hac : ∀ p ∈ A, act c R δ q p z) (hA : 2 < A.card) :
    ∃ r ∈ times I, |r| ≤ 2*(q:ℝ)^2 ∧ ∃ X, ∀ p ∈ A, pos p r = X := by
  obtain ⟨p,hp,p',hp',hn⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hl : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → s.1 ≠ t.1 := by
    intro s hs' t ht n e
    exact n (hg.1 s (hs hs') t (hs ht) z (hac s hs') (hac t ht) e)
  obtain ⟨x,_,h1,h0,_⟩ := sep (hl p hp p' hp' hn)
  have hx : x ≠ .inl () := by
    intro h
    rw [h] at h1
    simp [w] at h1
  let r := p'.2 x - p.2 x
  have hr : r ∈ times I := mem_image.mpr ⟨(p,p',x), by simp [hs hp,hs hp'],rfl⟩
  have hb : |r| ≤ 2*(q:ℝ)^2 := by
    unfold r
    have h := (hbox p (hs hp)).2 x hx
    have h' := (hbox p' (hs hp')).2 x hx
    rw [abs_le]
    constructor <;> linarith
  have he : ∀ s ∈ A, p ≠ s → p' ≠ s → pos p' r = pos p r ∧ pos s r = pos p r := by
    intro s ht n n'
    obtain ⟨u,e1,e2⟩ := hg.2 p (hs hp) p' (hs hp') s (hs ht) z
      (hac p hp) (hac p' hp') (hac s ht) ⟨hl p hp p' hp' hn, hl p hp s ht n, hl p' hp' s ht n'⟩
    have e₁ := sync (hbox p (hs hp)).1 (hbox p' (hs hp')).1 e1
    have e₂ := sync (hbox p (hs hp)).1 (hbox s (hs ht)).1 e2
    have e := congrFun e₁ x
    simp only [pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1,h0,mul_zero,mul_one] at e
    have eu : timeAt R p (-u) = r := by unfold r; linarith
    rw [eu] at e₁ e₂
    exact ⟨e₁,e₂⟩
  refine ⟨r,hr,hb,pos p r,?_⟩
  have hf : ∃ s ∈ A, p ≠ s ∧ p' ≠ s := by
    by_contra! h
    have ht : A ⊆ {p,p'} := by
      intro s hs'
      by_cases e : p = s
      · simp [e]
      · simp [h s hs' e]
    have := (card_le_card ht).trans (card_insert_le _ _)
    rw [card_singleton] at this
    omega
  obtain ⟨t,ht,n,n'⟩ := hf
  intro s hss
  by_cases e : p = s
  · rw [e]
  by_cases e' : p' = s
  · rw [← e']; exact (he t ht n n').1
  exact (he s hss e e').2

def slope (c : Vec m) (R δ : ℝ) (p : Row m) (r : ℝ) :=
  (c ⬝ᵥ w p.1 + δ * DG R (pos p r) p.1) / (H R p.1 + δ * DF R (pos p r) p.1)

def Tang (c : Vec m) (R δ : ℝ) (p : Row m) (r : ℝ) :=
  0 < H R p.1 + δ * DF R (pos p r) p.1 ∧ Close R p.1 (slope c R δ p r)

lemma small_tan {R : ℝ} (hR : 100 ≤ R) {c : Vec m} (hc : ∀ a, |c ⬝ᵥ w a - ideal R a| < 1/4)
    (p : Row m) (r : ℝ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), Tang c R δ p r := by
  let a := DF R (pos p r) p.1
  let b := DG R (pos p r) p.1
  let s := ideal R p.1
  let U := H R p.1
  have hu : 1 ≤ U := H_one hR p.1
  filter_upwards [ev_small (abs_nonneg a) (by norm_num : (0:ℝ) < 1/4),
    ev_small (abs_nonneg (b*U - s*a)) (by norm_num : (0:ℝ) < 1/8)] with δ h h'
  have h1 : |δ*a| < 1/4 := by rw [abs_mul,abs_of_pos h.1]; exact h.2.2
  have h2 : |δ*(b*U-s*a)| < 1/8 := by rw [abs_mul,abs_of_pos h.1]; exact h'.2.2
  have h3 : |c ⬝ᵥ w p.1 - s| < 1/4 := hc _
  rw [abs_lt] at h1 h2 h3
  have h0 : 0 < U + δ*a := by linarith
  have hU : 0 < U := by linarith
  refine ⟨h0,?_⟩
  change |(c ⬝ᵥ w p.1 + δ*b)/(U+δ*a) * U - s| ≤ 1/2
  rw [div_mul_eq_mul_div, abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith only [hu, h1, h2, mul_lt_mul_of_pos_right h3.1 hU,
    mul_lt_mul_of_pos_right h3.2 hU]

lemma small_inj {R : ℝ} (hR : 100 ≤ R) (c : Vec m) (p : Row m) (q : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Set.InjOn (vert c R δ p) (range q) := by
  suffices ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ range q, ∀ s ∈ range q,
      vert c R δ p t = vert c R δ p s → t = s by
    filter_upwards [this] with δ h t ht s hs he
    exact h t ht s hs he
  refine (eventually_all_finset _).mpr fun t _ => (eventually_all_finset _).mpr fun s _ => ?_
  by_cases e : t = s
  · exact Eventually.of_forall fun _ _ => e
  have h : (t:ℝ) ≠ s := by exact_mod_cast e
  have h' : ((t:ℝ)-s) * H R p.1 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h) (H_pos hR _).ne'
  filter_upwards [ev_small (abs_nonneg (F R (pos p s) - F R (pos p t)))
    (abs_pos.mpr h')] with δ hδ he
  have he' := congrArg (fun z : Plane => z 0) he
  simp only [vert,em,Grow.pt_x,pos,dotProduct_add,dotProduct_smul,smul_eq_mul,Xw] at he'
  have eq : ((t:ℝ)-s) * H R p.1 = δ*(F R (pos p s) - F R (pos p t)) := by
    unfold pos; linarith
  have hlt := hδ.2.2
  rw [eq,abs_mul,abs_of_pos hδ.1] at hlt
  exact (lt_irrefl _ hlt).elim

lemma choose_all {R : ℝ} (hR : 100 ≤ R) (q : ℕ) (I : Finset (Row m))
    (htime : ∀ p ∈ I, p.2 timeIx = 0) :
    ∃ c : Vec m, ∃ δ : ℝ, 0 < δ ∧ Good I c R δ q ∧
    (∀ p ∈ I, Set.InjOn (vert c R δ p) (range q)) ∧
    (∀ p ∈ I, ∀ r ∈ times I, Tang c R δ p r) := by
  obtain ⟨c,hc,hg⟩ := pick hR q I htime
  have hi := (eventually_all_finset I).mpr fun p _ => small_inj hR c p q
  have ht := (eventually_all_finset I).mpr fun p _ =>
    (eventually_all_finset (times I)).mpr fun r _ => small_tan hR hc p r
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and (hg.and (hi.and ht))).exists
  exact ⟨c,δ,hδ,h₁,h₂,h₃⟩

def htAt (δ : ℝ) (O : Plane) (s : ℝ) (z : Plane) := (z 1 - O 1)/δ - s*((z 0 - O 0)/δ)

lemma identityAt {R δ r : ℝ} {c : Vec m} {p : Row m} (hδ : 0 < δ) (hs : Tang c R δ p r) (t : ℕ) :
    htAt δ (em c R δ (pos p r)) (slope c R δ p r) (vert c R δ p t) =
    (R^bExp p.1.i p.1.j * code p.1 - slope c R δ p r * R^bExp p.1.i p.1.j) * ((t:ℝ)-r)^2 := by
  have e : pos p t = pos p r + ((t:ℝ)-r) • w p.1 := by
    unfold pos
    rw [sub_smul]
    abel
  have eq : slope c R δ p r * (H R p.1 + δ * DF R (pos p r) p.1) =
      c ⬝ᵥ w p.1 + δ * DG R (pos p r) p.1 := div_mul_cancel₀ _ hs.1.ne'
  unfold htAt vert
  simp only [em,Grow.pt_x,Grow.pt_y]
  rw [e,Fline,Gline]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Xw]
  field_simp
  linear_combination -((t:ℝ)-r) * eq
end P.Quads
end

/-! ## Marks -/
noncomputable section
open Finset
open scoped Classical
namespace P.Quads
variable {m : ℕ}
open P.Grow (hull_le hull_lt)

lemma ht_le {c : Vec m} {R δ s : ℝ} {p : Row m} {T : Finset ℕ} {z O : Plane} {b : ℝ}
    (hz : z ∈ hull c R δ p T) (h : ∀ t ∈ T, htAt δ O s (vert c R δ p t) ≤ b) :
    htAt δ O s z ≤ b := by
  unfold hull at hz
  unfold htAt at *
  have h' := hull_le hz (-s/δ) (1/δ) (b + (O 1 - s * O 0)/δ) (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_coe.mp hx)
    have := h t ht
    simp only [div_eq_mul_inv] at this ⊢
    linarith)
  simp only [div_eq_mul_inv] at h' ⊢
  linarith

lemma ht_some {c : Vec m} {R δ s : ℝ} {p : Row m} {T : Finset ℕ} {z O : Plane}
    (hz : z ∈ hull c R δ p T) :
    ∃ t ∈ T, htAt δ O s (vert c R δ p t) ≤ htAt δ O s z := by
  by_contra! h
  unfold hull at hz
  have h' := hull_lt hz (s/δ) (-1/δ) (s/δ*z 0 + (-1/δ)*z 1) (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_coe.mp hx)
    have := h t ht
    simp only [htAt,div_eq_mul_inv] at this ⊢
    linarith)
  exact lt_irrefl _ h'

def tiny (q : ℕ) (r : ℝ) : Finset ℕ := (range q).filter fun t : ℕ => |(t:ℝ)-r| < 1/2

lemma tiny_card (q : ℕ) (r : ℝ) : #(tiny q r) ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have ha := abs_lt.mp (mem_filter.mp ha).2
  have hb := abs_lt.mp (mem_filter.mp hb).2
  have h1 : (a:ℝ) < b + 1 := by linarith
  have h2 : (b:ℝ) < a + 1 := by linarith
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

lemma dichotomy {R δ r : ℝ} {q : ℕ} {c : Vec m} {p : Row m} {z : Plane} {X : Vec m}
    (hR : 100 ≤ R) (hδ : 0 < δ) (hr : |r| ≤ 2*(q:ℝ)^2)
    (he : pos p r = X) (hs : Tang c R δ p r) (ha : act c R δ q p z) :
    Big R (q:ℝ) ((z 1 - em c R δ X 1)/δ) ((z 0 - em c R δ X 0)/δ) (slope c R δ p r) p.1 ∨
    ∀ T ⊆ range q, z ∈ hull c R δ p T → ∃ t ∈ T, t ∈ tiny q r := by
  subst X
  let O := em c R δ (pos p r)
  let s := slope c R δ p r
  let K := R^bExp p.1.i p.1.j * code p.1 - s * R^bExp p.1.i p.1.j
  have hK : R^E p.1 / 2 ≤ K ∧ K ≤ 2*R^E p.1 := curv hR hs.2
  have h0 : 0 < R := by linarith
  have hk : 0 ≤ K := by linarith [show 0 < R^E p.1 by positivity]
  have ev : ∀ t : ℕ, htAt δ O s (vert c R δ p t) = K * ((t:ℝ) - r)^2 :=
    identityAt hδ hs
  by_cases h : R^E p.1 / 8 ≤ htAt δ O s z
  · left
    refine ⟨hs.2,h,?_⟩
    apply ht_le (O := O) (s := s) ha
    intro t ht
    rw [ev]
    have ht' : (t:ℝ) ≤ q := Nat.cast_le.mpr (mem_range.mp ht).le
    have hqq : (q:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) q
    have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : |(t:ℝ)-r| ≤ 3*(q:ℝ)^2 := by
      rw [abs_le] at hr ⊢
      constructor <;> linarith
    calc
      _ ≤ 2*R^E p.1 * (3*(q:ℝ)^2)^2 := by rw [← sq_abs]; gcongr; exact hK.2
      _ = _ := by ring
  · right
    intro T ht hz
    obtain ⟨t,ht',hd⟩ := ht_some (O := O) (s := s) hz
    refine ⟨t,ht',mem_filter.mpr ⟨ht ht',?_⟩⟩
    rw [ev] at hd
    by_contra! h1
    have h2 : (1/2:ℝ)^2 ≤ ((t:ℝ)-r)^2 := by rw [← sq_abs ((t:ℝ)-r)]; gcongr
    exact h (by linarith [mul_le_mul_of_nonneg_left h2 hk])

def Marks (I : Finset (Row m)) (c : Vec m) (R δ : ℝ) (q : ℕ) (z : Plane)
    (M : Row m → Finset ℕ) : Prop :=
  (∑ p ∈ I, #(M p)) ≤ 3*q ∧ ∀ p ∈ I, ∀ T ⊆ range q, z ∈ hull c R δ p T → ∃ t ∈ T, t ∈ M p

lemma mark_each {I : Finset (Row m)} {q : ℕ} {c : Vec m} {R δ : ℝ}
    (hq : q = m^4) (hq1 : 1 ≤ q) (hR : 1000000*(q:ℝ)^5 ≤ R) (hδ : 0 < δ)
    (hbox : ∀ p ∈ I, Box q p) (hg : Good I c R δ q)
    (htan : ∀ p ∈ I, ∀ r ∈ times I, Tang c R δ p r) (z : Plane) :
    ∃ M, Marks I c R δ q z M := by
  let A := I.filter fun p => act c R δ q p z
  have ha : ∀ p ∈ A, act c R δ q p z := fun _ hp => (mem_filter.mp hp).2
  have hs : A ⊆ I := filter_subset _ _
  have had : Set.InjOn (fun p : Row m => p.1) A := by
    intro p hp p' hp' e
    exact hg.1 p (hs hp) p' (hs hp') z (ha p hp) (ha p' hp') e
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq1
  have hq5 := one_le_pow₀ hq' (n := 5)
  have hr : 100 ≤ R := by linarith
  suffices ∃ B : Finset (Row m), B.card ≤ 2 ∧ ∃ r : ℝ,
      ∀ p ∈ A, p ∉ B → ∀ T ⊆ range q, z ∈ hull c R δ p T → ∃ t ∈ T, t ∈ tiny q r by
    obtain ⟨B,hB,r,h⟩ := this
    let M := fun p : Row m => if act c R δ q p z then
      (if p ∈ B then range q else tiny q r) else ∅
    refine ⟨M,?_,?_⟩
    · have hc : A.card ≤ q := calc
        _ = #(A.image Prod.fst) := (card_image_of_injOn had).symm
        _ ≤ Fintype.card (Quad m) := card_le_univ _
        _ = q := card_quad.trans hq.symm
      have hb : #(A.filter fun p => p ∈ B) ≤ 2 :=
        le_trans (card_le_card fun _ hp => (mem_filter.mp hp).2) hB
      calc
        _ = ∑ p ∈ A, #(if p ∈ B then range q else tiny q r) := by
          unfold A M
          rw [sum_filter]
          apply sum_congr rfl
          intro p _
          split_ifs <;> simp
        _ ≤ ∑ p ∈ A, ((if p ∈ B then q else 0) + 1) := by
          apply sum_le_sum
          intro p _
          split_ifs <;> simp [tiny_card]
        _ = (∑ _p ∈ A.filter (fun p => p ∈ B), q) + ∑ _p ∈ A, 1 := by
          rw [sum_add_distrib]
          conv_rhs => lhs; rw [sum_filter]
          refine congrArg₂ (· + ·) (sum_congr rfl ?_) rfl
          intro p _
          by_cases hp : p ∈ B <;> simp [hp]
        _ = #(A.filter fun p => p ∈ B)*q + A.card := by simp
        _ ≤ 3*q := by nlinarith
    · intro p hp T ht hz
      have h1 := subact ht hz
      have hp' : p ∈ A := mem_filter.mpr ⟨hp,h1⟩
      unfold M
      rw [ite_eq_left h1]
      split_ifs with hn
      · obtain ⟨t,ht',_⟩ := ht_some (O := z) (s := 0) hz
        exact ⟨t,ht',ht ht'⟩
      · exact h p hp' hn T ht hz
  by_cases hA : 2 < A.card
  swap
  · exact ⟨A, by omega, 0, fun _ hp h => (h hp).elim⟩
  obtain ⟨r,hrt,hrb,X,hX⟩ := common hbox hg hs ha hA
  let O := em c R δ X
  let B := A.filter fun p => Big R (q:ℝ) ((z 1-O 1)/δ) ((z 0-O 0)/δ) (slope c R δ p r) p.1
  refine ⟨B,?_,r,?_⟩
  · exact few B Prod.fst (fun p => slope c R δ p r) (d := (z 1-O 1)/δ) (h := (z 0-O 0)/δ)
      hq' hR (by exact_mod_cast hq.symm) (had.mono (show (↑B : Set (Row m)) ⊆ A from coe_subset.mpr (filter_subset _ _)))
      (fun p hp => (mem_filter.mp hp).2)
  · intro p hp hn
    exact (dichotomy hr hδ hrb (hX p hp) (htan p (hs hp) r hrt) (ha p hp)).resolve_left
      fun e => hn (mem_filter.mpr ⟨hp,e⟩)
end P.Quads
end

/-! ## Grid -/
noncomputable section
open Finset
open scoped Classical
namespace P.Quads
variable {m : ℕ}

def rr (q : ℕ) : Finset ℝ := (range q).image fun t : ℕ => (t:ℝ)
lemma card_rr (q : ℕ) : #(rr q) = q := by
  rw [rr,card_image_of_injective _ Nat.cast_injective,card_range]

def cs (q b : ℕ) : Ix m → Finset ℝ
  | .inl _ => rr b
  | .inr (.inl _) => rr q
  | .inr (.inr _) => rr (2*q^2)

def cb (q b : ℕ) (a : Quad m) : Ix m → Finset ℝ
  | .inl _ => rr b
  | .inr (.inl _) => {0}
  | .inr (.inr (.inl i)) => if i = a.i then rr (q^2) else rr (2*q^2)
  | .inr (.inr (.inr (.inl i))) => if i = a.j then rr (q^2) else rr (2*q^2)
  | .inr (.inr (.inr (.inr (.inl i)))) => if i = a.k then rr (q^2) else rr (2*q^2)
  | .inr (.inr (.inr (.inr (.inr (.inl i))))) => if i = a.h then rr (q^2) else rr (2*q^2)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) => if i = a.j then rr (q^2) else rr (2*q^2)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (i))))))) => if i = a.h then rr (q^2) else rr (2*q^2)

def offsets (q b : ℕ) (a : Quad m) := Fintype.piFinset (cb q b a)
def rows (m q b : ℕ) : Finset (Row m) := univ.biUnion fun a => (offsets q b a).image (Prod.mk a)
def gr (m q b : ℕ) : Finset (Vec m) := Fintype.piFinset (cs q b)
def N (m q : ℕ) := q*(2*q^2)^(6*m)

lemma card_gr (m q b : ℕ) : #(gr m q b) = b*N m q := by
  rw [gr,Fintype.card_piFinset]
  simp only [Fintype.prod_sum_type, cs, card_rr, prod_const, card_univ,
    Fintype.card_fin, Fintype.card_unit, Fintype.card_sum, pow_one]
  rw [show m+(m+(m+(m+(m+m)))) = 6*m by omega]
  unfold N
  ring

lemma prod_ite_mul {α : Type*} [Fintype α] [DecidableEq α] (f : α → ℕ) (i : α) (x : ℕ) :
    (∏ u, if u = i then x else f u) * f i = x * ∏ u, f u := by
  rw [← mul_prod_erase univ (fun u => if u = i then x else f u) (mem_univ i),
    ← mul_prod_erase univ f (mem_univ i)]
  have : ∏ u ∈ univ.erase i, (if u = i then x else f u) = ∏ u ∈ univ.erase i, f u :=
    prod_congr rfl fun u hu => by simp [(mem_erase.mp hu).1]
  rw [this]; simp; ring

lemma half_prod {n : ℕ} (i : Fin n) {q : ℕ} (hq : 0 < q) :
    2 * ∏ x : Fin n, #(if x = i then rr q else rr (2*q)) = (2*q)^n := by
  have h := prod_ite_mul (fun _ : Fin n => 2*q) i q
  simp only [prod_const,card_univ,Fintype.card_fin] at h
  have e : ∀ x, #(if x = i then rr q else rr (2*q)) = if x = i then q else 2*q := by
    intro x
    split_ifs <;> rw [card_rr]
  simp only [e]
  apply Nat.eq_of_mul_eq_mul_left hq
  rw [← h]
  ring

lemma card_offsets (a : Quad m) (b : ℕ) {q : ℕ} (hq : 0 < q) :
    64 * #(offsets q b a) = b * (2*q^2)^(6*m) := by
  rw [offsets,Fintype.card_piFinset]
  simp only [Fintype.prod_sum_type, cb, univ_unique, prod_singleton, card_rr, card_singleton]
  have hq2 : 0 < q^2 := by positivity
  have h1 := half_prod a.i hq2
  have e := fun j : Fin m => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((half_prod j hq2).trans h1.symm)
  rw [e a.j,e a.k,e a.h,show 6*m = m+m+m+m+m+m by omega]
  simp only [pow_add, ← h1]
  ring

lemma card_rows (b : ℕ) {q : ℕ} (he : q = m^4) (hq : 0 < q) :
    64 * #(rows m q b) = b*N m q := by
  have hc : #(rows m q b) = ∑ a : Quad m, #(offsets q b a) := by
    rw [rows,card_biUnion]
    · exact sum_congr rfl fun a _ => card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)
    · intro a _ a' _ h
      simp only [Function.onFun]
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨o, _, rfl⟩ := mem_image.mp hp
      obtain ⟨o', _, e⟩ := mem_image.mp hp'
      exact h (Prod.mk.inj e).1.symm
  rw [hc,mul_sum]
  simp only [card_offsets _ _ hq,sum_const,card_univ,card_quad,smul_eq_mul,←he,N]
  ring

lemma base_mem {q b : ℕ} {p : Row m} (hp : p ∈ rows m q b) (x : Ix m) : p.2 x ∈ cb q b p.1 x := by
  obtain ⟨a,_,hp⟩ := mem_biUnion.mp hp
  obtain ⟨o,ho,rfl⟩ := mem_image.mp hp
  exact Fintype.mem_piFinset.mp ho x

lemma base_zero {q b : ℕ} {p : Row m} (hp : p ∈ rows m q b) : p.2 timeIx = 0 := by
  simpa [cb] using base_mem hp timeIx

lemma mem_cb {q b : ℕ} {p : Row m} (hp : p ∈ rows m q b)
    (x : Ix m) (hx : x ≠ .inl ()) (hx' : x ≠ timeIx) :
    ((w p.1 x = 1 ∨ w p.1 x = code p.1) ∧ p.2 x ∈ rr (q^2)) ∨
      (w p.1 x = 0 ∧ p.2 x ∈ rr (2*q^2)) := by
  have h := base_mem hp x
  rcases x with a | a | i | i | i | i | i | i
  · exact (hx (by simp)).elim
  · exact (hx' (by simp [timeIx])).elim
  all_goals
    simp only [cb,w] at h ⊢
    split_ifs at h ⊢ <;> simp [h]

lemma row_box {q b : ℕ} {p : Row m} (hp : p ∈ rows m q b) : Box q p := by
  refine ⟨base_zero hp,?_⟩
  intro x hx
  by_cases he : x = timeIx
  · rw [he,base_zero hp]
    exact ⟨le_rfl, by positivity⟩
  rcases mem_cb hp x hx he with ⟨_,h⟩|⟨_,h⟩ <;>
    obtain ⟨t,ht,e⟩ := mem_image.mp h <;>
    rw [←e] <;> exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show t ≤ 2*q^2 from by
      have := mem_range.mp ht; omega)⟩

lemma in_gr {q b : ℕ} {p : Row m} (hq : q = m^4) (hp : p ∈ rows m q b)
    {t : ℕ} (ht : t ∈ range q) : pos p t ∈ gr m q b := by
  apply Fintype.mem_piFinset.mpr
  intro x
  by_cases hx : x = .inl ()
  · subst x
    simpa [cb,cs,pos,w] using base_mem hp (.inl ())
  by_cases hx' : x = timeIx
  · subst x
    simp only [pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, base_zero hp,
      show w p.1 timeIx = 1 by rfl, mul_one, zero_add]
    exact mem_image_of_mem _ ht
  have e : cs q b x = rr (2*q^2) := by
    rcases x with _|_|x
    · exact (hx (by simp)).elim
    · exact (hx' (by simp [timeIx])).elim
    · rfl
  simp only [e,pos,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases mem_cb hp x hx hx' with ⟨h1,h⟩|⟨h0,h⟩
  · obtain ⟨s,hs,he⟩ := mem_image.mp h
    have ht' := mem_range.mp ht
    have hv : ∃ n : ℕ, n ≤ q ∧ w p.1 x = n := by
      rcases h1 with h1|h1
      · exact ⟨1,by omega, by simpa using h1⟩
      · exact ⟨code p.1, by rw [hq]; exact code_le _, h1⟩
    obtain ⟨n,hn,hw⟩ := hv
    have htn : t*n ≤ q^2 := by rw [sq]; gcongr
    refine mem_image.mpr ⟨s+t*n, mem_range.mpr (by have := mem_range.mp hs; omega), ?_⟩
    rw [Nat.cast_add,Nat.cast_mul,he,hw]
  · simpa [h0] using h

end P.Quads
end

/-! ## Count -/
noncomputable section
open Finset
open scoped Classical
namespace P.Quads
variable {m : ℕ}

lemma line_cost {q b : ℕ} {R δ : ℝ} {c : Vec m} {ε : ℝ} {P Q : Finset Plane}
    (hsize : ε * P.card ≤ (q:ℝ)/2)
    (hnet : ∀ C : Set Plane, Convex ℝ C → ε * P.card < (P.filter (· ∈ C)).card → ∃ z ∈ Q, z ∈ C)
    (M : Plane → Row m → Finset ℕ) (hM : ∀ z, Marks (rows m q b) c R δ q z (M z))
    (p : Row m) (hp : p ∈ rows m q b)
    (hinj : Set.InjOn (vert c R δ p) (range q))
    (hv : ∀ t ∈ range q, vert c R δ p t ∈ P) :
    q ≤ 2 * ∑ z ∈ Q, #(M z p) := by
  by_contra! hno
  let A := Q.biUnion fun z => M z p
  let T := range q \ A
  have hAc : A.card ≤ ∑ z ∈ Q, #(M z p) := card_biUnion_le
  have ht : T ⊆ range q := sdiff_subset
  have hT : q < 2*T.card := by
    have h := le_card_sdiff A (range q)
    rw [card_range] at h
    unfold T
    omega
  let C := hull c R δ p T
  have hs : T.image (vert c R δ p) ⊆ P.filter (· ∈ C) := by
    intro x hx
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨hv t (ht ht'),subset_convexHull ℝ _ (mem_coe.mpr (mem_image_of_mem _ ht'))⟩
  have hc : T.card ≤ (P.filter (· ∈ C)).card := by
    rw [← card_image_of_injOn (hinj.mono (coe_subset.mpr ht))]
    exact card_le_card hs
  have hh : (q:ℝ) < 2*((P.filter (· ∈ C)).card:ℝ) := by exact_mod_cast (show q < 2*(P.filter (· ∈ C)).card by omega)
  obtain ⟨z,hz,hzc⟩ := hnet C (convex_convexHull _ _) (by linarith)
  obtain ⟨t,h1,h2⟩ := (hM z).2 p hp T ht hzc
  exact (mem_sdiff.mp h1).2 (mem_biUnion.mpr ⟨z,hz,h2⟩)

theorem finite_bound {q b k : ℕ} {ε : ℝ} (hq : q = m^4) (hq1 : 1 ≤ q)
    (he : 0 < ε) (hw : Works k ε) (hsize : ε * ((b * N m q : ℕ) : ℝ) ≤ (q:ℝ)/2) :
    b * N m q ≤ 384*k := by
  let I := rows m q b
  let R : ℝ := 1000000*(q:ℝ)^5
  have hR : 100 ≤ R := by
    have h : 1 ≤ (q:ℝ)^5 := one_le_pow₀ (by exact_mod_cast hq1)
    unfold R; linarith
  obtain ⟨c,δ,hδ,hg,hi,ht⟩ := choose_all hR q I (fun _ hp => base_zero hp)
  let P := (gr m q b).image (em c R δ)
  obtain ⟨Q,hQ,hnet⟩ := hw P
  have hP : ε * P.card ≤ (q:ℝ)/2 := by
    have hc : P.card ≤ b * N m q := card_image_le.trans (card_gr m q b).le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) he.le).trans hsize
  have hm := mark_each (I := I) hq hq1 (le_refl R) hδ (fun _ hp => row_box hp) hg ht
  choose M hM using hm
  have hl : ∀ p ∈ I, q ≤ 2 * ∑ z ∈ Q, #(M z p) := by
    intro p hp
    refine line_cost hP hnet M hM p hp (hi p hp) ?_
    exact fun t ht' => mem_image.mpr ⟨pos p t, in_gr hq hp ht',rfl⟩
  have hc : I.card * q ≤ (6*k) * q := by
    calc
      _ = ∑ _p ∈ I, q := by simp
      _ ≤ ∑ p ∈ I, 2 * ∑ z ∈ Q, #(M z p) := sum_le_sum hl
      _ = 2 * ∑ z ∈ Q, ∑ p ∈ I, #(M z p) := by rw [← mul_sum, sum_comm]
      _ ≤ 2 * ∑ _z ∈ Q, 3*q := Nat.mul_le_mul_left 2 (sum_le_sum fun z _ => (hM z).1)
      _ = 2 * (Q.card * (3*q)) := by simp
      _ ≤ 2 * (k * (3*q)) := by gcongr
      _ = _ := by ring
  have hl' : I.card ≤ 6*k := Nat.le_of_mul_le_mul_right hc hq1
  rw [← card_rows b hq hq1]
  change 64*I.card ≤ 384*k
  omega

lemma padding {k n : ℕ} (hn : 0 < n) (hle : n ≤ 64*k) :
    ∃ b : ℕ, 384*k < b*n ∧ b*n ≤ 448*k := by
  refine ⟨384*k/n+1,?_,?_⟩
  · have h := Nat.mod_lt (384*k) hn
    have e := Nat.mod_add_div (384*k) n
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (384*k/n)]
    omega
  · have h := Nat.div_mul_le_self (384*k) n
    rw [Nat.add_mul,Nat.one_mul]
    omega

lemma bound {m k : ℕ} {ε : ℝ} (hm : 0 < m) (hle : N m (m^4) ≤ 64*k) (he : 0 < ε)
    (hw : Works k ε) : (m:ℝ)^4 < 896 * ((k:ℝ) * ε) := by
  obtain ⟨b,h1,h2⟩ := padding (show 0 < N m (m^4) by unfold N; positivity) hle
  by_contra! hbad
  apply (not_le.mpr h1)
  apply finite_bound (m := m) rfl (one_le_pow₀ hm) he hw
  have ha : ((b * N m (m^4) : ℕ):ℝ) ≤ 448 * (k:ℝ) := by exact_mod_cast h2
  rw [Nat.cast_pow]
  linarith only [hbad, mul_le_mul_of_nonneg_left ha he.le]
end P.Quads
end

/-! ## Parameter choice for all k ≥ 3 -/

noncomputable section
namespace P.Quads

lemma log_bounds {k : ℕ} (hk : 3 ≤ k) :
    13/12 ≤ Real.log k ∧ 1/13 ≤ Real.log (Real.log k) := by
  have h₁ := Real.log_le_sub_one_of_pos (show (0:ℝ) < Real.exp 1 / 3 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at h₁
  have hJ : 13/12 ≤ Real.log k := by
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith [Real.exp_one_lt_d9, Real.log_le_log (by norm_num) hk']
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < (13/12)⁻¹ by norm_num)
  rw [Real.log_inv] at h₂
  exact ⟨hJ, by linarith [Real.log_le_log (by norm_num) hJ]⟩

lemma volume {m : ℕ} {J : ℝ} (hm : 2 ≤ m) (hmJ : (m:ℝ) ≤ J) :
    Real.log ((N m (m^4) : ℕ) : ℝ) ≤ 64 * m * Real.log J := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0:ℝ) < m := by linarith
  have h1 := Real.log_le_log h0 hmJ
  have h2 := Real.log_le_log (by norm_num) (hm'.trans hmJ)
  have h3 := Real.log_nonneg (show 1 ≤ J by linarith)
  unfold N
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h1 h0.le, mul_le_mul_of_nonneg_left h2 h0.le,
    mul_le_mul_of_nonneg_right hm' h3]

lemma param {k : ℕ} (hk : 3 ≤ k) :
    ∃ m : ℕ, 1 ≤ m ∧ N m (m^4) ≤ 64*k ∧
      Real.log k / Real.log (Real.log k) ≤ 128*(m:ℝ) := by
  let J := Real.log k
  obtain ⟨h₁,h₂⟩ := log_bounds hk
  have hJ : 0 < J := by unfold J; linarith
  have hL : 0 < Real.log J := by unfold J; linarith
  let x := J / (64 * Real.log J)
  let m := max 1 ⌊x⌋₊
  have hm : 1 ≤ m := le_max_left _ _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨m,hm,?_,?_⟩
  · by_cases h : m = 1
    · rw [h]
      norm_num [N]
      omega
    have hm2 : 2 ≤ m := by omega
    have hmF : m = ⌊x⌋₊ := by unfold m at *; omega
    have hb : (m:ℝ) ≤ x := by rw [hmF]; exact Nat.floor_le (by unfold x; positivity)
    have hmJ : (m:ℝ) ≤ J := by
      apply hb.trans
      exact div_le_self hJ.le (by change 1 ≤ 64 * Real.log (Real.log k); linarith)
    have hv : Real.log ((N m (m^4) : ℕ) : ℝ) ≤ J := by
      apply (volume hm2 hmJ).trans
      have hmx := (le_div_iff₀ (by positivity : 0 < 64 * Real.log J)).mp hb
      linarith
    have h0 : 0 < N m (m^4) := by unfold N; positivity
    have h1 := (Real.log_le_log_iff (show (0:ℝ) < (N m (m^4) : ℝ) by positivity)
      (show (0:ℝ) < k by positivity)).mp hv
    have : N m (m^4) ≤ k := by exact_mod_cast h1
    omega
  · have hf : (⌊x⌋₊:ℝ) ≤ m := Nat.cast_le.mpr (le_max_right _ _)
    have hx : x ≤ 2 * (m:ℝ) := by linarith [Nat.lt_floor_add_one x]
    change J / Real.log J ≤ _
    rw [div_le_iff₀ hL]
    have hx' := (div_le_iff₀ (by positivity : 0 < 64 * Real.log J)).mp hx
    linarith

end P.Quads
end

open P.Quads in
theorem P.main : P.Target := by
  intro k hk ε he h hw
  obtain ⟨m,hm,hN,hL⟩ := param hk
  obtain ⟨h₁,h₂⟩ := log_bounds hk
  have h0 : 0 ≤ Real.log k / Real.log (Real.log k) := div_nonneg (by linarith) (by linarith)
  have h4 := pow_le_pow_left₀ h0 hL 4
  linarith only [h, h4, bound hm hN he hw]

end WeakNets.QuarticLower
