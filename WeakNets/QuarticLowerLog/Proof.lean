import Mathlib
import WeakNets.QuarticLowerLog.Statement

namespace WeakNets.QuarticLowerLog

/-!
Planar weak epsilon-nets: k ε ≥ c (ln k)^4/(ln ln k)^3 with c = 1/(303104·10^14).
Four one-hot indices (i,j,k,h) and a speed level n. The abscissa speed depends on h, and one integer
code `lam` occurs in the slope and in both quadratic coefficients.
At each point the two active rows with the smallest height scales control all others (`third`),
and the rows of one macro type decay geometrically. The namespace P.Grow is reused from
accepted_triples.lean.
-/

/-! ## Old -/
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

omit [Fintype ι] in
lemma exists_generic {κ : Type*} (K : Finset κ) (p : κ → MvPolynomial ι ℝ) (h : ∀ i ∈ K, p i ≠ 0) :
    ∃ c : ι → ℝ, ∀ i ∈ K, MvPolynomial.eval c (p i) ≠ 0 := by
  by_contra! hno
  have : ∏ i ∈ K, p i = 0 := by
    apply MvPolynomial.funext
    intro c
    obtain ⟨i, hi, h0⟩ := hno c
    rw [map_prod, map_zero]
    exact prod_eq_zero hi h0
  obtain ⟨i, hi, h0⟩ := prod_eq_zero_iff.mp this
  exact h i hi h0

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


/-! ## Directions -/

noncomputable section
open Finset
open scoped Classical
namespace P.Quad

/-- A type: four free indices and a speed level. -/
structure Tr (m l : ℕ) where
  i : Fin m
  j : Fin m
  k : Fin m
  h : Fin m
  n : Fin l
  deriving Fintype, DecidableEq

variable {m l : ℕ}

lemma Tr.ext' {a b : Tr m l} (h1 : a.i.val = b.i.val) (h2 : a.j.val = b.j.val)
    (h3 : a.k.val = b.k.val) (h4 : a.h.val = b.h.val) (h5 : a.n.val = b.n.val) : a = b := by
  cases a; cases b
  simp_all only [Fin.val_inj]

def code (a : Tr m l) : ℕ := ((a.i.val*m+a.j.val)*m+a.k.val)*m+a.h.val
def lam (a : Tr m l) : ℕ := 2*4^l*code a + 4^(l-a.n.val)
def Y (m l : ℕ) : ℕ := 2*m^4*4^l
def v (a : Tr m l) : ℕ := m*(a.k.val+1) - a.h.val
def D (m : ℕ) : ℕ := m*m+1
def bx (i j : Fin m) : ℕ := (m*m+1)*(m*i.val+j.val)
def E (a : Tr m l) : ℕ := bx a.i a.j + v a

lemma digit {m x y r s : ℕ} (hr : r < m) (hs : s < m) (h : x*m+r = y*m+s) : x = y ∧ r = s := by
  have hm : 0 < m := by omega
  have h1 : (x*m+r)/m = x := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (y*m+s)/m = y := by
    rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, add_zero]
  have : x = y := by rw [← h1, h, h2]
  subst this
  exact ⟨rfl, by omega⟩

def same (a b : Tr m l) : Prop := a.i = b.i ∧ a.j = b.j ∧ a.k = b.k ∧ a.h = b.h

lemma code_inj {a b : Tr m l} (e : code a = code b) : same a b := by
  unfold code at e
  obtain ⟨e, h4⟩ := digit a.h.isLt b.h.isLt e
  obtain ⟨e, h3⟩ := digit a.k.isLt b.k.isLt e
  obtain ⟨h1, h2⟩ := digit a.j.isLt b.j.isLt e
  exact ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3, Fin.ext h4⟩

lemma code_lt (a : Tr m l) : code a + 1 ≤ m^4 := by
  have h1 := a.i.isLt
  have h2 := a.j.isLt
  have h3 := a.k.isLt
  have h4 := a.h.isLt
  have e1 : a.i.val*m+a.j.val + 1 ≤ m*m := by
    have := Nat.mul_le_mul_right m (show a.i.val+1 ≤ m from h1)
    rw [Nat.add_mul] at this; omega
  have e2 : (a.i.val*m+a.j.val)*m+a.k.val + 1 ≤ m*m*m := by
    have := Nat.mul_le_mul_right m e1
    rw [Nat.add_mul] at this; omega
  have e3 := Nat.mul_le_mul_right m e2
  rw [Nat.add_mul] at e3
  have : m^4 = m*m*m*m := by ring
  unfold code
  omega

lemma v_bounds (a : Tr m l) : 1 ≤ v a ∧ v a < D m := by
  have h4 := a.h.isLt
  have h3 := Nat.mul_le_mul_left m (show a.k.val+1 ≤ m from a.k.isLt)
  have h5 : m ≤ m*(a.k.val+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold v D
  omega

lemma hv (a : Tr m l) : a.h.val + v a = m*(a.k.val+1) := by
  have h4 := a.h.isLt
  have h5 : m ≤ m*(a.k.val+1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold v
  omega

lemma E_same {a b : Tr m l} (e : E a = E b) : same a b := by
  have ha := v_bounds a
  have hb := v_bounds b
  unfold D at ha hb
  unfold E bx at e
  have e' : (m*a.i.val+a.j.val)*(m*m+1) + v a = (m*b.i.val+b.j.val)*(m*m+1) + v b := by
    rw [mul_comm _ (m*m+1), mul_comm _ (m*m+1)]; exact e
  obtain ⟨e1, e2⟩ := digit ha.2 hb.2 e'
  rw [mul_comm m, mul_comm m] at e1
  obtain ⟨h1, h2⟩ := digit a.j.isLt b.j.isLt e1
  have va := hv a
  have vb := hv b
  have e3 : a.k.val*m + (m-1-a.h.val) = b.k.val*m + (m-1-b.h.val) := by
    have := a.h.isLt
    have := b.h.isLt
    rw [Nat.mul_add, mul_comm m] at va vb
    omega
  obtain ⟨h3, h4⟩ := digit (by have := a.h.isLt; omega) (by have := a.h.isLt; omega) e3
  exact ⟨Fin.ext h1, Fin.ext h2, Fin.ext h3, Fin.ext (by have := a.h.isLt; have := b.h.isLt; omega)⟩

/-- Order of the height scales. -/
def key (a : Tr m l) : ℕ := E a * l + a.n.val

lemma key_inj : Function.Injective (key (m := m) (l := l)) := by
  intro a b e
  obtain ⟨h1, h2⟩ := digit a.n.isLt b.n.isLt e
  obtain ⟨h3, h4, h5, h6⟩ := E_same h1
  exact Tr.ext' (by rw [h3]) (by rw [h4]) (by rw [h5]) (by rw [h6]) h2

lemma key_lt {a b : Tr m l} (h : key a < key b) : E a < E b ∨ (E a = E b ∧ a.n.val < b.n.val) := by
  rcases lt_trichotomy (E a) (E b) with h1 | h1 | h1
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    unfold key at h; rw [h1] at h; omega
  · exfalso
    have := Nat.mul_le_mul_right l (show E b + 1 ≤ E a from h1)
    rw [Nat.add_mul] at this
    have := b.n.isLt
    unfold key at h; omega

lemma pow4 (a : Tr m l) : 4 ≤ 4^(l-a.n.val) ∧ 4^(l-a.n.val) ≤ 4^l := by
  have := a.n.isLt
  refine ⟨?_, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  calc 4 = 4^1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma lam_le (a : Tr m l) : lam a ≤ Y m l := by
  have h1 := Nat.mul_le_mul_left (2*4^l) (code_lt a)
  have h2 := pow4 a
  rw [Nat.mul_add] at h1
  have : Y m l = 2*4^l*m^4 := by unfold Y; ring
  unfold lam
  omega

lemma lam_pos (a : Tr m l) : 1 ≤ lam a := by
  have h2 := pow4 a
  unfold lam
  omega

/-- Different macro types: the codes differ by at least 4^l+4. -/
lemma lam_far {a b : Tr m l} (h : code a < code b) : lam a + 4^l + 4 ≤ lam b := by
  have h1 := Nat.mul_le_mul_left (2*4^l) (show code a + 1 ≤ code b from h)
  have h2 := pow4 a
  have h3 := pow4 b
  rw [Nat.mul_add] at h1
  unfold lam
  omega

lemma lam_near {a b : Tr m l} (h : code a = code b) (hn : a.n.val < b.n.val) :
    lam b + 3 * 4^(l-b.n.val) ≤ lam a := by
  have h1 : 4 * 4^(l-b.n.val) ≤ 4^(l-a.n.val) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by have := b.n.isLt; omega)
  unfold lam
  rw [h]
  omega

lemma card_tr : Fintype.card (Tr m l) = m^4*l := by
  let e : Tr m l ≃ Fin m × Fin m × Fin m × Fin m × Fin l :=
    ⟨fun a => (a.i,a.j,a.k,a.h,a.n),fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp; ring

/-! Blocks and direction vectors -/
abbrev Ix (m : ℕ) := Unit ⊕ Unit ⊕ (Fin 8 × Fin m)
abbrev Vec (m : ℕ) := Ix m → ℝ
abbrev Row (m l : ℕ) := Tr m l × Vec m
abbrev tm (m : ℕ) : Ix m := .inr (.inl ())
abbrev co (β : Fin 8) (x : Fin m) : Ix m := .inr (.inr (β,x))

def nl (a : Tr m l) : Fin m := ⟨a.n.val % m, Nat.mod_lt _ (Nat.zero_lt_of_lt a.i.isLt)⟩
def lab (a : Tr m l) : Fin 8 → Fin m := ![a.i,a.j,a.k,a.h,nl a,a.j,a.k,a.h]
def sp (a : Tr m l) : Fin 8 → ℕ := ![1,1,1,1,1,lam a,4^a.n.val,lam a]

def w (a : Tr m l) : Vec m
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (β,x)) => if x = lab a β then (sp a β : ℝ) else 0

lemma w_co (a : Tr m l) (β : Fin 8) (x : Fin m) :
    w a (co β x) = if x = lab a β then (sp a β : ℝ) else 0 := rfl

lemma sp_pos (a : Tr m l) (β : Fin 8) : 1 ≤ sp a β := by
  have h := lam_pos a
  have h' : 1 ≤ 4^a.n.val := Nat.one_le_pow _ _ (by norm_num)
  fin_cases β <;> simp [sp, h, h']

lemma sp_small (a : Tr m l) (β : Fin 8) (h : β.val < 5) : sp a β = 1 := by
  fin_cases β <;> simp [sp] at h ⊢

lemma sp_le (a : Tr m l) (β : Fin 8) : sp a β ≤ Y m l := by
  have h := lam_le a
  have h1 := lam_pos a
  have h' : 4^a.n.val ≤ Y m l := by
    have h1 : 4^a.n.val ≤ 4^l := Nat.pow_le_pow_right (by norm_num) a.n.isLt.le
    have h2 : 1 ≤ m^4 := by have := code_lt a; omega
    have h3 := Nat.mul_le_mul_right (4^l) h2
    unfold Y
    rw [mul_assoc]
    omega
  have h1' : 1 ≤ Y m l := h1.trans h
  fin_cases β <;> simp [sp, h, h', h1']

lemma lab_ne (hl : l ≤ m) {a b : Tr m l} (hne : a ≠ b) :
    ∃ β : Fin 8, β.val < 5 ∧ lab a β ≠ lab b β := by
  by_contra! h
  apply hne
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  simp only [lab] at h0 h1 h2 h3 h4
  have h4' : a.n.val % m = b.n.val % m := congrArg Fin.val h4
  rw [Nat.mod_eq_of_lt (a.n.isLt.trans_le hl), Nat.mod_eq_of_lt (b.n.isLt.trans_le hl)] at h4'
  exact Tr.ext' (congrArg Fin.val h0) (congrArg Fin.val h1) (congrArg Fin.val h2)
    (congrArg Fin.val h3) h4'

lemma dot (c : Vec m) (a : Tr m l) :
    c ⬝ᵥ w a = c (tm m) + ∑ β, c (co β (lab a β)) * (sp a β : ℝ) := by
  simp only [dotProduct, Fintype.sum_sum_type, w, Fintype.sum_prod_type]
  simp

def xi (R : ℝ) : Vec m
  | .inr (.inr (β,x)) => if β = 3 then R^x.val else 0
  | _ => 0

def center (R : ℝ) : Vec m
  | .inr (.inr (β,x)) => if β = 7 then R^(x.val+D m) else if β = 6 then -R^(m*(x.val+1)) else 0
  | _ => 0

def ideal (R : ℝ) (a : Tr m l) : ℝ := R^D m * lam a - 4^a.n.val * R^v a

lemma xi_dot (R : ℝ) (a : Tr m l) : xi R ⬝ᵥ w a = R^a.h.val := by
  rw [dot, Fin.sum_univ_eight]
  simp [xi, lab, sp, tm, co]

lemma center_dot (R : ℝ) (a : Tr m l) : center R ⬝ᵥ w a = R^a.h.val * ideal R a := by
  rw [dot, Fin.sum_univ_eight]
  simp [center, lab, sp, tm, co, ideal]
  rw [← hv a, pow_add, pow_add]
  ring

/-- Normalised direction: unit speed of the unperturbed abscissa. -/
def W (R : ℝ) (a : Tr m l) : Vec m := (R^a.h.val)⁻¹ • w a

lemma W_pos {R : ℝ} (hR : 0 < R) (a : Tr m l) (β : Fin 8) : 0 < W R a (co β (lab a β)) := by
  have h : (0:ℝ) < sp a β := by exact_mod_cast sp_pos a β
  simp only [W, Pi.smul_apply, w_co, if_true, smul_eq_mul]
  positivity

lemma W_zero (R : ℝ) (a : Tr m l) {β : Fin 8} {x : Fin m} (h : x ≠ lab a β) : W R a (co β x) = 0 := by
  simp [W, w, h]

lemma W_ne (hl : l ≤ m) {R : ℝ} (hR : 0 < R) {a b : Tr m l} (hne : a ≠ b) : W R a ≠ W R b := by
  obtain ⟨β, _, h⟩ := lab_ne hl hne
  intro e
  have h1 := W_pos hR a β
  rw [e, W_zero R b h] at h1
  exact lt_irrefl _ h1

lemma ind (hl : l ≤ m) {R : ℝ} (hR : 0 < R) (a b d : Tr m l) (h1 : a ≠ b) (h2 : a ≠ d) (h3 : b ≠ d)
    (r : ℝ) : W R a - W R d ≠ r • (W R a - W R b) := by
  intro he
  obtain ⟨β, _, h⟩ := lab_ne hl h1
  have e1 := congrFun he (co β (lab a β))
  have e2 := congrFun he (co β (lab b β))
  have pa := W_pos hR a β
  have pb := W_pos hR b β
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, W_zero R b h, W_zero R a h.symm] at e1 e2
  by_cases hd : lab d β = lab a β
  · rw [W_zero R d (show lab b β ≠ lab d β by rw [hd]; exact h.symm)] at e2
    have : r = 0 := by
      have : r * W R b (co β (lab b β)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right pb.ne'
    rw [this, zero_smul] at he
    exact W_ne hl hR h2 (sub_eq_zero.mp he)
  · rw [W_zero R d (Ne.symm hd)] at e1
    have : r = 1 := by
      have : (r-1) * W R a (co β (lab a β)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right pa.ne']
    rw [this, one_smul] at he
    exact W_ne hl hR h3 (sub_right_inj.mp he.symm)
end P.Quad
end

/-! ## Cost of the active rows at one point -/

noncomputable section
open Finset
open scoped Classical
namespace P.Quad
variable {m l : ℕ}

/-- `Q = q²`; `R` is the base of all large scales. -/
structure Par (m l : ℕ) (Q R : ℝ) : Prop where
  hQ : 1 ≤ Q
  hY : 1 ≤ (Y m l : ℝ)
  hR : 100000 * (Q * Y m l * 4^l) ≤ R

lemma Par.basic {Q R : ℝ} (P : Par m l Q R) : 1 ≤ (4:ℝ)^l ∧ 100000 * (4:ℝ)^l ≤ R ∧ 100000 ≤ R := by
  have h1 : 1 ≤ (4:ℝ)^l := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ Q * Y m l := one_le_mul_of_one_le_of_one_le P.hQ P.hY
  have h3 : (4:ℝ)^l ≤ Q * Y m l * 4^l := le_mul_of_one_le_left (by linarith) h2
  have := P.hR
  exact ⟨h1, by linarith, by linarith⟩

lemma step {R c : ℝ} (hR : c ≤ R) (h1 : 1 ≤ R) {i j : ℕ} (h : i < j) : c * R^i ≤ R^j := by
  have h0 : (0:ℝ) ≤ R^i := by positivity
  calc
    _ ≤ R * R^i := by gcongr
    _ = R^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h1 h

lemma n_le (a : Tr m l) : (1:ℝ) ≤ 4^a.n.val ∧ (4:ℝ)^a.n.val ≤ 4^l :=
  ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) a.n.isLt.le⟩

lemma small_part {Q R : ℝ} (P : Par m l Q R) (a : Tr m l) :
    100 ≤ 4^a.n.val * R^v a ∧ 1000 * (4^a.n.val * R^v a) ≤ R^D m := by
  obtain ⟨h1, h2, h3⟩ := P.basic
  obtain ⟨g1, g2⟩ := n_le a
  obtain ⟨e1, e2⟩ := v_bounds a
  have hr : 1 ≤ R := by linarith
  have k1 := step h3 hr (show 0 < v a from e1)
  have k2 := step h2 hr e2
  rw [pow_zero, mul_one] at k1
  have k3 : (0:ℝ) ≤ R^v a := by linarith
  have k4 := mul_le_mul_of_nonneg_right g1 k3
  have k5 := mul_le_mul_of_nonneg_right g2 k3
  constructor <;> linarith

lemma slope_lam {Q R s : ℝ} (P : Par m l Q R) {a : Tr m l} (hs : |s - ideal R a| ≤ 1) :
    |s - R^D m * lam a| ≤ R^D m / 100 := by
  obtain ⟨h1, h2⟩ := small_part P a
  unfold ideal at hs
  rw [abs_le] at hs ⊢
  constructor <;> linarith [hs.1, hs.2]

/-- Curvature relative to the tangent. -/
def curvK (R s : ℝ) (a : Tr m l) : ℝ := R^(bx a.i a.j + D m) * lam a - s * R^bx a.i a.j

lemma curv {Q R s : ℝ} (P : Par m l Q R) {a : Tr m l} (hs : |s - ideal R a| ≤ 1) :
    4^a.n.val * R^E a / 2 ≤ curvK R s a ∧ curvK R s a ≤ 2 * (4^a.n.val * R^E a) := by
  obtain ⟨h1, h2⟩ := small_part P a
  have hR := P.basic.2.2
  have hp : (0:ℝ) ≤ R^bx a.i a.j := by positivity
  unfold ideal at hs
  rw [abs_le] at hs
  have e : curvK R s a = R^bx a.i a.j * (R^D m * lam a - s) := by unfold curvK; rw [pow_add]; ring
  have e' : 4^a.n.val * R^E a = R^bx a.i a.j * (4^a.n.val * R^v a) := by unfold E; rw [pow_add]; ring
  rw [e, e']
  constructor
  · have := mul_le_mul_of_nonneg_left
      (show 4^a.n.val * R^v a / 2 ≤ R^D m * lam a - s by linarith [hs.2]) hp
    linarith
  · have := mul_le_mul_of_nonneg_left
      (show R^D m * lam a - s ≤ 2*(4^a.n.val * R^v a) by linarith [hs.1]) hp
    linarith

/-- The data of a row active at a point with rescaled displacement `(h,d)`. -/
def Act (Q R d h s : ℝ) (a : Tr m l) : Prop :=
  |s - ideal R a| ≤ 1 ∧ 0 ≤ d - s*h ∧ d - s*h ≤ 18 * Q * (4^a.n.val * R^E a)

lemma three {d h s₁ s₂ s₃ V C : ℝ} (h1 : 0 ≤ d - s₁*h) (h1' : d - s₁*h ≤ V)
    (h2 : 0 ≤ d - s₂*h) (h2' : d - s₂*h ≤ V) (hC : 0 ≤ C) (hs : |s₂-s₃| ≤ C*|s₁-s₂|) :
    d - s₃*h ≤ (1+C)*V := by
  have e1 : (s₂-s₃)*h ≤ |s₂-s₃| * |h| := by rw [← abs_mul]; exact le_abs_self _
  have e2 : |s₂-s₃| * |h| ≤ C*|s₁-s₂| * |h| := mul_le_mul_of_nonneg_right hs (abs_nonneg h)
  have e3 : |s₁-s₂| * |h| ≤ V := by
    rw [← abs_mul, abs_le]; constructor <;> linarith
  have e4 := mul_le_mul_of_nonneg_left e3 hC
  linarith

lemma E_of_code {a b : Tr m l} (h : code a = code b) : E a = E b := by
  obtain ⟨h1, h2, h3, h4⟩ := code_inj h
  unfold E v
  rw [h1, h2, h3, h4]

/-- For consecutive keys the first two slopes are separated by at least the scale of the second. -/
lemma gap12 {Q R s₁ s₂ : ℝ} (P : Par m l Q R) {a b : Tr m l} (hs : |s₁ - ideal R a| ≤ 1)
    (ht : |s₂ - ideal R b| ≤ 1) (hk : key a < key b) :
    R^D m * 4^(l-b.n.val) ≤ |s₁-s₂| := by
  have h1 := abs_le.mp (slope_lam P hs)
  have h2 := abs_le.mp (slope_lam P ht)
  have hR := P.basic.2.2
  have hp : (0:ℝ) < R^D m := by positivity
  have hb := pow4 b
  have key' : ∀ x y : ℕ, x + 4^(l-b.n.val) + 4 ≤ y →
      R^D m * x + R^D m * 4^(l-b.n.val) + R^D m * 4 ≤ R^D m * y := by
    intro x y h
    have : (x:ℝ) + 4^(l-b.n.val) + 4 ≤ y := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left this hp.le
    linarith
  rcases lt_trichotomy (code a) (code b) with h | h | h
  · have := key' _ _ (show lam a + 4^(l-b.n.val) + 4 ≤ lam b by have := lam_far h; omega)
    rw [abs_sub_comm]
    exact le_trans (by linarith [h1.1, h1.2, h2.1, h2.2]) (le_abs_self _)
  · have hn : a.n.val < b.n.val := by
      rcases key_lt hk with e | e
      · exact absurd (E_of_code h) e.ne
      · exact e.2
    have := key' _ _ (show lam b + 4^(l-b.n.val) + 4 ≤ lam a by have := lam_near h hn; omega)
    exact le_trans (by linarith [h1.1, h1.2, h2.1, h2.2]) (le_abs_self _)
  · have := key' _ _ (show lam b + 4^(l-b.n.val) + 4 ≤ lam a by have := lam_far h; omega)
    exact le_trans (by linarith [h1.1, h1.2, h2.1, h2.2]) (le_abs_self _)

/-- The third row in the order of the keys: either negligible height or geometric decay. -/
lemma third {Q R d h s₁ s₂ s₃ : ℝ} (P : Par m l Q R) {a b c : Tr m l}
    (ha : Act Q R d h s₁ a) (hb : Act Q R d h s₂ b) (hc : Act Q R d h s₃ c)
    (h1 : key a < key b) (h2 : key b < key c) :
    (d - s₃*h ≤ 4^c.n.val * R^E c / 8) ∨
    (E c = E b ∧ b.n.val < c.n.val ∧ d - s₃*h ≤ 36*Q*(4^b.n.val * R^E b)) := by
  obtain ⟨z1, z2, z3⟩ := P.basic
  have hr : 1 ≤ R := by linarith
  have hp : (0:ℝ) < R^D m := by positivity
  have hQ := P.hQ
  have hY := P.hY
  have g := gap12 P ha.1 hb.1 h1
  have p4 : (4:ℝ) ≤ 4^(l-b.n.val) := by exact_mod_cast (pow4 b).1
  have g' : R^D m ≤ |s₁-s₂| := le_trans (le_mul_of_one_le_right hp.le (by linarith)) g
  have eb := abs_le.mp (slope_lam P hb.1)
  have ec := abs_le.mp (slope_lam P hc.1)
  have ab : 4^a.n.val * R^E a ≤ 4^l * R^E b ∧ 4^b.n.val * R^E b ≤ 4^l * R^E b := by
    have hle : E a ≤ E b := by rcases key_lt h1 with e | e <;> omega
    have := n_le a
    have := n_le b
    constructor
    · exact mul_le_mul (n_le a).2 (pow_le_pow_right₀ hr hle) (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_right (n_le b).2 (by positivity)
  rcases key_lt h2 with e | ⟨e, en⟩
  · left
    have hs : |s₂-s₃| ≤ (2*(Y m l:ℝ))*|s₁-s₂| := by
      have t1 : |s₂-s₃| ≤ 2*(Y m l:ℝ)*R^D m := by
        have b1 := mul_le_mul_of_nonneg_left (show (lam b:ℝ) ≤ Y m l by exact_mod_cast lam_le b) hp.le
        have b2 := mul_le_mul_of_nonneg_left (show (lam c:ℝ) ≤ Y m l by exact_mod_cast lam_le c) hp.le
        have b3 : 0 ≤ R^D m * (lam b:ℝ) := by positivity
        have b4 : 0 ≤ R^D m * (lam c:ℝ) := by positivity
        have b5 := mul_le_mul_of_nonneg_left hY hp.le
        rw [abs_le]
        constructor <;> linarith [eb.1, eb.2, ec.1, ec.2]
      exact t1.trans (mul_le_mul_of_nonneg_left g' (by positivity))
    have V1 : d - s₁*h ≤ 18*Q*(4^l * R^E b) :=
      ha.2.2.trans (mul_le_mul_of_nonneg_left ab.1 (by positivity))
    have V2 : d - s₂*h ≤ 18*Q*(4^l * R^E b) :=
      hb.2.2.trans (mul_le_mul_of_nonneg_left ab.2 (by positivity))
    have t := three ha.2.1 V1 hb.2.1 V2 (by positivity) hs
    have u := step P.hR hr e
    have pos : 0 ≤ Q * (4^l * R^E b) := by positivity
    have u1 := mul_le_mul_of_nonneg_left hY pos
    have u2 : R^E c ≤ 4^c.n.val * R^E c := le_mul_of_one_le_left (by positivity) (n_le c).1
    linarith
  · right
    refine ⟨e.symm, en, ?_⟩
    have cd : code b = code c := by
      obtain ⟨q1, q2, q3, q4⟩ := E_same e
      unfold code; rw [q1, q2, q3, q4]
    have hs : |s₂-s₃| ≤ 1*|s₁-s₂| := by
      rw [one_mul]
      refine le_trans ?_ g
      have n1 := lam_near cd en
      have n2 := pow4 c
      have n3 : lam b ≤ lam c + 4^(l-b.n.val) - 4 := by
        unfold lam; rw [cd]; have := pow4 b; omega
      have n4 : (lam b:ℝ) + 4 ≤ lam c + 4^(l-b.n.val) := by
        have := pow4 b
        exact_mod_cast (show lam b + 4 ≤ lam c + 4^(l-b.n.val) by omega)
      have n5 : (lam c:ℝ) + 4 ≤ lam b := by exact_mod_cast (show lam c + 4 ≤ lam b by omega)
      have n4' := mul_le_mul_of_nonneg_left n4 hp.le
      have n5' := mul_le_mul_of_nonneg_left n5 hp.le
      have n6 : 0 ≤ R^D m * 4^(l-b.n.val) := by positivity
      rw [abs_le]
      constructor <;> linarith [eb.1, eb.2, ec.1, ec.2]
    have ab' : 4^a.n.val * R^E a ≤ 4^b.n.val * R^E b := by
      rcases key_lt h1 with e | ⟨e, en⟩
      · calc _ ≤ 4^l * R^E a := mul_le_mul_of_nonneg_right (n_le a).2 (by positivity)
          _ ≤ R^E b := step (by linarith) hr e
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (n_le b).1
      · rw [e]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) en.le) (by positivity)
    have t := three ha.2.1 (ha.2.2.trans (mul_le_mul_of_nonneg_left ab' (by positivity)))
      hb.2.1 hb.2.2 zero_le_one hs
    linarith

lemma near_card {S : Finset ℕ} {r ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ t ∈ S, |(t:ℝ)-r| ≤ ρ) :
    (S.card:ℝ) ≤ 2*ρ+1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp; positivity
  have h1 : S ⊆ Icc (S.min' hS) (S.max' hS) := fun t ht =>
    mem_Icc.mpr ⟨S.min'_le t ht, S.le_max' t ht⟩
  have h2 := card_le_card h1
  rw [Nat.card_Icc] at h2
  have a1 := abs_le.mp (h _ (S.min'_mem hS))
  have a2 := abs_le.mp (h _ (S.max'_mem hS))
  have h3 : S.min' hS ≤ S.max' hS := S.min'_le_max' hS
  have h4 : S.card + S.min' hS ≤ S.max' hS + 1 := by omega
  have h5 : (S.card:ℝ) + (S.min' hS : ℕ) ≤ (S.max' hS : ℕ) + 1 := by exact_mod_cast h4
  linarith [a1.1, a1.2, a2.1, a2.2]

/-- The marked vertices of one row. -/
def mk (q : ℕ) (r K V : ℝ) : Finset ℕ := (range q).filter fun t : ℕ => K*((t:ℝ)-r)^2 ≤ V

lemma mk_le (q : ℕ) (r K V : ℝ) : #(mk q r K V) ≤ q :=
  (card_filter_le _ _).trans (card_range q).le

lemma third_cost {q : ℕ} {R d h r s₁ s₂ s₃ : ℝ} (P : Par m l ((q:ℝ)^2) R) {a b c : Tr m l}
    (ha : Act ((q:ℝ)^2) R d h s₁ a) (hb : Act ((q:ℝ)^2) R d h s₂ b) (hc : Act ((q:ℝ)^2) R d h s₃ c)
    (h1 : key a < key b) (h2 : key b < key c) :
    (#(mk q r (curvK R s₃ c) (d-s₃*h)) : ℝ) ≤
      2 + if E c = E b ∧ b.n.val < c.n.val then 18*q*(1/2:ℝ)^(c.n.val-b.n.val) else 0 := by
  have hR := P.basic.2.2
  have hK := (curv P hc.1).1
  have hpos : (0:ℝ) < 4^c.n.val * R^E c := by positivity
  have hif : (0:ℝ) ≤ if E c = E b ∧ b.n.val < c.n.val then 18*q*(1/2:ℝ)^(c.n.val-b.n.val) else 0 := by
    split_ifs <;> positivity
  rcases third P ha hb hc h1 h2 with e | ⟨e1, e2, e3⟩
  · have := near_card (S := mk q r (curvK R s₃ c) (d-s₃*h)) (r := r) (ρ := 1/2) (by norm_num) (by
      intro t ht
      have ht := (mem_filter.mp ht).2
      have := mul_le_mul_of_nonneg_right hK (sq_nonneg ((t:ℝ)-r))
      have h3 : ((t:ℝ)-r)^2 ≤ (1/2)^2 := by
        by_contra! hh
        have := mul_lt_mul_of_pos_left hh hpos
        linarith
      exact abs_le_of_sq_le_sq h3 (by norm_num))
    linarith
  · rw [if_pos ⟨e1,e2⟩]
    have := near_card (S := mk q r (curvK R s₃ c) (d-s₃*h)) (r := r)
        (ρ := 9*q*(1/2:ℝ)^(c.n.val-b.n.val)) (by positivity) (by
      intro t ht
      have ht := (mem_filter.mp ht).2
      have t1 := mul_le_mul_of_nonneg_right hK (sq_nonneg ((t:ℝ)-r))
      have e4 : (4:ℝ)^b.n.val = 4^c.n.val * ((1/2:ℝ)^(c.n.val-b.n.val))^2 := by
        rw [← pow_mul, mul_comm _ 2, pow_mul, show ((1/2:ℝ)^2) = 4⁻¹ by norm_num, inv_pow]
        rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add]
        congr 1; omega
      have h3 : ((t:ℝ)-r)^2 ≤ (9*q*(1/2:ℝ)^(c.n.val-b.n.val))^2 := by
        by_contra! hh
        have := mul_lt_mul_of_pos_left hh hpos
        rw [e4, ← e1] at e3
        have hx : 0 ≤ (4^c.n.val * R^E c) * ((q:ℝ)*(1/2:ℝ)^(c.n.val-b.n.val))^2 := by positivity
        nlinarith only [this, e3, ht, t1, hx]
      exact abs_le_of_sq_le_sq h3 (by positivity))
    linarith

lemma geom_le (S : Finset ℕ) : ∑ i ∈ S, (1/2:ℝ)^i ≤ 2 := by
  have h := summable_geometric_two.sum_le_tsum S (fun _ _ => by positivity)
  rwa [tsum_geometric_two] at h

/-- All active rows at one point cost O(q). -/
theorem total {α : Type*} {q : ℕ} {R d h r : ℝ} (P : Par m l ((q:ℝ)^2) R)
    (A : Finset α) (ty : α → Tr m l) (s : α → ℝ) (hi : Set.InjOn ty A) (hq : A.card ≤ q)
    (hA : ∀ p ∈ A, Act ((q:ℝ)^2) R d h (s p) (ty p)) :
    ∑ p ∈ A, #(mk q r (curvK R (s p) (ty p)) (d - s p * h)) ≤ 40*q := by
  let f : α → ℕ := fun p => #(mk q r (curvK R (s p) (ty p)) (d - s p * h))
  have hf : ∀ p, f p ≤ q := fun p => mk_le _ _ _ _
  change ∑ p ∈ A, f p ≤ 40*q
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha, hamin⟩ := A.exists_min_image (fun p => key (ty p)) hne
  rw [← add_sum_erase A f ha]
  rcases (A.erase a).eq_empty_or_nonempty with e | hne'
  · rw [e, sum_empty]; have := hf a; omega
  obtain ⟨b, hb, hbmin⟩ := (A.erase a).exists_min_image (fun p => key (ty p)) hne'
  rw [← add_sum_erase (A.erase a) f hb]
  have hbA := mem_of_mem_erase hb
  have lt_of : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → key (ty x) ≤ key (ty y) → key (ty x) < key (ty y) :=
    fun x hx y hy n h => h.lt_of_ne fun e => n (hi hx hy (key_inj e))
  have hab := lt_of a ha b hbA (mem_erase.mp hb).1.symm (hamin b hbA)
  let C := (A.erase a).erase b
  have hC : ∀ p ∈ C, p ∈ A ∧ key (ty b) < key (ty p) := by
    intro p hp
    obtain ⟨n, hp'⟩ := mem_erase.mp hp
    have hpA := mem_of_mem_erase hp'
    exact ⟨hpA, lt_of b hbA p hpA n.symm (hbmin p hp')⟩
  let B := C.filter fun p => E (ty p) = E (ty b) ∧ (ty b).n.val < (ty p).n.val
  have hsum : (∑ p ∈ C, f p : ℝ) ≤ 2 * C.card + 36*q := by
    calc (∑ p ∈ C, f p : ℝ) ≤ ∑ p ∈ C, (2 + if E (ty p) = E (ty b) ∧ (ty b).n.val < (ty p).n.val
            then 18*q*(1/2:ℝ)^((ty p).n.val-(ty b).n.val) else 0) :=
          sum_le_sum fun p hp => third_cost P (hA a ha) (hA b hbA) (hA p (hC p hp).1) hab (hC p hp).2
      _ = 2 * C.card + 18*q * ∑ p ∈ B, (1/2:ℝ)^((ty p).n.val-(ty b).n.val) := by
          rw [sum_add_distrib, ← sum_filter, mul_sum]; simp [B, mul_comm]
      _ ≤ 2 * C.card + 18*q * 2 := by
          have hinj : Set.InjOn (fun p => (ty p).n.val-(ty b).n.val) B := by
            intro x hx y hy e
            obtain ⟨hx1, hx2, hx3⟩ := mem_filter.mp (mem_coe.mp hx)
            obtain ⟨hy1, hy2, hy3⟩ := mem_filter.mp (mem_coe.mp hy)
            apply hi (hC x hx1).1 (hC y hy1).1
            apply key_inj
            unfold key
            simp only at e
            rw [hx2, hy2]; omega
          rw [← sum_image (f := fun i => (1/2:ℝ)^i) hinj]
          gcongr
          exact geom_le _
      _ = _ := by ring
  have hcC : C.card ≤ q := (card_le_card fun p hp => (hC p hp).1).trans hq
  have : (∑ p ∈ C, f p) ≤ 2*C.card + 36*q := by exact_mod_cast hsum
  have := hf a
  have := hf b
  change f a + (f b + ∑ p ∈ C, f p) ≤ _
  omega
end P.Quad
end

/-! ## Perturbation and generic projection -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Quad
open P.Grow (lin eval_lin lin_ne_zero common_ratio hull_le hull_lt)
variable {m l : ℕ}

def F (R : ℝ) (p : Vec m) := ∑ i : Fin m, ∑ j : Fin m, R^bx i j * (p (co 0 i) * p (co 1 j))
def G (R : ℝ) (p : Vec m) := ∑ i : Fin m, ∑ j : Fin m, R^(bx i j + D m) * (p (co 0 i) * p (co 5 j))
def DF (R : ℝ) (p : Vec m) (a : Tr m l) :=
  ∑ i : Fin m, ∑ j : Fin m, R^bx i j * (p (co 0 i) * w a (co 1 j) + w a (co 0 i) * p (co 1 j))
def DG (R : ℝ) (p : Vec m) (a : Tr m l) :=
  ∑ i : Fin m, ∑ j : Fin m, R^(bx i j + D m) * (p (co 0 i) * w a (co 5 j) + w a (co 0 i) * p (co 5 j))

lemma Fline (R : ℝ) (p : Vec m) (a : Tr m l) (t : ℝ) :
    F R (p + t • w a) = F R p + t * DF R p a + R^bx a.i a.j * t^2 := by
  have hw : F R (w a) = R^bx a.i a.j := by simp [F,w,lab,sp]
  rw [← hw]
  unfold F DF
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma Gline (R : ℝ) (p : Vec m) (a : Tr m l) (t : ℝ) :
    G R (p + t • w a) = G R p + t * DG R p a + R^(bx a.i a.j + D m) * lam a * t^2 := by
  have hw : G R (w a) = R^(bx a.i a.j + D m) * lam a := by
    simp [G,w,lab,sp]
    rw [Finset.sum_eq_single a.j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [← hw]
  unfold G DG
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

def pos (p : Row m l) (t : ℝ) := p.2 + t • w p.1
def em (c : Vec m) (R δ : ℝ) (x : Vec m) : Plane :=
  Grow.pt (xi R ⬝ᵥ x + δ * F R x) (c ⬝ᵥ x + δ * G R x)
def vert (c : Vec m) (R δ : ℝ) (p : Row m l) (t : ℕ) : Plane := em c R δ (pos p t)
def hull (c : Vec m) (R δ : ℝ) (p : Row m l) (T : Finset ℕ) :=
  convexHull ℝ ((T.image (vert c R δ p) : Finset Plane) : Set Plane)
def act (c : Vec m) (R δ : ℝ) (q : ℕ) (p : Row m l) (z : Plane) :=
  z ∈ hull c R δ p (range q)
lemma subact {c : Vec m} {R δ : ℝ} {q : ℕ} {p : Row m l} {T : Finset ℕ} {z : Plane}
    (ht : T ⊆ range q) (hz : z ∈ hull c R δ p T) : act c R δ q p z :=
  convexHull_mono (Finset.coe_subset.mpr (image_mono _ ht)) hz

/-- Offset of the row when it is parametrised by the unperturbed abscissa. -/
def off (R : ℝ) (p : Row m l) : Vec m := p.2 - (xi R ⬝ᵥ p.2) • W R p.1

lemma xi_pos (R : ℝ) (p : Row m l) (t : ℝ) : xi R ⬝ᵥ pos p t = xi R ⬝ᵥ p.2 + t * R^p.1.h.val := by
  rw [pos, dotProduct_add, dotProduct_smul, xi_dot, smul_eq_mul]

lemma cW (c : Vec m) (R : ℝ) (a : Tr m l) : c ⬝ᵥ W R a = (R^a.h.val)⁻¹ * (c ⬝ᵥ w a) := by
  rw [W, dotProduct_smul, smul_eq_mul]

lemma line_eq {R : ℝ} (hR : 0 < R) (c : Vec m) (p : Row m l) (t : ℝ) :
    c ⬝ᵥ off R p + (xi R ⬝ᵥ pos p t) * (c ⬝ᵥ W R p.1) = c ⬝ᵥ pos p t := by
  have h : R^p.1.h.val ≠ 0 := by positivity
  rw [xi_pos, off, dotProduct_sub, dotProduct_smul, cW, pos, dotProduct_add, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp
  ring

def conc (R : ℝ) (p q r : Row m l) : Prop :=
  ∃ t : ℝ, off R p - off R q = t • (W R p.1 - W R q.1) ∧ off R p - off R r = t • (W R p.1 - W R r.1)
def distTy (p q r : Row m l) : Prop := p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1
def det (R : ℝ) (c : Vec m) (p q r : Row m l) : ℝ :=
  (c ⬝ᵥ (off R p - off R q)) * (c ⬝ᵥ (W R p.1 - W R r.1)) -
  (c ⬝ᵥ (off R p - off R r)) * (c ⬝ᵥ (W R p.1 - W R q.1))

lemma off_inj {R : ℝ} {p q : Row m l} (h1 : p.1 = q.1) (hp : p.2 (tm m) = 0) (hq : q.2 (tm m) = 0)
    (hR : 0 < R) (e : off R p = off R q) : p = q := by
  have hw : W R q.1 (tm m) ≠ 0 := by
    have : 0 < R^q.1.h.val := by positivity
    simp only [W, Pi.smul_apply, smul_eq_mul, w]; positivity
  have e1 := congrFun e (tm m)
  simp only [off, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, hp, hq] at e1
  have e2 : xi R ⬝ᵥ p.2 = xi R ⬝ᵥ q.2 := by
    have : (xi R ⬝ᵥ p.2 - xi R ⬝ᵥ q.2) * W R q.1 (tm m) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_right hw]
  simp only [off, h1, e2] at e
  exact Prod.ext h1 (sub_left_inj.mp e)

lemma generic_box {κ : Type*} (c₀ : Vec m) {τ : ℝ} (hτ : 0 < τ) (K : Finset κ)
    (p : κ → MvPolynomial (Ix m) ℝ) (h : ∀ i ∈ K, p i ≠ 0) :
    ∃ c : Vec m, (∀ x, c x ∈ Set.Ioo (c₀ x) (c₀ x + τ)) ∧
      ∀ i ∈ K, MvPolynomial.eval c (p i) ≠ 0 := by
  by_contra! hno
  have : ∏ i ∈ K, p i = 0 := by
    apply MvPolynomial.funext_set (fun x => Set.Ioo (c₀ x) (c₀ x + τ))
      (fun _ => Set.Ioo_infinite (by linarith))
    intro c hc
    obtain ⟨i, hi, h0⟩ := hno c (fun u => hc u (Set.mem_univ u))
    rw [map_prod, map_zero]
    exact prod_eq_zero hi h0
  obtain ⟨i, hi, h0⟩ := prod_eq_zero_iff.mp this
  exact h i hi h0

lemma box_width (R : ℝ) : ∃ τ : ℝ, 0 < τ ∧ ∀ c : Vec m,
    (∀ x, c x ∈ Set.Ioo (center R x) (center R x + τ)) →
    ∀ a : Tr m l, |c ⬝ᵥ w a - R^a.h.val * ideal R a| < 1/2 := by
  obtain ⟨S, hS, hSa⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ a : Tr m l, ∑ x, |w a x| ≤ S := by
    have hn : ∀ a : Tr m l, 0 ≤ ∑ x, |w a x| := fun a => sum_nonneg fun _ _ => abs_nonneg _
    exact ⟨∑ a : Tr m l, ∑ x, |w a x|, sum_nonneg fun a _ => hn a,
      fun a => single_le_sum (fun a _ => hn a) (mem_univ a)⟩
  have hτ : 0 < 1/(2*(S+1)) := by positivity
  refine ⟨1/(2*(S+1)), hτ, fun c hc a => ?_⟩
  have h2 : 1/(2*(S+1)) * S < 1/2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  generalize 1/(2*(S+1)) = τ at hτ hc h2
  have e : c ⬝ᵥ w a - R^a.h.val * ideal R a = ∑ x, (c x - center R x) * w a x := by
    rw [← center_dot, ← sub_dotProduct]; rfl
  rw [e]
  refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
  refine lt_of_le_of_lt ?_ h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hSa a) hτ.le)
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have := hc x
  rw [abs_le]
  constructor <;> linarith [this.1, this.2]

lemma get_c (hl : l ≤ m) {R : ℝ} (hR : 0 < R) (I : Finset (Row m l)) (hI : ∀ p ∈ I, p.2 (tm m) = 0) :
    ∃ c : Vec m, (∀ a : Tr m l, |c ⬝ᵥ w a - R^a.h.val * ideal R a| < 1/2) ∧
    (∀ p ∈ I, ∀ q ∈ I, p ≠ q → p.1 = q.1 → c ⬝ᵥ (off R p - off R q) ≠ 0) ∧
    (∀ p ∈ I, ∀ q ∈ I, ∀ r ∈ I, distTy p q r → ¬conc R p q r → det R c p q r ≠ 0) := by
  let A := Row m l
  let P1 : A × A → MvPolynomial (Ix m) ℝ := fun q =>
    if off R q.1 ≠ off R q.2 then lin (off R q.1 - off R q.2) else 1
  let P3 : A × A × A → MvPolynomial (Ix m) ℝ := fun q =>
    if distTy q.1 q.2.1 q.2.2 ∧ ¬ conc R q.1 q.2.1 q.2.2 then
      lin (off R q.1 - off R q.2.1) * lin (W R q.1.1 - W R q.2.2.1) -
        lin (off R q.1 - off R q.2.2) * lin (W R q.1.1 - W R q.2.1.1) else 1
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
      refine common_ratio (ind hl hR _ _ _ h1 h2 h3) (ind hl hR _ _ _ h2 h1 h3.symm) ?_
      intro c
      have := congrArg (MvPolynomial.eval c) h0
      simp only [map_sub, map_mul, eval_lin, map_zero] at this
      linarith
    · exact one_ne_zero
  obtain ⟨τ, hτ, hbox⟩ := box_width (m := m) (l := l) R
  obtain ⟨c, hcb, hc⟩ := generic_box (center R) hτ ((I ×ˢ I) ×ˢ (I ×ˢ I ×ˢ I)) (fun q => P1 q.1 * P3 q.2)
    (fun q _ => mul_ne_zero (g1 _) (g3 _))
  refine ⟨c, hbox c hcb, ?_, ?_⟩
  · intro p hp q hq ne eq
    have := hc ((p,q),(p,p,p)) (by simp [hp,hq])
    rw [map_mul] at this
    have n' : off R p ≠ off R q := fun e => ne (off_inj eq (hI p hp) (hI q hq) hR e)
    simpa only [P1, if_pos n', eval_lin] using left_ne_zero_of_mul this
  · intro p hp q hq r hr ht hn
    have := hc ((p,p),(p,q,r)) (by simp [hp,hq,hr])
    rw [map_mul] at this
    simpa only [P3, if_pos (And.intro ht hn), map_sub, map_mul, eval_lin, det] using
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

lemma strip (c : Vec m) {R : ℝ} (hR : 0 < R) (q : ℕ) (p : Row m l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ z, act c R δ q p z →
    |c ⬝ᵥ off R p + z 0 * (c ⬝ᵥ W R p.1) - z 1| ≤ δ*M := by
  let f : ℕ → ℝ := fun t => F R (pos p t) * (c ⬝ᵥ W R p.1) - G R (pos p t)
  let M := ∑ t ∈ range q, |f t|
  refine ⟨M, sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro δ hδ z hz
  have h : ∀ x ∈ (↑((range q).image (vert c R δ p)) : Set Plane),
      - (δ*M) ≤ c ⬝ᵥ off R p + x 0 * (c ⬝ᵥ W R p.1) - x 1 ∧
      c ⬝ᵥ off R p + x 0 * (c ⬝ᵥ W R p.1) - x 1 ≤ δ*M := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    have e : c ⬝ᵥ off R p + vert c R δ p t 0 * (c ⬝ᵥ W R p.1) - vert c R δ p t 1 = δ * f t := by
      have := line_eq hR c p t
      simp only [vert, em, Grow.pt_x, Grow.pt_y, f]
      linear_combination this
    rw [e, ← abs_le, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun t => |f t|) (fun _ _ => abs_nonneg _) ht) hδ.le
  rw [abs_le]
  unfold act hull at hz
  constructor
  · have hi := hull_le hz (-(c ⬝ᵥ W R p.1)) 1 (δ*M + c ⬝ᵥ off R p)
      (fun x hx => by linarith [(h x hx).1])
    linarith
  · have hi := hull_le hz (c ⬝ᵥ W R p.1) (-1) (δ*M - c ⬝ᵥ off R p)
      (fun x hx => by linarith [(h x hx).2])
    linarith

lemma pair (c : Vec m) {R : ℝ} (hR : 0 < R) (q : ℕ) (p p' : Row m l) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → ∀ z, act c R δ q p z → act c R δ q p' z →
    |c ⬝ᵥ (off R p - off R p') + z 0 * (c ⬝ᵥ (W R p.1 - W R p'.1))| ≤ δ*M := by
  obtain ⟨M,hM,h⟩ := strip c hR q p
  obtain ⟨N,hN,h'⟩ := strip c hR q p'
  refine ⟨M+N, by positivity, ?_⟩
  intro δ hδ z a a'
  have hh := abs_le.mp (h δ hδ z a)
  have hh' := abs_le.mp (h' δ hδ z a')
  rw [dotProduct_sub,dotProduct_sub,abs_le]
  constructor <;> linarith

lemma farTriple {c : Vec m} {R : ℝ} (hR : 0 < R) (q : ℕ) (p₁ p₂ p₃ : Row m l)
    (hc : det R c p₁ p₂ p₃ ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z, act c R δ q p₁ z → act c R δ q p₂ z → act c R δ q p₃ z → False := by
  obtain ⟨M,hM,h⟩ := pair c hR q p₁ p₂
  obtain ⟨M',hM',h'⟩ := pair c hR q p₁ p₃
  unfold det at hc
  generalize c ⬝ᵥ (off R p₁ - off R p₂) = A at *
  generalize c ⬝ᵥ (off R p₁ - off R p₃) = B at *
  generalize c ⬝ᵥ (W R p₁.1 - W R p₂.1) = F at *
  generalize c ⬝ᵥ (W R p₁.1 - W R p₃.1) = G at *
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

def Good (I : Finset (Row m l)) (c : Vec m) (R δ : ℝ) (q : ℕ) :=
    (∀ p ∈ I, ∀ p' ∈ I, ∀ z, act c R δ q p z → act c R δ q p' z → p.1 = p'.1 → p = p') ∧
    (∀ p ∈ I, ∀ p' ∈ I, ∀ p'' ∈ I, ∀ z, act c R δ q p z → act c R δ q p' z → act c R δ q p'' z →
      distTy p p' p'' → conc R p p' p'')

lemma pick (hl : l ≤ m) {R : ℝ} (hR : 0 < R) (q : ℕ) (I : Finset (Row m l))
    (hI : ∀ p ∈ I, p.2 (tm m) = 0) :
    ∃ c : Vec m, (∀ a : Tr m l, |c ⬝ᵥ w a - R^a.h.val * ideal R a| < 1/2) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), Good I c R δ q := by
  obtain ⟨c,hc,h1,h3⟩ := get_c hl hR I hI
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
end P.Quad
end

/-! ## Tangents and marks -/

noncomputable section
open Finset Filter Topology
open scoped Classical
namespace P.Quad
open P.Grow (hull_le hull_lt)
variable {m l : ℕ}

/-- Rows start at time zero and have offsets at most `2q` in the unit speed blocks. -/
def Box (q : ℕ) (p : Row m l) : Prop :=
  p.2 (tm m) = 0 ∧ ∀ β : Fin 8, β.val < 5 → ∀ x, 0 ≤ p.2 (co β x) ∧ p.2 (co β x) ≤ 2*(q:ℝ)

def times (I : Finset (Row m l)) : Finset ℝ :=
  (I ×ˢ I ×ˢ (univ : Finset (Ix m))).image fun t => t.2.1.2 t.2.2 - t.1.2 t.2.2

lemma conc_pos {R : ℝ} {p q s : Row m l} (hp : p.2 (tm m) = 0) (hq : q.2 (tm m) = 0)
    (hs : s.2 (tm m) = 0) (h : conc R p q s) : ∃ r : ℝ, pos p r = pos q r ∧ pos p r = pos s r := by
  obtain ⟨t, h1, h2⟩ := h
  -- the common point in the source
  have key : ∀ x : Row m l, off R x - t • W R x.1 = pos x (-(xi R ⬝ᵥ x.2 + t) * (R^x.1.h.val)⁻¹) := by
    intro x
    unfold off pos W
    module
  have time : ∀ x : Row m l, x.2 (tm m) = 0 → ∀ r, pos x r (tm m) = r := by
    intro x hx r
    simp [pos, w, hx]
  have e1 : off R p - t • W R p.1 = off R q - t • W R q.1 := by
    rw [smul_sub] at h1
    linear_combination (norm := abel) h1
  have e2 : off R p - t • W R p.1 = off R s - t • W R s.1 := by
    rw [smul_sub] at h2
    linear_combination (norm := abel) h2
  rw [key, key] at e1 e2
  have t1 := congrFun e1 (tm m)
  have t2 := congrFun e2 (tm m)
  rw [time p hp, time q hq] at t1
  rw [time p hp, time s hs] at t2
  refine ⟨-(xi R ⬝ᵥ p.2 + t) * (R^p.1.h.val)⁻¹, ?_, ?_⟩
  · rw [e1, t1]
  · rw [e2, t2]

lemma common (hl : l ≤ m) {I A : Finset (Row m l)} {q : ℕ} {c : Vec m} {R δ : ℝ} (hR : 0 < R)
    {z : Plane} (hbox : ∀ p ∈ I, Box q p) (hg : Good I c R δ q)
    (hs : A ⊆ I) (hac : ∀ p ∈ A, act c R δ q p z) (hA : 2 < A.card) :
    ∃ r ∈ times I, |r| ≤ 2*(q:ℝ) ∧ ∃ X, ∀ p ∈ A, pos p r = X := by
  obtain ⟨p,hp,p',hp',hn⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have hty : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → s.1 ≠ t.1 := by
    intro s hs' t ht n e
    exact n (hg.1 s (hs hs') t (hs ht) z (hac s hs') (hac t ht) e)
  obtain ⟨β,hβ,hx⟩ := lab_ne hl (hty p hp p' hp' hn)
  let x := co β (lab p.1 β)
  have w1 : w p.1 x = 1 := by simp [x, w_co, sp_small _ _ hβ]
  have w0 : w p'.1 x = 0 := by simp [x, w_co, hx]
  let r := p'.2 x - p.2 x
  have hr : r ∈ times I := mem_image.mpr ⟨(p,p',x), by simp [hs hp,hs hp'],rfl⟩
  have hb : |r| ≤ 2*(q:ℝ) := by
    have h := (hbox p (hs hp)).2 β hβ (lab p.1 β)
    have h' := (hbox p' (hs hp')).2 β hβ (lab p.1 β)
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  have he : ∀ s ∈ A, p ≠ s → p' ≠ s → pos p' r = pos p r ∧ pos s r = pos p r := by
    intro s ht n n'
    obtain ⟨u,e1,e2⟩ := conc_pos (hbox p (hs hp)).1 (hbox p' (hs hp')).1 (hbox s (hs ht)).1
      (hg.2 p (hs hp) p' (hs hp') s (hs ht) z (hac p hp) (hac p' hp') (hac s ht)
        ⟨hty p hp p' hp' hn, hty p hp s ht n, hty p' hp' s ht n'⟩)
    have e := congrFun e1 x
    simp only [pos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w1, w0, mul_one, mul_zero, add_zero] at e
    have eu : u = r := by simp only [r]; linarith
    rw [eu] at e1 e2
    exact ⟨e1.symm, e2.symm⟩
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

def slope (c : Vec m) (R δ : ℝ) (p : Row m l) (r : ℝ) :=
  (c ⬝ᵥ w p.1 + δ * DG R (pos p r) p.1) / (R^p.1.h.val + δ * DF R (pos p r) p.1)

def Tang (c : Vec m) (R δ : ℝ) (p : Row m l) (r : ℝ) :=
  0 < R^p.1.h.val + δ * DF R (pos p r) p.1 ∧ |slope c R δ p r - ideal R p.1| ≤ 1

lemma small_tan {R : ℝ} (hR : 1 ≤ R) {c : Vec m}
    (hc : ∀ a : Tr m l, |c ⬝ᵥ w a - R^a.h.val * ideal R a| < 1/2)
    (p : Row m l) (r : ℝ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), Tang c R δ p r := by
  let a := DF R (pos p r) p.1
  let b := DG R (pos p r) p.1
  let s := ideal R p.1
  filter_upwards [ev_small (abs_nonneg a) (by norm_num : (0:ℝ) < 1/4),
    ev_small (abs_nonneg (b - s*a)) (by norm_num : (0:ℝ) < 1/4)] with δ h h'
  have h1 : |δ*a| < 1/4 := by rw [abs_mul,abs_of_pos h.1]; exact h.2.2
  have h2 : |δ*(b-s*a)| < 1/4 := by rw [abs_mul,abs_of_pos h.1]; exact h'.2.2
  have h3 : |c ⬝ᵥ w p.1 - R^p.1.h.val * s| < 1/2 := hc _
  have h4 : 1 ≤ R^p.1.h.val := one_le_pow₀ hR
  rw [abs_lt] at h1 h2 h3
  have h0 : 0 < R^p.1.h.val + δ*a := by linarith
  refine ⟨h0,?_⟩
  change |(c ⬝ᵥ w p.1 + δ*b)/(R^p.1.h.val+δ*a) - s| ≤ 1
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> linarith

lemma small_inj {R : ℝ} (hR : 0 < R) (c : Vec m) (p : Row m l) (q : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Set.InjOn (vert c R δ p) (range q) := by
  suffices ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ t ∈ range q, ∀ s ∈ range q,
      vert c R δ p t = vert c R δ p s → t = s by
    filter_upwards [this] with δ h t ht s hs he
    exact h t ht s hs he
  refine (eventually_all_finset _).mpr fun t _ => (eventually_all_finset _).mpr fun s _ => ?_
  by_cases e : t = s
  · exact Eventually.of_forall fun _ _ => e
  have h : (t:ℝ) - s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
  have hH : R^p.1.h.val ≠ 0 := by positivity
  filter_upwards [ev_small (abs_nonneg (F R (pos p s) - F R (pos p t)))
    (abs_pos.mpr (mul_ne_zero h hH))] with δ hδ he
  have he' := congrArg (fun z : Plane => z 0) he
  simp only [vert,em,Grow.pt_x,xi_pos] at he'
  have eq : ((t:ℝ)-s)*R^p.1.h.val = δ*(F R (pos p s) - F R (pos p t)) := by linarith
  have hlt := hδ.2.2
  rw [eq,abs_mul,abs_of_pos hδ.1] at hlt
  exact (lt_irrefl _ hlt).elim

lemma choose_all (hl : l ≤ m) {R : ℝ} (hR : 1 ≤ R) (q : ℕ) (I : Finset (Row m l))
    (hI : ∀ p ∈ I, p.2 (tm m) = 0) :
    ∃ c : Vec m, ∃ δ : ℝ, 0 < δ ∧ Good I c R δ q ∧
    (∀ p ∈ I, Set.InjOn (vert c R δ p) (range q)) ∧
    (∀ p ∈ I, ∀ r ∈ times I, Tang c R δ p r) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨c,hc,hg⟩ := pick hl hR0 q I hI
  have hi := (eventually_all_finset I).mpr fun p _ => small_inj hR0 c p q
  have ht := (eventually_all_finset I).mpr fun p _ =>
    (eventually_all_finset (times I)).mpr fun r _ => small_tan hR hc p r
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and (hg.and (hi.and ht))).exists
  exact ⟨c,δ,hδ,h₁,h₂,h₃⟩

def htAt (δ : ℝ) (O : Plane) (s : ℝ) (z : Plane) := (z 1 - O 1)/δ - s*((z 0 - O 0)/δ)

lemma identityAt {R δ r : ℝ} {c : Vec m} {p : Row m l} (hδ : 0 < δ) (hs : Tang c R δ p r) (t : ℕ) :
    htAt δ (em c R δ (pos p r)) (slope c R δ p r) (vert c R δ p t) =
    curvK R (slope c R δ p r) p.1 * ((t:ℝ)-r)^2 := by
  have e : pos p t = pos p r + ((t:ℝ)-r) • w p.1 := by
    unfold pos
    rw [sub_smul]
    abel
  have eq : slope c R δ p r * (R^p.1.h.val + δ * DF R (pos p r) p.1) =
      c ⬝ᵥ w p.1 + δ * DG R (pos p r) p.1 := div_mul_cancel₀ _ hs.1.ne'
  unfold htAt vert curvK
  simp only [em,Grow.pt_x,Grow.pt_y]
  rw [e,Fline,Gline,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_add,dotProduct_smul,
    smul_eq_mul,xi_dot]
  field_simp
  linear_combination -((t:ℝ)-r) * eq

lemma ht_le {c : Vec m} {R δ s : ℝ} {p : Row m l} {T : Finset ℕ} {z O : Plane} {b : ℝ}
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

lemma ht_some {c : Vec m} {R δ s : ℝ} {p : Row m l} {T : Finset ℕ} {z O : Plane}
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

def Marks (I : Finset (Row m l)) (c : Vec m) (R δ : ℝ) (q : ℕ) (z : Plane)
    (M : Row m l → Finset ℕ) : Prop :=
  (∑ p ∈ I, #(M p)) ≤ 40*q ∧ ∀ p ∈ I, ∀ T ⊆ range q, z ∈ hull c R δ p T → ∃ t ∈ T, t ∈ M p

lemma mark_each (hl : l ≤ m) {I : Finset (Row m l)} {q : ℕ} {c : Vec m} {R δ : ℝ}
    (hq : q = m^4*l) (P : Par m l ((q:ℝ)^2) R) (hδ : 0 < δ)
    (hbox : ∀ p ∈ I, Box q p) (hg : Good I c R δ q)
    (htan : ∀ p ∈ I, ∀ r ∈ times I, Tang c R δ p r) (z : Plane) :
    ∃ M, Marks I c R δ q z M := by
  have hR0 : 0 < R := by linarith [P.basic.2.2]
  let A := I.filter fun p => act c R δ q p z
  have ha : ∀ p ∈ A, act c R δ q p z := fun _ hp => (mem_filter.mp hp).2
  have hs : A ⊆ I := filter_subset _ _
  have had : Set.InjOn (fun p : Row m l => p.1) A := by
    intro p hp p' hp' e
    exact hg.1 p (hs hp) p' (hs hp') z (ha p hp) (ha p' hp') e
  have hc : A.card ≤ q := calc
    _ = #(A.image Prod.fst) := (card_image_of_injOn had).symm
    _ ≤ Fintype.card (Tr m l) := card_le_univ _
    _ = q := card_tr.trans hq.symm
  -- it suffices to mark the active rows
  suffices ∃ M : Row m l → Finset ℕ, ∑ p ∈ A, #(M p) ≤ 40*q ∧
      ∀ p ∈ A, ∀ T ⊆ range q, z ∈ hull c R δ p T → ∃ t ∈ T, t ∈ M p by
    obtain ⟨M,h1,h2⟩ := this
    refine ⟨fun p => if act c R δ q p z then M p else ∅, ?_, ?_⟩
    · refine le_trans (le_of_eq ?_) h1
      unfold A
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : act c R δ q p z <;> simp [h]
    · intro p hp T ht hz
      have h := subact ht hz
      simp only [h, if_true]
      exact h2 p (mem_filter.mpr ⟨hp,h⟩) T ht hz
  by_cases hA : 2 < A.card
  swap
  · refine ⟨fun _ => range q, ?_, ?_⟩
    · rw [sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro p _ T ht hz
      obtain ⟨t,ht',_⟩ := ht_some (O := z) (s := 0) hz
      exact ⟨t,ht',ht ht'⟩
  obtain ⟨r,hrt,hrb,X,hX⟩ := common hl hR0 hbox hg hs ha hA
  let O := em c R δ X
  have ev : ∀ p ∈ A, ∀ t : ℕ, htAt δ O (slope c R δ p r) (vert c R δ p t) =
      curvK R (slope c R δ p r) p.1 * ((t:ℝ)-r)^2 := by
    intro p hp t
    have := identityAt hδ (htan p (hs hp) r hrt) t
    rwa [hX p hp] at this
  refine ⟨fun p => mk q r (curvK R (slope c R δ p r) p.1)
    ((z 1-O 1)/δ - slope c R δ p r * ((z 0-O 0)/δ)), ?_, ?_⟩
  · refine total P A Prod.fst (fun p => slope c R δ p r) had hc fun p hp => ?_
    have hK := curv P (htan p (hs hp) r hrt).2
    have hpos : (0:ℝ) < 4^p.1.n.val * R^E p.1 := by positivity
    refine ⟨(htan p (hs hp) r hrt).2, ?_, ?_⟩
    · obtain ⟨t,_,h⟩ := ht_some (O := O) (s := slope c R δ p r) (ha p hp)
      rw [ev p hp] at h
      exact le_trans (mul_nonneg (by linarith [hK.1]) (sq_nonneg _)) h
    · apply ht_le (O := O) (s := slope c R δ p r) (ha p hp)
      intro t ht
      rw [ev p hp]
      have ht' : (t:ℝ) ≤ q := Nat.cast_le.mpr (mem_range.mp ht).le
      have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg t
      have h1 : |(t:ℝ)-r| ≤ 3*(q:ℝ) := by
        rw [abs_le] at hrb ⊢
        constructor <;> linarith
      calc
        _ ≤ 2*(4^p.1.n.val * R^E p.1) * (3*(q:ℝ))^2 := by rw [← sq_abs]; gcongr; exact hK.2
        _ = _ := by ring
  · intro p hp T ht hz
    obtain ⟨t,ht',h⟩ := ht_some (O := O) (s := slope c R δ p r) hz
    rw [ev p hp] at h
    exact ⟨t,ht',mem_filter.mpr ⟨ht ht',h⟩⟩
end P.Quad
end

/-! ## The grid -/

noncomputable section
open Finset
open scoped Classical
namespace P.Quad
variable {m l : ℕ}

def rr (q : ℕ) : Finset ℝ := (range q).image fun t : ℕ => (t:ℝ)
lemma card_rr (q : ℕ) : #(rr q) = q := by
  rw [rr,card_image_of_injective _ Nat.cast_injective,card_range]

/-- Half side of the grid in the coordinates of one block. -/
def sz (m l q : ℕ) (β : Fin 8) : ℕ := if β.val < 5 then q else q * Y m l

def cs (l q b : ℕ) : Ix m → Finset ℝ
  | .inl _ => rr b
  | .inr (.inl _) => rr q
  | .inr (.inr (β,_)) => rr (2*sz m l q β)

def cb (q b : ℕ) (a : Tr m l) : Ix m → Finset ℝ
  | .inl _ => rr b
  | .inr (.inl _) => rr 1
  | .inr (.inr (β,x)) => rr (if x = lab a β then sz m l q β else 2*sz m l q β)

def offsets (q b : ℕ) (a : Tr m l) := Fintype.piFinset (cb q b a)
def rows (m l q b : ℕ) : Finset (Row m l) := univ.biUnion fun a => (offsets q b a).image (Prod.mk a)
def gr (m l q b : ℕ) : Finset (Vec m) := Fintype.piFinset (cs l q b)
def N (m l q : ℕ) := q * ∏ β, (2*sz m l q β)^m

lemma card_gr (m l q b : ℕ) : #(gr m l q b) = b*N m l q := by
  rw [gr,Fintype.card_piFinset]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, cs, card_rr, prod_const, card_univ,
    Fintype.card_fin, univ_unique, card_singleton, pow_one]
  rfl

lemma half_prod {n : ℕ} (i : Fin n) (s : ℕ) :
    2 * ∏ x : Fin n, (if x = i then s else 2*s) = (2*s)^n := by
  have h : ∏ x : Fin n, (2*s) = (2*s) * ∏ x ∈ univ.erase i, (2*s) :=
    (mul_prod_erase univ _ (mem_univ i)).symm
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h, ← mul_prod_erase univ _ (mem_univ i), if_pos rfl, ← mul_assoc]
  congr 1
  exact prod_congr rfl fun x hx => by rw [if_neg (mem_erase.mp hx).1]

lemma card_offsets (a : Tr m l) (q b : ℕ) :
    256 * #(offsets q b a) = b * ∏ β, (2*sz m l q β)^m := by
  rw [offsets,Fintype.card_piFinset]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, cb, univ_unique, prod_singleton, card_rr]
  have : ∏ β : Fin 8, (2*sz m l q β)^m =
      ∏ β : Fin 8, (2 * ∏ x : Fin m, (if x = lab a β then sz m l q β else 2*sz m l q β)) :=
    prod_congr rfl fun β _ => (half_prod _ _).symm
  rw [this, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  ring

lemma card_rows (b : ℕ) {q : ℕ} (he : q = m^4*l) :
    256 * #(rows m l q b) = b*N m l q := by
  have hc : #(rows m l q b) = ∑ a : Tr m l, #(offsets q b a) := by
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
  simp only [card_offsets,sum_const,card_univ,card_tr,smul_eq_mul,←he,N]
  ring

lemma base_mem {q b : ℕ} {p : Row m l} (hp : p ∈ rows m l q b) (x : Ix m) : p.2 x ∈ cb q b p.1 x := by
  obtain ⟨a,_,hp⟩ := mem_biUnion.mp hp
  obtain ⟨o,ho,rfl⟩ := mem_image.mp hp
  exact Fintype.mem_piFinset.mp ho x

lemma row_time {q b : ℕ} {p : Row m l} (hp : p ∈ rows m l q b) : p.2 (tm m) = 0 := by
  have h := base_mem hp (tm m)
  simpa [cb, rr] using h

lemma row_unit {q b : ℕ} {p : Row m l} (hp : p ∈ rows m l q b) (β : Fin 8) (hβ : β.val < 5)
    (x : Fin m) : 0 ≤ p.2 (co β x) ∧ p.2 (co β x) ≤ 2*(q:ℝ) := by
  have h := base_mem hp (co β x)
  simp only [cb, sz, if_pos hβ] at h
  obtain ⟨t,ht,e⟩ := mem_image.mp h
  have ht := mem_range.mp ht
  rw [← e]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  have : t ≤ 2*q := by split_ifs at ht <;> omega
  exact_mod_cast this

lemma sp_sz (a : Tr m l) (q : ℕ) (β : Fin 8) : q * sp a β ≤ sz m l q β := by
  unfold sz
  split_ifs with h
  · rw [sp_small a β h, mul_one]
  · exact Nat.mul_le_mul_left _ (sp_le a β)

lemma in_gr {q b : ℕ} {p : Row m l} (hp : p ∈ rows m l q b) {t : ℕ} (ht : t ∈ range q) :
    p.2 + (t:ℝ) • w p.1 ∈ gr m l q b := by
  have htq := mem_range.mp ht
  refine Fintype.mem_piFinset.mpr ?_
  rintro (_|_|⟨β,x⟩)
  · simpa [cb,cs,w] using base_mem hp (.inl ())
  · have h0 := row_time hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, mul_one, cs]
    rw [show p.2 (Sum.inr (Sum.inl PUnit.unit)) = 0 from h0, zero_add]
    exact mem_image_of_mem _ ht
  · have h := base_mem hp (co β x)
    simp only [cb] at h
    obtain ⟨s,hs,he⟩ := mem_image.mp h
    have hs := mem_range.mp hs
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cs]
    rw [show w p.1 (Sum.inr (Sum.inr (β,x))) = w p.1 (co β x) from rfl, w_co]
    rw [show p.2 (Sum.inr (Sum.inr (β,x))) = p.2 (co β x) from rfl, ← he]
    split_ifs at hs ⊢ with hx
    · have h1 := sp_sz p.1 q β
      have h2 := Nat.mul_le_mul_right (sp p.1 β) htq.le
      exact mem_image.mpr ⟨s+t*sp p.1 β, mem_range.mpr (by omega), by push_cast; ring⟩
    · exact mem_image.mpr ⟨s, mem_range.mpr hs, by ring⟩
end P.Quad
end

/-! ## Counting -/
noncomputable section
open Finset
open scoped Classical
namespace P.Quad
variable {m l : ℕ}

lemma line_cost {I : Finset (Row m l)} {q : ℕ} {R δ : ℝ} {c : Vec m} {ε : ℝ} {P Q : Finset Plane}
    (hsize : ε * P.card ≤ (q:ℝ)/2)
    (hnet : ∀ C : Set Plane, Convex ℝ C → ε * P.card < (P.filter (· ∈ C)).card → ∃ z ∈ Q, z ∈ C)
    (M : Plane → Row m l → Finset ℕ) (hM : ∀ z, Marks I c R δ q z (M z))
    (p : Row m l) (hp : p ∈ I)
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

theorem finite_bound (hl : l ≤ m) (hl1 : 1 ≤ l) {q b k : ℕ} {ε : ℝ} (hq : q = m^4*l)
    (he : 0 < ε) (hw : Works k ε) (hsize : ε * ((b * N m l q : ℕ) : ℝ) ≤ (q:ℝ)/2) :
    b * N m l q ≤ 20480*k := by
  have hm : 0 < m := by omega
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.mul_pos (by positivity) hl1
  have hY1 : 1 ≤ Y m l := by unfold Y; exact Nat.succ_le_of_lt (by positivity)
  let I := rows m l q b
  let R : ℝ := 100000 * ((q:ℝ)^2 * Y m l * 4^l)
  have P0 : Par m l ((q:ℝ)^2) R :=
    ⟨one_le_pow₀ (by exact_mod_cast hq1), by exact_mod_cast hY1, le_rfl⟩
  have hR : 1 ≤ R := by linarith [P0.basic.2.2]
  obtain ⟨c,δ,hδ,hg,hi,ht⟩ := choose_all hl hR q I (fun _ hp => row_time hp)
  let P := (gr m l q b).image (em c R δ)
  obtain ⟨Q,hQ,hnet⟩ := hw P
  have hP : ε * P.card ≤ (q:ℝ)/2 := by
    have hc : P.card ≤ b * N m l q := card_image_le.trans (card_gr m l q b).le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) he.le).trans hsize
  have hm := mark_each hl (I := I) hq P0 hδ (fun _ hp => ⟨row_time hp, row_unit hp⟩) hg ht
  choose M hM using hm
  have hl : ∀ p ∈ I, q ≤ 2 * ∑ z ∈ Q, #(M z p) := by
    intro p hp
    refine line_cost hP hnet M hM p hp (hi p hp) ?_
    exact fun t ht' => mem_image.mpr ⟨pos p t, in_gr hp ht',rfl⟩
  have hc : I.card * q ≤ (80*k) * q := by
    calc
      _ = ∑ _p ∈ I, q := by simp
      _ ≤ ∑ p ∈ I, 2 * ∑ z ∈ Q, #(M z p) := sum_le_sum hl
      _ = 2 * ∑ z ∈ Q, ∑ p ∈ I, #(M z p) := by rw [← mul_sum, sum_comm]
      _ ≤ 2 * ∑ _z ∈ Q, 40*q := Nat.mul_le_mul_left 2 (sum_le_sum fun z _ => (hM z).1)
      _ = 2 * (Q.card * (40*q)) := by simp
      _ ≤ 2 * (k * (40*q)) := by gcongr
      _ = _ := by ring
  have hl' : I.card ≤ 80*k := Nat.le_of_mul_le_mul_right hc hq1
  rw [← card_rows b hq]
  change 256*I.card ≤ 20480*k
  omega

lemma padding {k n : ℕ} (hn : 0 < n) (hle : n ≤ 131072*k) :
    ∃ b : ℕ, 20480*k < b*n ∧ b*n ≤ 151552*k := by
  refine ⟨20480*k/n+1,?_,?_⟩
  · have h := Nat.mod_lt (20480*k) hn
    have e := Nat.mod_add_div (20480*k) n
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (20480*k/n)]
    omega
  · have h := Nat.div_mul_le_self (20480*k) n
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Finite form: `q = m⁴ l` is at most a constant times `k ε`. -/
theorem bound {k : ℕ} {ε : ℝ} (hl : l ≤ m) (hl1 : 1 ≤ l) (hle : N m l (m^4*l) ≤ 131072*k)
    (he : 0 < ε) (hw : Works k ε) : ((m^4*l : ℕ):ℝ) < 303104 * ((k:ℝ) * ε) := by
  have hm : 0 < m := by omega
  have hpos : 0 < N m l (m^4*l) := by
    have hY1 : 0 < Y m l := by unfold Y; positivity
    have hq : 0 < m^4*l := by positivity
    unfold N
    refine Nat.mul_pos hq (prod_pos fun β _ => ?_)
    have : 0 < sz m l (m^4*l) β := by unfold sz; split_ifs <;> positivity
    positivity
  obtain ⟨b,h1,h2⟩ := padding hpos hle
  by_contra! hbad
  apply (not_le.mpr h1)
  apply finite_bound hl hl1 rfl he hw
  have ha : ((b * N m l (m^4*l) : ℕ):ℝ) ≤ 151552 * (k:ℝ) := by exact_mod_cast h2
  linarith only [hbad, mul_le_mul_of_nonneg_left ha he.le]
end P.Quad
end

/-! ## Choice of the parameters -/
noncomputable section
open Finset
namespace P.Quad

def T (s : ℕ) : ℕ := 100*(s+1)*2^s

lemma N_le (s : ℕ) : N (2^s) (s+1) ((2^s)^4*(s+1)) ≤ 2^T s := by
  have hq : (2^s)^4*(s+1) ≤ 2^(5*s) := by
    calc _ ≤ (2^s)^4*2^s := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hY : Y (2^s) (s+1) = 2^(6*s+3) := by
    unfold Y
    rw [show 4 = 2^2 by rfl, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
    congr 1; omega
  have hsz : ∀ β, 2*sz (2^s) (s+1) ((2^s)^4*(s+1)) β ≤ 2^(11*s+4) := by
    intro β
    have h1 : sz (2^s) (s+1) ((2^s)^4*(s+1)) β ≤ (2^s)^4*(s+1) * Y (2^s) (s+1) := by
      unfold sz
      split_ifs
      · exact Nat.le_mul_of_pos_right _ (by rw [hY]; positivity)
      · exact le_rfl
    calc _ ≤ 2*(2^(5*s) * 2^(6*s+3)) := by
          rw [hY] at h1
          exact Nat.mul_le_mul_left 2 (h1.trans (Nat.mul_le_mul_right _ hq))
      _ = _ := by rw [← pow_add, ← pow_succ']; congr 1; omega
  unfold N
  calc _ ≤ 2^(5*s) * ∏ _β : Fin 8, (2^(11*s+4))^(2^s) :=
        Nat.mul_le_mul hq (prod_le_prod' fun β _ => Nat.pow_le_pow_left (hsz β) _)
    _ = 2^(5*s + (11*s+4)*2^s*8) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
    _ ≤ _ := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h : 1 ≤ 2^s := Nat.one_le_two_pow
        have h' := Nat.mul_le_mul_left (5*s) h
        unfold T
        nlinarith

lemma N_zero : N (2^0) (0+1) ((2^0)^4*(0+1)) = 131072 := by
  simp [N, sz, Y, Fin.prod_univ_eight]

lemma param {k : ℕ} (hk : 3 ≤ k) :
    ∃ s : ℕ, N (2^s) (s+1) ((2^s)^4*(s+1)) ≤ 131072*k ∧ 0 < Real.log (Real.log k) ∧
      Real.log k ^ 4 ≤ 10^14 * (((2^s)^4*(s+1) : ℕ):ℝ) * Real.log (Real.log k)^3 := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hJ : 1.09 ≤ Real.log k := by
    have h1 : Real.log 3 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3/Real.exp 1 by positivity)
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp, inv_div] at h2
    have := Real.exp_one_lt_d9
    linarith
  set J := Real.log k with hJdef
  have hJ0 : 0 < J := by linarith
  have hlow : 0.08 ≤ Real.log J := by
    have h1 := Real.one_sub_inv_le_log_of_pos hJ0
    have h2 : J⁻¹ ≤ 1.09⁻¹ := by gcongr
    have : (1.09:ℝ)⁻¹ ≤ 0.92 := by norm_num
    linarith
  by_cases hsmall : J < 400
  · refine ⟨0, by rw [N_zero]; omega, by linarith, ?_⟩
    have h1 : J^4 ≤ 400^4 := by gcongr
    have h2 : (0.08:ℝ)^3 ≤ Real.log J^3 := by gcongr
    norm_num at h1 h2 ⊢
    linarith
  push Not at hsmall
  have hex : ∃ s : ℕ, J < T (s+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt J
    refine ⟨n, hn.trans_le ?_⟩
    have h : 1 ≤ 2^(n+1) := Nat.one_le_two_pow
    exact_mod_cast (show n ≤ T (n+1) by unfold T; nlinarith)
  let s := Nat.find hex
  have hs : J < T (s+1) := Nat.find_spec hex
  have hs1 : 1 ≤ s := by
    by_contra! h0
    rw [show s = 0 by omega] at hs
    norm_num [T] at hs
    linarith
  have hT : (T s : ℝ) ≤ J := by
    have := Nat.find_min hex (m := s-1) (by change s-1 < s; omega)
    rw [Nat.sub_add_cancel hs1] at this
    exact not_lt.mp this
  have hx : (0:ℝ) < 2^s := by positivity
  have hN : N (2^s) (s+1) ((2^s)^4*(s+1)) ≤ k := by
    have h1 : ((2:ℝ)^T s) ≤ k := by
      calc (2:ℝ)^T s ≤ Real.exp 1 ^ T s := by
            gcongr; linarith [Real.add_one_le_exp (1:ℝ)]
        _ = Real.exp (T s) := Real.exp_one_pow _
        _ ≤ Real.exp J := Real.exp_le_exp.mpr hT
        _ = k := Real.exp_log hk0
    exact (N_le s).trans (by exact_mod_cast h1)
  have hTs : (T s:ℝ) = 100*((s:ℝ)+1)*2^s := by unfold T; push_cast; ring
  have hTs' : (T (s+1):ℝ) = 200*((s:ℝ)+2)*2^s := by unfold T; push_cast; ring
  have hs0 : (1:ℝ) ≤ s := by exact_mod_cast hs1
  have hlog : ((s:ℝ)+1)/2 ≤ Real.log J := by
    have h1 : (2:ℝ)^(s+1) ≤ J := by
      refine le_trans ?_ hT
      rw [hTs, pow_succ]
      nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    have := Real.log_two_gt_d9
    nlinarith
  refine ⟨s, by omega, by linarith, ?_⟩
  have h1 : J ≤ 400*((s:ℝ)+1)*2^s := by
    rw [hTs'] at hs
    nlinarith
  have h2 : (((s:ℝ)+1)/2)^3 ≤ Real.log J^3 := by gcongr
  have h3 : J^4 ≤ (400*((s:ℝ)+1)*2^s)^4 := by gcongr
  push_cast
  have h4 : (0:ℝ) ≤ (2^s)^4*((s:ℝ)+1) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 h4
  have h6 : (0:ℝ) ≤ (2^s)^4*((s:ℝ)+1) * ((s:ℝ)+1)^3 := by positivity
  calc J^4 ≤ (400*((s:ℝ)+1)*2^s)^4 := h3
    _ = 204800000000 * ((2^s)^4*((s:ℝ)+1) * (((s:ℝ)+1)/2)^3) := by ring
    _ ≤ 204800000000 * ((2^s)^4*((s:ℝ)+1) * Real.log J^3) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg h4 (show 0 ≤ Real.log J^3 by positivity)]
end P.Quad
end

/-! ## Conclusion -/
open P.Quad in
theorem P.main : P.Target := by
  refine ⟨1/(303104*10^14), by norm_num, ?_⟩
  intro k hk ε he h hw
  obtain ⟨s,hN,h0,hJ⟩ := param hk
  have h1 := bound (Nat.succ_le_of_lt Nat.lt_two_pow_self) (by omega) hN he hw
  have h2 : Real.log k ^ 4 / Real.log (Real.log k)^3 ≤ 10^14 * (((2^s)^4*(s+1) : ℕ):ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact hJ
  linarith only [h,h1,h2]

end WeakNets.QuarticLowerLog
