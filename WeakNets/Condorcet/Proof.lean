import Mathlib
import WeakNets.Condorcet.Statement

namespace WeakNets.Condorcet

/-! ### Base -/
namespace Majority
variable {V W I J : Type}
abbrev Form (V : Type) := V → V → V → ℤ
abbrev Edge (V : Type) := V → V → ℤ
def box (R : I → V → Prop) (T : J → W → Prop) (i : I × J) (v : V × W) := R i.1 v.1 ∧ T i.2 v.2
def closed (R : I → V → Prop) (f : Form V) : Prop :=
  ∀ i a b c d, R i a → R i b → R i c → R i d →
    f b c d - f a c d + f a b d - f a b c = 0
def d (f : Edge V) : Form V := fun a b c => f b c - f a c + f a b
def cube (f : Form V) := fun a b c x y => f a b c * f c x y
structure Sphere (R : I → V → Prop) where
  o : V
  cov : ∀ x, ∃ i, R i x
  it : Form V →+ ℤ
  loc : ∀ {f g : Form V}, (∀ i a b c, R i a → R i b → R i c → f a b c = g a b c) → it f = it g
  cyc : ∀ e : Edge V, it (d e) = 0
  P : V → Edge V →+ ℤ
  p0 : ∀ f, P o f = 0
  prim : ∀ x (f : V → ℤ), P x (fun a b => f b - f a) = f x - f o
  eloc : ∀ x {f g}, (∀ i a b, R i a → R i b → f a b = g a b) → P x f = P x g
  exact1 : ∀ f : Edge V, (∀ i a b c, R i a → R i b → R i c → d f a b c = 0) →
      ∀ i a b, R i a → R i b → P b f - P a f = f a b

theorem closed_sq {R : I → V → Prop} {f : Form V} (h : closed R f) (i : I) (a b c d e g : V)
    (ha : R i a) (hb : R i b) (hc : R i c) (hd : R i d) (he : R i e) (hg : R i g) :
    cube f b c d e g - cube f a c d e g + cube f a b d e g - cube f a b c e g +
      cube f a b c d g - cube f a b c d e = 0 := by
  unfold cube
  linear_combination f d e g * h i a b c d ha hb hc hd + f a b c * h i c d e g hc hd he hg

namespace Sphere
variable {R : I → V → Prop} (S : Sphere R)
def vert (f : Form (V × V)) (x : V) : Form V := fun a b c => f (x,a) (x,b) (x,c)
def horiz (f : Form (V × V)) (x : V) : Form V := fun a b c => f (a,x) (b,x) (c,x)
def mix (f : Form (V × V)) (a b x y : V) : ℤ :=
    f (a,x) (b,x) (b,y) - f (a,x) (a,y) (b,y)
variable {f : Form (V × V)} (h : closed (box R R) f)
include h in
theorem mixv {i j : I} {a b x y z : V} (ha : R i a) (hb : R i b)
    (hx : R j x) (hy : R j y) (hz : R j z) :
    mix f a b y z - mix f a b x z + mix f a b x y = vert f b x y z - vert f a x y z := by
  unfold mix vert
  have H := h (i,j) (a,x)
  linarith only [H (b,x) (b,y) (b,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hb,hz⟩,
    H (a,y) (b,y) (b,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hb,hz⟩,
    H (a,y) (a,z) (b,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨ha,hz⟩ ⟨hb,hz⟩]

include h in
theorem mixh {i j : I} {a b c x y : V} (ha : R i a) (hb : R i b) (hc : R i c)
    (hx : R j x) (hy : R j y) :
    mix f b c x y - mix f a c x y + mix f a b x y = horiz f x a b c - horiz f y a b c := by
  unfold mix horiz
  have H := h (i,j) (a,x)
  linarith only [H (b,x) (c,x) (c,y) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hc,hx⟩ ⟨hc,hy⟩,
    H (b,x) (b,y) (c,y) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hc,hy⟩,
    H (a,y) (b,y) (c,y) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hc,hy⟩]

def B (f : Form (V × V)) (a x y : V) := S.P a (fun i j => mix f i j x y)
def A0 (f : Form (V × V)) (a b x y : V) := S.B f b x y - S.B f a x y - mix f a b x y
def A (f : Form (V × V)) (a b x : V) := S.P x (S.A0 f a b)
def D (f : Form (V × V)) : Edge (V × V) := fun u v =>
    S.A f u.1 v.1 u.2 + S.B f v.1 u.2 v.2 - f u (v.1,u.2) v
include h in
theorem Beq (a : V) {j : I} {x y z : V} (hx : R j x) (hy : R j y) (hz : R j z) :
    S.B f a y z - S.B f a x z + S.B f a x y = vert f a x y z - vert f S.o x y z := by
  unfold B
  rw [← map_sub, ← map_add, ← S.prim a (fun b => vert f b x y z)]
  exact S.eloc a fun _ _ _ hi hj => mixv h hi hj hx hy hz

include h in
theorem Aeq (x : V) {i : I} {a b c : V} (ha : R i a) (hb : R i b) (hc : R i c) :
    S.A f b c x - S.A f a c x + S.A f a b x = horiz f x a b c - horiz f S.o a b c := by
  unfold A
  rw [← map_sub, ← map_add, ← S.prim x (fun y => horiz f y a b c)]
  apply S.eloc
  intro j y z hy hz
  change S.A0 f b c y z - S.A0 f a c y z + S.A0 f a b y z = _
  unfold A0
  linarith only [mixh h ha hb hc hy hz]

include h in
theorem ABeq {i j : I} {a b x y : V} (ha : R i a) (hb : R i b) (hx : R j x) (hy : R j y) :
    S.A f a b y - S.A f a b x = S.B f b x y - S.B f a x y - mix f a b x y := by
  apply S.exact1 (S.A0 f a b) _ j x y hx hy
  intro k u v w hu hv hw
  unfold d A0
  linarith only [mixv h ha hb hu hv hw, S.Beq h b hu hv hw, S.Beq h a hu hv hw]
include h in
theorem kunneth {i j : I} {a b c x y z : V} (ha : R i a) (hb : R i b) (hc : R i c)
    (hx : R j x) (hy : R j y) (hz : R j z) :
    f (a,x) (b,y) (c,z) = horiz f S.o a b c + vert f S.o x y z +
      d (S.D f) (a,x) (b,y) (c,z) := by
  have H := h (i,j) (a,x)
  have m := S.ABeq h hb hc hx hy
  unfold mix at m
  have p := S.Aeq h x ha hb hc
  have q := S.Beq h c hx hy hz
  dsimp [horiz, vert] at p q
  dsimp [d, D, horiz, vert]
  linarith only [m,p,q,
     H (b,x) (b,y) (c,y) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hc,hy⟩,
     H (b,x) (c,x) (c,y) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hc,hx⟩ ⟨hc,hy⟩,
     H (c,x) (c,y) (c,z) ⟨ha,hx⟩ ⟨hc,hx⟩ ⟨hc,hy⟩ ⟨hc,hz⟩,
     H (b,y) (c,y) (c,z) ⟨ha,hx⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hc,hz⟩]

include h in
theorem diagonal :
    S.it (fun a b c => f (a,a) (b,b) (c,c)) = S.it (horiz f S.o) + S.it (vert f S.o) := by
  rw [← map_add, ← add_zero (S.it (horiz f S.o + vert f S.o)), ← S.cyc (fun a b => S.D f (a,a) (b,b)), ← map_add]
  exact S.loc fun _ _ _ _ ha hb hc => S.kunneth h ha hb hc ha hb hc
end Sphere
end Majority

/-! ### Shuffle -/
namespace Majority
variable {I J V W : Type} {R : I → V → Prop} {T : J → W → Prop}
abbrev Three (V : Type) := V → V → V → V → ℤ
abbrev Four (V : Type) := V → V → V → V → V → ℤ
def d3 (f : Three V) : Four V := fun a b c x y =>
  f b c x y - f a c x y + f a b x y - f a b c y + f a b c x
def closed4 (R : I → V → Prop) (q : Four V) : Prop :=
  ∀ i a b c x y z, R i a → R i b → R i c → R i x → R i y → R i z →
    q b c x y z - q a c x y z + q a b x y z - q a b c y z + q a b c x z - q a b c x y = 0
def normalized (R : I → V → Prop) (f : Form V) : Prop :=
  ∀ i a b, R i a → R i b → f a a b = 0 ∧ f a b b = 0

def sh12 (L : Three (V × W)) (a b : V) (x y z : W) : ℤ :=
  L (a,x) (b,x) (b,y) (b,z)
  - L (a,x) (a,y) (b,y) (b,z)
  + L (a,x) (a,y) (a,z) (b,z)
def sh21 (L : Three (V × W)) (a b c : V) (x y : W) : ℤ :=
  L (a,x) (b,x) (c,x) (c,y)
  - L (a,x) (b,x) (b,y) (c,y)
  + L (a,x) (a,y) (b,y) (c,y)
def sh22 (Q : Four (V × W)) (a b c : V) (x y z : W) : ℤ :=
  Q (a,x) (b,x) (c,x) (c,y) (c,z)
  - Q (a,x) (b,x) (b,y) (c,y) (c,z)
  + Q (a,x) (b,x) (b,y) (b,z) (c,z)
  + Q (a,x) (a,y) (b,y) (c,y) (c,z)
  - Q (a,x) (a,y) (b,y) (b,z) (c,z)
  + Q (a,x) (a,y) (a,z) (b,z) (c,z)
def sh31 (Q : Four (V × W)) (a b c g : V) (x y : W) : ℤ :=
  Q (a,x) (b,x) (c,x) (g,x) (g,y)
  - Q (a,x) (b,x) (c,x) (c,y) (g,y)
  + Q (a,x) (b,x) (b,y) (c,y) (g,y)
  - Q (a,x) (a,y) (b,y) (c,y) (g,y)

namespace Sphere
variable (S : Sphere R) (U : Sphere T)
def sl (Q : Four (V × W)) : Form V := fun a b c => U.it (sh22 Q a b c)
theorem sl_closed {Q : Four (V × W)} (h : closed4 (box R T) Q) : closed R (U.sl Q) := by
  intro i a b c g ha hb hc hg
  unfold sl
  rw [← map_sub, ← map_add, ← map_sub, ← U.cyc (sh31 Q a b c g)]
  apply U.loc
  intro j x y z hx hy hz
  change sh22 Q b c g x y z - sh22 Q a c g x y z + sh22 Q a b g x y z -
    sh22 Q a b c x y z = d (sh31 Q a b c g) x y z
  unfold d sh22 sh31
  have H := h (i,j)
  linear_combination
    H (a,x) (b,x) (c,x) (g,x) (g,y) (g,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hc,hx⟩ ⟨hg,hx⟩ ⟨hg,hy⟩ ⟨hg,hz⟩
    - H (a,x) (b,x) (c,x) (c,y) (g,y) (g,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hc,hx⟩ ⟨hc,hy⟩ ⟨hg,hy⟩ ⟨hg,hz⟩
    + H (a,x) (b,x) (c,x) (c,y) (c,z) (g,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hc,hx⟩ ⟨hc,hy⟩ ⟨hc,hz⟩ ⟨hg,hz⟩
    + H (a,x) (b,x) (b,y) (c,y) (g,y) (g,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hg,hy⟩ ⟨hg,hz⟩
    - H (a,x) (b,x) (b,y) (c,y) (c,z) (g,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hc,hz⟩ ⟨hg,hz⟩
    + H (a,x) (b,x) (b,y) (b,z) (c,z) (g,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hb,hz⟩ ⟨hc,hz⟩ ⟨hg,hz⟩
    - H (a,x) (a,y) (b,y) (c,y) (g,y) (g,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hg,hy⟩ ⟨hg,hz⟩
    + H (a,x) (a,y) (b,y) (c,y) (c,z) (g,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hc,hz⟩ ⟨hg,hz⟩
    - H (a,x) (a,y) (b,y) (b,z) (c,z) (g,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hb,hz⟩ ⟨hc,hz⟩ ⟨hg,hz⟩
    + H (a,x) (a,y) (a,z) (b,z) (c,z) (g,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨ha,hz⟩ ⟨hb,hz⟩ ⟨hc,hz⟩ ⟨hg,hz⟩

theorem sl_d3 (L : Three (V × W)) :
    U.sl (d3 L) = d (fun a b => U.it (sh12 L a b)) := by
  funext a b c
  unfold d sl
  rw [← map_sub, ← map_add, ← add_zero (U.it (sh12 L b c - sh12 L a c + sh12 L a b)),
    ← U.cyc (sh21 L a b c), ← map_add]
  congr 1
  funext x y z
  change sh22 (d3 L) a b c x y z = sh12 L b c x y z - sh12 L a c x y z +
      sh12 L a b x y z + d (sh21 L a b c) x y z
  unfold d sh22 sh21 sh12 d3
  ring

theorem it_mul (f : Form V) (n : ℤ) : S.it (fun x y z => n * f x y z) = n * S.it f := by
  exact map_zsmul S.it n f

theorem it_sl_congr {Q Q' : Four (V × W)}
    (h : ∀ i a b c e f, box R T i a → box R T i b → box R T i c → box R T i e →
      box R T i f → Q a b c e f = Q' a b c e f) :
    S.it (U.sl Q) = S.it (U.sl Q') := by
  apply S.loc
  intro i a b c ha hb hc
  apply U.loc
  intro j x y z hx hy hz
  unfold sh22
  have H := h (i,j)
  rw [
    H (a,x) (b,x) (c,x) (c,y) (c,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hc,hx⟩ ⟨hc,hy⟩ ⟨hc,hz⟩,
    H (a,x) (b,x) (b,y) (c,y) (c,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hc,hz⟩,
    H (a,x) (b,x) (b,y) (b,z) (c,z) ⟨ha,hx⟩ ⟨hb,hx⟩ ⟨hb,hy⟩ ⟨hb,hz⟩ ⟨hc,hz⟩,
    H (a,x) (a,y) (b,y) (c,y) (c,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hc,hy⟩ ⟨hc,hz⟩,
    H (a,x) (a,y) (b,y) (b,z) (c,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨hb,hy⟩ ⟨hb,hz⟩ ⟨hc,hz⟩,
    H (a,x) (a,y) (a,z) (b,z) (c,z) ⟨ha,hx⟩ ⟨ha,hy⟩ ⟨ha,hz⟩ ⟨hb,hz⟩ ⟨hc,hz⟩]
def pure (p q : Form V) : Form (V × V) := fun a b c => p a.1 b.1 c.1 + q a.2 b.2 c.2
theorem pure_sq {p q : Form V} (hp : normalized R p) (hq : normalized R q) :
    S.it (S.sl (cube (pure p q))) = 2 * S.it p * S.it q := by
  rw [mul_right_comm, ← S.it_mul]
  apply S.loc
  intro i a b c ha hb hc
  unfold sl
  rw [show 2 * S.it q * p a b c = 2 * p a b c * S.it q by ring, ← S.it_mul]
  apply S.loc
  intro j x y z hx hy hz
  dsimp [cube, sh22, pure]
  simp only [(hp i a b ha hb).1,(hp i a b ha hb).2,(hp i b c hb hc).1,
    (hp i b c hb hc).2,(hp i a a ha ha).1,(hp i c c hc hc).1,
    (hq j x y hx hy).1,(hq j x y hx hy).2,(hq j y z hy hz).1,
    (hq j y z hy hz).2,(hq j x x hx hx).1,(hq j z z hz hz).1]
  ring

def homot (f : Form V) (g : Edge V) : Three V :=
  fun a b c x => g a b * f b c x + (f a b c - d g a b c) * g c x
theorem homot_eq {f : Form V} (hf : closed R f) (g : Edge V)
    (i : I) (a b c x y : V) (ha : R i a) (hb : R i b) (hc : R i c) (hx : R i x) (hy : R i y) :
    cube f a b c x y =
    (f a b c - d g a b c) * (f c x y - d g c x y) + d3 (homot f g) a b c x y := by
  unfold cube d3 homot d
  linear_combination g a b * hf i b c x y hb hc hx hy - g x y * hf i a b c x ha hb hc hx

theorem pair_sq {f : Form (V × V)} (hf : closed (box R R) f) (hn : normalized (box R R) f) :
    S.it (S.sl (cube f)) = 2 * S.it (horiz f S.o) * S.it (vert f S.o) := by
  obtain ⟨l,hl⟩ := S.cov S.o
  have hp : normalized R (horiz f S.o) := fun i a b ha hb =>
    hn (i,l) (a,S.o) (b,S.o) ⟨ha,hl⟩ ⟨hb,hl⟩
  have hq : normalized R (vert f S.o) := fun i a b ha hb =>
    hn (l,i) (S.o,a) (S.o,b) ⟨hl,ha⟩ ⟨hl,hb⟩
  let g := pure (horiz f S.o) (vert f S.o)
  let L := homot f (S.D f)
  have eq : S.it (S.sl (cube f)) = S.it (S.sl (cube g + d3 L)) := by
    apply S.it_sl_congr S
    rintro ⟨i,j⟩ ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ ⟨a',x'⟩ ⟨b',y'⟩ ⟨ha,hx⟩ ⟨hb,hy⟩ ⟨hc,hz⟩ ⟨ha',hx'⟩ ⟨hb',hy'⟩
    rw [homot_eq hf (S.D f) (i,j) _ _ _ _ _ ⟨ha,hx⟩ ⟨hb,hy⟩ ⟨hc,hz⟩ ⟨ha',hx'⟩ ⟨hb',hy'⟩,
      S.kunneth hf ha hb hc hx hy hz, S.kunneth hf hc ha' hb' hz hx' hy',
      add_sub_cancel_right, add_sub_cancel_right]
    rfl
  have sladd : S.sl (cube g + d3 L) = S.sl (cube g) + S.sl (d3 L) := by
    funext a b c
    change S.it _ = S.it _ + S.it _
    rw [← map_add]
    congr 1
    funext x y z
    simp only [Pi.add_apply, sh22]
    ring
  rw [eq, sladd, S.sl_d3, map_add, S.cyc, add_zero]
  exact S.pure_sq hp hq
end Sphere
end Majority

/-! ### Lift -/
namespace Majority
-- Local, integral cup square of a parity cocycle on an ordered 4-simplex.
def bit (x : ℤ) : Bool := decide (x % 2 = 1)
theorem parity {a b c d : ℤ} (h : d - c + b - a = 0) :
    bit d = (bit a ^^ bit b ^^ bit c) := by
  unfold bit
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> by_cases hc : c % 2 = 1 <;>
    simp [ha, hb, hc] <;> omega

def qbit (a b _c d e f : Bool) : ℤ :=
  if a then ((if e then 1 else 0) - (if d then 1 else 0) +
      if f then (if b || e then -1 else 1) else 0) else 0

theorem lift_square {a b c d e f : ℤ}
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hd : -1 ≤ d ∧ d ≤ 1) (he : -1 ≤ e ∧ e ≤ 1) (hf : -1 ≤ f ∧ f ≤ 1)
    (hu : -1 ≤ d-b+a ∧ d-b+a ≤ 1) (hv : -1 ≤ e-c+a ∧ e-c+a ≤ 1)
    (hw : -1 ≤ f-c+b ∧ f-c+b ≤ 1) (hx : -1 ≤ f-e+d ∧ f-e+d ≤ 1)
    (ht1 : a = 0 ∨ b = 0 ∨ d = 0 ∨ d-b+a = 0)
    (ht2 : a = 0 ∨ c = 0 ∨ e = 0 ∨ e-c+a = 0)
    (ht3 : b = 0 ∨ c = 0 ∨ f = 0 ∨ f-c+b = 0)
    (ht4 : d = 0 ∨ e = 0 ∨ f = 0 ∨ f-e+d = 0)
    (h : d-b+a = 0 ∨ e-c+a = 0 ∨ f-c+b = 0 ∨ f-e+d = 0) :
    qbit (bit a) (bit b) (bit c) (bit d) (bit e) (bit f) = a * (f-e+d) := by
  have H : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  rcases H with H|H|H <;> subst a <;> simp [qbit, bit, Bool.or_eq_true] <;>
    split_ifs <;> omega
set_option synthInstance.maxSize 16000
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
theorem check6 : ∀ (b012 b013 b014 b015 b023 b024 b025 b034 b035 b045 : Bool),
  let b123 := b012 ^^ b013 ^^ b023
  let b124 := b012 ^^ b014 ^^ b024
  let b125 := b012 ^^ b015 ^^ b025
  let b134 := b013 ^^ b014 ^^ b034
  let b135 := b013 ^^ b015 ^^ b035
  let b145 := b014 ^^ b015 ^^ b045
  let b234 := b023 ^^ b024 ^^ b034
  let b235 := b023 ^^ b025 ^^ b035
  let b245 := b024 ^^ b025 ^^ b045
  let b345 := b034 ^^ b035 ^^ b045
  (b012 = false  ∨  b013 = false  ∨  b023 = false  ∨  b123 = false) →
  (b012 = false  ∨  b014 = false  ∨  b024 = false  ∨  b124 = false) →
  (b012 = false  ∨  b015 = false  ∨  b025 = false  ∨  b125 = false) →
  (b013 = false  ∨  b014 = false  ∨  b034 = false  ∨  b134 = false) →
  (b013 = false  ∨  b015 = false  ∨  b035 = false  ∨  b135 = false) →
  (b014 = false  ∨  b015 = false  ∨  b045 = false  ∨  b145 = false) →
  (b023 = false  ∨  b024 = false  ∨  b034 = false  ∨  b234 = false) →
  (b023 = false  ∨  b025 = false  ∨  b035 = false  ∨  b235 = false) →
  (b024 = false  ∨  b025 = false  ∨  b045 = false  ∨  b245 = false) →
  (b034 = false  ∨  b035 = false  ∨  b045 = false  ∨  b345 = false) →
  (b123 = false  ∨  b124 = false  ∨  b134 = false  ∨  b234 = false) →
  (b123 = false  ∨  b125 = false  ∨  b135 = false  ∨  b235 = false) →
  (b124 = false  ∨  b125 = false  ∨  b145 = false  ∨  b245 = false) →
  (b134 = false  ∨  b135 = false  ∨  b145 = false  ∨  b345 = false) →
  (b234 = false  ∨  b235 = false  ∨  b245 = false  ∨  b345 = false) →
  ((b012 = false  ∧  b013 = false  ∧  b023 = false  ∧  b123 = false) ∨
    (b012 = false  ∧  b014 = false  ∧  b024 = false  ∧  b124 = false) ∨
    (b012 = false  ∧  b015 = false  ∧  b025 = false  ∧  b125 = false) ∨
    (b013 = false  ∧  b014 = false  ∧  b034 = false  ∧  b134 = false) ∨
    (b013 = false  ∧  b015 = false  ∧  b035 = false  ∧  b135 = false) ∨
    (b014 = false  ∧  b015 = false  ∧  b045 = false  ∧  b145 = false) ∨
    (b023 = false  ∧  b024 = false  ∧  b034 = false  ∧  b234 = false) ∨
    (b023 = false  ∧  b025 = false  ∧  b035 = false  ∧  b235 = false) ∨
    (b024 = false  ∧  b025 = false  ∧  b045 = false  ∧  b245 = false) ∨
    (b034 = false  ∧  b035 = false  ∧  b045 = false  ∧  b345 = false) ∨
    (b123 = false  ∧  b124 = false  ∧  b134 = false  ∧  b234 = false) ∨
    (b123 = false  ∧  b125 = false  ∧  b135 = false  ∧  b235 = false) ∨
    (b124 = false  ∧  b125 = false  ∧  b145 = false  ∧  b245 = false) ∨
    (b134 = false  ∧  b135 = false  ∧  b145 = false  ∧  b345 = false) ∨
    (b234 = false  ∧  b235 = false  ∧  b245 = false  ∧  b345 = false)) →
  qbit b123 b124 b125 b134 b135 b145
    - qbit b023 b024 b025 b034 b035 b045
    + qbit b013 b014 b015 b034 b035 b045
    - qbit b012 b014 b015 b024 b025 b045
    + qbit b012 b013 b015 b023 b025 b035
    - qbit b012 b013 b014 b023 b024 b034 = 0 := by
  decide +kernel
end Majority

/-! ### Local -/
namespace Majority
variable {I V : Type} {R : I → V → Prop}
abbrev Pred3 (V : Type) := V → V → V → Prop
def zero4 (P : Pred3 V) (a b c d : V) : Prop := P a b c ∧ P a b d ∧ P a c d ∧ P b c d
def some4 (P : Pred3 V) : Prop := ∀ a b c d, P a b c ∨ P a b d ∨ P a c d ∨ P b c d
def some6 (P : Pred3 V) : Prop := ∀ a b c d e f,
  zero4 P a b c d ∨
  zero4 P a b c e ∨
  zero4 P a b c f ∨
  zero4 P a b d e ∨
  zero4 P a b d f ∨
  zero4 P a b e f ∨
  zero4 P a c d e ∨
  zero4 P a c d f ∨
  zero4 P a c e f ∨
  zero4 P a d e f ∨
  zero4 P b c d e ∨
  zero4 P b c d f ∨
  zero4 P b c e f ∨
  zero4 P b d e f ∨
  zero4 P c d e f

def Q (t : Form V) : Four V := fun a b c d e =>
  qbit (bit (t a b c)) (bit (t a b d)) (bit (t a b e)) (bit (t a c d)) (bit (t a c e)) (bit (t a d e))
theorem Qclosed {P : Pred3 V} (h4 : some4 P) (h6 : some6 P)
    {t : Form V} (ht : closed R t) (hz : ∀ a b c, P a b c → t a b c = 0) :
    closed4 R (Q t) := by
  intro i a b c d e f ha hb hc hd he hf
  have hh (x y z : V) (h : P x y z) : bit (t x y z) = false := by rw [hz x y z h]; rfl
  have k4 (x y z w : V) : bit (t x y z) = false ∨ bit (t x y w) = false ∨
      bit (t x z w) = false ∨ bit (t y z w) = false :=
    (h4 x y z w).imp (hh x y z) (Or.imp (hh x y w) (Or.imp (hh x z w) (hh y z w)))
  have k6 (x y z w : V) (H : zero4 P x y z w) :
      bit (t x y z) = false ∧ bit (t x y w) = false ∧
      bit (t x z w) = false ∧ bit (t y z w) = false :=
    ⟨hh x y z H.1,hh x y w H.2.1,hh x z w H.2.2.1,hh y z w H.2.2.2⟩
  have H := check6
    (bit (t a b c))
    (bit (t a b d))
    (bit (t a b e))
    (bit (t a b f))
    (bit (t a c d))
    (bit (t a c e))
    (bit (t a c f))
    (bit (t a d e))
    (bit (t a d f))
    (bit (t a e f))
  dsimp only at H
  rw [
    ← parity (ht i a b c d ha hb hc hd),
    ← parity (ht i a b c e ha hb hc he),
    ← parity (ht i a b c f ha hb hc hf),
    ← parity (ht i a b d e ha hb hd he),
    ← parity (ht i a b d f ha hb hd hf),
    ← parity (ht i a b e f ha hb he hf),
    ← parity (ht i a c d e ha hc hd he),
    ← parity (ht i a c d f ha hc hd hf),
    ← parity (ht i a c e f ha hc he hf),
    ← parity (ht i a d e f ha hd he hf)] at H
  apply H
  · exact k4 a b c d
  · exact k4 a b c e
  · exact k4 a b c f
  · exact k4 a b d e
  · exact k4 a b d f
  · exact k4 a b e f
  · exact k4 a c d e
  · exact k4 a c d f
  · exact k4 a c e f
  · exact k4 a d e f
  · exact k4 b c d e
  · exact k4 b c d f
  · exact k4 b c e f
  · exact k4 b d e f
  · exact k4 c d e f
  · have L := h6 a b c d e f
    exact L.imp (k6 a b c d) ((Or.imp (k6 a b c e) (Or.imp (k6 a b c f) (Or.imp (k6 a b d e) (Or.imp (k6 a b d f) (Or.imp (k6 a b e f) (Or.imp (k6 a c d e) (Or.imp (k6 a c d f) (Or.imp (k6 a c e f) (Or.imp (k6 a d e f) (Or.imp (k6 b c d e) (Or.imp (k6 b c d f) (Or.imp (k6 b c e f) (Or.imp (k6 b d e f) (k6 c d e f)))))))))))))))
theorem Qlift {P : Pred3 V} (h4 : some4 P)
    {t s : Form V} (hs : closed R s) (hz : ∀ a b c, P a b c → s a b c = 0)
    (bd : ∀ i a b c, R i a → R i b → R i c → -1 ≤ s a b c ∧ s a b c ≤ 1)
    (eq : ∀ a b c, bit (t a b c) = bit (s a b c))
    (i : I) (a b c d e : V) (ha : R i a) (hb : R i b) (hc : R i c) (hd : R i d) (he : R i e) :
    Q t a b c d e = cube s a b c d e := by
  have m4 (x y z w : V) : s x y z = 0 ∨ s x y w = 0 ∨ s x z w = 0 ∨ s y z w = 0 :=
    (h4 x y z w).imp (hz x y z) (Or.imp (hz x y w) (Or.imp (hz x z w) (hz y z w)))
  have pq (x y z : V) (hx : R i x) (hy : R i y) (hz : R i z) :
      s a y z - s a x z + s a x y = s x y z := by linarith only [hs i a x y z ha hx hy hz]
  simp only [Q, cube, eq]
  rw [← pq c d e hc hd he]
  apply lift_square
  · exact bd i a b c ha hb hc
  · exact bd i a b d ha hb hd
  · exact bd i a b e ha hb he
  · exact bd i a c d ha hc hd
  · exact bd i a c e ha hc he
  · exact bd i a d e ha hd he
  · rw [pq b c d hb hc hd]; exact bd i b c d hb hc hd
  · rw [pq b c e hb hc he]; exact bd i b c e hb hc he
  · rw [pq b d e hb hd he]; exact bd i b d e hb hd he
  · rw [pq c d e hc hd he]; exact bd i c d e hc hd he
  · rw [pq b c d hb hc hd]; exact m4 a b c d
  · rw [pq b c e hb hc he]; exact m4 a b c e
  · rw [pq b d e hb hd he]; exact m4 a b d e
  · rw [pq c d e hc hd he]; exact m4 a c d e
  · rw [pq b c d hb hc hd, pq b c e hb hc he, pq b d e hb hd he, pq c d e hc hd he]; exact m4 b c d e
end Majority

/-! ### Global -/
namespace Majority
variable {I V : Type} {R : I → V → Prop}
abbrev X (V : Type) := (V × V) × V
abbrev Sq (R : I → V → Prop) := box R R
abbrev Xr (R : I → V → Prop) := box (Sq R) R
def pull {V W : Type} (u : V → W) (f : Form W) : Form V := fun a b c => f (u a) (u b) (u c)
def small (R : I → V → Prop) (f : Form V) :=
  ∀ i a b c, R i a → R i b → R i c → -1 ≤ f a b c ∧ f a b c ≤ 1

def sing (o a : V) : X V := ((a,o),o)
def duet (o a : V) : X V := ((o,a),o)
def lastPt (o a : V) : X V := ((o,o),a)
def alpha (o : V) (a : V × V) : X V := ((o,a.1),a.2)
def beta (o : V) (a : V × V) : X V := ((a.1,o),a.2)
def delta (a : V × V) : X V := ((a.1,a.1),a.2)
structure Data (S : Sphere R) where
  t : Form (X V)
  u : Form (X V)
  v : Form (X V)
  P : Pred3 (X V)
  four : some4 P
  six : some6 P
  zero : ∀ a b c, P a b c → t a b c = 0 ∧ u a b c = 0 ∧ v a b c = 0
  ct : closed (Xr R) t
  cu : closed (Xr R) u
  cv : closed (Xr R) v
  nt : normalized (Xr R) t
  nu : normalized (Xr R) u
  nv : normalized (Xr R) v
  sv : small (Xr R) v
  st : small (Xr R) (t - v)
  su : small (Xr R) (u - v)
  it : ∀ (a b c : X V), a.1.1 = S.o → b.1.1 = S.o → c.1.1 = S.o → t a b c = 0
  iu : ∀ (a b c : X V), a.1.2 = S.o → b.1.2 = S.o → c.1.2 = S.o → u a b c = 0
  iv : ∀ (a b c : X V), a.2 = S.o → b.2 = S.o → c.2 = S.o → v a b c = 0
  same : ∀ a b c, pull delta t a b c = pull delta u a b c
  dt : S.it (pull (sing S.o) t) = 1
  du : S.it (pull (duet S.o) u) = 1
  dv : S.it (pull (lastPt S.o) v) = 1

namespace Data
open Sphere
variable {S : Sphere R} (D : Data S)
def total : Form (X V) := D.t + D.u + D.v
def r : Form (V × V) := S.sl (Q D.total)
theorem r_closed : closed (Sq R) D.r := by
  apply S.sl_closed
  apply Qclosed D.four D.six
  · intro i a b c d ha hb hc hd
    simp only [total, Pi.add_apply]
    linarith only [D.ct i a b c d ha hb hc hd, D.cu i a b c d ha hb hc hd, D.cv i a b c d ha hb hc hd]
  · intro a b c h
    obtain ⟨x,y,z⟩ := D.zero a b c h
    simp [total,x,y,z]
def graph (l : V → V × V) (p : V × V) : X V := (l p.1, p.2)

theorem evaluate (l : V → V × V) (l' : I → I × I)
    (hl : ∀ i a, R i a → Sq R (l' i) (l a))
    (s : Form (X V)) (cs : closed (Xr R) s) (ns : normalized (Xr R) s)
    (ss : small (Xr R) s) (zs : ∀ a b c, D.P a b c → s a b c = 0)
    (eq : ∀ a b c, bit (pull (graph l) D.total a b c) = bit (pull (graph l) s a b c)) :
    S.it (pull l D.r) =
      2 * S.it (horiz (pull (graph l) s) S.o) * S.it (vert (pull (graph l) s) S.o) := by
  have H (i : I × I) (a : V × V) (ha : Sq R i a) :
      Xr R (l' i.1, i.2) (graph l a) := ⟨hl _ _ ha.1, ha.2⟩
  have h1 : closed (Sq R) (pull (graph l) s) := fun i a b c d ha hb hc hd =>
    cs _ _ _ _ _ (H i a ha) (H i b hb) (H i c hc) (H i d hd)
  have h2 : normalized (Sq R) (pull (graph l) s) := fun i a b ha hb =>
    ns _ _ _ (H i a ha) (H i b hb)
  have h3 : some4 (fun a b c => D.P (graph l a) (graph l b) (graph l c)) :=
    fun a b c d => D.four (graph l a) (graph l b) (graph l c) (graph l d)
  rw [← S.pair_sq h1 h2]
  change S.it (S.sl (Q (pull (graph l) D.total))) = _
  apply S.it_sl_congr S
  exact Qlift h3 h1 (fun _ _ _ => zs _ _ _) (fun i a b c ha hb hc =>
    ss _ _ _ _ (H i a ha) (H i b hb) (H i c hc)) eq

theorem closed_sub {f g : Form V} (h : closed R f) (k : closed R g) : closed R (f - g) := by
  intro i a b c d ha hb hc hd
  simp only [Pi.sub_apply]
  linarith only [h i a b c d ha hb hc hd,k i a b c d ha hb hc hd]
theorem norm_sub {f g : Form V} (h : normalized R f) (k : normalized R g) :
    normalized R (f - g) := by
  intro i a b ha hb
  simp only [Pi.sub_apply,(h i a b ha hb).1,(h i a b ha hb).2,(k i a b ha hb).1,
    (k i a b ha hb).2,sub_self,and_self]
theorem bitadd {a b c : ℤ} (h : (a+b+c) % 2 = 0) : bit (a+b) = bit c := by
  simp [bit]; omega

theorem bitminus (x y : ℤ) : bit (x+y) = bit (x-y) := by simp [bit]; omega
theorem axis1 : S.it (vert D.r S.o) = -2 := by
  obtain ⟨i,hi⟩ := S.cov S.o
  let l := fun a : V => (S.o,a)
  have eq : ∀ a b c, bit (pull (graph l) D.total a b c) = bit (pull (graph l) (D.u-D.v) a b c) := by
    intro a b c
    simp [pull, total, D.it (graph l a) (graph l b) (graph l c)
      rfl rfl rfl]
    exact bitminus _ _
  have h := D.evaluate l (fun j => (i,j)) (fun _ _ h => ⟨hi,h⟩) _ (closed_sub D.cu D.cv)
    (norm_sub D.nu D.nv) D.su (fun a b c p => sub_eq_zero.mpr
      ((D.zero a b c p).2.1.trans (D.zero a b c p).2.2.symm)) eq
  have h1 : horiz (pull (graph l) (D.u-D.v)) S.o = pull (duet S.o) D.u := by
    funext a b c
    change D.u (duet S.o a) (duet S.o b) (duet S.o c) - D.v (duet S.o a) (duet S.o b) (duet S.o c) = _
    rw [D.iv _ _ _ rfl rfl rfl, sub_zero]; rfl
  have h2 : vert (pull (graph l) (D.u-D.v)) S.o = -(pull (lastPt S.o) D.v) := by
    funext a b c
    change D.u (lastPt S.o a) (lastPt S.o b) (lastPt S.o c) - D.v (lastPt S.o a) (lastPt S.o b) (lastPt S.o c) = _
    rw [D.iu _ _ _ rfl rfl rfl, zero_sub]; rfl
  rw [h1,h2,map_neg,D.du,D.dv] at h
  exact h
theorem axis2 : S.it (horiz D.r S.o) = -2 := by
  obtain ⟨i,hi⟩ := S.cov S.o
  let l := fun a : V => (a,S.o)
  have eq : ∀ a b c, bit (pull (graph l) D.total a b c) = bit (pull (graph l) (D.t-D.v) a b c) := by
    intro a b c
    simp [pull, total, D.iu (graph l a) (graph l b) (graph l c)
      rfl rfl rfl]
    exact bitminus _ _
  have h := D.evaluate l (fun j => (j,i)) (fun _ _ h => ⟨h,hi⟩) _ (closed_sub D.ct D.cv)
    (norm_sub D.nt D.nv) D.st (fun a b c p => sub_eq_zero.mpr
      ((D.zero a b c p).1.trans (D.zero a b c p).2.2.symm)) eq
  have h1 : horiz (pull (graph l) (D.t-D.v)) S.o = pull (sing S.o) D.t := by
    funext a b c
    change D.t (sing S.o a) (sing S.o b) (sing S.o c) - D.v (sing S.o a) (sing S.o b) (sing S.o c) = _
    rw [D.iv _ _ _ rfl rfl rfl, sub_zero]; rfl
  have h2 : vert (pull (graph l) (D.t-D.v)) S.o = -(pull (lastPt S.o) D.v) := by
    funext a b c
    change D.t (lastPt S.o a) (lastPt S.o b) (lastPt S.o c) - D.v (lastPt S.o a) (lastPt S.o b) (lastPt S.o c) = _
    rw [D.it _ _ _ rfl rfl rfl, zero_sub]; rfl
  rw [h1,h2,map_neg,D.dt,D.dv] at h
  exact h
theorem diag : S.it (fun a b c => D.r (a,a) (b,b) (c,c)) = 0 := by
  let l := fun a : V => (a,a)
  have eq : ∀ a b c, bit (pull (graph l) D.total a b c) = bit (pull (graph l) D.v a b c) := by
    intro a b c
    change bit (pull delta D.t a b c + pull delta D.u a b c + pull delta D.v a b c) =
      bit (pull delta D.v a b c)
    rw [D.same]
    simp [bit]; omega
  have h := D.evaluate l (fun j => (j,j)) (fun _ _ h => ⟨h,h⟩) _ D.cv D.nv D.sv
    (fun a b c p => (D.zero a b c p).2.2) eq
  have h1 : horiz (pull (graph l) D.v) S.o = 0 := by
    funext a b c
    exact D.iv (graph l (a,S.o)) (graph l (b,S.o)) (graph l (c,S.o)) rfl rfl rfl
  rw [h1,map_zero,mul_zero,zero_mul] at h
  exact h
include D in theorem impossible : False := by
  have h := S.diagonal D.r_closed
  rw [D.diag,D.axis1,D.axis2] at h
  omega
end Data
end Majority

/-! ### Grid -/
namespace Majority.Grid
open Finset
abbrev G := ℕ × ℕ
def far (n : ℕ) (a : G) : Prop := a.1 = 0 ∨ a.2 = 0 ∨ n ≤ a.1 ∨ n ≤ a.2
def near (x a : G) : Prop := (a.1 = x.1 ∨ a.1 = x.1 + 1) ∧ (a.2 = x.2 ∨ a.2 = x.2 + 1)
def r (n : ℕ) (i : Option G) (a : G) : Prop :=
  match i with
  | none => far n a
  | some x => near x a
variable (n : ℕ)
def o : G := (0,0)
theorem ro : r n none o := Or.inl rfl
theorem ll (a : G) : r n (some a) a := ⟨.inl rfl,.inl rfl⟩
theorem lr (x y : ℕ) : r n (some (x,y)) (x+1,y) := ⟨.inr rfl,.inl rfl⟩
theorem ul (x y : ℕ) : r n (some (x,y)) (x,y+1) := ⟨.inl rfl,.inr rfl⟩
theorem ur (x y : ℕ) : r n (some (x,y)) (x+1,y+1) := ⟨.inr rfl,.inr rfl⟩
theorem corners {x y : ℕ} {a : G} (h : r n (some (x,y)) a) :
    a = (x,y) ∨ a = (x+1,y) ∨ a = (x,y+1) ∨ a = (x+1,y+1) := by
  rcases a with ⟨a,b⟩
  simp only [r,near] at h
  rcases h with ⟨h|h,k|k⟩ <;> subst a <;> subst b <;> simp

def H (e : Edge G) (x y : ℕ) := ∑ i ∈ range x, e (i,y) (i+1,y)
def V (e : Edge G) (x y : ℕ) := ∑ i ∈ range y, e (x,i) (x,i+1)
def P (a : G) : Edge G →+ ℤ where
  toFun e := H e a.1 0 + V e a.1 a.2
  map_zero' := by simp [H,V]
  map_add' := by
    intro f g
    simp [H,V,sum_add_distrib]
    ring
theorem pdef (x y : ℕ) (e : Edge G) : P (x,y) e = H e x 0 + V e x y := rfl
theorem p0 (e : Edge G) : P o e = 0 := by simp [o,pdef,H,V]
theorem locP (x : G) {e f : Edge G} (h : ∀ i a b, r n i a → r n i b → e a b = f a b) :
    P x e = P x f := by
  rcases x with ⟨x,y⟩
  rw [pdef,pdef]
  congr 1
  · exact sum_congr rfl (fun i _ => h _ _ _ (ll n (i,0)) (lr n i 0))
  · exact sum_congr rfl (fun i _ => h _ _ _ (ll n (x,i)) (ul n x i))
theorem tele (f : ℕ → ℤ) (m : ℕ) : ∑ i ∈ range m, (f (i+1) - f i) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih]; ring
theorem pprim (a : G) (f : G → ℤ) : P a (fun x y => f y - f x) = f a - f o := by
  rcases a with ⟨x,y⟩
  rw [pdef]
  unfold H V o
  rw [tele (fun i => f (i,0)), tele (fun i => f (x,i))]
  ring

theorem up (x y : ℕ) (e : Edge G) : P (x,y+1) e - P (x,y) e = e (x,y) (x,y+1) := by
  simp only [pdef,V,sum_range_succ]
  ring

variable {n} {e : Edge G}
def one (n : ℕ) (e : Edge G) := ∀ i a b c, r n i a → r n i b → r n i c → d e a b c = 0
theorem right (he : one n e) (x y : ℕ) : P (x+1,y) e - P (x,y) e = e (x,y) (x+1,y) := by
  induction y with
  | zero => simp [pdef,V,H,sum_range_succ]
  | succ y hy =>
    have h := he _ _ _ _ (ll n (x,y)) (lr n x y) (ur n x y)
    have k := he _ _ _ _ (ll n (x,y)) (ul n x y) (ur n x y)
    unfold d at h k
    linarith only [h,k,hy,up x y e,up (x+1) y e]
theorem step (he : one n e) {a b : G} (h : r n (some a) b) :
    P b e - P a e = e a b := by
  rcases a with ⟨x,y⟩
  rcases corners n h with rfl|rfl|rfl|rfl
  · have t := he _ _ _ _ h h h
    unfold d at t
    linarith
  · exact right he x y
  · exact up x y e
  · have t := he _ _ _ _ (ll n _) (lr n x y) h
    unfold d at t
    linarith only [right he x y,up (x+1) y e,t]

theorem border (he : one n e) (x y : ℕ) (h : far n (x,y)) : P (x,y) e = e o (x,y) := by
  have h0 : P (0,0) e = e o (0,0) := by
    have t := he _ _ _ _ (ro n) (ro n) (ro n)
    unfold d at t
    change P o e = e o o
    rw [p0]; omega
  have f1 (i : ℕ) : P (i,0) e = e o (i,0) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have t := he none o (i,0) (i+1,0) (ro n) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      unfold d at t
      linarith only [ih,t,right he i 0]
  have f2 (i : ℕ) : P (0,i) e = e o (0,i) := by
    induction i with
    | zero => exact h0
    | succ i ih =>
      have t := he none o (0,i) (0,i+1) (ro n) (Or.inl rfl) (Or.inl rfl)
      unfold d at t
      linarith only [ih,t,up 0 i e]
  simp only [far] at h
  rcases h with rfl|rfl|hx|hy
  · exact f2 y
  · exact f1 x
  · have h' (i : ℕ) : r n none (x,i) := Or.inr (Or.inr (Or.inl hx))
    induction y with
    | zero => exact f1 x
    | succ y ih =>
      have t := he _ _ _ _ (ro n) (h' y) (h' (y+1))
      unfold d at t
      linarith only [ih,t,up x y e]
  · have h' (i : ℕ) : r n none (i,y) := Or.inr (Or.inr (Or.inr hy))
    induction x with
    | zero => exact f2 y
    | succ x ih =>
      have t := he _ _ _ _ (ro n) (h' x) (h' (x+1))
      unfold d at t
      linarith only [ih,t,right he x y]

theorem exact1 (he : one n e) (i : Option G) (a b : G) (ha : r n i a) (hb : r n i b) :
    P b e - P a e = e a b := by
  cases i with
  | some c =>
    have t := he _ _ _ _ (ll n c) ha hb
    unfold d at t
    linarith only [step he ha,step he hb,t]
  | none =>
    have t := he _ _ _ _ (ro n) ha hb
    unfold d at t
    rw [border he b.1 b.2 hb,border he a.1 a.2 ha]; simp only [Prod.mk.eta]; omega

variable (n)
def area (f : Form G) := ∑ x ∈ range n, ∑ y ∈ range n,
    (f (x,y) (x+1,y) (x+1,y+1) - f (x,y) (x,y+1) (x+1,y+1))
def perim (e : Edge G) := H e n 0 + V e n n - H e n n - V e 0 n
def it : Form G →+ ℤ where
  toFun f := area n f - perim n (f o)
  map_zero' := by simp [area,perim,V,H]
  map_add' := by
    intro f g
    simp only [area,perim,V,H,Pi.add_apply, sum_sub_distrib, sum_add_distrib]
    ring
theorem stokes (e : Edge G) : area n (d e) = perim n e := by
  let g (x y : ℕ) := e (x,y) (x,y+1)
  let f (x y : ℕ) := e (x,y) (x+1,y)
  calc
    area n (d e) = ∑ x ∈ range n, ∑ y ∈ range n,
        ((g (x+1) y - g x y) - (f x (y+1) - f x y)) := by
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro y _
          unfold d
          dsimp [g,f]; ring
    _ = ∑ x ∈ range n, ((V e (x+1) n - V e x n) - (f x n - f x 0)) := by
          apply sum_congr rfl
          intro x _
          rw [sum_sub_distrib,tele (f x),sum_sub_distrib]
          rfl
    _ = _ := by
          rw [sum_sub_distrib,tele (fun x => V e x n),sum_sub_distrib]
          unfold perim H
          dsimp [f]
          ring

theorem area_loc {f g : Form G}
    (h : ∀ i a b c, r n (some i) a → r n (some i) b → r n (some i) c →
      f a b c = g a b c) : area n f = area n g := by
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [h _ _ _ _ (ll n _) (lr n x y) (ur n x y),h _ _ _ _ (ll n _) (ul n x y) (ur n x y)]

theorem perim_loc {f g : Edge G}
    (h : ∀ a b, far n a → far n b → f a b = g a b) : perim n f = perim n g := by
  unfold perim H V
  have a (i : ℕ) : far n (i,0) := Or.inr (.inl rfl)
  have b (i : ℕ) : far n (n,i) := Or.inr (.inr (.inl le_rfl))
  have c (i : ℕ) : far n (i,n) := Or.inr (.inr (.inr le_rfl))
  have e (i : ℕ) : far n (0,i) := Or.inl rfl
  simp only [h _ _ (a _) (a _), h _ _ (b _) (b _), h _ _ (c _) (c _), h _ _ (e _) (e _)]
theorem idef (f : Form G) : it n f = area n f - perim n (f o) := rfl
def sphere : Sphere (r n) where
  o := o
  cov x := ⟨some x, ll n x⟩
  it := it n
  loc := by
    intro f g h
    rw [idef,idef,area_loc n (fun i => h (some i)),perim_loc n (fun a b => h none _ _ _ (ro n))]
  cyc e := by
    have t : d (d e o) = d e := by
      funext a b c
      dsimp [d]
      ring
    rw [idef, ← stokes,t,sub_self]
  P := P
  p0 := p0
  prim := pprim
  eloc := locP n
  exact1 _ := exact1

theorem degree {f : Form G} {g : Edge G}
    (h : ∀ i a b c, r n (some i) a → r n (some i) b → r n (some i) c →
      f a b c = d g a b c)
    (hz : ∀ a b, far n a → far n b → f o a b = 0)
    (hg : perim n g = 1) : (sphere n).it f = 1 := by
  change it n f = _
  rw [idef, area_loc n h,stokes,hg,perim_loc n (g := 0) hz]
  simp [perim,V,H]
end Majority.Grid

/-! ### Crossing -/

/-! The ray crossing lemma used in the grid proof. -/

namespace PiercingCrossing
noncomputable section
abbrev Pt := EuclideanSpace ℝ (Fin 2)

def det (a b : Pt) := a 0 * b 1 - a 1 * b 0

theorem skew (a b : Pt) : det a b = -det b a := by
  unfold det
  ring

/-- Count upward or downward crossings of the rightward ray.
The horizontal line belongs to the lower part. -/
def step (a b : Pt) : ℤ :=
  if 0 < a 1 then
    if 0 < b 1 then 0 else if det a b < 0 then -1 else 0
  else
    if 0 < b 1 then (if 0 < det a b then 1 else 0) else 0

theorem rev (a b : Pt) : step a b = -step b a := by
  unfold step
  rw [skew b a]
  split_ifs <;> first | rfl | linarith

def turns (a b c : Pt) : ℤ := step a b + step b c + step c a

theorem cyc (a b c : Pt) : turns a b c = turns b c a := by
  unfold turns
  ring

theorem flip (a b c : Pt) : turns a c b = -turns a b c := by
  unfold turns
  rw [rev a c, rev c b, rev b a]
  ring

theorem bounded (a b c : Pt) : -1 ≤ turns a b c ∧ turns a b c ≤ 1 := by
  unfold turns step
  split_ifs <;> omega

theorem dep (a b c : Pt) (i : Fin 2) :
    a i * det b c + b i * det c a + c i * det a b = 0 := by
  have h : i = 0 ∨ i = 1 := by decide +revert
  rcases h with rfl | rfl <;> unfold det <;> ring

theorem nonneg {a b c : Pt} (h : 0 < turns a b c) : 0 ≤ det a b := by
  by_contra! n
  have d := dep a b c 1
  unfold turns step at h
  by_cases ha : 0 < a 1 <;> by_cases hb : 0 < b 1 <;> by_cases hc : 0 < c 1 <;>
    simp [ha, hb, hc, n, not_lt.mpr n.le] at h <;> try (split_ifs at h <;> omega)
  all_goals
    split_ifs at h <;> try omega
  all_goals
    nlinarith

theorem wpos {a b c : Pt} (h : 0 < turns a b c) :
    0 < det b c + det c a + det a b := by
  have h₁ := nonneg h
  rw [cyc] at h
  have h₂ := nonneg h
  rw [cyc] at h
  have h₃ := nonneg h
  by_contra! hn
  have h₄ : det a b = 0 := by linarith
  have h₅ : det b c = 0 := by linarith
  have h₆ : det c a = 0 := by linarith
  simp [turns, step, h₄, h₅, h₆] at h

def area (a b c : Pt) := det b c + det c a + det a b

theorem translated (a b c p : Pt) :
    area (a-p) (b-p) (c-p) = area a b c := by
  simp [area, det]
  ring

theorem sign {a b c p : Pt} (h : 0 < turns (a-p) (b-p) (c-p)) :
    0 < area a b c := by
  rw [← translated a b c p]
  exact wpos h

theorem coherence (a b c p q : Pt) :
    let u := turns (a-p) (b-p) (c-p);
    let v := turns (a-q) (b-q) (c-q);
    -1 ≤ u-v ∧ u-v ≤ 1 := by
  have hp := bounded (a-p) (b-p) (c-p)
  have hq := bounded (a-q) (b-q) (c-q)
  have eq : area a c b = -area a b c := by unfold area det; ring
  have f (x : Pt) : 0 < turns (a-x) (b-x) (c-x) → 0 < area a b c := sign
  have g (x : Pt) : turns (a-x) (b-x) (c-x) < 0 → area a b c < 0 := by
    intro h
    have w : 0 < turns (a-x) (c-x) (b-x) := by rw [flip]; omega
    have t := sign w
    linarith
  by_cases h : 0 < area a b c
  · have u := mt (g p) (not_lt.mpr h.le)
    have v := mt (g q) (not_lt.mpr h.le)
    dsimp
    omega
  · have u := mt (f p) h
    have v := mt (f q) h
    dsimp
    omega

theorem surrounds {S : Set Pt} (hs : Convex ℝ S) {a b c : Pt}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (h : 0 < turns a b c) : 0 ∈ S := by
  let T := det b c + det c a + det a b
  have t : 0 < T := wpos h
  let w : Fin 3 → ℝ := ![det b c / T, det c a / T, det a b / T]
  let z : Fin 3 → Pt := ![a,b,c]
  have W : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    have h₁ := nonneg h
    rw [cyc] at h
    have h₂ := nonneg h
    rw [cyc] at h
    have h₃ := nonneg h
    fin_cases i <;> exact div_nonneg (by first | exact h₁ | exact h₂ | exact h₃) t.le
  have T1 : ∑ i : Fin 3, w i = 1 := by
    simpa [Fin.sum_univ_succ, w, ← add_div, T, add_assoc] using div_self t.ne'
  have Z : ∀ i ∈ Finset.univ, z i ∈ S := by
    intro i _
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have eq : ∑ i : Fin 3, w i • z i = 0 := by
    ext i
    simp [Fin.sum_univ_succ, w, z]
    field_simp
    linarith [dep a b c i]
  exact eq ▸ hs.sum_mem W T1 Z

theorem chord {S : Set Pt} (hs : Convex ℝ S) (hn : 0 ∉ S) {a b c : Pt}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    step a b + step b c = step a c := by
  have x : ¬ 0 < turns a b c := fun h => hn (surrounds hs ha hb hc h)
  have y : ¬ 0 < turns a c b := fun h => hn (surrounds hs ha hc hb h)
  rw [flip] at y
  unfold turns at x y
  rw [rev c a] at x y
  omega

open scoped Pointwise

def edge (a z b u v : Pt) :=
  step (a-u) (z-u) + step (z-u) (z-v) + step (z-v) (b-v)

theorem step_self (u : Pt) : step u u = 0 := by
  have h := rev u u
  omega

theorem edge_const (a u v : Pt) : edge a a a u v = step (a-u) (a-v) := by
  simp [edge, step_self]

theorem shortened {S R : Set Pt} (hs : Convex ℝ S) (hr : Convex ℝ R)
    (h : Disjoint S R) {a b c u v w : Pt}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R) :
    step (a-u) (b-v) + step (b-v) (c-w) = step (a-u) (c-w) := by
  have hn : (0 : Pt) ∉ S - R := by
    intro g
    obtain ⟨x,hx,y,hy,e⟩ := Set.mem_sub.mp g
    exact Set.disjoint_left.mp h hx ((sub_eq_zero.mp e).symm ▸ hy)
  exact chord (hs.sub hr) hn (Set.mem_sub.mpr ⟨a,ha,u,hu,rfl⟩)
    (Set.mem_sub.mpr ⟨b,hb,v,hv,rfl⟩) (Set.mem_sub.mpr ⟨c,hc,w,hw,rfl⟩)

theorem move {A B R : Set Pt} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (hr : Convex ℝ R) (da : Disjoint A R) (db : Disjoint B R)
    {a z b u v r : Pt} (aA : a ∈ A) (zA : z ∈ A) (zB : z ∈ B) (bB : b ∈ B)
    (hu : u ∈ R) (hv : v ∈ R) (hw : r ∈ R) :
    edge a z b u v = step (a-u) (a-r) + step (a-r) (z-r) +
      step (z-r) (b-r) + step (b-r) (b-v) := by
  unfold edge
  rw [← shortened ha hr da zA zA zA hu hw hv]
  rw [shortened ha hr da aA aA zA hu hw hw]
  rw [add_assoc _ (step (z-r) (b-r)), shortened hb hr db zB bB bB hw hw hv]
  rw [← add_assoc, shortened ha hr da aA zA zA hu hu hw, add_assoc,
    shortened hb hr db zB zB bB hw hv hv]

/-- Reduction of the three relative edge counts to one ordinary triangle. -/
theorem triangle {A B C R : Set Pt} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (hc : Convex ℝ C) (hr : Convex ℝ R)
    (da : Disjoint A R) (db : Disjoint B R) (dc : Disjoint C R)
    {a b c x y z u v w r : Pt} (aA : a ∈ A) (bB : b ∈ B) (cC : c ∈ C)
    (xA : x ∈ A) (xB : x ∈ B) (yB : y ∈ B) (yC : y ∈ C) (zC : z ∈ C) (zA : z ∈ A)
    (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R) (ht : r ∈ R) :
    edge a x b u v + edge b y c v w + edge c z a w u = turns (x-r) (y-r) (z-r) := by
  rw [move ha hb hr da db aA xA xB bB hu hv ht, move hb hc hr db dc bB yB yC cC hv hw ht,
    move hc ha hr dc da cC zC zA aA hw hu ht]
  unfold turns
  rw [← shortened hb hr db xB bB yB ht ht ht, ← shortened hc hr dc yC cC zC ht ht ht,
    ← shortened ha hr da zA aA xA ht ht ht, rev (a-r) (a-u), rev (b-r) (b-v), rev (c-r) (c-w)]
  ring

theorem common {A B C R : Set Pt} (ha : Convex ℝ A) (hb : Convex ℝ B)
    (hc : Convex ℝ C) (hr : Convex ℝ R)
    (da : Disjoint A R) (db : Disjoint B R) (dc : Disjoint C R)
    {m x y z r : Pt} (mA : m ∈ A) (mB : m ∈ B) (mC : m ∈ C)
    (xA : x ∈ A) (xB : x ∈ B) (yB : y ∈ B) (yC : y ∈ C) (zC : z ∈ C) (zA : z ∈ A)
    (ht : r ∈ R) : turns (x-r) (y-r) (z-r) = 0 := by
  unfold turns
  rw [← shortened hb hr db xB mB yB ht ht ht, ← shortened hc hr dc yC mC zC ht ht ht,
    ← shortened ha hr da zA mA xA ht ht ht, rev (m-r) (x-r), rev (m-r) (y-r), rev (m-r) (z-r)]
  ring

end
end PiercingCrossing




/-! ### Geo -/
namespace Majority.Geo
open PiercingCrossing
noncomputable section
abbrev G := ℕ × ℕ
abbrev XG := X G
abbrev XI := (Option G × Option G) × Option G

theorem cv_ge (k : Fin 2) (L : ℝ) : Convex ℝ {p : Pt | L ≤ p k} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
theorem cv_le (k : Fin 2) (L : ℝ) : Convex ℝ {p : Pt | p k ≤ L} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have e : a * L + b * L = L := by rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- Everything the grid argument needs from a hypothetical counterexample. -/
structure Cfg where
  ι : Type
  S : ι → Set Pt
  cv : ∀ i, Convex ℝ (S i)
  w : ι → ι → Pt
  wl : ∀ i j, w i j ∈ S i
  wr : ∀ i j, w i j ∈ S j
  ws : ∀ i j, w i j = w j i
  C : ι → ι → ι → Prop
  cm : ∀ i j k, C i j k → ∃ m, m ∈ S i ∧ m ∈ S j ∧ m ∈ S k
  four : some4 C
  six : some6 C
  n : ℕ
  h : ℝ
  M : ℝ
  h0 : 0 < h
  hn : n * h = 2 * M
  hb : ∀ i, ∀ p ∈ S i, ∀ k, -M + h < p k ∧ p k < M - h
  lab : XG → ι

namespace Cfg
variable (K : Cfg)
def pos (a : G) : Pt := !₂[K.h * a.1 - K.M, K.h * a.2 - K.M]
theorem pos0 (a : G) : K.pos a 0 = K.h * a.1 - K.M := by simp [pos]
theorem pos1 (a : G) : K.pos a 1 = K.h * a.2 - K.M := by simp [pos]
def bx (x : G) : Set Pt :=
  ({p | K.h * x.1 - K.M ≤ p 0} ∩ {p | p 0 ≤ K.h * x.1 - K.M + K.h}) ∩
  ({p | K.h * x.2 - K.M ≤ p 1} ∩ {p | p 1 ≤ K.h * x.2 - K.M + K.h})
theorem bx_cv (x : G) : Convex ℝ (K.bx x) :=
  ((cv_ge 0 _).inter (cv_le 0 _)).inter ((cv_ge 1 _).inter (cv_le 1 _))
theorem pos_bx {x a : G} (h : Grid.near x a) : K.pos a ∈ K.bx x := by
  have := K.h0
  rcases h with ⟨h1, h2⟩
  simp only [bx, Set.mem_inter_iff, Set.mem_ofPred_eq, pos0, pos1]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> push_cast <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- A square touching the outside region misses every label. -/
theorem far_miss {x a : G} (h : Grid.near x a) (f : Grid.far K.n a) (i : K.ι) :
    Disjoint (K.S i) (K.bx x) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [Set.mem_ofPred_eq] at h1 h2 h3 h4
  have b0 := K.hb i p hp 0
  have b1 := K.hb i p hp 1
  have hn := K.hn
  have := K.h0
  have key : ∀ u v : ℕ, (v = u ∨ v = u + 1) → K.n ≤ v → 2 * K.M ≤ K.h * u + K.h := by
    intro u v huv hv
    have : (K.n : ℝ) ≤ u + 1 := by
      have : K.n ≤ u + 1 := by omega
      exact_mod_cast this
    nlinarith
  rcases h with ⟨g1, g2⟩
  rcases f with f | f | f | f
  · have : x.1 = 0 := by omega
    rw [this] at h2; push_cast at h2; linarith [b0.1]
  · have : x.2 = 0 := by omega
    rw [this] at h4; push_cast at h4; linarith [b1.1]
  · linarith [key _ _ g1 f, b0.2]
  · linarith [key _ _ g2 f, b1.2]

def loc (a b c : XG) : Prop :=
  ∃ i : XI, Xr (Grid.r K.n) i a ∧ Xr (Grid.r K.n) i b ∧ Xr (Grid.r K.n) i c
def z (a b : XG) : Pt := K.w (K.lab a) (K.lab b)
theorem zs (a b : XG) : K.z a b = K.z b a := K.ws _ _

open Classical in
/-- Winding of the triangle of common points around query number `π`. -/
def tw (π : XG → G) : Form XG := fun a b c =>
  if K.loc a b c then turns (K.z a b - K.pos (π a)) (K.z b c - K.pos (π a)) (K.z c a - K.pos (π a)) else 0
def g (π : XG → G) : Edge XG := fun a b =>
  edge (K.z a a) (K.z a b) (K.z b b) (K.pos (π a)) (K.pos (π b))

/-- `π` is a coordinate, `ρ` the same coordinate on cells, and labels miss the cells. -/
structure Good (π : XG → G) (ρ : XI → Option G) : Prop where
  comp : ∀ i a, Xr (Grid.r K.n) i a → Grid.r K.n (ρ i) (π a)
  miss : ∀ a x, Grid.near x (π a) → Disjoint (K.S (K.lab a)) (K.bx x)

theorem edge_rev (a z b u v : Pt) : edge b z a v u = -edge a z b u v := by
  unfold edge
  rw [rev (b-v) (z-v), rev (z-v) (z-u), rev (z-u) (a-u)]
  ring
theorem g_rev (π : XG → G) (a b : XG) : K.g π b a = -K.g π a b := by
  unfold g
  rw [K.zs b a, edge_rev]

variable {K} {π π' : XG → G} {ρ ρ' : XI → Option G}

theorem tw_some (H : K.Good π ρ) {i : XI} {x : G} (hx : ρ i = some x) {a b c : XG}
    (ha : Xr (Grid.r K.n) i a) (hb : Xr (Grid.r K.n) i b) (hc : Xr (Grid.r K.n) i c) :
    K.tw π a b c = d (K.g π) a b c := by
  have L : K.loc a b c := ⟨i, ha, hb, hc⟩
  have ka : Grid.near x (π a) := by have := H.comp i a ha; rwa [hx] at this
  have kb : Grid.near x (π b) := by have := H.comp i b hb; rwa [hx] at this
  have kc : Grid.near x (π c) := by have := H.comp i c hc; rwa [hx] at this
  have T := triangle (K.cv (K.lab a)) (K.cv (K.lab b)) (K.cv (K.lab c)) (K.bx_cv x)
    (H.miss a x ka) (H.miss b x kb) (H.miss c x kc)
    (K.wl (K.lab a) (K.lab a)) (K.wl (K.lab b) (K.lab b)) (K.wl (K.lab c) (K.lab c))
    (K.wl (K.lab a) (K.lab b)) (K.wr (K.lab a) (K.lab b))
    (K.wl (K.lab b) (K.lab c)) (K.wr (K.lab b) (K.lab c))
    (K.wl (K.lab c) (K.lab a)) (K.wr (K.lab c) (K.lab a))
    (K.pos_bx ka) (K.pos_bx kb) (K.pos_bx kc) (K.pos_bx ka)
  rw [tw, ite_eq_left L]
  change _ = K.g π b c - K.g π a c + K.g π a b
  have e : K.g π a c = -K.g π c a := K.g_rev π c a
  rw [e]
  change K.g π a b + K.g π b c + K.g π c a = _ at T
  unfold z
  linarith only [T]

theorem tw_far {a b c : XG} (f : Grid.far K.n (π a)) : K.tw π a b c = 0 := by
  unfold tw
  split_ifs
  · set q := K.pos (π a) with hq
    have hh := K.h0
    have key : ∃ U : Set Pt, Convex ℝ U ∧ (∀ i, K.S i ⊆ U) ∧ q ∉ U := by
      have hn := K.hn
      have big : ∀ v : ℕ, K.n ≤ v → 2 * K.M ≤ K.h * v := by
        intro v hv
        have : (K.n : ℝ) ≤ v := by exact_mod_cast hv
        nlinarith
      rcases f with f | f | f | f
      · refine ⟨_, cv_ge 0 (-K.M + K.h), fun i p hp => (K.hb i p hp 0).1.le, ?_⟩
        simp only [Set.mem_ofPred_eq, hq, pos0, f]; push_cast; linarith
      · refine ⟨_, cv_ge 1 (-K.M + K.h), fun i p hp => (K.hb i p hp 1).1.le, ?_⟩
        simp only [Set.mem_ofPred_eq, hq, pos1, f]; push_cast; linarith
      · refine ⟨_, cv_le 0 (K.M - K.h), fun i p hp => (K.hb i p hp 0).2.le, ?_⟩
        simp only [Set.mem_ofPred_eq, hq, pos0]; linarith [big _ f]
      · refine ⟨_, cv_le 1 (K.M - K.h), fun i p hp => (K.hb i p hp 1).2.le, ?_⟩
        simp only [Set.mem_ofPred_eq, hq, pos1]; linarith [big _ f]
    obtain ⟨U, cU, sU, nU⟩ := key
    have dj : Disjoint U {q} := Set.disjoint_singleton_right.mpr nU
    exact common cU cU cU (convex_singleton q) dj dj dj
      (sU _ (K.wl (K.lab a) (K.lab b))) (sU _ (K.wl (K.lab a) (K.lab b)))
      (sU _ (K.wl (K.lab a) (K.lab b))) (sU _ (K.wl (K.lab a) (K.lab b)))
      (sU _ (K.wl (K.lab a) (K.lab b))) (sU _ (K.wl (K.lab b) (K.lab c)))
      (sU _ (K.wl (K.lab b) (K.lab c))) (sU _ (K.wl (K.lab c) (K.lab a)))
      (sU _ (K.wl (K.lab c) (K.lab a))) (Set.mem_singleton q)
  · rfl

theorem tw_closed (H : K.Good π ρ) : closed (Xr (Grid.r K.n)) (K.tw π) := by
  intro i a b c e ha hb hc he
  rcases hx : ρ i with _ | x
  · have F : ∀ a, Xr (Grid.r K.n) i a → Grid.far K.n (π a) := by
      intro a ha
      have := H.comp i a ha
      rwa [hx] at this
    rw [tw_far (F b hb), tw_far (F a ha), tw_far (F a ha), tw_far (F a ha)]; rfl
  · rw [tw_some H hx hb hc he, tw_some H hx ha hc he, tw_some H hx ha hb he,
      tw_some H hx ha hb hc]
    unfold d
    ring

theorem tw_zero (H : K.Good π ρ) {a b c : XG} (h : K.C (K.lab a) (K.lab b) (K.lab c)) :
    K.tw π a b c = 0 := by
  by_cases L : K.loc a b c
  · obtain ⟨i, ha, hb, hc⟩ := id L
    rcases hx : ρ i with _ | x
    · apply tw_far
      have := H.comp i a ha
      rwa [hx] at this
    · have ka : Grid.near x (π a) := by have := H.comp i a ha; rwa [hx] at this
      have kb : Grid.near x (π b) := by have := H.comp i b hb; rwa [hx] at this
      have kc : Grid.near x (π c) := by have := H.comp i c hc; rwa [hx] at this
      obtain ⟨m, ma, mb, mc⟩ := K.cm _ _ _ h
      rw [tw, ite_eq_left L]
      exact common (K.cv (K.lab a)) (K.cv (K.lab b)) (K.cv (K.lab c)) (K.bx_cv x)
        (H.miss a x ka) (H.miss b x kb) (H.miss c x kc) ma mb mc
        (K.wl (K.lab a) (K.lab b)) (K.wr (K.lab a) (K.lab b))
        (K.wl (K.lab b) (K.lab c)) (K.wr (K.lab b) (K.lab c))
        (K.wl (K.lab c) (K.lab a)) (K.wr (K.lab c) (K.lab a)) (K.pos_bx ka)
  · rw [tw, ite_eq_right L]

theorem tw_norm (π : XG → G) : normalized (Xr (Grid.r K.n)) (K.tw π) := by
  intro i a b _ _
  unfold tw turns
  rw [K.zs b a]
  constructor
  · split_ifs
    · rw [step_self, rev (K.z a b - _) (K.z a a - _)]; ring
    · rfl
  · split_ifs
    · rw [step_self, rev (K.z b b - _) (K.z a b - _)]; ring
    · rfl

theorem tw_small (π : XG → G) : small (Xr (Grid.r K.n)) (K.tw π) := by
  intro i a b c _ _ _
  unfold tw
  split_ifs
  · exact bounded _ _ _
  · omega

theorem tw_sub (π π' : XG → G) : small (Xr (Grid.r K.n)) (K.tw π - K.tw π') := by
  intro i a b c _ _ _
  simp only [Pi.sub_apply]
  unfold tw
  split_ifs
  · exact coherence _ _ _ _ _
  · omega

/-- Winding number one along the boundary of the big square. -/
theorem perim_one (q : Pt) (hq : ∀ k, -K.M + K.h < q k ∧ q k < K.M - K.h) :
    Grid.perim K.n (fun a b => step (q - K.pos a) (q - K.pos b)) = 1 := by
  have hh := K.h0
  have hn := K.hn
  have q0 := hq 0
  have q1 := hq 1
  have A : Grid.H (fun a b => step (q - K.pos a) (q - K.pos b)) K.n 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have e : ∀ j : ℕ, 0 < (q - K.pos (j,0)) 1 := by
      intro j; simp only [PiLp.sub_apply, pos1]; push_cast; linarith
    simp only [step, e, ite_true]
  have B : Grid.H (fun a b => step (q - K.pos a) (q - K.pos b)) K.n K.n = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have e : ∀ j : ℕ, ¬ 0 < (q - K.pos (j,K.n)) 1 := by
      intro j; simp only [PiLp.sub_apply, pos1]; nlinarith
    simp only [step, e, ite_false]
  have C : Grid.V (fun a b => step (q - K.pos a) (q - K.pos b)) K.n K.n = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [step, det, PiLp.sub_apply, pos0, pos1]
    push_cast
    have e : q 0 - (K.h * K.n - K.M) < 0 := by nlinarith
    split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | (exfalso; nlinarith)
  have D : Grid.V (fun a b => step (q - K.pos a) (q - K.pos b)) 0 K.n = -1 := by
    let χ : ℕ → ℤ := fun i => if 0 < (q - K.pos (0,i)) 1 then 1 else 0
    have e : Grid.V (fun a b => step (q - K.pos a) (q - K.pos b)) 0 K.n =
        ∑ i ∈ Finset.range K.n, (χ (i+1) - χ i) := by
      apply Finset.sum_congr rfl
      intro i _
      have e : 0 < q 0 - (K.h * (0:ℕ) - K.M) := by push_cast; linarith
      simp only [χ, step, det, PiLp.sub_apply, pos0, pos1]
      push_cast at e ⊢
      split_ifs with h1 h2 h3 h4 h5 <;> first | rfl | (exfalso; nlinarith)
    rw [e, Grid.tele]
    have e0 : 0 < (q - K.pos (0,0)) 1 := by
      simp only [PiLp.sub_apply, pos1]; push_cast; linarith
    have e1 : ¬ 0 < (q - K.pos (0,K.n)) 1 := by
      simp only [PiLp.sub_apply, pos1]; nlinarith
    simp only [χ, e0, e1, ite_true, ite_false]
    rfl
  unfold Grid.perim
  rw [A, B, C, D]
  rfl

/-- Unit integral on a coordinate sphere `s` for the coordinate `π`. -/
theorem tw_deg (H : K.Good π ρ) (s : G → XG) (σ : Option G → XI)
    (hs : ∀ i a, Grid.r K.n i a → Xr (Grid.r K.n) (σ i) (s a))
    (hρ : ∀ i, ρ (σ i) = i) (hπ : ∀ a, π (s a) = a)
    (hc : ∀ a b, Grid.far K.n a → Grid.far K.n b → K.lab (s a) = K.lab (s b)) :
    (Grid.sphere K.n).it (pull s (K.tw π)) = 1 := by
  apply Grid.degree K.n (g := fun a b => K.g π (s a) (s b))
  · intro i a b c ha hb hc
    exact tw_some H (hρ _) (hs _ _ ha) (hs _ _ hb) (hs _ _ hc)
  · intro a b _ _
    apply tw_far
    rw [hπ]
    exact Grid.ro K.n
  · rw [← perim_one (K := K) (K.w (K.lab (s Grid.o)) (K.lab (s Grid.o)))
      (fun k => K.hb _ _ (K.wl _ _) k)]
    apply Grid.perim_loc
    intro a b ha hb
    have ea := hc a _ ha (Grid.ro K.n)
    have eb := hc b _ hb (Grid.ro K.n)
    unfold g z
    rw [ea, eb, hπ, hπ, edge_const]

theorem impossible (K : Cfg)
    (h1 : K.Good (fun a => a.1.1) (fun i => i.1.1))
    (h2 : K.Good (fun a => a.1.2) (fun i => i.1.2))
    (h3 : K.Good (fun a => a.2) (fun i => i.2))
    (c1 : ∀ a b, Grid.far K.n a → Grid.far K.n b →
      K.lab ((a, Grid.o), Grid.o) = K.lab ((b, Grid.o), Grid.o))
    (c2 : ∀ a b, Grid.far K.n a → Grid.far K.n b →
      K.lab ((Grid.o, a), Grid.o) = K.lab ((Grid.o, b), Grid.o))
    (c3 : ∀ a b, Grid.far K.n a → Grid.far K.n b →
      K.lab ((Grid.o, Grid.o), a) = K.lab ((Grid.o, Grid.o), b)) : False := by
  have fo := Grid.ro K.n
  let D : Data (Grid.sphere K.n) :=
    { t := K.tw (fun a => a.1.1)
      u := K.tw (fun a => a.1.2)
      v := K.tw (fun a => a.2)
      P := fun a b c => K.C (K.lab a) (K.lab b) (K.lab c)
      four := fun a b c d => K.four _ _ _ _
      six := fun a b c d e f => K.six _ _ _ _ _ _
      zero := fun a b c h => ⟨tw_zero h1 h, tw_zero h2 h, tw_zero h3 h⟩
      ct := tw_closed h1
      cu := tw_closed h2
      cv := tw_closed h3
      nt := tw_norm _
      nu := tw_norm _
      nv := tw_norm _
      sv := tw_small _
      st := tw_sub _ _
      su := tw_sub _ _
      it := by
        intro a b c h _ _
        apply tw_far
        rw [h]; exact fo
      iu := by
        intro a b c h _ _
        apply tw_far
        rw [h]; exact fo
      iv := by
        intro a b c h _ _
        apply tw_far
        rw [h]; exact fo
      same := fun a b c => rfl
      dt := tw_deg h1 _ (fun i => ((i, none), none)) (fun i a h => ⟨⟨h, fo⟩, fo⟩)
        (fun _ => rfl) (fun _ => rfl) c1
      du := tw_deg h2 _ (fun i => ((none, i), none)) (fun i a h => ⟨⟨fo, h⟩, fo⟩)
        (fun _ => rfl) (fun _ => rfl) c2
      dv := tw_deg h3 _ (fun i => ((none, none), i)) (fun i a h => ⟨⟨fo, fo⟩, h⟩)
        (fun _ => rfl) (fun _ => rfl) c3 }
  exact D.impossible
end Cfg
end
end Majority.Geo

/-! ### Count -/
namespace Majority
open Finset
variable {A : Type} [DecidableEq A]
/-- Double counting: among `m` subsets some point lies in more than `m/2` of them. -/
theorem heavy (P : Finset A) (m : ℕ) (hm : 0 < m) (T : Fin m → Finset A) (hT : ∀ i, T i ⊆ P)
    (hc : ∀ i, P.card < 2 * (T i).card) :
    ∃ p ∈ P, m < 2 * (univ.filter (fun i => p ∈ T i)).card := by
  by_contra! h
  have e : ∑ p ∈ P, (univ.filter (fun i => p ∈ T i)).card = ∑ i, (T i).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hT i)]
  have h1 : ∑ p ∈ P, 2 * (univ.filter (fun i => p ∈ T i)).card ≤ P.card * m := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h
  have h2 : m * (P.card + 1) ≤ ∑ i, 2 * (T i).card := by
    have := card_nsmul_le_sum (univ : Finset (Fin m)) (fun i => 2 * (T i).card) (P.card + 1)
      (fun i _ => hc i)
    simpa using this
  rw [← mul_sum] at h1 h2
  rw [e] at h1
  nlinarith

def share (a b c : Finset A) : Prop := ∃ m, m ∈ a ∧ m ∈ b ∧ m ∈ c

theorem two (P : Finset A) (a b : Finset A) (ha : a ⊆ P) (hb : b ⊆ P)
    (ca : P.card < 2 * a.card) (cb : P.card < 2 * b.card) : ∃ m, m ∈ a ∧ m ∈ b := by
  obtain ⟨p, _, h⟩ := heavy P 2 (by norm_num) ![a,b]
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)
  refine ⟨p, ?_⟩
  simp only [card_filter, Fin.sum_univ_succ] at h
  by_cases h0 : p ∈ a <;> by_cases h1 : p ∈ b <;> simp_all

theorem bool4 : ∀ a b c d : Bool,
    4 < 2 * (a.toNat + b.toNat + c.toNat + d.toNat) →
    (a && b && c) || (a && b && d) || (a && c && d) || (b && c && d) := by decide
theorem bool6 : ∀ a b c d e f : Bool,
    6 < 2 * (a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat) →
    (a && b && c && d) || (a && b && c && e) || (a && b && c && f) || (a && b && d && e) ||
    (a && b && d && f) || (a && b && e && f) || (a && c && d && e) || (a && c && d && f) ||
    (a && c && e && f) || (a && d && e && f) || (b && c && d && e) || (b && c && d && f) ||
    (b && c && e && f) || (b && d && e && f) || (c && d && e && f) := by decide

variable (P : Finset A)
abbrev Maj := {T : Finset A // T ⊆ P ∧ P.card < 2 * T.card}

theorem maj4 : some4 (fun a b c : Maj P => share a.1 b.1 c.1) := by
  intro a b c d
  obtain ⟨p, _, h⟩ := heavy P 4 (by norm_num) ![a.1,b.1,c.1,d.1]
    (by intro i; fin_cases i; exacts [a.2.1,b.2.1,c.2.1,d.2.1])
    (by intro i; fin_cases i; exacts [a.2.2,b.2.2,c.2.2,d.2.2])
  have k := bool4 (decide (p ∈ a.1)) (decide (p ∈ b.1)) (decide (p ∈ c.1)) (decide (p ∈ d.1)) (by
    simp only [card_filter, Fin.sum_univ_succ] at h
    simp [Bool.toNat, add_assoc] at h ⊢
    convert h <;> split_ifs <;> simp_all)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
  unfold share
  rcases k with ((k|k)|k)|k
  · exact .inl ⟨p, k.1.1, k.1.2, k.2⟩
  · exact .inr (.inl ⟨p, k.1.1, k.1.2, k.2⟩)
  · exact .inr (.inr (.inl ⟨p, k.1.1, k.1.2, k.2⟩))
  · exact .inr (.inr (.inr ⟨p, k.1.1, k.1.2, k.2⟩))

theorem maj6 : some6 (fun a b c : Maj P => share a.1 b.1 c.1) := by
  intro a b c d e f
  obtain ⟨p, _, h⟩ := heavy P 6 (by norm_num) ![a.1,b.1,c.1,d.1,e.1,f.1]
    (by intro i; fin_cases i; exacts [a.2.1,b.2.1,c.2.1,d.2.1,e.2.1,f.2.1])
    (by intro i; fin_cases i; exacts [a.2.2,b.2.2,c.2.2,d.2.2,e.2.2,f.2.2])
  have k := bool6 (decide (p ∈ a.1)) (decide (p ∈ b.1)) (decide (p ∈ c.1)) (decide (p ∈ d.1))
    (decide (p ∈ e.1)) (decide (p ∈ f.1)) (by
    simp only [card_filter, Fin.sum_univ_succ] at h
    simp [Bool.toNat, add_assoc] at h ⊢
    convert h <;> split_ifs <;> simp_all)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
  have z (x y u v : Maj P) (h : ((p ∈ x.1 ∧ p ∈ y.1) ∧ p ∈ u.1) ∧ p ∈ v.1) :
      zero4 (fun a b c : Maj P => share a.1 b.1 c.1) x y u v :=
    ⟨⟨p, h.1.1.1, h.1.1.2, h.1.2⟩, ⟨p, h.1.1.1, h.1.1.2, h.2⟩, ⟨p, h.1.1.1, h.1.2, h.2⟩,
      ⟨p, h.1.1.2, h.1.2, h.2⟩⟩
  simp only [or_assoc] at k
  exact k.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _)
    (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _)
    (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _)
    (Or.imp (z _ _ _ _) (Or.imp (z _ _ _ _) (z _ _ _ _))))))))))))))
end Majority

/-! ### Leb -/
section Leb
namespace Majority
open PiercingCrossing Metric
noncomputable section

theorem pt_dist {p q : Pt} {h δ : ℝ} (h0 : 0 < h) (hd : 2 * h < δ)
    (a : |p 0 - q 0| ≤ h) (b : |p 1 - q 1| ≤ h) : dist p q < δ := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' (by linarith), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  nlinarith [sq_nonneg h]

theorem pt_norm {p : Pt} {M : ℝ} (hM : 0 < M) (a : |p 0| ≤ M) (b : |p 1| ≤ M) : ‖p‖ ≤ 2 * M := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by linarith), Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  have a' := abs_le.mp a
  have b' := abs_le.mp b
  nlinarith [sq_nonneg M]

open Classical in
/-- Collapse the outside region to the base point. -/
def cl (n : ℕ) (a : ℕ × ℕ) : ℕ × ℕ := if Grid.far n a then Grid.o else a

/-- A bounded family of closed convex sets, any two meeting, with the two sharing properties,
is pierced by three points. -/
theorem final {ι : Type} (S : ι → Set Pt) (cv : ∀ i, Convex ℝ (S i)) (cs : ∀ i, IsClosed (S i))
    (C : ι → ι → ι → Prop) (cm : ∀ i j k, C i j k → ∃ m, m ∈ S i ∧ m ∈ S j ∧ m ∈ S k)
    (pair : ∀ i j, ∃ m, m ∈ S i ∧ m ∈ S j) (four : some4 C) (six : some6 C)
    (R : ℝ) (R0 : 0 ≤ R) (hR : ∀ i, ∀ p ∈ S i, ‖p‖ ≤ R)
    (none : ∀ p q r : Pt, ∃ i, p ∉ S i ∧ q ∉ S i ∧ r ∉ S i) : False := by
  classical
  -- a symmetric choice of common points
  have sym : ∃ w : ι → ι → Pt, (∀ i j, w i j ∈ S i) ∧ (∀ i j, w i j ∈ S j) ∧
      ∀ i j, w i j = w j i := by
    have h : ∀ e : Sym2 ι, ∃ m, ∀ i ∈ e, m ∈ S i := by
      intro e
      induction e using Sym2.ind with
      | _ i j =>
        obtain ⟨m, a, b⟩ := pair i j
        refine ⟨m, fun k hk => ?_⟩
        rcases Sym2.mem_iff.mp hk with rfl | rfl <;> assumption
    choose f hf using h
    exact ⟨fun i j => f s(i, j), fun i j => hf _ _ (Sym2.mem_mk_left i j),
      fun i j => hf _ _ (Sym2.mem_mk_right i j), fun i j => congrArg f Sym2.eq_swap⟩
  obtain ⟨w, wl, wr, ws⟩ := sym
  set M := R + 1 with hM
  have M0 : 0 < M := by linarith
  let c : ι → Set (Pt × Pt × Pt) := fun i => {p | p.1 ∉ S i ∧ p.2.1 ∉ S i ∧ p.2.2 ∉ S i}
  have oc : ∀ i, IsOpen (c i) := fun i =>
    ((cs i).isOpen_compl.preimage continuous_fst).inter
      (((cs i).isOpen_compl.preimage (continuous_fst.comp continuous_snd)).inter
        ((cs i).isOpen_compl.preimage (continuous_snd.comp continuous_snd)))
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric
    (isCompact_closedBall (0 : Pt × Pt × Pt) (2 * M)) oc (by
      intro p _
      obtain ⟨i, h⟩ := none p.1 p.2.1 p.2.2
      exact Set.mem_iUnion.mpr ⟨i, h⟩)
  have hf : ∀ x : Pt × Pt × Pt, ∃ i, x ∈ closedBall (0 : Pt × Pt × Pt) (2 * M) → ball x δ ⊆ c i := by
    intro x
    by_cases hx : x ∈ closedBall (0 : Pt × Pt × Pt) (2 * M)
    · obtain ⟨i, h⟩ := hδ x hx
      exact ⟨i, fun _ => h⟩
    · obtain ⟨i, _⟩ := none x.1 x.1 x.1
      exact ⟨i, fun h => absurd h hx⟩
  choose f hf using hf
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M / min 1 (δ / 2))
  have m0 : 0 < min 1 (δ / 2) := lt_min one_pos (by linarith)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  let h := 2 * M / n
  have h0 : 0 < h := by positivity
  have hnn : n * h = 2 * M := by simp only [h]; field_simp
  have hs : h < min 1 (δ / 2) := by
    rw [div_lt_iff₀ m0] at hn
    rw [div_lt_iff₀ n0]; linarith
  have h1 : h < 1 := lt_of_lt_of_le hs (min_le_left _ _)
  have h2 : 2 * h < δ := by have := lt_of_lt_of_le hs (min_le_right _ _); linarith
  let ps : ℕ × ℕ → Pt := fun a => !₂[h * a.1 - M, h * a.2 - M]
  let lab : Geo.XG → ι := fun a => f (ps (cl n a.1.1), ps (cl n a.1.2), ps (cl n a.2))
  let K : Geo.Cfg :=
    { ι := ι, S := S, cv := cv, w := w, wl := wl, wr := wr, ws := ws, C := C, cm := cm
      four := four, six := six, n := n, h := h, M := M, h0 := h0, hn := hnn
      hb := by
        intro i p hp k
        have a := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p k).trans (hR i p hp))
        constructor <;> linarith [a.1, a.2]
      lab := lab }
  have big : ∀ a, ‖ps (cl n a)‖ ≤ 2 * M := by
    intro a
    have k : (cl n a).1 ≤ n ∧ (cl n a).2 ≤ n := by
      unfold cl
      split_ifs with g
      · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · simp only [Grid.far, not_or, not_le] at g
        exact ⟨g.2.2.1.le, g.2.2.2.le⟩
    have k1 : ((cl n a).1 : ℝ) ≤ n := by exact_mod_cast k.1
    have k2 : ((cl n a).2 : ℝ) ≤ n := by exact_mod_cast k.2
    have k3 : (0 : ℝ) ≤ (cl n a).1 := Nat.cast_nonneg _
    have k4 : (0 : ℝ) ≤ (cl n a).2 := Nat.cast_nonneg _
    apply pt_norm M0
    · have e : ps (cl n a) 0 = h * (cl n a).1 - M := by simp [ps]
      rw [e, abs_le]; constructor <;> nlinarith
    · have e : ps (cl n a) 1 = h * (cl n a).2 - M := by simp [ps]
      rw [e, abs_le]; constructor <;> nlinarith
  have inK : ∀ a : Geo.XG, (ps (cl n a.1.1), ps (cl n a.1.2), ps (cl n a.2)) ∈
      closedBall (0 : Pt × Pt × Pt) (2 * M) := by
    intro a
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le (big _) (max_le (big _) (big _))
  have near : ∀ (b x : ℕ × ℕ) (p : Pt), Grid.near x b → p ∈ K.bx x → dist p (ps b) < δ := by
    rintro b x p ⟨g1, g2⟩ ⟨⟨u1, u2⟩, u3, u4⟩
    simp only [Set.mem_ofPred_eq] at u1 u2 u3 u4
    change h * x.1 - M ≤ p 0 at u1
    change p 0 ≤ h * x.1 - M + h at u2
    change h * x.2 - M ≤ p 1 at u3
    change p 1 ≤ h * x.2 - M + h at u4
    have e0 : ps b 0 = h * b.1 - M := by simp [ps]
    have e1 : ps b 1 = h * b.2 - M := by simp [ps]
    apply pt_dist h0 h2
    · rw [e0, abs_le]
      rcases g1 with g | g <;> rw [g] <;> push_cast <;> constructor <;> nlinarith
    · rw [e1, abs_le]
      rcases g2 with g | g <;> rw [g] <;> push_cast <;> constructor <;> nlinarith
  have clf : ∀ a, Grid.far n a → cl n a = Grid.o := fun a h => by simp [cl, h]
  have cln : ∀ a, ¬ Grid.far n a → cl n a = a := fun a h => by simp [cl, h]
  apply Geo.Cfg.impossible K
  · refine ⟨fun i a h => h.1.1, fun a x hx => ?_⟩
    by_cases g : Grid.far n a.1.1
    · exact K.far_miss hx g _
    · rw [Set.disjoint_right]
      intro p hp
      have q := near _ _ _ hx hp
      have := hf _ (inK a) (show (p, ps (cl n a.1.2), ps (cl n a.2)) ∈ ball _ δ by
        rw [mem_ball, Prod.dist_eq, Prod.dist_eq, cln _ g]
        simp [q])
      exact this.1
  · refine ⟨fun i a h => h.1.2, fun a x hx => ?_⟩
    by_cases g : Grid.far n a.1.2
    · exact K.far_miss hx g _
    · rw [Set.disjoint_right]
      intro p hp
      have q := near _ _ _ hx hp
      have := hf _ (inK a) (show (ps (cl n a.1.1), p, ps (cl n a.2)) ∈ ball _ δ by
        rw [mem_ball, Prod.dist_eq, Prod.dist_eq, cln _ g]
        simp [q])
      exact this.2.1
  · refine ⟨fun i a h => h.2, fun a x hx => ?_⟩
    by_cases g : Grid.far n a.2
    · exact K.far_miss hx g _
    · rw [Set.disjoint_right]
      intro p hp
      have q := near _ _ _ hx hp
      have := hf _ (inK a) (show (ps (cl n a.1.1), ps (cl n a.1.2), p) ∈ ball _ δ by
        rw [mem_ball, Prod.dist_eq, Prod.dist_eq, cln _ g]
        simp [q])
      exact this.2.2
  all_goals
    intro a b ha hb
    change lab _ = lab _
    simp only [lab, clf a ha, clf b hb]
end
end Majority

end Leb

/-! ### Indexed majorities and Euclidean elections

The proof of `Majority.final` adapts the winding and signed-lift method of
Dohyeon Lee (arXiv:2612.11695). We count voter indices before taking images.
The rounding step follows de Azevedo and Hennebelle (arXiv:2608.27653, Lemma 5.4).
-/

namespace P

open Majority

/-- A set of at most three points hits the hull of every strict majority of
voter indices, even when several of the voters have the same location. -/
theorem pierce_majorities {n : ℕ} (v : Fin n → Plane) :
    ∃ Q : Finset Plane, Q.card ≤ 3 ∧ ∀ T : Finset (Fin n), n < 2 * T.card →
      ∃ q ∈ Q, q ∈ convexHull ℝ (v '' (T : Set (Fin n))) := by
  classical
  let X : Finset (Fin n) := Finset.univ
  let S : Maj X → Set Plane := fun T => convexHull ℝ (v '' (T.1 : Set (Fin n)))
  have inside (T : Maj X) (i : Fin n) (hi : i ∈ T.1) : v i ∈ S T :=
    subset_convexHull ℝ _ (Set.mem_image_of_mem v hi)
  obtain ⟨R, hR⟩ := (Set.finite_range v).isBounded.subset_closedBall (0 : Plane)
  by_contra! miss
  refine Majority.final S (fun _ => convex_convexHull ℝ _)
    (fun T => ((T.1.finite_toSet.image v).isCompact_convexHull ℝ).isClosed)
    (fun a b c => share a.1 b.1 c.1)
    (fun a b c ⟨i, ha, hb, hc⟩ => ⟨v i, inside a i ha, inside b i hb, inside c i hc⟩)
    (fun a b => ?_) (maj4 X) (maj6 X) (max R 0) (le_max_right _ _) (fun T p hp => ?_)
    (fun p q r => ?_)
  · obtain ⟨i, ha, hb⟩ := two X a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2
    exact ⟨v i, inside a i ha, inside b i hb⟩
  · have sub : S T ⊆ Metric.closedBall 0 R :=
      convexHull_min ((Set.image_subset_range v _).trans hR) (convex_closedBall _ _)
    exact (mem_closedBall_zero_iff.mp (sub hp)).trans (le_max_left _ _)
  · obtain ⟨T, hT, hmiss⟩ := miss {p, q, r} Finset.card_le_three
    have hcard : X.card < 2 * T.card := by simpa [X] using hT
    exact ⟨⟨T, Finset.subset_univ _, hcard⟩, hmiss p (by simp), hmiss q (by simp),
      hmiss r (by simp)⟩

/-- Strict Euclidean preference for one candidate over another is convex. -/
theorem convex_prefer (y w : Plane) :
    Convex ℝ {x : Plane | dist x y < dist x w} := by
  have eq : {x : Plane | dist x y < dist x w} =
      {x : Plane | inner ℝ (w - y) x < (‖w‖ ^ 2 - ‖y‖ ^ 2) / 2} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [dist_comm x y, dist_comm x w, ← sq_lt_sq₀ dist_nonneg dist_nonneg,
      dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
    constructor <;> intro h <;> linarith
  rw [eq]
  exact convex_halfSpace_lt (innerₗ Plane (w - y)).isLinear _

end P

theorem P.main : P.Target := by
  classical
  intro n v K hK
  obtain ⟨Q, hQ, hits⟩ := P.pierce_majorities v
  choose nearest hmem hmin using fun q : P.Plane => K.exists_min_image (dist q) hK
  refine ⟨Q.image nearest, Finset.image_subset_iff.mpr (fun q _ => hmem q),
    Finset.card_image_le.trans hQ, ?_⟩
  intro y hy hmaj
  let T := Finset.univ.filter fun i : Fin n =>
    ∀ w ∈ Q.image nearest, dist (v i) y < dist (v i) w
  obtain ⟨q, hq, hit⟩ := hits T hmaj
  -- Only the half-space for the candidate nearest this particular q is needed.
  have sub : convexHull ℝ (v '' (T : Set (Fin n))) ⊆
      {x : P.Plane | dist x y < dist x (nearest q)} := by
    apply convexHull_min _ (P.convex_prefer _ _)
    rintro _ ⟨i, hi, rfl⟩
    exact (Finset.mem_filter.mp hi).2 _ (Finset.mem_image_of_mem nearest hq)
  exact (not_lt_of_ge (hmin q y hy)) (sub hit)

end WeakNets.Condorcet
