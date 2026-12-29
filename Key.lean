import Std
namespace Layers
open Classical
noncomputable section
variable {X I J : Type}

/-- A least natural satisfying a nonempty predicate. -/
private theorem leastEx (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,t⟩ := b
      exact ih m lt t
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_gt fun lt => b ⟨m,lt,hm⟩⟩

structure Data (X I J : Type) where
  H : Nat
  pos : 0 < H
  r : I → X → Nat
  l : I → X → Nat
  rb : ∀ i x, r i x ≤ H
  lb : ∀ i x, l i x ≤ H
  A : J → I
  B : J → I
  w : J → Nat

namespace Data
variable (D : Data X I J)

def Fits (x y : X) (n : Nat) : Prop :=
  (x ≠ y → 0 < n) ∧
  (∀ i, D.r i x ≤ n + D.r i y) ∧ (∀ i, D.l i y ≤ n + D.l i x)

theorem fitH (x y : X) : D.Fits x y D.H :=
  ⟨fun _ => D.pos, fun i => Nat.le_trans (D.rb i x) (Nat.le_add_right ..),
   fun i => Nat.le_trans (D.lb i y) (Nat.le_add_right ..)⟩

def p (x y : X) := (leastEx (D.Fits x y) ⟨_,D.fitH x y⟩).choose

theorem fit (x y : X) : D.Fits x y (D.p x y) :=
  (leastEx (D.Fits x y) ⟨_,D.fitH x y⟩).choose_spec.1

theorem bound {x y : X} {n : Nat} (h : D.Fits x y n) : D.p x y ≤ n :=
  (leastEx (D.Fits x y) ⟨_,D.fitH x y⟩).choose_spec.2 n h

theorem pzero (x y : X) : D.p x y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have := (D.fit x y).1 ne
    omega
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (D.bound
      ⟨fun ne => (ne rfl).elim, fun i => by simp, fun i => by simp⟩)

theorem tri (x y z : X) : D.p x z ≤ D.p x y + D.p y z := by
  apply D.bound
  refine ⟨?_,?_,?_⟩
  · intro ne
    by_cases h : x = y
    · subst y; have := (D.fit x z).1 ne; omega
    · have := (D.fit x y).1 h; omega
  · intro i
    have := (D.fit x y).2.1 i
    have := (D.fit y z).2.1 i
    omega
  · intro i
    have := (D.fit x y).2.2 i
    have := (D.fit y z).2.2 i
    omega

def cost (j : J) (x y : X) := D.r (D.A j) x + D.w j + D.l (D.B j) y
def Route (x y : X) (n : Nat) := n = D.H ∨ ∃ j, n = D.cost j x y
def q (x y : X) := (leastEx (D.Route x y) ⟨_, Or.inl rfl⟩).choose

theorem route (x y : X) : D.Route x y (D.q x y) :=
  (leastEx (D.Route x y) ⟨_, Or.inl rfl⟩).choose_spec.1

theorem qle {x y : X} {n : Nat} (h : D.Route x y n) : D.q x y ≤ n :=
  (leastEx (D.Route x y) ⟨_, Or.inl rfl⟩).choose_spec.2 n h

theorem left (x y z : X) : D.q x z ≤ D.p x y + D.q y z := by
  rcases D.route y z with e | ⟨j,e⟩
  · have := D.qle (x:=x) (y:=z) (Or.inl rfl)
    omega
  · have h := D.qle (x:=x) (y:=z) (Or.inr ⟨j,rfl⟩)
    have := (D.fit x y).2.1 (D.A j)
    unfold cost at h e
    omega

theorem right (x y z : X) : D.q x z ≤ D.q x y + D.p y z := by
  rcases D.route x y with e | ⟨j,e⟩
  · have := D.qle (x:=x) (y:=z) (Or.inl rfl)
    omega
  · have h := D.qle (x:=x) (y:=z) (Or.inr ⟨j,rfl⟩)
    have := (D.fit y z).2.2 (D.B j)
    unfold cost at h e
    omega

/-- Local witnesses to both endpoint distances and the rectangle test. -/
structure Checks : Prop where
  nearA : ∀ j x, ∃ a, D.r (D.A j) a = 0 ∧ D.p x a ≤ D.r (D.A j) x
  nearB : ∀ j y, ∃ b, D.l (D.B j) b = 0 ∧ D.p b y ≤ D.l (D.B j) y
  rect : ∀ j a b, D.r (D.A j) a = 0 → D.l (D.B j) b = 0 → D.p a b ≤ D.w j

variable {D} (C : D.Checks)
include C
theorem dominates (x y : X) : D.p x y ≤ D.q x y := by
  rcases D.route x y with e | ⟨j,e⟩
  · rw [e]; exact D.bound (D.fitH x y)
  · obtain ⟨a,ma,ha⟩ := C.nearA j x
    obtain ⟨b,mb,hb⟩ := C.nearB j y
    have := C.rect j a b ma mb
    have := D.tri x a b
    have := D.tri x b y
    unfold cost at e
    omega

omit C in
theorem pin (j : J) (x : X) (a : D.r (D.A j) x = 0)
    (b : D.l (D.B j) x = 0) (w : D.w j = 0) : D.q x x = 0 := by
  have h := D.qle (x:=x) (y:=x) (Or.inr ⟨j,rfl⟩)
  unfold cost at h
  omega

variable (D)
structure Node where
  val : X
  side : Bool
  ok : side = true → 0 < D.q val val

def lift (x : X) (b : Bool) : D.Node :=
  ⟨x, if D.q x x = 0 then false else b, by
    split
    · simp
    · intro; omega⟩

variable {D}
def dist (x y : D.Node) :=
  if x.side = y.side then D.p x.val y.val else D.q x.val y.val

theorem sandwich (x y : D.Node) :
    D.p x.val y.val ≤ dist x y ∧ dist x y ≤ D.q x.val y.val := by
  unfold dist
  have := dominates C x.val y.val
  split <;> omega

theorem zero (x y : D.Node) : dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h0 := (sandwich C x y).1
    have e := (D.pzero x.val y.val).mp (by omega)
    have f : x.side = y.side := by
      apply Classical.byContradiction
      intro ne
      rw [dist, ite_eq_right ne, e] at h
      have hx := x.ok
      have hy := y.ok
      rw [e] at hx
      cases a : x.side <;> cases b : y.side <;> simp_all
    cases x; cases y; simp_all
  · rintro rfl
    simpa [dist] using (D.pzero x.val x.val).mpr rfl

theorem triangle (x y z : D.Node) : dist x z ≤ dist x y + dist y z := by
  have h := (sandwich C x y).1
  have k := (sandwich C y z).1
  by_cases e : x.side = z.side
  · rw [dist, ite_eq_left e]
    exact Nat.le_trans (D.tri ..) (Nat.add_le_add h k)
  rw [dist, ite_eq_right e]
  by_cases b : x.side = y.side
  · have ne : y.side ≠ z.side := fun u => e (b.trans u)
    rw [show dist y z = D.q y.val z.val from ite_eq_right ne]
    exact Nat.le_trans (D.left ..) (Nat.add_le_add_right h _)
  · rw [dist, ite_eq_right b]
    exact Nat.le_trans (D.right ..) (Nat.add_le_add_left k _)

omit C in
theorem symmetric (hl : ∀ i x, D.r i x = D.l i x)
    (rev : ∀ j, ∃ k, D.A k = D.B j ∧ D.B k = D.A j ∧ D.w k = D.w j)
    (x y : D.Node) : dist x y = dist y x := by
  suffices ∀ a b : D.Node, dist a b ≤ dist b a from
    Nat.le_antisymm (this x y) (this y x)
  intro a b
  by_cases e : a.side = b.side
  · rw [dist, ite_eq_left e, dist, ite_eq_left e.symm]
    obtain ⟨f,g,h⟩ := D.fit b.val a.val
    exact D.bound ⟨fun ne => f (Ne.symm ne), fun i => by simpa [hl] using h i,
      fun i => by simpa [hl] using g i⟩
  rw [dist, ite_eq_right e, dist, ite_eq_right (Ne.symm e)]
  apply D.qle
  rcases D.route b.val a.val with h | ⟨j,h⟩
  · exact Or.inl h
  · obtain ⟨k,ka,kb,kw⟩ := rev j
    refine Or.inr ⟨k,?_⟩
    rw [h]
    simp only [cost,ka,kb,kw,hl]
    omega

theorem extremes (x : D.Node) (y : X) :
    dist x (D.lift y x.side) = D.p x.val y ∧
    dist x (D.lift y (!x.side)) = D.q x.val y := by
  have co (e : D.q y y = 0) : D.p x.val y = D.q x.val y := by
    have := dominates C x.val y
    have := D.left x.val y y
    omega
  by_cases h : D.q y y = 0
  · simp [dist,lift,h,co h]
  · cases e : x.side <;> simp [dist,lift,h,e]

theorem near (x : D.Node) (P : X → Prop) (a : Nat) :
    (∃ y, dist x y ≤ a ∧ P y.val) ↔ ∃ y, D.p x.val y ≤ a ∧ P y := by
  constructor
  · rintro ⟨y,h,g⟩; exact ⟨y.val,Nat.le_trans (sandwich C x y).1 h,g⟩
  · rintro ⟨y,h,g⟩
    exact ⟨D.lift y x.side,by rw [(extremes C x y).1]; exact h,g⟩

theorem far (x : D.Node) (P : X → Prop) (a : Nat) :
    (∃ y, a < dist x y ∧ P y.val) ↔ ∃ y, a < D.q x.val y ∧ P y := by
  constructor
  · rintro ⟨y,h,g⟩; exact ⟨y.val,Nat.lt_of_lt_of_le h (sandwich C x y).2,g⟩
  · rintro ⟨y,h,g⟩
    exact ⟨D.lift y (!x.side),by rw [(extremes C x y).2]; exact h,g⟩


omit C
variable {U : Type}

/-- Input on the integer grid with its indicated record map. -/
structure Cover (D : Data X I J) (d : U → U → Nat) (f : U → X) : Prop where
  onto : ∀ x, ∃ u, f u = x
  sep : ∀ u v, d u v = 0 ↔ u = v
  triangle : ∀ u v t, d u t ≤ d u v + d v t
  cap : ∀ u v, d u v ≤ D.H
  rmin : ∀ i u v, D.r i (f v) = 0 → D.r i (f u) ≤ d u v
  lmin : ∀ i u v, D.l i (f u) = 0 → D.l i (f v) ≤ d u v
  ratt : ∀ i u, ∃ v, D.r i (f v) = 0 ∧ d u v ≤ D.r i (f u)
  latt : ∀ i v, ∃ u, D.l i (f u) = 0 ∧ d u v ≤ D.l i (f v)
  rect : ∀ j u v, D.r (D.A j) (f u) = 0 → D.l (D.B j) (f v) = 0 → d u v ≤ D.w j

variable {d : U → U → Nat} {f : U → X} (K : D.Cover d f)
include K

theorem contract (u v : U) : D.p (f u) (f v) ≤ d u v := by
  apply D.bound
  refine ⟨?_,?_,?_⟩
  · intro ne
    exact Nat.pos_of_ne_zero fun h => ne (congrArg f ((K.sep u v).mp h))
  · intro i
    obtain ⟨t,ht,h⟩ := K.ratt i v
    have := K.rmin i u t ht
    have := K.triangle u v t
    omega
  · intro i
    obtain ⟨t,ht,h⟩ := K.latt i u
    have := K.lmin i t v ht
    have := K.triangle t u v
    omega

theorem expand (u v : U) : d u v ≤ D.q (f u) (f v) := by
  rcases D.route (f u) (f v) with e | ⟨j,e⟩
  · rw [e]; exact K.cap u v
  · obtain ⟨a,ma,ha⟩ := K.ratt (D.A j) u
    obtain ⟨b,mb,hb⟩ := K.latt (D.B j) v
    have := K.rect j a b ma mb
    have := K.triangle u a b
    have := K.triangle u b v
    unfold cost at e
    omega

theorem checks : D.Checks := by
  constructor
  · intro j x
    obtain ⟨u,rfl⟩ := K.onto x
    obtain ⟨a,m,h⟩ := K.ratt (D.A j) u
    exact ⟨f a,m,Nat.le_trans (contract K u a) h⟩
  · intro j y
    obtain ⟨v,rfl⟩ := K.onto y
    obtain ⟨b,m,h⟩ := K.latt (D.B j) v
    exact ⟨f b,m,Nat.le_trans (contract K b v) h⟩
  · intro j a b
    obtain ⟨u,rfl⟩ := K.onto a
    obtain ⟨v,rfl⟩ := K.onto b
    exact fun h g => Nat.le_trans (contract K u v) (K.rect j u v h g)

theorem nearTransfer (P : U → Prop) (R : X → Prop)
    (rep : ∀ u, R (f u) ↔ P u)
    (track : (∃ u, P u) → ∃ i, ∀ u, D.r i (f u) = 0 ↔ P u)
    (u : U) (a : Nat) :
    (∃ y, D.p (f u) y ≤ a ∧ R y) ↔ ∃ v, d u v ≤ a ∧ P v := by
  constructor
  · rintro ⟨y,h,g⟩
    obtain ⟨v,rfl⟩ := K.onto y
    have pv := (rep v).mp g
    obtain ⟨i,m⟩ := track ⟨v,pv⟩
    obtain ⟨z,mz,hz⟩ := K.ratt i u
    have := (D.fit (f u) (f v)).2.1 i
    have := (m v).mpr pv
    exact ⟨z,by omega,(m z).mp mz⟩
  · rintro ⟨v,h,g⟩
    exact ⟨f v,Nat.le_trans (contract K u v) h,(rep v).mpr g⟩

theorem farTransfer (P : U → Prop) (R : X → Prop)
    (rep : ∀ u, R (f u) ↔ P u) (u : U) (a : Nat)
    (block : (¬ ∃ v, a < d u v ∧ P v) → (∃ v, P v) →
      ∃ j, D.r (D.A j) (f u) = 0 ∧ D.w j ≤ a ∧ ∀ v, P v → D.l (D.B j) (f v) = 0) :
    (∃ y, a < D.q (f u) y ∧ R y) ↔ ∃ v, a < d u v ∧ P v := by
  constructor
  · rintro ⟨y,h,g⟩
    obtain ⟨v,rfl⟩ := K.onto y
    have pv := (rep v).mp g
    apply Classical.byContradiction
    intro b
    obtain ⟨j,m,w,n⟩ := block b ⟨v,pv⟩
    have hq := D.qle (x:=f u) (y:=f v) (Or.inr ⟨j,rfl⟩)
    unfold cost at hq
    have := n v pv
    omega
  · rintro ⟨v,h,g⟩
    exact ⟨f v,Nat.lt_of_lt_of_le h (expand K u v),(rep v).mpr g⟩

theorem onName (c : U) (hc : D.q (f c) (f c) = 0)
    (x : D.Node) (u : U) (h : x.val = f u) :
    x = D.lift (f c) false ↔ u = c := by
  constructor
  · intro e
    have t : f u = f c := h.symm.trans (congrArg Node.val e)
    have := expand K u c
    rw [t,hc] at this
    exact (K.sep u c).mp (by omega)
  · rintro rfl
    apply (zero (checks K) ..).mp
    have b : dist x (D.lift (f u) false) ≤ D.q x.val (f u) := (sandwich (checks K) ..).2
    rw [h,hc] at b
    exact Nat.eq_zero_of_le_zero b

theorem named (c e : U) (hj : ∃ j, D.r (D.A j) (f c) = 0 ∧
    D.l (D.B j) (f e) = 0 ∧ D.w j = d c e)
    (single : ∃ i, ∀ v, D.r i (f v) = 0 ↔ v = e) :
    dist (D.lift (f c) false) (D.lift (f e) false) = d c e := by
  obtain ⟨j,r,l,w⟩ := hj
  obtain ⟨i,m⟩ := single
  obtain ⟨v,mv,hv⟩ := K.ratt i c
  rw [(m v).mp mv] at hv
  have := (D.fit (f c) (f e)).2.1 i
  have := (m e).mpr rfl
  have hq := D.qle (x:=f c) (y:=f e) (Or.inr ⟨j,rfl⟩)
  unfold cost at hq
  have b : D.p (f c) (f e) ≤ dist (D.lift (f c) false) (D.lift (f e) false) ∧
      dist (D.lift (f c) false) (D.lift (f e) false) ≤ D.q (f c) (f e) :=
    sandwich (checks K) (D.lift (f c) false) (D.lift (f e) false)
  omega


end Data

inductive Term where
  | atom (i : Nat)
  | singleton (c : Nat)
  | top
  | neg (t : Term)
  | meet (t s : Term)
  | close (a : Nat) (t : Term)
  | remote (a : Nat) (t : Term)

inductive Formula where
  | member (c : Nat) (t : Term)
  | same (t s : Term)
  | lt (c e a : Nat)
  | eq (c e a : Nat)
  | neg (g : Formula)
  | conj (g h : Formula)

structure Model (U : Type) where
  d : U → U → Nat
  V : Nat → U → Prop
  name : Nat → U

namespace Model
variable {U : Type} (M : Model U)

def ev : Term → U → Prop
  | .atom i, u => M.V i u
  | .singleton c, u => u = M.name c
  | .top, _ => True
  | .neg t, u => ¬ ev t u
  | .meet t s, u => ev t u ∧ ev s u
  | .close a t, u => ∃ v, M.d u v ≤ a ∧ ev t v
  | .remote a t, u => ∃ v, a < M.d u v ∧ ev t v

def sat : Formula → Prop
  | .member c t => M.ev t (M.name c)
  | .same t s => ∀ u, M.ev t u ↔ M.ev s u
  | .lt c e a => M.d (M.name c) (M.name e) < a
  | .eq c e a => M.d (M.name c) (M.name e) = a
  | .neg g => ¬ sat g
  | .conj g h => sat g ∧ sat h

variable (D : Data X I J) (f : U → X)

def tracked : Term → Prop
  | .atom i => ∀ u v, f u = f v → (M.V i u ↔ M.V i v)
  | .singleton c => D.q (f (M.name c)) (f (M.name c)) = 0
  | .top => True
  | .neg t => tracked t
  | .meet t s => tracked t ∧ tracked s
  | .close _ t => tracked t ∧
      ((∃ u, M.ev t u) → ∃ i, ∀ u, D.r i (f u) = 0 ↔ M.ev t u)
  | .remote a t => tracked t ∧
      (∀ u, (¬ ∃ v, a < M.d u v ∧ M.ev t v) → (∃ v, M.ev t v) →
       ∃ j, D.r (D.A j) (f u) = 0 ∧ D.w j ≤ a ∧ ∀ v, M.ev t v → D.l (D.B j) (f v) = 0)

def exactPair (c e : Nat) : Prop :=
  (∃ j, D.r (D.A j) (f (M.name c)) = 0 ∧ D.l (D.B j) (f (M.name e)) = 0 ∧
    D.w j = M.d (M.name c) (M.name e)) ∧
  (∃ i, ∀ v, D.r i (f v) = 0 ↔ v = M.name e)

def ready : Formula → Prop
  | .member _ t => M.tracked D f t
  | .same t s => M.tracked D f t ∧ M.tracked D f s
  | .lt c e _ | .eq c e _ => M.exactPair D f c e
  | .neg g => ready g
  | .conj g h => ready g ∧ ready h

def compressed : Model D.Node where
  d := Data.dist
  V i x := ∃ u, x.val = f u ∧ M.V i u
  name c := D.lift (f (M.name c)) false

variable {D f M} (K : D.Cover M.d f)
include K

theorem truth (t : Term) (ht : M.tracked D f t)
    (x : D.Node) (u : U) (e : x.val = f u) :
    (M.compressed D f).ev t x ↔ M.ev t u := by
  induction t generalizing x u with
  | atom i =>
    change (∃ v, x.val = f v ∧ M.V i v) ↔ M.V i u
    rw [tracked] at ht
    constructor
    · rintro ⟨v,h,g⟩; exact (ht v u (h.symm.trans e)).mp g
    · exact fun h => ⟨u,e,h⟩
  | singleton c =>
    exact Data.onName K (M.name c) ht x u e
  | top => exact Iff.rfl
  | neg t ih =>
    exact not_congr (ih ht x u e)
  | meet t s ih jh =>
    rw [tracked] at ht
    exact and_congr (ih ht.1 x u e) (jh ht.2 x u e)
  | close a t ih =>
    rw [tracked] at ht
    let R := fun y => (M.compressed D f).ev t (D.lift y false)
    have rep : ∀ v, R (f v) ↔ M.ev t v :=
      fun v => ih ht.1 (D.lift (f v) false) v rfl
    have same (y : D.Node) : (M.compressed D f).ev t y ↔ R y.val := by
      obtain ⟨v,h⟩ := K.onto y.val
      exact (ih ht.1 y v h.symm).trans (by rw [← rep v,h])
    rw [ev,ev]
    simp only [same]
    exact (Data.near (Data.checks K) x R a).trans
      (by rw [e]; exact Data.nearTransfer K _ R rep ht.2 u a)
  | remote a t ih =>
    rw [tracked] at ht
    let R := fun y => (M.compressed D f).ev t (D.lift y false)
    have rep : ∀ v, R (f v) ↔ M.ev t v :=
      fun v => ih ht.1 (D.lift (f v) false) v rfl
    have same (y : D.Node) : (M.compressed D f).ev t y ↔ R y.val := by
      obtain ⟨v,h⟩ := K.onto y.val
      exact (ih ht.1 y v h.symm).trans (by rw [← rep v,h])
    rw [ev,ev]
    simp only [same]
    exact (Data.far (Data.checks K) x R a).trans
      (by rw [e]; exact Data.farTransfer K _ R rep u a (ht.2 u))

theorem preserve (g : Formula) (hg : M.ready D f g) :
    (M.compressed D f).sat g ↔ M.sat g := by
  induction g with
  | member c t => exact truth K t hg (D.lift (f (M.name c)) false) (M.name c) rfl
  | same t s =>
    rw [ready] at hg
    rw [sat,sat]
    constructor
    · intro h u
      let x := D.lift (f u) false
      exact (truth K t hg.1 x u rfl).symm.trans ((h x).trans (truth K s hg.2 x u rfl))
    · intro h x
      obtain ⟨u,b⟩ := K.onto x.val
      exact (truth K t hg.1 x u b.symm).trans ((h u).trans (truth K s hg.2 x u b.symm).symm)
  | lt c e a =>
    rw [ready,exactPair] at hg
    simp only [sat,compressed,Data.named K (M.name c) (M.name e) hg.1 hg.2]
  | eq c e a =>
    rw [ready,exactPair] at hg
    simp only [sat,compressed,Data.named K (M.name c) (M.name e) hg.1 hg.2]
  | neg g ih => exact not_congr (ih hg)
  | conj g h ih jh =>
    rw [ready] at hg
    exact and_congr (ih hg.1) (jh hg.2)
end Model


/-- The integral slack on a simple path after clearing denominators.
s is the sum of ceilings and k counts discounted named edges. -/
theorem slack (s k a L : Nat) (h : k < L) (g : a < s) :
    a*L < s*L - k := by
  have b := Nat.mul_le_mul_right L g
  rw [Nat.succ_mul] at b
  omega

theorem weakLower (s k a L : Nat) (h : k < L) (g : a ≤ s)
    (t : s = a → k = 0) : a*L ≤ s*L - k := by
  by_cases eq : s = a
  · simp [eq,t eq]
  · exact Nat.le_of_lt (slack s k a L h (by omega))

/-- A coordinate of a rectangle constraint with a fixed separator. -/
theorem separator (a b w m : Nat) (l : a ≤ w + m) (r : m ≤ b) :
    a ≤ w + b := by omega

namespace Pruning
variable (Need : X → I → Prop) (Can : X → I → X → Prop)
def closed (S : X → Prop) : Prop :=
  ∀ x, S x → ∀ i, Need x i → ∃ y, S y ∧ Can x i y

def step (S : X → Prop) (x : X) : Prop :=
  S x ∧ ∀ i, Need x i → ∃ y, S y ∧ Can x i y

def iterate (S : X → Prop) : Nat → X → Prop
  | 0 => S
  | n+1 => step Need Can (iterate S n)

theorem survives (S T : X → Prop) (inc : ∀ x, T x → S x)
    (cl : closed Need Can T) (n : Nat) :
    ∀ x, T x → iterate Need Can S n x := by
  induction n with
  | zero => exact inc
  | succ n ih =>
    intro x h
    refine ⟨ih x h,fun i req => ?_⟩
    obtain ⟨y,hy,ok⟩ := cl x h i req
    exact ⟨y,ih y hy,ok⟩

theorem stable (S : X → Prop) (n : Nat)
    (eq : iterate Need Can S n = iterate Need Can S (n+1)) :
    closed Need Can (iterate Need Can S n) := by
  intro x h
  have t : iterate Need Can S (n+1) x := eq ▸ h
  exact t.2
end Pruning

#check Model.preserve
#print axioms Data.pin
#print axioms Data.dominates
#print axioms Data.zero
#print axioms Data.triangle
#print axioms Data.symmetric
#print axioms Data.extremes
#print axioms Data.near
#print axioms Data.far
#print axioms Data.contract
#print axioms Data.expand
#print axioms Data.checks
#print axioms Data.nearTransfer
#print axioms Data.farTransfer
#print axioms Data.onName
#print axioms Data.named
#print axioms Model.truth
#print axioms Model.preserve
#print axioms slack
#print axioms weakLower
#print axioms separator
#print axioms Pruning.survives
#print axioms Pruning.stable
end
end Layers

namespace Layers
open Classical
noncomputable section
namespace Grid
variable {U : Type}

structure Space (M : Model U) (H : Nat) : Prop where
  pos : 0 < H
  sep : ∀ u v, M.d u v = 0 ↔ u = v
  tri : ∀ u v t, M.d u t ≤ M.d u v + M.d v t
  cap : ∀ u v, M.d u v ≤ H

variable (M : Model U)

def names (c : Nat) : U → Prop := fun v => v = M.name c

def terms : Term → List (U → Prop)
  | .atom i => [M.V i]
  | .singleton c => [names M c]
  | .top => []
  | .neg t => terms t
  | .meet t s => terms t ++ terms s
  | .close _ t => M.ev t :: terms t
  | .remote a t => (fun u => ¬ M.ev (.remote a t) u) :: M.ev t :: terms t

def fields : Formula → List (U → Prop)
  | .member c t => names M c :: terms M t
  | .same t s => terms M t ++ terms M s
  | .lt c e _ | .eq c e _ => [names M c,names M e]
  | .neg g => fields g
  | .conj g h => fields g ++ fields h

variable (S : List (U → Prop))
abbrev Idx := {P : U → Prop // P ∈ S ∧ ∃ u, P u}

def atCost (i : Idx S) (g : U → Nat) (n : Nat) : Prop := ∃ u, i.val u ∧ g u = n

variable {S}
theorem someCost (i : Idx S) (g : U → Nat) : ∃ n, atCost S i g n := by
  obtain ⟨v,hv⟩ := i.property.2
  exact ⟨g v,v,hv,rfl⟩

def least (i : Idx S) (g : U → Nat) := (leastEx _ (someCost i g)).choose

theorem attain (i : Idx S) (g : U → Nat) : ∃ v, i.val v ∧ g v = least i g :=
  (leastEx _ (someCost i g)).choose_spec.1

theorem least_le (i : Idx S) (g : U → Nat) {v : U} (h : i.val v) : least i g ≤ g v :=
  (leastEx _ (someCost i g)).choose_spec.2 _ ⟨v,h,rfl⟩

variable {M} {H : Nat} (G : Space M H)
theorem bounded (i : Idx S) (g : U → Nat) (b : ∀ v, g v ≤ H) : least i g ≤ H := by
  obtain ⟨v,_,e⟩ := attain i g
  exact e ▸ b v

variable (S)
def record (u : U) (i : Idx S) : Fin (H+1) × Fin (H+1) :=
  (⟨least i (M.d u),Nat.lt_succ_of_le (bounded i _ (G.cap u))⟩,
   ⟨least i (fun v => M.d v u),Nat.lt_succ_of_le (bounded i _ (fun v => G.cap v u))⟩)

abbrev Rec := {p : Idx S → Fin (H+1) × Fin (H+1) // ∃ u, record S G u = p}

def project (u : U) : Rec S G := ⟨record S G u,u,rfl⟩

structure Box (M : Model U) (H : Nat) (S : List (U → Prop)) where
  A : Idx S
  B : Idx S
  w : Fin (H+1)
  ok : ∀ u v, A.val u → B.val v → M.d u v ≤ w.val

def labels : Data (Rec S G) (Idx S) (Box M H S) where
  H := H
  pos := G.pos
  r i x := (x.val i).1.val
  l i x := (x.val i).2.val
  rb i x := Nat.le_of_lt_succ (x.val i).1.isLt
  lb i x := Nat.le_of_lt_succ (x.val i).2.isLt
  A j := j.A
  B j := j.B
  w j := j.w.val

variable {S}
theorem rz (i : Idx S) (u : U) : (labels S G).r i (project S G u) = 0 ↔ i.val u := by
  change least i (M.d u) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨v,m,e⟩ := attain i (M.d u)
    rw [(G.sep u v).mp (e.trans h)]
    exact m
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (least_le i (M.d u) h) (Nat.le_of_eq ((G.sep u u).mpr rfl)))

theorem lz (i : Idx S) (u : U) : (labels S G).l i (project S G u) = 0 ↔ i.val u := by
  change least i (fun v => M.d v u) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨v,m,e⟩ := attain i (fun v => M.d v u)
    rw [← (G.sep v u).mp (e.trans h)]
    exact m
  · intro h
    exact Nat.eq_zero_of_le_zero (Nat.le_trans (least_le i (fun v => M.d v u) h)
      (Nat.le_of_eq ((G.sep u u).mpr rfl)))

variable (S)
theorem cover : (labels S G).Cover M.d (project S G) where
  onto := by
    rintro ⟨p,u,rfl⟩
    exact ⟨u,rfl⟩
  sep := G.sep
  triangle := G.tri
  cap := G.cap
  rmin i u v h := least_le i (M.d u) ((rz G i v).mp h)
  lmin i u v h := least_le i (fun t => M.d t v) ((lz G i u).mp h)
  ratt i u := by
    obtain ⟨v,m,e⟩ := attain i (M.d u)
    exact ⟨v,(rz G i v).mpr m,Nat.le_of_eq e⟩
  latt i v := by
    obtain ⟨u,m,e⟩ := attain i (fun t => M.d t v)
    exact ⟨u,(lz G i u).mpr m,Nat.le_of_eq e⟩
  rect j u v h g := j.ok u v ((rz G j.A u).mp h) ((lz G j.B v).mp g)


variable {S}
def nom (c : Nat) (h : names M c ∈ S) : Idx S :=
  ⟨names M c,h,M.name c,rfl⟩

def pair (c e : Nat) (a : names M c ∈ S) (b : names M e ∈ S) : Box M H S where
  A := nom c a
  B := nom e b
  w := ⟨M.d (M.name c) (M.name e), Nat.lt_succ_of_le (G.cap ..)⟩
  ok := by
    intro u v h g
    change u = M.name c at h
    change v = M.name e at g
    subst u; subst v; exact Nat.le_refl _

theorem exactNames (c e : Nat) (a : names M c ∈ S) (b : names M e ∈ S) :
    M.exactPair (labels S G) (project S G) c e :=
  ⟨⟨pair G c e a b,(rz G (nom c a) _).mpr rfl,(lz G (nom e b) _).mpr rfl,rfl⟩,
    ⟨nom e b,rz G (nom e b)⟩⟩

theorem tracking (t : Term) (sub : ∀ P ∈ terms M t, P ∈ S) :
    M.tracked (labels S G) (project S G) t := by
  induction t with
  | atom i =>
    rw [Model.tracked]
    intro u v e
    by_cases b : ∃ z, M.V i z
    · let k : Idx S := ⟨M.V i,sub _ (by simp [terms]),b⟩
      exact (rz G k u).symm.trans (by rw [e]; exact rz G k v)
    · exact iff_of_false (fun h => b ⟨u,h⟩) (fun h => b ⟨v,h⟩)
  | singleton c =>
    have h := sub (names M c) (by simp [terms])
    exact Data.pin (D:=labels S G) (pair G c c h h) (project S G (M.name c))
      ((rz G (nom c h) _).mpr rfl) ((lz G (nom c h) _).mpr rfl)
      ((G.sep ..).mpr rfl)
  | top => exact True.intro
  | neg t ih => exact ih sub
  | meet t s ih jh =>
    rw [Model.tracked]
    exact ⟨ih (fun P h => sub P (List.mem_append_left _ h)),
      jh (fun P h => sub P (List.mem_append_right _ h))⟩
  | close a t ih =>
    rw [Model.tracked]
    refine ⟨ih (fun P h => sub P (List.mem_cons_of_mem _ h)),fun b => ?_⟩
    let k : Idx S := ⟨M.ev t,sub _ (by simp [terms]),b⟩
    exact ⟨k,rz G k⟩
  | remote a t ih =>
    rw [Model.tracked]
    refine ⟨ih (fun P h => sub P (by simp [terms,h])),?_⟩
    intro u fail nonempty
    let F : Idx S := ⟨fun v => ¬ M.ev (.remote a t) v,sub _ (by simp [terms]),u,fail⟩
    let T : Idx S := ⟨M.ev t,sub _ (by simp [terms]),nonempty⟩
    have ok : ∀ x y, F.val x → T.val y → M.d x y ≤ min a H := by
      intro x y hx hy
      exact Nat.le_min.mpr ⟨Nat.le_of_not_gt (fun gt => hx ⟨y,gt,hy⟩),G.cap x y⟩
    let j : Box M H S := ⟨F,T,⟨min a H,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,ok⟩
    exact ⟨j,(rz G F u).mpr fail,Nat.min_le_left ..,fun v hv => (lz G T v).mpr hv⟩

theorem prepared (g : Formula) (sub : ∀ P ∈ fields M g, P ∈ S) :
    M.ready (labels S G) (project S G) g := by
  induction g with
  | member c t => exact tracking G t (fun P h => sub P (List.mem_cons_of_mem _ h))
  | same t s =>
    rw [Model.ready]
    exact ⟨tracking G t (fun P h => sub P (List.mem_append_left _ h)),
      tracking G s (fun P h => sub P (List.mem_append_right _ h))⟩
  | lt c e a | eq c e a =>
    exact exactNames G c e (sub _ (by simp [fields])) (sub _ (by simp [fields]))
  | neg g ih => exact ih sub
  | conj g h ih jh =>
    rw [Model.ready]
    exact ⟨ih (fun P a => sub P (List.mem_append_left _ a)),
      jh (fun P a => sub P (List.mem_append_right _ a))⟩

def small (g : Formula) :=
  M.compressed (labels (fields M g) G) (project (fields M g) G)

def Symm (N : Model U) := ∀ u v, N.d u v = N.d v u

theorem sym (g : Formula) (h : Symm M) : Symm (small G g) := by
  let S := fields M g
  intro x y
  apply Data.symmetric (D:=labels S G) _ _ x y
  · intro i z
    obtain ⟨u,rfl⟩ := (cover S G).onto z
    change least i (M.d u) = least i (fun v => M.d v u)
    exact congrArg (least i) (funext (h u))
  · intro j
    let k : Box M H S := ⟨j.B,j.A,j.w,fun u v a b => by
      rw [h u v]; exact j.ok v u b a⟩
    exact ⟨k,rfl,rfl,rfl⟩

theorem compression (g : Formula) :
    Space (small G g) H ∧ (Symm M → Symm (small G g)) ∧
    ((small G g).sat g ↔ M.sat g) := by
  let S := fields M g
  have K := cover S G
  have C := Data.checks K
  refine ⟨⟨G.pos, Data.zero C, Data.triangle C, ?_⟩,sym G g,
    Model.preserve K g (prepared G g (fun _ h => h))⟩
  intro x y
  exact Nat.le_trans (Data.sandwich C x y).2
    ((labels S G).qle (x:=x.val) (y:=y.val) (Or.inl rfl))

#check compression
#print axioms cover
#print axioms tracking
#print axioms prepared
#print axioms sym
#print axioms compression
end Grid
end
end Layers

namespace Layers.Grid
open Classical
noncomputable section
variable {U : Type} {M : Model U} {H : Nat} (S : List (U → Prop)) (G : Space M H)

/-- One pair of bounded entries per syntactic field, padded for empty fields. -/
def read (x : Rec S G) (P : U → Prop) : Fin (H+1) × Fin (H+1) :=
  if h : P ∈ S ∧ ∃ u, P u then x.val ⟨P,h⟩ else (0,0)

def encode (x : (labels S G).Node) :=
  (x.side, S.map (read S G x.val))

theorem width (x : (labels S G).Node) : (encode S G x).2.length = S.length :=
  by simp [encode]

private theorem agree {A B : Type} (s : List A) (f g : A → B)
    (e : s.map f = s.map g) (a : A) (m : a ∈ s) : f a = g a := by
  induction s with
  | nil => simp at m
  | cons b l ih =>
    simp only [List.map_cons,List.cons.injEq] at e
    rcases List.mem_cons.mp m with rfl | h
    · exact e.1
    · exact ih e.2 h

theorem injective (x y : (labels S G).Node) (h : encode S G x = encode S G y) :
    x = y := by
  have side := congrArg Prod.fst h
  have f : x.val = y.val := by
    apply Subtype.ext
    funext i
    have e := agree S (read S G x.val) (read S G y.val)
      (congrArg Prod.snd h) i.val i.property.1
    simpa only [read,dite_eq_left i.property] using e
  change x.side = y.side at side
  cases x; cases y; simp_all
#print axioms width
#print axioms injective
end
end Layers.Grid
