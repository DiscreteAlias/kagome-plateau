import Kagome.Variational.Star

/-! Center-lattice bookkeeping. Two disjoint sets of centers of the same
color have disjoint incident faces. This also works across a periodic seam.
No injectivity of a 29-site chart is assumed for this separation result. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Variational
open Finset Projection.Periodic
open Plateau (Spins Cells Color3)

variable {T : Type} [AddCommGroup T] {u v x : T}

/-- Actual vertices of an up or down elementary triangle. -/
def Corner (u v : T) (f : Cells T) (x : T) : Prop :=
  x = f.1 + u ∨ x = f.1 + v ∨ x = if f.2 then f.1 + u + v else f.1

theorem corner_unique (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    {f : Cells T} {p q : T} (a : Corner u v f p) (b : Corner u v f q)
    (e : χ p = χ q) : p = q := by
  have c : (1 : Color3) ≠ -1 := by decide
  have n : (1 : Color3) ≠ 0 := by decide
  have l : (-1 : Color3) ≠ 0 := by decide
  have s : χ (if f.2 then f.1 + u + v else f.1) = χ f.1 := by
    split <;> simp [hu,hv]
  rcases a with rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl <;>
    first | rfl | (simp only [s,map_add,hu,hv,add_right_inj,add_eq_left,
      left_eq_add] at e; grind)

/-- The two incident faces each have a corner in C. -/
def Guards (u v : T) (C : Finset T) (i : Spins T) : Prop :=
  ∀ f, (torus u v).onFace f i → ∃ x ∈ C, Corner u v f x

def Covers (u v : T) (C : Finset T) (X : Finset (Spins T)) : Prop :=
  ∀ i ∈ X, Guards u v C i

theorem by_faces {C : Finset T} {i : Spins T} {p q : T} (a : p ∈ C) (b : q ∈ C)
    (l : Corner u v (up i,false) p) (r : Corner u v (down u v i,true) q) :
    Guards u v C i := by
  intro f m
  rcases (incidents u v i f).mp m with rfl | rfl
  · exact ⟨p,a,l⟩
  · exact ⟨q,b,r⟩

theorem separate {C D : Finset T} {X Y : Finset (Spins T)}
    (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    (a : Covers u v C X) (b : Covers u v D Y) (d : Disjoint C D)
    (same : ∀ p ∈ C, ∀ q ∈ D, χ p = χ q) : Apart u v X Y := by
  intro f i j hi hj mi mj
  obtain ⟨p,hp,l⟩ := a i mi f hi
  obtain ⟨q,hq,r⟩ := b j mj f hj
  have e := corner_unique χ hu hv l r (same p hp q hq)
  exact disjoint_left.mp d hp (e.symm ▸ hq)

variable [DecidableEq T] (u v x : T)

def ringSites : Finset (Spins T) :=
  {east x,north x,diag (x-u),east (x-u),north (x-v),diag (x-v)}

def stepA : T := u + v
def stepB : T := v - u + v

def centers : Finset T :=
  {x,x+stepA u v,x+stepB u v,x+stepA u v+stepB u v}

def bridges : Finset (Spins T) :=
  {diag x,east (x+v-u),east (x+stepA u v+v-u),north (x+v),diag (x+stepB u v)}

def block : Finset (Spins T) :=
  (centers u v x).biUnion (ringSites u v) ∪ bridges u v x

theorem ring_covers {C : Finset T} (m : x ∈ C) : Covers u v C (ringSites u v x) := by
  intro i h
  simp only [ringSites,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply by_faces m m <;>
    simp [Corner,up,down,east,north,diag]
  right; right; abel

theorem bridge_covers : Covers u v (centers u v x) (bridges u v x) := by
  let a := stepA u v
  let b := stepB u v
  have h0 : x ∈ centers u v x := by simp [centers]
  have h1 : x+a ∈ centers u v x := by simp [centers,a]
  have h2 : x+b ∈ centers u v x := by simp [centers,b]
  have h3 : x+a+b ∈ centers u v x := by simp [centers,a,b]
  intro i h
  simp only [bridges,mem_insert,mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · apply by_faces h0 h1
    · exact .inr (.inr rfl)
    · right; right; change x + (u+v) = x+u+v; abel
  · apply by_faces h2 h0
    · right; left; change x+(v-u+v) = x+v-u+v; abel
    · left; change x = x+v-u-v+u; abel
  · apply by_faces h3 h1
    · right; left; change x+a+(v-u+v) = x+a+v-u+v; abel
    · left; change x+a = x+a+v-u-v+u; abel
  · apply by_faces h1 h2
    · left; change x+(u+v) = x+v+u; abel
    · right; left; change x+(v-u+v) = x+v-u+v; abel
  · apply by_faces h2 h3
    · exact .inr (.inr rfl)
    · right; right; change x+(u+v)+b = x+b+u+v; abel

theorem block_covers : Covers u v (centers u v x) (block u v x) := by
  intro i h
  rcases mem_union.mp h with r | b
  · obtain ⟨p,m,hp⟩ := mem_biUnion.mp r
    exact ring_covers u v p m i hp
  · exact bridge_covers u v x i b

theorem centers_color (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    (p : T) (m : p ∈ centers u v x) : χ p = χ x := by
  have eq : (-1 : Color3) - 1 + -1 = 0 := by decide
  have a : χ (stepA u v) = 0 := by simp [stepA,hu,hv]
  have b : χ (stepB u v) = 0 := by rw [stepB,map_add,map_sub,hu,hv,eq]
  simp only [centers,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl | rfl | rfl <;> simp [a,b]

theorem blocks_apart (y : T) (χ : T →+ Color3) (hu : χ u = 1) (hv : χ v = -1)
    (col : χ x = χ y) (d : Disjoint (centers u v x) (centers u v y)) :
    Apart u v (block u v x) (block u v y) := by
  apply separate χ hu hv (block_covers u v x) (block_covers u v y) d
  intro p hp q hq
  rw [centers_color u v x χ hu hv p hp,centers_color u v y χ hu hv q hq,col]

end Kagome.Variational
