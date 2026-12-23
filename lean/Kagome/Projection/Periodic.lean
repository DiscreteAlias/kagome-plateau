import Kagome.Projection.Family

/-! The actual triangular quotient by its step elements. The two faces at
x are (x,x+u,x+v) and (x+u+v,x+u,x+v). Each of the three spin species
is anchored at its unique up face. No coordinate periods are presumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Projection.Periodic
open Kagome.Spin Kagome.Disk Kagome.Span.Grid Finset

abbrev Site (T : Type) := T ⊕ T ⊕ T
abbrev Face (T : Type) := T × Bool

variable {T : Type} [AddCommGroup T] (u v : T)

def torus : Patch T (Site T) (Face T) where
  src
    | .inl x => x
    | .inr (.inl x) => x + v
    | .inr (.inr x) => x + u
  dst
    | .inl x => x + u
    | .inr (.inl x) => x
    | .inr (.inr x) => x + v
  a := fun (x,b) => .inl (if b then x + v else x)
  b := fun (x,b) => if b then .inr (.inl (x + u)) else .inr (.inr x)
  c := fun (x,b) => if b then .inr (.inr x) else .inr (.inl x)
  ab := by rintro ⟨x,b⟩; cases b <;> simp [add_right_comm]
  bc := by rintro ⟨x,b⟩; cases b <;> rfl
  ca := by rintro ⟨x,b⟩; cases b <;> rfl
  dab := by rintro ⟨x,b⟩; cases b <;> simp
  dbc := by rintro ⟨x,b⟩; cases b <;> simp
  dca := by rintro ⟨x,b⟩; cases b <;> simp

def offset (i j : ℕ) : T := i • u + j • v

def Fits (m n : ℕ) : Prop :=
  Function.Injective (fun p : Vertex m n => offset u v p.1.val p.2.val)

def SystoleAtLeast (s : ℕ) : Prop :=
  ∀ a b : ℤ, a • u + b • v = 0 → a ≠ 0 ∨ b ≠ 0 →
    s ≤ max (max a.natAbs b.natAbs) (a+b).natAbs

variable {u v} {m n s : ℕ}

theorem fits_of_systole (short : SystoleAtLeast u v s) (size : m + n < s) :
    Fits u v m n := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change i.val • u + j.val • v = k.val • u + l.val • v at h
  have z : ((i.val : ℤ) - k.val) • u + ((j.val : ℤ) - l.val) • v = 0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm]
    simp only [natCast_zsmul]
    exact sub_eq_zero.mpr h
  have d := short _ _ z
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

variable (fit : Fits u v m n) (x : T)

def place {a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ n + 1) : Fin a × Fin b ↪ T where
  toFun := fun p => x + offset u v p.1.val p.2.val
  inj' := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    have eq := fit (a₁ := (i.castLE ha,j.castLE hb)) (a₂ := (k.castLE ha,l.castLE hb))
      (add_left_cancel h)
    exact Prod.ext (Fin.ext (congrArg (fun p : Vertex m n => p.1.val) eq))
      (Fin.ext (congrArg (fun p : Vertex m n => p.2.val) eq))

def sites : Edge m n ↪ Site T :=
  (place fit x (Nat.le_succ m) le_rfl).sumMap
    ((place fit x le_rfl (Nat.le_succ n)).sumMap
      (place fit x (Nat.le_succ m) (Nat.le_succ n)))

def faces : Triangle m n ↪ Face T :=
  (place fit x (Nat.le_succ m) (Nat.le_succ n)).prodMap (Function.Embedding.refl Bool)

theorem face_apply (f : Triangle m n) :
    faces fit x f = (x + offset u v f.1.1.val f.1.2.val,f.2) := rfl

theorem sites_h (i : Fin m) (j : Fin (n+1)) :
    sites fit x (hor i j) = .inl (x + offset u v i.val j.val) := rfl

theorem sites_v (i : Fin (m+1)) (j : Fin n) :
    sites fit x (ver i j) = .inr (.inl (x + offset u v i.val j.val)) := rfl

theorem sites_d (i : Fin m) (j : Fin n) :
    sites fit x (diag i j) = .inr (.inr (x + offset u v i.val j.val)) := rfl

variable [DecidableEq T]

def chart : Chart (grid m n) (torus u v) where
  site := sites fit x
  face := faces fit x
  fits := by
    rintro ⟨⟨i,j⟩,b⟩
    cases b
    · rfl
    · let z := x + offset u v i.val j.val
      change ({sites fit x (hor i j.succ),sites fit x (ver i.succ j),
        sites fit x (Kagome.Span.Grid.diag i j)} : Finset (Site T)) =
          {Sum.inl (z+v),Sum.inr (.inl (z+u)),Sum.inr (.inr z)}
      simp only [sites_h,sites_v,sites_d,Fin.val_succ,z,offset,add_smul,
        one_smul,add_assoc,add_left_comm,add_comm]

omit [DecidableEq T] in
theorem endpoints (e : Edge m n) :
    (torus u v).src (sites fit x e) = place fit x le_rfl le_rfl ((grid m n).src e) ∧
    (torus u v).dst (sites fit x e) = place fit x le_rfl le_rfl ((grid m n).dst e) := by
  have ru (a b : ℕ) : x + offset u v a b + u = x + offset u v (a+1) b := by
    simp only [offset,add_smul,one_smul,add_assoc]
    rw [add_comm (b • v) u]
  have rv (a b : ℕ) : x + offset u v a b + v = x + offset u v a (b+1) := by
    simp only [offset,add_smul,one_smul,add_assoc]
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · exact ⟨rfl,ru i.val j.val⟩
  · exact ⟨rv i.val j.val,rfl⟩
  · exact ⟨ru i.val j.val,rv i.val j.val⟩

end Kagome.Projection.Periodic
