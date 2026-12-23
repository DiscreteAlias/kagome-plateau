import Kagome.Span.Bridge
import Mathlib.Tactic.LinearCombination

/-! Triangular grids with all rim sides included. Exactness is proved by
integrating a linear functional along the bottom row and then each column.
There is no bound on either side length. -/
set_option autoImplicit false
namespace Kagome.Span.Grid
open Finset Kagome.Disk

theorem exactOfGradient {E V F : Type} [Fintype E] [DecidableEq E] [Fintype V]
    [DecidableEq V] (P : Patch V E F)
    (grad : ∀ l : (E → ℂ) →ₗ[ℂ] ℂ, (∀ f, l (face P f) = 0) →
      ∃ g : V → ℂ, ∀ e, l (atom e) = g (P.dst e) - g (P.src e)) : ExactFaces P := by
  intro x hx
  by_contra h
  obtain ⟨l,ne,kill⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨g,hg⟩ := grad l (fun f => LinearMap.mem_ker.mp
    (kill (Submodule.subset_span (Set.mem_range_self f))))
  apply ne
  calc
    l x = l (∑ e, x e • atom e) := by rw [basisSum]
    _ = ∑ e, x e * (g (P.dst e) - g (P.src e)) := by simp only [map_sum,map_smul,smul_eq_mul,hg]
    _ = ∑ v, bd P x v * g v := by
      change _ = ∑ v, (∑ e, x e * (atom (P.dst e) v - atom (P.src e) v)) * g v
      simp only [sum_mul]
      rw [Finset.sum_comm (s := (univ : Finset V))]
      apply sum_congr rfl
      intro e _
      simp [atom,mul_sub,sub_mul,mul_ite,ite_mul,sum_sub_distrib]
    _ = 0 := by rw [LinearMap.mem_ker.mp hx]; simp

abbrev Vertex (m n : ℕ) := Fin (m+1) × Fin (n+1)
abbrev Edge (m n : ℕ) := (Fin m × Fin (n+1)) ⊕ (Fin (m+1) × Fin n) ⊕ (Fin m × Fin n)
abbrev Triangle (m n : ℕ) := (Fin m × Fin n) × Bool

variable {m n : ℕ}
def hor (i : Fin m) (j : Fin (n+1)) : Edge m n := .inl (i,j)
def ver (i : Fin (m+1)) (j : Fin n) : Edge m n := .inr (.inl (i,j))
def diag (i : Fin m) (j : Fin n) : Edge m n := .inr (.inr (i,j))

/-- Orient horizontals right, verticals down, diagonals up and left.
False denotes the lower-left triangle, true the upper-right triangle. -/
def grid (m n : ℕ) : Patch (Vertex m n) (Edge m n) (Triangle m n) where
  src
    | .inl (i,j) => (i.castSucc,j)
    | .inr (.inl (i,j)) => (i,j.succ)
    | .inr (.inr (i,j)) => (i.succ,j.castSucc)
  dst
    | .inl (i,j) => (i.succ,j)
    | .inr (.inl (i,j)) => (i,j.castSucc)
    | .inr (.inr (i,j)) => (i.castSucc,j.succ)
  a := fun ((i,j),b) => hor i (if b then j.succ else j.castSucc)
  b := fun ((i,j),b) => if b then ver i.succ j else diag i j
  c := fun ((i,j),b) => if b then diag i j else ver i.castSucc j
  ab := by rintro ⟨⟨i,j⟩,b⟩; cases b <;> rfl
  bc := by rintro ⟨⟨i,j⟩,b⟩; cases b <;> rfl
  ca := by rintro ⟨⟨i,j⟩,b⟩; cases b <;> rfl
  dab := by rintro ⟨⟨i,j⟩,b⟩; cases b <;> simp [hor,ver,diag]
  dbc := by rintro ⟨⟨i,j⟩,b⟩; cases b <;> simp [ver,diag]
  dca := by rintro ⟨⟨i,j⟩,b⟩; cases b <;> simp [hor,ver,diag]

theorem integrate {R : Type} [CommRing R] (h : Fin m → Fin (n+1) → R) (v : Fin (m+1) → Fin n → R)
    (d : Fin m → Fin n → R)
    (low : ∀ i j, h i j.castSucc + d i j + v i.castSucc j = 0)
    (high : ∀ i j, h i j.succ + v i.succ j + d i j = 0) :
    ∃ g : Fin (m+1) → Fin (n+1) → R,
      (∀ i j, h i j = g i.succ j - g i.castSucc j) ∧
      (∀ i j, v i j = g i j.castSucc - g i j.succ) ∧
      (∀ i j, d i j = g i.castSucc j.succ - g i.succ j.castSucc) := by
  let start : Fin (m+1) → R := Fin.induction (motive := fun _ => R) 0 (fun i z => z + h i 0)
  let g (i : Fin (m+1)) : Fin (n+1) → R :=
    Fin.induction (motive := fun _ => R) (start i) (fun j z => z - v i j)
  have step (i : Fin (m+1)) (j : Fin n) : g i j.succ = g i j.castSucc - v i j :=
    Fin.induction_succ _ _ _
  have right (i : Fin m) (j : Fin (n+1)) : h i j = g i.succ j - g i.castSucc j := by
    induction j using Fin.induction with
    | zero =>
      change h i 0 = start i.succ - start i.castSucc
      have s : start i.succ = start i.castSucc + h i 0 := Fin.induction_succ _ _ _
      rw [s,add_sub_cancel_left]
    | succ j ih =>
      rw [step,step]
      linear_combination high i j - low i j + ih
  refine ⟨g,right,?_,?_⟩
  · intro i j
    rw [step,sub_sub_cancel]
  · intro i j
    rw [step]
    linear_combination low i j - right i j.castSucc

theorem gridPotential {R : Type} [CommRing R] (x : Edge m n → R)
    (kill : ∀ f, x ((grid m n).a f) + x ((grid m n).b f) + x ((grid m n).c f) = 0) :
    ∃ g : Vertex m n → R, ∀ e, x e = g ((grid m n).dst e) - g ((grid m n).src e) := by
  obtain ⟨g,h,v,d⟩ := integrate (m := m) (n := n) (fun i j => x (hor i j))
    (fun i j => x (ver i j)) (fun i j => x (diag i j))
    (fun i j => kill ((i,j),false)) (fun i j => kill ((i,j),true))
  refine ⟨fun u => g u.1 u.2, ?_⟩
  rintro (⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩)
  · exact h i j
  · exact v i j
  · exact d i j

theorem gridExact (m n : ℕ) : ExactFaces (grid m n) := by
  apply exactOfGradient
  intro l kill
  simp only [face,map_add] at kill
  exact gridPotential (fun e => l (atom e)) kill

theorem near (hn : 0 < n) (j : Fin (n+1)) :
    ∃ k : Fin n, k.castSucc = j ∨ k.succ = j := by
  by_cases h : j.val < n
  · exact ⟨⟨j.val,h⟩,.inl rfl⟩
  · exact ⟨⟨n-1,by omega⟩,.inr (by apply Fin.ext; change n - 1 + 1 = j.val; omega)⟩

theorem gridCovered (hm : 0 < m) (hn : 0 < n) (e : Edge m n) :
    ∃ f, (grid m n).onFace f e := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ | ⟨i,j⟩
  · obtain ⟨k,rfl|rfl⟩ := near hn j
    · exact ⟨((i,k),false), .inl rfl⟩
    · exact ⟨((i,k),true), .inl rfl⟩
  · obtain ⟨k,rfl|rfl⟩ := near hm i
    · exact ⟨((k,j),false), .inr (.inr rfl)⟩
    · exact ⟨((k,j),true), .inr (.inl rfl)⟩
  · exact ⟨((i,j),false), .inr (.inl rfl)⟩

/-- At most one incident face of either orientation. -/
theorem sameSide {f g : Triangle m n} (side : f.2 = g.2) {e : Edge m n}
    (ef : (grid m n).onFace f e) (eg : (grid m n).onFace g e) : f = g := by
  rcases f with ⟨⟨i,j⟩,b⟩
  rcases g with ⟨⟨k,l⟩,c⟩
  change b = c at side
  subst c
  rcases ef with rfl | rfl | rfl <;> cases b <;>
    simp [Patch.onFace,grid,hor,ver,diag] at eg ⊢ <;> exact eg

theorem across {i k : Fin m} {j l : Fin n} {e d : Edge m n}
    (ef : (grid m n).onFace ((i,j),false) e) (df : (grid m n).onFace ((i,j),false) d)
    (eg : (grid m n).onFace ((k,l),true) e) (dg : (grid m n).onFace ((k,l),true) d) :
    e = d := by
  rcases ef with rfl | rfl | rfl <;> rcases df with rfl | rfl | rfl <;>
    first | rfl | (simp [Patch.onFace,grid,hor,ver,diag] at eg dg
                   simp only [Fin.ext_iff, Fin.val_succ, Fin.coe_castSucc] at eg dg
                   exfalso; omega)

theorem gridRegular (hm : 0 < m) (hn : 0 < n) : Regular (grid m n) := by
  refine ⟨gridCovered hm hn,?_,?_⟩
  · intro e f g h ef eg eh
    have eq : f.2 = g.2 ∨ f.2 = h.2 ∨ g.2 = h.2 := by
      cases f.2 <;> cases g.2 <;> cases h.2 <;> decide
    exact eq.imp (fun a => sameSide a ef eg)
      (Or.imp (fun a => sameSide a ef eh) (fun a => sameSide a eg eh))
  · rintro e d ⟨⟨i,j⟩,b⟩ ⟨⟨k,l⟩,c⟩ ne ef df eg dg
    cases b <;> cases c
    · exact sameSide rfl ef eg
    · exact (ne (across ef df eg dg)).elim
    · exact (ne (across eg dg ef df)).elim
    · exact sameSide rfl ef eg

variable {I : Type} [Fintype I] [DecidableEq I]
  {B : MultilinearMap ℂ (fun _ : I => Edge m n → ℂ) ℂ}

theorem gridExpansion (eqs : FaceEquations (grid m n) B) :
    Nonempty (Output (grid m n) B) := expansionFromFaces (gridExact m n) eqs

theorem gridRouting (hm : 0 < m) (hn : 0 < n) (w : I → Edge m n)
    (eqs : FaceEquations (grid m n) B) (nz : B (fun i => atom (w i)) ≠ 0) :
    ∃ routes, Routing (grid m n) w routes :=
  routeFromFaces (gridExact m n) (gridRegular hm hn) w eqs nz

theorem gridSingle (hm : 0 < m) (hn : 0 < n) (w : I → Edge m n)
    (eqs : FaceEquations (grid m n) B) (nz : B (fun i => atom (w i)) ≠ 0) :
    ∃ C : MultilinearMap ℂ (fun _ : I => Edge m n → ℂ) ℂ, FaceEquations (grid m n) C ∧
      Nonempty (Expansion (grid m n) C Unit) ∧ C (fun i => atom (w i)) ≠ 0 :=
  singleFromFaces (gridExact m n) (gridRegular hm hn) w eqs nz

end Kagome.Span.Grid
