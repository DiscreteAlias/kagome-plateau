import Kagome.Projection.Periodic

/-! The uniform Hamiltonian on the embedded periodic model counts each
spin twice for the field and every adjacent pair once for exchange. -/
set_option autoImplicit false
namespace Kagome.Projection.Periodic
open Kagome.Disk Kagome.Span.Grid

variable {T : Type} [AddCommGroup T] (u v : T)

def up : Site T → T
  | .inl x => x
  | .inr (.inl x) => x
  | .inr (.inr x) => x

def down : Site T → T
  | .inl x => x - v
  | .inr (.inl x) => x - u
  | .inr (.inr x) => x

theorem incidents (e : Site T) (a : Face T) :
    (torus u v).onFace a e ↔ a = (up e,false) ∨ a = (down u v e,true) := by
  obtain ⟨x,b⟩ := a
  rcases e with y | y | y <;> cases b <;>
    simp [Patch.onFace,torus,up,down,eq_sub_iff_add_eq] <;> exact eq_comm

theorem two_faces (e : Site T) : Two (fun a => (torus u v).onFace a e) :=
  ⟨(up e,false),(down u v e,true),by simp,incidents u v e⟩

variable {u v} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (fit : Fits u v m n)

include hm hn fit in
theorem steps : u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  let a : Fin (m+1) := ⟨1,by omega⟩
  let b : Fin (n+1) := ⟨1,by omega⟩
  have h1 := fit.ne (show ((a,0) : Vertex m n) ≠ (0,0) by
    intro e; have := congrArg (fun p : Vertex m n => p.1.val) e; simp [a] at this)
  have h2 := fit.ne (show ((0,b) : Vertex m n) ≠ (0,0) by
    intro e; have := congrArg (fun p : Vertex m n => p.2.val) e; simp [b] at this)
  have h3 := fit.ne (show ((a,0) : Vertex m n) ≠ (0,b) by
    intro e; have := congrArg (fun p : Vertex m n => p.1.val) e; simp [a] at this)
  simpa [a,b,offset] using And.intro h1 (And.intro h2 h3)

include hm hn fit in
theorem pair_unique (e d : Site T) (h : up e = up d) (k : down u v e = down u v d) :
    e = d := by
  obtain ⟨hu,hv,hne⟩ := steps hm hn fit
  rcases e with x | x | x <;> rcases d with y | y | y <;> simp only [up] at h <;> subst y
  all_goals first | rfl | simp [down,hu,hv,hne,Ne.symm hne] at k
  all_goals rw [eq_sub_iff_add_eq] at k; simp [hu,hv] at k

include hm hn fit in
theorem regular : Regular (torus u v) where
  covered e := ⟨(up e,false),(incidents _ _ _ _).mpr (.inl rfl)⟩
  atMostTwo e a b c ha hb hc := by
    rw [incidents] at ha hb hc
    grind
  common e d a b ne ha hd hb he := by
    rw [incidents] at ha hd hb he
    have bad := fun h k => ne (pair_unique hm hn fit e d h k)
    grind

end Kagome.Projection.Periodic
