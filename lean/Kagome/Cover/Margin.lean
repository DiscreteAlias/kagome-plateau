import Kagome.Cover.Shortfall

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Cover
open Finset Kagome.Color Kagome.Projection.Periodic Kagome.Disk

open Kagome.Projection Kagome.Span.Grid Kagome.Color.Bulk
variable {T : Type} [AddCommGroup T] {u v : T} {m n : ℕ} (fit : Fits u v m n)

/- An embedded rectangle rules out all periods shorter than its
smaller side plus one. Only the case of side at least three is needed. -/
include fit in
theorem no_short (s : ℕ) (hm : s ≤ m+1) (hn : s ≤ n+1) : SystoleAtLeast u v s := by
  intro a b rel nz
  by_contra bad
  let i : Fin (m+1) := ⟨a.toNat,by omega⟩
  let j : Fin (n+1) := ⟨b.toNat,by omega⟩
  let k : Fin (m+1) := ⟨(-a).toNat,by omega⟩
  let l : Fin (n+1) := ⟨(-b).toNat,by omega⟩
  have eq : offset u v i.val j.val = offset u v k.val l.val := by
    have ea : a = (i.val : ℤ) - k.val := by simp only [i,k]; omega
    have eb : b = (j.val : ℤ) - l.val := by simp only [j,l]; omega
    rw [ea,eb,sub_smul,sub_smul,sub_add_sub_comm,sub_eq_zero] at rel
    simpa only [offset,natCast_zsmul] using rel
  have h := fit (a₁ := (i,j)) (a₂ := (k,l)) eq
  have hi := congrArg (fun q : Vertex m n => q.1.val) h
  have hj := congrArg (fun q : Vertex m n => q.2.val) h
  dsimp [i,j,k,l] at hi hj
  omega

theorem shift_to_grid (y : T) (i j a b : ℕ) (s t : ℤ)
    (hi : (a : ℤ) = i+s) (hj : (b : ℤ) = j+t) :
    y + -offset u v i j + offset u v a b = y + (s • u + t • v) := by
  have ha : a • u = i • u + s • u := by
    rw [← natCast_zsmul u a,hi,add_smul,natCast_zsmul]
  have hb : b • v = j • v + t • v := by
    rw [← natCast_zsmul v b,hj,add_smul,natCast_zsmul]
  unfold offset
  rw [ha,hb]
  abel

theorem face_margin (x : T) {i j r : ℕ} (hi : r ≤ i) (hj : r ≤ j)
    (im : i+r < m) (jn : j+r < n) (f : Face T) (near : Within u v x r f.1) :
    f ∈ Set.range (faces fit (x + -offset u v i j)) := by
  obtain ⟨s,t,hs,ht,_,e⟩ := near.lift
  let a : Fin m := ⟨((i : ℤ)+s).toNat,by omega⟩
  let b : Fin n := ⟨((j : ℤ)+t).toNat,by omega⟩
  refine ⟨((a,b),f.2),?_⟩
  rw [face_apply]
  apply Prod.ext
  · change x + -offset u v i j + offset u v a.val b.val = f.1
    exact (shift_to_grid _ _ _ _ _ s t (by dsimp [a]; omega)
      (by dsimp [b]; omega)).trans e.symm
  · rfl

variable [DecidableEq T] (w : Finset (Site T))

theorem patch_margin {l i j : ℕ} (hi : l+4 ≤ i) (hj : l+4 ≤ j)
    (im : i+(l+4) < m) (jn : j+(l+4) < n)
    (P : Plan (translates fit (-(offset u v i j))) w)
    (x : T) (hx : events (translates fit (-(offset u v i j))) w x = 0) :
    Margin (board _ w P x hx) x l := by
  intro d _ near f df
  exact face_margin fit x hi hj im jn f (near.append df)

theorem square_margin (ok : Fits u v (6*radius) (6*radius)) (P : Plan (squares ok) w)
    (x : T) (hx : events (squares ok) w x = 0) :
    Margin (board _ w P x hx) x cutoff :=
  patch_margin ok w (i := 3*radius) (j := 3*radius) (l := cutoff)
    (by decide) (by decide) (by decide) (by decide) P x hx

end Kagome.Cover
