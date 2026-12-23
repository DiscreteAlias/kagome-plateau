import Kagome.Plateau.Product

set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Kagome.Plateau
open Finset

/-! Local geometry of any directed triangle. The selected color is a
single corner. Its incoming and outgoing edges have opposite coefficients. -/
variable {E T : Type} [DecidableEq E] [DecidableEq T]

def TripleOK (ψ : Vec E) (i j k : E) : Prop :=
  (∀ w, eraseRow i ψ w + eraseRow j ψ w + eraseRow k ψ w = 0) ∧
  (∀ w, i ∈ w → j ∈ w → ψ w = 0) ∧
  (∀ w, j ∈ w → k ∈ w → ψ w = 0) ∧
  (∀ w, k ∈ w → i ∈ w → ψ w = 0)

theorem rotate {ψ : Vec E} {i j k : E} (ok : TripleOK ψ i j k) : TripleOK ψ j k i := by
  refine ⟨fun w => ?_,ok.2.2.1,ok.2.2.2,ok.2.1⟩
  rw [add_comm,← add_assoc]
  exact ok.1 w

variable (owner : E → Option T) (q : ℕ) (phase : E → ℂ)

theorem local_pair {i j k : E} (ne : i ≠ j) (eq : owner i = owner j)
    (opp : phase i = -phase j) (off : owner k = none) :
    TripleOK (productState owner q phase) i j k := by
  refine ⟨fun w => ?_,fun _ => collision owner q phase ne eq,
    fun _ _ => off_color owner q phase off,fun _ h _ => off_color owner q phase off h⟩
  rw [off_row owner q phase off,add_zero]
  exact opposite_rows owner q phase ne eq opp w

variable (lit : T → Prop) [DecidablePred lit] (src dst : E → T)

def trap (e : E) : Option T :=
  if lit (src e) then some (src e) else if lit (dst e) then some (dst e) else none

noncomputable def signAt (e : E) : ℂ := if lit (src e) then 1 else -1

def OneCorner (x y z : T) : Prop :=
  (lit x ∧ ¬lit y ∧ ¬lit z) ∨ (lit y ∧ ¬lit z ∧ ¬lit x) ∨ (lit z ∧ ¬lit x ∧ ¬lit y)

omit [DecidableEq E] [DecidableEq T] in
theorem sign_ne (e : E) : signAt lit src e ≠ 0 := by
  unfold signAt
  split <;> simp

/-- A triangle is read in its directed order, with the same orientation
of each edge in both incident triangles. -/
theorem triangle_cancels {i j k : E}
    (ij : dst i = src j) (jk : dst j = src k) (ki : dst k = src i)
    (uniq : OneCorner lit (src i) (src j) (src k)) :
    TripleOK (productState (trap lit src dst) q (signAt lit src)) i j k := by
  rcases uniq with ⟨hi,hj,hk⟩|⟨hj,hk,hi⟩|⟨hk,hi,hj⟩
  · apply rotate
    apply local_pair
    · exact fun e => hk (e.symm ▸ hi)
    · simp [trap,hi,hk,ki]
    · simp [signAt,hi,hk]
    · simp [trap,hj,hk,jk]
  · apply local_pair
    · exact fun e => hi (e.symm ▸ hj)
    · simp [trap,hi,hj,ij]
    · simp [signAt,hj,hi]
    · simp [trap,hk,hi,ki]
  · apply rotate
    apply rotate
    apply local_pair
    · exact fun e => hj (e.symm ▸ hk)
    · simp [trap,hj,hk,jk]
    · simp [signAt,hk,hj]
    · simp [trap,hi,hj,ij]

/-- Place one outgoing edge at each chosen center to obtain a certified
nonzero coefficient of the product. -/
theorem witness (S : Finset T) (chosen : ∀ x ∈ S, lit x) (edge : T → E)
    (right : ∀ x, src (edge x) = x) :
    productState (trap lit src dst) S.card (signAt lit src) ≠ 0 := by
  have inj : Function.Injective edge := Function.LeftInverse.injective right
  have image : (S.image edge).image (trap lit src dst) = S.image some := by
    rw [image_image]
    apply image_congr
    intro x hx
    simp [trap,right,chosen x hx]
  apply product_ne _ _ _ (w := S.image edge)
  · rw [Admissible,image,card_image_of_injective _ inj,
      card_image_of_injective S (show Function.Injective (@some T) from
        fun _ _ h => Option.some.inj h)]
    simp
  exact fun e _ => sign_ne lit src e

end Kagome.Plateau
