import Kagome.Span.Walk

/-! Finite products of cut forms with an edge budget. The factors are
indexed, so equality of two restricted linear forms never removes a factor. -/
set_option autoImplicit false
namespace Kagome.Span
open Kagome.Disk Finset

variable {V : Type} {G : Net V} {u v : V} {m n : ℕ}

structure Block (V : Type) where
  slot : Type
  slots : Fintype slot
  cuts : slot → V → Bool

attribute [instance] Block.slots

def Block.size (b : Block V) := Fintype.card b.slot

def Block.charge (b : Block V) (x y : V) : ℕ := ∑ i, cost (b.cuts i) x y

def Fits (G : Net V) (b : Block V) : Prop :=
  ∀ ⦃x y k⦄, G x y k → b.charge x y ≤ k

def Block.join (b c : Block V) : Block V :=
  ⟨b.slot ⊕ c.slot, inferInstance, Sum.elim b.cuts c.cuts⟩

theorem joinSize (b c : Block V) : (b.join c).size = b.size + c.size :=
  Fintype.card_sum

theorem joinCharge (b c : Block V) (x y : V) :
    (b.join c).charge x y = b.charge x y + c.charge x y :=
  Fintype.sum_sum_type (fun i => cost ((b.join c).cuts i) x y)

theorem Fits.walk {b : Block V} (fit : Fits G b) (w : Walk G u v n) :
    b.charge u v ≤ n := by
  induction w with
  | here => simp [Block.charge,cost]
  | @step y z a k _ e ih =>
    apply le_trans _ (Nat.add_le_add ih (fit e))
    unfold Block.charge
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold cost
    cases b.cuts i u <;> cases b.cuts i y <;> cases b.cuts i z <;> decide

noncomputable def marks (G : Net V) (S : Finset V) : Block V :=
  ⟨↥S, inferInstance, fun i => component G i.val⟩

theorem marksSize (G : Net V) (S : Finset V) : (marks G S).size = S.card :=
  Fintype.card_coe S

theorem marksCharge (G : Net V) (S : Finset V) (x y : V) :
    (marks G S).charge x y = toll G S x y :=
  (S.sum_subtype (p := fun i => i ∈ S) (fun _ => Iff.rfl)
    (fun i => cost (component G i) x y)).symm

variable [Fintype V]

noncomputable def Block.value (b : Block V) (z : Vec V) : ℂ :=
  ∏ i, cutForm (b.cuts i) z

theorem joinValue (b c : Block V) (z : Vec V) :
    (b.join c).value z = b.value z * c.value z :=
  Fintype.prod_sum_type (fun i => cutForm ((b.join c).cuts i) z)

noncomputable def linearCut (A : V → Bool) : Vec V →ₗ[ℂ] ℂ where
  toFun := cutForm A
  map_add' x y := by simp [cutForm, mul_add, sum_add_distrib]
  map_smul' c z := by
    simp only [cutForm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem blockHom (b : Block V) : Hom b.size b.value := by
  have h := homProduct univ (fun i => linearCut (b.cuts i))
  rw [card_univ] at h
  exact h

variable [DecidableEq V] {D S : Finset V} {p q : Func V}

theorem markValue (dis : Distinct G D) (hu : u ∈ D) {z : Vec V} (hz : Zone D z) :
    cutForm (component G u) z = z u := by
  unfold cutForm
  rw [Finset.sum_eq_single u]
  · simp [mark, component_iff.mpr (Walk.here : Walk G u u 0)]
  · intro i _ ne
    by_cases hi : i ∈ D
    · have no : ¬ component G u i = true :=
        fun h => ne (dis u hu i hi (component_iff.mp h)).symm
      simp [mark,no]
    · rw [hz.2 _ hi, mul_zero]
  · simp

theorem marksValue (dis : Distinct G D) (sub : S ⊆ D) {z : Vec V} (hz : Zone D z) :
    (marks G S).value z = ∏ i ∈ S, z i := by
  rw [Finset.prod_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)]
  exact Finset.prod_congr rfl fun i _ => markValue dis (sub i.property) hz

theorem cutLine (A : V → Bool) (u v : V) (z : Vec V) :
    Line (cost A u v) (fun t => cutForm A (z + t • diff u v)) := by
  have hd : linearCut A (diff u v) = mark A v - mark A u := by
    change cutForm A (atom v - atom u) = _
    simp [cutForm, atom, mul_sub, sum_sub_distrib, mul_ite]
  change Line (cost A u v) (fun t => linearCut A (z + t • diff u v))
  simp only [map_add, map_smul, hd, smul_eq_mul, cost]
  split
  · rename_i h
    have e : mark A u = mark A v := by simp [mark,h]
    simp only [e, sub_self, mul_zero, add_zero]
    exact lineConst _ _
  · exact lineAffine _ _

theorem blockAdmits {b : Block V} (fit : Fits G b) (D : Finset V) :
    Admits G D b.value := by
  intro u v n _ _ w z _
  apply Line.weaken _ (fit.walk w)
  unfold Block.charge Block.value
  generalize (univ : Finset b.slot) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty]; exact lineConst _ _
  | insert i s h ih =>
    simp only [sum_insert h, prod_insert h]
    exact (cutLine (b.cuts i) u v z).mul ih

/-- Finite linear combinations. The function is defined on the ambient
space, while equality to the target will only be required on the terminals. -/
inductive Built (G : Net V) (n : ℕ) : Func V → Prop where
  | zero : Built G n 0
  | term (b : Block V) (len : b.size = n) (fit : Fits G b) (c : ℂ) :
      Built G n (fun z => c * b.value z)
  | add {p q} : Built G n p → Built G n q → Built G n (fun z => p z + q z)

omit [DecidableEq V] in
theorem Built.hom (h : Built G n p) : Hom n p := by
  induction h with
  | zero => exact Hom.zero _
  | term b len _ c => rw [← len]; exact (blockHom b).scale c
  | add _ _ i j => exact i.add j

theorem Built.admits (h : Built G n p) (D : Finset V) : Admits G D p := by
  induction h with
  | zero => exact fun _ _ _ _ _ _ _ _ => lineConst _ 0
  | term b _ fit c =>
    intro u v k hu hv w z hz
    have a := (lineConst 0 c).mul (blockAdmits fit D hu hv w z hz)
    simpa only [Nat.zero_add] using a
  | add _ _ i j => exact fun _ _ _ hu hv w z hz => (i hu hv w z hz).add (j hu hv w z hz)

theorem liftBuilt (sym : Sym G) (dis : Distinct G S) (pay : Spends G S q)
    (h : Built (reduced G S) m p) : Built G (S.card+m) (fun z => (marks G S).value z * p z) := by
  induction h with
  | zero => simpa using (Built.zero (G := G) (n := S.card+m))
  | add _ _ i j =>
    simp only [mul_add]
    exact i.add j
  | term b len fit c =>
    have ok : Fits G ((marks G S).join b) := by
      intro x y k e
      have costLe := tollPaid sym dis pay e
      have red : reduced G S x y (k - toll G S x y) := by
        unfold reduced
        rwa [Nat.sub_add_cancel costLe]
      rw [joinCharge, marksCharge]
      have := fit red
      omega
    have len' : ((marks G S).join b).size = S.card+m := by rw [joinSize,marksSize,len]
    simpa only [joinValue, mul_left_comm c] using Built.term _ len' ok c

end Kagome.Span
