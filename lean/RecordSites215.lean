import RecordedOrbit215

/-! Distinct indices are assigned tags before they move. The resulting
positions can coincide, or lie off the vertical axis. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.RearWord.LabelAction
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

variable {K A : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} {W : RearWord} {T J : Type} {r : ℕ}
  {B : LabelAction W K ζ M T J r} {O P : Type} [Fintype O] [Fintype P]

abbrev Tags (W : RearWord) (O P : Type) := (Σ b, W.copies b) ⊕ O ⊕ P

def encode (W : RearWord) (O P : Type) [Fintype O] [Fintype P] : Tags W O P ↪ Plane :=
  ((Fintype.equivFin (Tags W O P)).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding Plane)

def liftTags (f : Tags W O P → Plane) : Plane → Plane :=
  Function.extend (encode W O P) f 0

theorem lift_eq (f : Tags W O P → Plane) (i : Tags W O P) :
    liftTags f (encode W O P i) = f i := (encode W O P).injective.extend_apply f 0 i

structure Sites (B : LabelAction W K ζ M T J r) (O P : Type) where
  old : Layout O T
  rows : Layout P J
  stable : ∀ h, old.Local old (B.q h)
  anchor : ∀ b, W.copies b → Plane
  oldAt : O → Plane
  rowsAt : P → Plane

namespace Sites
variable (S : Sites B O P)

def start : Tags W O P → Plane := Sum.elim (fun x => S.anchor x.1 x.2) (Sum.elim S.oldAt S.rowsAt)
def velocity (W : RearWord) (O P : Type) : Tags W O P → Plane :=
  Sum.elim (fun x => W.position x.1 x.2) (fun _ => 0)

def positions : B.Positions where
  tags := fun b i => encode W O P (.inl ⟨b,i⟩)
  oldSites := S.old.map (fun i => encode W O P (.inr (.inl i)))
  rowSites := S.rows.map (fun i => encode W O P (.inr (.inr i)))
  local_old := fun h => (S.stable h).map _
  fixed := liftTags S.start
  drift := liftTags (velocity W O P)
  tags_drift := fun b i => lift_eq _ _
  old_zero := by
    rw [Layout.supp_map]
    rintro _ ⟨i,_,rfl⟩
    exact lift_eq _ _
  row_zero := by
    rw [Layout.supp_map]
    rintro _ ⟨i,_,rfl⟩
    exact lift_eq _ _

def actual (R : ℝ) : Layout Plane (W.Space × T × J) :=
  (Layout.pi fun b => Layout.shared (fun i => S.anchor b i + R • W.position b i) (W.labels b)).prod
    ((S.old.map S.oldAt).prod (S.rows.map S.rowsAt))

theorem exact_layout (j : J) (hj : ∀ y, B.row ζ y j = 1) (R : ℝ) :
    (B.labelled S.positions).layout.map ((B.path S.positions j hj).point R) = S.actual R := by
  let f := (B.path S.positions j hj).point R
  have he (t : Tags W O P) : f (encode W O P t) = S.start t + R • velocity W O P t := by
    change liftTags S.start _ + R • liftTags (velocity W O P) _ = _
    rw [lift_eq,lift_eq]
  change ((Layout.pi fun b => Layout.shared (fun i => encode W O P (.inl ⟨b,i⟩)) (W.labels b)).prod
    ((S.old.map (fun i => encode W O P (.inr (.inl i)))).prod
      (S.rows.map (fun i => encode W O P (.inr (.inr i)))))).map f = _
  simp only [actual,Layout.map_prod,Layout.shared,Layout.map_pi,Layout.map_atom,← Layout.map_comp,
    Function.comp_def,he,start,velocity,Sum.elim_inl,Sum.elim_inr,smul_zero,add_zero]

end Sites
end FLT215.Tables.RearWord.LabelAction

#print axioms FLT215.Tables.RearWord.LabelAction.lift_eq
#print axioms FLT215.Tables.RearWord.LabelAction.Sites.positions
#print axioms FLT215.Tables.RearWord.LabelAction.Sites.exact_layout
