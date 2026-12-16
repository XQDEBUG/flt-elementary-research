import RecordedNorm215
import RearPath215

/-! One permutation on each independent label, acting on all its rear
copies. The old record is transformed by its own local permutation. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.RearWord
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open GridFinite
open scoped Classical NumberField

variable (W : RearWord) {A J T : Type} [Field A] {r : ℕ}

def change (p : ∀ b, Equiv.Perm (W.labels b)) : Equiv.Perm W.Inputs := Equiv.piCongrRight p

def changeAll (p : ∀ b, Equiv.Perm (W.labels b)) : Equiv.Perm W.Space :=
  Equiv.piCongrRight fun b => Equiv.piCongrRight fun _ => p b

theorem change_local (p : ∀ b, Equiv.Perm (W.labels b)) (tags : ∀ b, W.copies b → Plane) :
    let L := Layout.pi fun b => Layout.shared (tags b) (W.labels b)
    L.Local L (W.changeAll p) := by
  intro L a x y h b i e
  exact congrArg (p b) (h b i e)

theorem table_change (p : ∀ b, Equiv.Perm (W.labels b)) (x : W.Space) :
    W.table A (W.changeAll p x) = W.table A x := by
  refine Finset.prod_congr rfl fun b _ => ?_
  have he : (∀ i j, W.changeAll p x b i = W.changeAll p x b j) ↔ ∀ i j, x b i = x b j :=
    ⟨fun h i j => (p b).injective (h i j),fun h i j => congrArg (p b) (h i j)⟩
  simp only [shared,he]
  split_ifs <;> rfl

variable {K : Type} [Field K] [NumberField K] [Algebra K A] {ζ : A} {M : ℕ} [NeZero M]

structure LabelAction (W : RearWord) (K : Type) [Field K] [NumberField K] [Algebra K A]
    (ζ : A) (M : ℕ) [NeZero M] (T J : Type) (r : ℕ) where
  origin : ∀ b, W.copies b
  origin_zero : ∀ b, W.position b (origin b) = 0
  old : W.Inputs → T
  G : W.Inputs → J → MvPolynomial (Fin r) (Polynomial (𝓞 K))
  p : (ZMod M)ˣ → ∀ b, Equiv.Perm (W.labels b)
  q : (ZMod M)ˣ → Equiv.Perm T
  old_eq : ∀ h y, old (W.change (p h) y) = q h (old y)
  row_eq : ∀ h y j, MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A)
    (Fourier.phase ζ h)) (G y j) = MvPolynomial.map (Polynomial.eval₂RingHom
      (Lifted.coeffMap K A) ζ) (G (W.change (p h) y) j)

namespace LabelAction
variable {W} (B : LabelAction W K ζ M T J r)

def row (a : A) (y : W.Inputs) (j : J) : Poly A r :=
  MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) a) (B.G y j)

def raw (x : W.Space × T × J) : MvPolynomial (Fin r) (Polynomial (𝓞 K)) :=
  if W.copiesOf (W.read B.origin x.1) = x.1 ∧ x.2.1 = B.old (W.read B.origin x.1) then
    B.G (W.read B.origin x.1) x.2.2 else 0

theorem evaluate (a : A) (x : W.Space × T × J) :
    MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) a) (B.raw x) =
      W.recorded B.origin B.old (B.row a) x := by
  by_cases h : W.copiesOf (W.read B.origin x.1) = x.1
  · have he : W.table A x.1 = 1 := by
      exact (congrArg (W.table A) h).symm.trans (W.copies_eq_one _)
    simp only [raw,h,true_and,recorded,he,map_one,one_mul,attached,row]
    split <;> simp
  · have he : W.table A x.1 = 0 := not_ne_iff.mp (fun hn => h (W.copies_of_nonzero B.origin x.1 hn))
    simp [raw,h,recorded,he]

def perm (h : (ZMod M)ˣ) : Equiv.Perm (W.Space × T × J) :=
  Equiv.prodCongr (W.changeAll (B.p h)) (Equiv.prodCongr (B.q h) (Equiv.refl J))

theorem perm_eq (h : (ZMod M)ˣ) (x : W.Space × T × J) :
    MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) (Fourier.phase ζ h)) (B.raw x) =
    MvPolynomial.map (Polynomial.eval₂RingHom (Lifted.coeffMap K A) ζ) (B.raw (B.perm h x)) := by
  rw [B.evaluate,B.evaluate]
  change W.recorded B.origin B.old (B.row (Fourier.phase ζ h)) x =
    W.recorded B.origin B.old (B.row ζ) (W.changeAll (B.p h) x.1,B.q h x.2.1,x.2.2)
  have hr : W.read B.origin (W.changeAll (B.p h) x.1) = W.change (B.p h) (W.read B.origin x.1) := rfl
  simp only [recorded,attached,W.table_change,hr,B.old_eq,Equiv.apply_eq_iff_eq]
  split
  · exact congrArg (_ * ·) (B.row_eq h _ _)
  · rfl

structure Positions (B : LabelAction W K ζ M T J r) where
  tags : ∀ b, W.copies b → Plane
  oldSites : Layout Plane T
  rowSites : Layout Plane J
  local_old : ∀ h, oldSites.Local oldSites (B.q h)
  fixed : Plane → Plane
  drift : Plane → Plane
  tags_drift : ∀ b i, drift (tags b i) = W.position b i
  old_zero : ∀ i ∈ oldSites.supp, drift i = 0
  row_zero : ∀ i ∈ rowSites.supp, drift i = 0

variable (S : B.Positions)

def labelled (S : B.Positions) : LabelTable K ζ M (W.Space × T × J) r where
  layout := (Layout.pi fun b => Layout.shared (S.tags b) (W.labels b)).prod (S.oldSites.prod S.rowSites)
  raw := B.raw
  perm := B.perm
  local_perm := fun h a _ _ hxy => ⟨W.change_local (B.p h) S.tags a hxy.1,
    S.local_old h a hxy.2.1,hxy.2.2⟩
  action := B.perm_eq

theorem poly_eq (S : B.Positions) :
    (B.labelled S).poly = W.recorded B.origin B.old (B.row ζ) := funext (B.evaluate ζ)

theorem collapse_layout (S : B.Positions) :
    (B.labelled S).layout.map S.drift = (W.layout 1).prod (Layout.atom 0 (T × J)) := by
  have e : (S.oldSites.prod S.rowSites).map S.drift = Layout.atom 0 (T × J) := by
    refine ((S.oldSites.prod S.rowSites).map_congr (g := fun _ => 0) ?_).trans (Layout.map_const ..)
    intro i hi
    exact ((S.oldSites.supp_prod S.rowSites) hi).elim (S.old_zero i) (S.row_zero i)
  change ((Layout.pi fun b => Layout.shared (S.tags b) (W.labels b)).prod
    (S.oldSites.prod S.rowSites)).map S.drift = _
  rw [Layout.map_prod,e]
  simp only [Layout.map_pi,Layout.shared,Layout.map_atom,S.tags_drift,layout,one_smul]

private def relabel {X Y : Type} {L L' : Layout Plane X} {N : Layout Plane Y}
    {F F' : X → Poly A r} {U : Y → A} (hl : L' = L) (hf : F' = F)
    (E : Origin L N F U) : Origin L' N F' U where
  src := E.src
  sectionMap := E.sectionMap
  row := E.row
  forward := hl.symm ▸ E.forward
  backward := hl.symm ▸ E.backward
  at_zero := hl.symm ▸ E.at_zero
  factor := hf.symm ▸ E.factor
  recover := hf.symm ▸ E.recover

def path (S : B.Positions) (j : J) (hj : ∀ y, B.row ζ y j = 1) : RearPath (B.labelled S) where
  fixed := S.fixed
  drift := S.drift
  word := W
  origin := relabel (B.collapse_layout S) (B.poly_eq S)
    (W.recorded_origin B.origin B.origin_zero B.old (B.row ζ) j hj)

theorem valid (S : B.Positions) (j : J) (hj : ∀ y, B.row ζ y j = 1) {w : Fin r → ℝ}
    (hw : ∀ y i, IntegralRow w (B.row ζ y i)) : (B.path S j hj).Valid w :=
  W.attached_integral B.origin B.old (B.row ζ) hw

theorem nonzero (S : B.Positions) (j : J) (hj : ∀ y, B.row ζ y j = 1) :
    (B.labelled S).poly ≠ 0 := by
  rw [B.poly_eq]
  exact W.recorded_ne B.origin B.old (B.row ζ) j hj

theorem degree (S : B.Positions) {D : ℕ} (hd : ∀ y, Degree (B.row ζ y) D) :
    Degree (B.labelled S).poly D := by
  rw [B.poly_eq]
  exact W.degree B.origin B.old (B.row ζ) hd

theorem torus (S : B.Positions) [Finite T] [Finite J] [Nonempty J]
    (ρ : A →+* ℂ) (w : Fin r → ℝ) (hb : ∀ z : Fin r → ℂ, (∀ i, ‖z i‖ = Real.exp (w i)) →
      ∀ y i, ‖MvPolynomial.eval₂Hom ρ z (B.row ζ y i)‖ ≤ 1) :
    TorusBound ρ (B.labelled S).poly w (Real.log (Nat.card (W.Inputs × J)) / 2) := by
  rw [B.poly_eq]
  exact W.torus B.origin B.old (B.row ζ) ρ w hb

end LabelAction
end FLT215.Tables.RearWord

#print axioms FLT215.Tables.RearWord.change_local
#print axioms FLT215.Tables.RearWord.table_change
#print axioms FLT215.Tables.RearWord.LabelAction.evaluate
#print axioms FLT215.Tables.RearWord.LabelAction.perm_eq
#print axioms FLT215.Tables.RearWord.LabelAction.poly_eq
#print axioms FLT215.Tables.RearWord.LabelAction.collapse_layout
#print axioms FLT215.Tables.RearWord.LabelAction.path
#print axioms FLT215.Tables.RearWord.LabelAction.valid
#print axioms FLT215.Tables.RearWord.LabelAction.nonzero
#print axioms FLT215.Tables.RearWord.LabelAction.degree
#print axioms FLT215.Tables.RearWord.LabelAction.torus
