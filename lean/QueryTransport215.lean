import RetainedBatch215
import RectangleTransport215

/-! Equality of measured lists is stable under changes of lift, permutations
and extension of the priced field. All statements retain the old tensor. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Tables.GridFinite Tables.GridFinite.Precision Rectangle
open scoped Classical

variable {V Y S K B : Type} [Field K] [Field B] {W : Finset S → ℝ}
  {v : AbsoluteValue K ℝ} {w : AbsoluteValue B ℝ}
  {hv : IsNonarchimedean v} {hw : IsNonarchimedean w}

namespace Queries
variable (D E : Queries hv Y) (η : integers hv)

def SameResidues := ∃ e : D.I ≃ E.I, ∀ i, D.u i = E.u (e i) ∧
  ∀ y, reduce η (D.signal y i) = reduce η (E.signal y (e i))

theorem same_residues_extend (h : D.SameResidues E η) (xs : List (Request hv Y)) :
    (D.extend xs).SameResidues (E.extend xs) η := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.optionCongr,?_⟩
    rintro (_|i)
    · exact ⟨rfl,fun _ => rfl⟩
    · exact he i

variable [Finite V] [Finite Y] (P : Price W v) (a b : S) (L : Layout S V)
  (T : V → Y → K) (hT : T ≠ 0)

include hT in
theorem value_residues (h : D.SameResidues E η) :
    D.value P a b L T η = E.value P a b L T η := by
  obtain ⟨e,he⟩ := h
  let F : Queries hv Y := ⟨D.I,fun i => E.col (e i)⟩
  have hu : D.u = F.u := funext fun i => (he i).1
  refine Eq.trans ?_ (F.value_same E P a b L T η hT ⟨e,fun _ => rfl⟩)
  unfold value total levels
  rw [hu]
  exact iSup_congr fun n => change_residues P _ _ _ _ _ n η
    (fun i y => D.signal y i) (fun i y => F.signal y i) (fun i => (he i).2)

include hT in
theorem net_residues (h : D.SameResidues E η) (xs : List (Request hv Y)) :
    D.net η P a b L T xs = E.net η P a b L T xs := by
  unfold net
  rw [value_residues _ _ η P a b L T hT (D.same_residues_extend E η h xs)]

end Queries

namespace Transfer
variable (φ : K →+* B) (iso : ∀ x, w (φ x) = v x)

def intMap (hw : IsNonarchimedean w) (x : integers hv) : integers hw :=
  ⟨φ x.val,(iso _).trans_le x.property⟩

def req (hw : IsNonarchimedean w) (r : Request hv Y) : Request hw Y :=
  ⟨φ r.weight,r.pos.trans_eq (iso _).symm,(iso _).trans_lt r.small,intMap φ iso hw ∘ r.signal⟩

def group (hw : IsNonarchimedean w) (D : Queries hv Y) : Queries hw Y :=
  ⟨D.I,req φ iso hw ∘ D.col⟩

variable (D : Queries hv Y) (η : integers hv) (xs : List (Request hv Y))

theorem extend (hw : IsNonarchimedean w) :
    (group φ iso hw D).extend (xs.map (req φ iso hw)) = group φ iso hw (D.extend xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    change ((group φ iso hw D).extend _).push _ = group φ iso hw ((D.extend xs).push x)
    rw [ih]
    unfold group Queries.push
    congr 1
    funext i
    cases i <;> rfl

variable [Finite V] [Finite Y] (P : Price W v) (Q : Price W w)
  (preserve : ∀ {X : Type} [Finite X] (M : Layout S X) (f : X → K),
    Q.real M (φ ∘ f) = P.real M f)
  (a b : S) (L : Layout S V) (T : V → Y → K)

include preserve in
theorem value : (group φ iso Q.ultra D).value Q a b L (fun z y => φ (T z y))
    (intMap φ iso Q.ultra η) = D.value P a b L T η := by
  unfold Queries.value total levels
  have eq : repeatLabel (I := D.I) (fun z y => φ (T z y)) =
      fun z y => φ (repeatLabel T z y) := by
    funext z y
    simp only [repeatLabel,apply_ite φ,map_zero]
  refine iSup_congr fun n => ?_
  change amount Q (fun _ => a) (fun _ => b) (L.prod (Layout.atom a Y))
    (repeatLabel (I := D.I) (fun z y => φ (T z y))) _ _ _ n = _
  rw [eq]
  exact transport_amount P Q _ _ _ (repeatLabel T) D.u (fun _ => η.val)
    (fun i y => (D.signal y i).val) n φ preserve

include preserve in
theorem charge : Queries.charge (intMap φ iso Q.ultra η) Q a b (xs.map (req φ iso Q.ultra)) =
    Queries.charge η P a b xs := by
  unfold Queries.charge
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun r _ => iSup_congr fun n =>
    transport_zero P Q φ preserve a b r.weight η.val n

include preserve in
theorem net : (group φ iso Q.ultra D).net (intMap φ iso Q.ultra η) Q a b L
    (fun z y => φ (T z y)) (xs.map (req φ iso Q.ultra)) = D.net η P a b L T xs := by
  unfold Queries.net
  rw [extend,charge φ iso η xs P Q preserve,value φ iso _ η P Q preserve]

end Transfer
end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.Queries.same_residues_extend
#print axioms FLT215.PowerShear.Jet.Queries.value_residues
#print axioms FLT215.PowerShear.Jet.Queries.net_residues
#print axioms FLT215.PowerShear.Jet.Transfer.extend
#print axioms FLT215.PowerShear.Jet.Transfer.value
#print axioms FLT215.PowerShear.Jet.Transfer.charge
#print axioms FLT215.PowerShear.Jet.Transfer.net
