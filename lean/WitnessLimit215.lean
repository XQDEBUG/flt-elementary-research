import WitnessRear215

/-! The old and enlarged readings use the same rear distance. The
deductions for the old block and the old requests are retained on both
sides. Only the fresh tuple contributes a separate rear rate. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.GridFinite Rectangle Filter Topology
open scoped Classical

variable {V Z Y K I J W H : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} [Fintype I] [Fintype J] {E : J → Type}
  [∀ j, Finite (E j)] [Fintype H] {B : H → Type} [∀ i, Finite (B i)]
  [Finite V] [Finite Z] [Finite Y] [Nonempty Y] (D : Queries hv Z) (η : integers hv)
  (P : PlanePrice v) (a b : Plane) (L : Layout Plane V) (T : V → Z → K)
  (x y : Plane → Plane) (rate : ℝ) (A : Block hv Plane B) (f : Z → ∀ i, B i)
  (xs : List (Request hv Z)) (p : I → Plane) (g : Z → ∀ j, E j)
  (h : (∀ j, E j) → Equiv.Perm Y) (r : W → Request hv Z)
  (s : W → Y → integers hv) (t : W → Z × Y → integers hv) (is : List W)

def enlarged (R : ℝ) :=
  let M := Layout.shared (fun i => R • p i) Y
  let U := copies I K (Y := Y)
  let sys := (D.extend xs).along (Prod.fst : Z × Y → Z)
  sys.mixedNet A P a b ((L.map (x + R • y)).prod M) (marked (cross T U) (f ∘ Prod.fst)) η
    (is.map fun i => ask (r i) (t i)) - charge η P a b xs - A.deduction P -
      (D.asBlock a b η).deduction P - R * (rate + rearRate p Y)

variable (hT : T ≠ 0)
  (ha : ∀ᶠ R : ℝ in atTop, accessible a (L.map (x + R • y)) T (fun i => R • p i) g)
  (hs : ∀ i ∈ is, (D.extend xs).Supplies η (r i))
  (he : ∀ i ∈ is, ∀ z u, η ∣ t i (z,h (g z) u) - (s i u + (r i).signal z))

include hT ha hs he in
theorem enlarged_eq :
    D.enlarged η P a b L T x y rate A f xs p r t is =ᶠ[atTop]
      D.withRecords A P a b L T f η x y rate xs +
      witnessNet P a b p η (is.map fun i => ask (r i) (s i)) := by
  filter_upwards [ha] with R hr
  have e := (D.extend xs).mixed_witness_zero η P a b (L.map (x + R • y)) T _ g h A f hT hr
    r s t is hs he
  dsimp only at e
  simp only [Pi.add_apply,enlarged,withRecords,mixedNet,witnessNet]
  unfold mixedNet at e
  linarith only [e]

include hT ha hs he in
theorem witness_limit (G : Queries hv Z) {z : ℝ}
    (ht : Tendsto (G.path P a b L T η x y rate) atTop (𝓝 z)) :
    let before := D.reading A P a b L T f η x y rate xs
    let after := D.enlarged η P a b L T x y rate A f xs p r t is
    let fee := witnessNet P a b p η (is.map fun i => ask (r i) (s i))
    Tendsto after atTop (𝓝 (limUnder atTop after)) ∧
    Tendsto fee atTop (𝓝 (limUnder atTop fee)) ∧
    limUnder atTop after - before - limUnder atTop fee = 0 := by
  intro before after fee
  have hu := witness_tends P a b p η (is.map fun i => ask (r i) (s i))
  have hv := D.reading_tends A P a b L T f η x y rate xs hT G ht
  have hw : Tendsto after atTop (𝓝 (before + limUnder atTop fee)) :=
    (hv.add hu).congr' (D.enlarged_eq η P a b L T x y rate A f xs p g h r s t is hT ha hs he).symm
  rw [hw.limUnder_eq,add_sub_cancel_left,sub_self]
  exact ⟨hw,hu,rfl⟩

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.enlarged_eq
#print axioms FLT215.PowerShear.Jet.Queries.witness_limit
