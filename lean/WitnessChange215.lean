import WitnessColumns215

/-! A finite reading may use the same fresh witness in all its rows.
Shear one row at a time with every other row present, then permute the
fresh assignment and all its copies just once for the whole reading. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite
open scoped Classical

variable {V Z Y K I J W X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} [Fintype I] [Fintype J] {E : J → Type}
  [∀ j, Finite (E j)] [Finite V] [Finite Z] [Finite Y]
  (D : Queries hv Z) (η : integers hv) (P : PlanePrice v) (a b : Plane)
  (L : Layout Plane V) (T : V → Z → K) (p : I → Plane)
  (g : Z → ∀ j, E j) (h : (∀ j, E j) → Equiv.Perm Y)

def ask (r : Request hv Z) (u : X → integers hv) : Request hv X := ⟨r.weight,r.pos,r.small,u⟩

theorem batch_shear [Finite X] (q : X → Z) (U : V → X → K) (hU : U ≠ 0)
    (r : W → Request hv Z) (s t : W → X → integers hv) (is : List W)
    (hs : ∀ i ∈ is, D.Supplies η (r i))
    (he : ∀ i ∈ is, ∀ x, η ∣ t i x - (s i x + (r i).signal (q x)))
    (xs : List (Request hv X)) :
    (D.along q).net η P a b L U ((is.map fun i => ask (r i) (t i)) ++ xs) =
    (D.along q).net η P a b L U ((is.map fun i => ask (r i) (s i)) ++ xs) := by
  induction is generalizing xs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,List.cons_append]
    erw [D.pull_shear q η (r i) P a b L U hU (hs i (by simp)) _ (s i) (t i) (he i (by simp))]
    have perm (us : List (Request hv X)) := (D.along q).net_perm η P a b L U hU
      (List.perm_middle (a := ask (r i) (s i)) (l₁ := us) (l₂ := xs))
    erw [← perm,← perm]
    exact ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
      (fun j hj => he j (List.mem_cons_of_mem _ hj)) _

theorem net_fibre [Nonempty Y] (hT : T ≠ 0) (ha : accessible a L T p g)
    (xs : List (Request hv (Z × Y))) :
    let price := (D.along Prod.fst).net η P a b (L.prod (Layout.shared p Y)) (cross T (copies I K))
    price (xs.map (Request.along (fibre g h))) = price xs := by
  intro price
  have eq := fibre_value P a b L T p g h ((D.along Prod.fst).extend xs) η hT ha
  rw [along_extend] at eq
  have iden : (D.along (Prod.fst : Z × Y → Z)).along (fibre g h) = D.along Prod.fst := rfl
  rw [iden] at eq
  unfold price net
  rw [eq,charge,charge,List.map_map]
  rfl

theorem witness_change [Nonempty Y] (hT : T ≠ 0) (ha : accessible a L T p g)
    (r : W → Request hv Z) (s t : W → Z × Y → integers hv) (is : List W)
    (hs : ∀ i ∈ is, D.Supplies η (r i))
    (he : ∀ i ∈ is, ∀ z y, η ∣ t i (z,h (g z) y) - (s i (z,y) + (r i).signal z)) :
    let price := (D.along Prod.fst).net η P a b (L.prod (Layout.shared p Y)) (cross T (copies I K))
    price (is.map fun i => ask (r i) (t i)) = price (is.map fun i => ask (r i) (s i)) := by
  intro price
  unfold price
  rw [← D.net_fibre η P a b L T p g h hT ha _,List.map_map]
  have hn := cross_ne T (copies I K (Y := Y)) hT copies_ne
  have eq := D.batch_shear η P a b (L.prod (Layout.shared p Y)) Prod.fst _ hn r s
    (fun i => t i ∘ fibre g h) is hs (fun i hi z => he i hi z.1 z.2) []
  rw [List.append_nil,List.append_nil] at eq
  exact eq

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.batch_shear
#print axioms FLT215.PowerShear.Jet.Queries.net_fibre
#print axioms FLT215.PowerShear.Jet.Queries.witness_change
