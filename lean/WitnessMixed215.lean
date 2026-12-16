import WitnessZero215
import MixedReadings215

/-! Keep the full mixed-position block through witness replacement.
At each rectangular truncation it is part of the old coefficient table.
The zero-input factor is the same for all these truncations. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite FloorCopy Rectangle Filter Topology
open scoped Classical

variable {V Z Y K I J W X H : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} [Fintype I] [Fintype J] {E : J → Type}
  [∀ j, Finite (E j)] [Fintype H] {B : H → Type} [∀ i, Finite (B i)]
  [Finite V] [Finite Z] [Finite Y] (D : Queries hv Z) (η : integers hv)
  (P : PlanePrice v) (a b : Plane) (L : Layout Plane V) (T : V → Z → K)
  (p : I → Plane) (g : Z → ∀ j, E j) (h : (∀ j, E j) → Equiv.Perm Y)
  (A : Block hv Plane B) (f : Z → ∀ i, B i)

theorem repack [Finite X] (M : Layout Plane X) (U : X → Z → K)
    (e : V ≃ X) (hl : L.Local M e) (he : ∀ v z, T v z = U (e v) z)
    (ht : T ≠ 0) (hu : U ≠ 0) : D.value P a b L T η = D.value P a b M U η := by
  have lim := (uniform_levels P a b L T D.u η D.signal ht (fun i => (D.col i).pos)
    (fun i => (D.col i).small)).1
  have lim' := (uniform_levels P a b M U D.u η D.signal hu (fun i => (D.col i).pos)
    (fun i => (D.col i).small)).1
  refine tendsto_nhds_unique (lim.congr' (.of_forall fun n => ?_)) lim'
  rw [← WithBot.coe_eq_coe (α := ℝ),← level_eq _ _ _ _ _ _ _ _ ht,
    ← level_eq _ _ _ _ _ _ _ _ hu]
  refine P.val_equiv (e.prodCongr (Equiv.refl _)) (fun s _ _ h => ⟨hl s h.1,h.2⟩) ?_
  intro x
  simp only [array,he,Equiv.prodCongr_apply,Equiv.refl_apply]
  rfl

theorem accessible_marked (ha : accessible a L T p g) (n : H → ℕ) :
    accessible a (L.prod (A.atSites n)) (A.leftover (marked T f) n) p g := by
  intro i j
  refine convexHull_mono ?_ (ha i j)
  rintro u ⟨q,hq,he⟩
  refine ⟨fun z => q (z.1.1,z.2),fun x y hxy => hq (x.1.1,x.2) (y.1.1,y.2)
    ⟨hxy.1.1,hxy.2⟩,fun z hz => he (z.1.1,z.2) ?_⟩
  intro e
  change T z.1.1 z.2 = 0 at e
  exact hz (by simp [Function.uncurry,Block.leftover,Block.applyTo,table,marked,e])

variable [Nonempty Y]

theorem old_first (hT : T ≠ 0) (n : H → ℕ) (Q : Queries hv (Z × Y)) :
    Q.value P a b ((L.prod (Layout.shared p Y)).prod (A.atSites n))
      (A.leftover (marked (cross T (copies I K)) (f ∘ Prod.fst)) n) η =
    Q.value P a b ((L.prod (A.atSites n)).prod (Layout.shared p Y))
      (cross (A.leftover (marked T f) n) (copies I K)) η := by
  let e : ((V × (I → Y)) × Rows B n) ≃ ((V × Rows B n) × (I → Y)) :=
    ⟨fun t => ((t.1.1,t.2),t.1.2),fun t => ((t.1.1,t.2),t.1.2),fun _ => rfl,fun _ => rfl⟩
  have hn := cross_ne T (copies I K (Y := Y)) hT copies_ne
  refine Q.repack η P a b _ _ _ _ e (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) ?_
    (A.leftover_ne _ _ (marked_ne _ _ hn)) (cross_ne _ _ (A.leftover_ne _ _ (marked_ne _ _ hT)) copies_ne)
  rintro ⟨⟨v,w⟩,u⟩ ⟨z,y⟩
  simp only [Block.leftover,Block.applyTo,table,marked,Function.comp_apply,cross,e,Equiv.coe_fn_mk]
  split <;> simp [mul_right_comm]

theorem mixed_witness_zero (hT : T ≠ 0) (ha : accessible a L T p g)
    (r : W → Request hv Z) (s : W → Y → integers hv) (t : W → Z × Y → integers hv)
    (is : List W) (hs : ∀ i ∈ is, D.Supplies η (r i))
    (he : ∀ i ∈ is, ∀ z y, η ∣ t i (z,h (g z) y) - (s i y + (r i).signal z)) :
    let M := Layout.shared p Y
    let U := copies I K (Y := Y)
    let fee := (blank hv Y).net η P a b M U (is.map fun i => ask (r i) (s i))
    let out := (D.along Prod.fst).mixedNet A P a b (L.prod M) (marked (cross T U) (f ∘ Prod.fst)) η
      (is.map fun i => ask (r i) (t i))
    out - D.mixed A P a b L (marked T f) η - fee = 0 := by
  intro M U fee out
  have hn := cross_ne T U hT copies_ne
  have ht := (D.along Prod.fst).mixedNet_tends A P a b (L.prod M) _ η
    (marked_ne _ (f ∘ Prod.fst) hn) (is.map fun i => ask (r i) (t i))
  have hu := D.mixed_tends A P a b L _ η (marked_ne T f hT)
  refine tendsto_nhds_unique (((ht.sub hu).sub_const fee).congr' (.of_forall fun n => ?_))
    tendsto_const_nhds
  dsimp only [net,M,U]
  rw [old_first η P a b L T p A f hT n]
  exact D.witness_zero η P a b _ _ p g h (A.leftover_ne _ _ (marked_ne T f hT))
    (accessible_marked a L T p g A f ha n) r s t is hs he

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.repack
#print axioms FLT215.PowerShear.Jet.Queries.accessible_marked
#print axioms FLT215.PowerShear.Jet.Queries.old_first
#print axioms FLT215.PowerShear.Jet.Queries.mixed_witness_zero
