import MixedSites215

/-! Price a distinguished group of columns in an arbitrary rectangular
context. The coupling tensor can depend on all labels of both groups. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Rectangle Filter Topology
open scoped Classical

variable {I S V Y Z K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  {W : Finset S → ℝ} [Fintype I] {E : I → Type} (A : Block hv S E)
  (P : Price W v) (a b : S) (L : Layout S V)
  (T : V → (∀ i, E i) → Z → K) (η : integers hv) (D : Queries hv Z)

def asBlock : Block hv S (fun _ : D.I => Z) where
  floor _ := a
  target _ := b
  u := D.u
  pos i := (D.col i).pos
  small i := (D.col i).small
  t _ := η
  x i z := D.signal z i

def couple (p : V × Z) (e : ∀ i, E i) (z : D.I → Z) :=
  if ∀ i, z i = p.2 then T p.1 e p.2 else 0

theorem couple_ne (hT : T ≠ 0) : D.couple T ≠ 0 := by
  intro h
  apply hT
  funext t e z
  simpa [couple] using congrFun (congrFun (congrFun h (t,z)) e) (fun _ => z)

variable [Finite V] [Finite Z] [∀ i, Finite (E i)]

def mixed := A.joint (D.asBlock a b η) P (L.prod (Layout.atom a Z)) (D.couple T)

theorem couple_at (n : I → ℕ) (m : D.I → ℕ) :
    A.both (D.asBlock a b η) P (L.prod (Layout.atom a Z)) (D.couple T) n m =
      levels P a b (L.prod (A.atSites n)) (A.leftover T n) D.u η D.signal m := by
  let e : (((V × Z) × Rows E n) × Rows (fun _ => Z) m) ≃
      (((V × Rows E n) × Z) × Rows (fun _ => Z) m) :=
    ⟨fun z => (((z.1.1.1,z.1.2),z.1.1.2),z.2),fun z => (((z.1.1.1,z.1.2),z.1.1.2),z.2),
      fun _ => rfl,fun _ => rfl⟩
  unfold Block.both Block.price levels amount FlexPrice.real
  apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
  refine P.val_equiv e (fun _ _ _ h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.1.1.2⟩,h.2⟩) ?_
  rintro ⟨⟨⟨t,z⟩,x⟩,y⟩
  simp only [Block.applyTo,Block.leftover,table,couple,repeatLabel,e,Equiv.coe_fn_mk,asBlock]
  split <;> simp

theorem mixed_tends (hT : T ≠ 0) :
    Tendsto (fun n => D.value P a b (L.prod (A.atSites n)) (A.leftover T n) η)
      atTop (𝓝 (D.mixed A P a b L T η)) := by
  have h := A.joint_tends (D.asBlock a b η) P (L.prod (Layout.atom a Z)) _ (D.couple_ne T hT)
  simp only [couple_at] at h
  exact h

def mixedNet (xs : List (Request hv Z)) := (D.extend xs).mixed A P a b L T η -
  charge η P a b xs

theorem mixedNet_tends (hT : T ≠ 0) (xs : List (Request hv Z)) :
    Tendsto (fun n => D.net η P a b (L.prod (A.atSites n)) (A.leftover T n) xs)
      atTop (𝓝 (D.mixedNet A P a b L T η xs)) :=
  ((D.extend xs).mixed_tends A P a b L T η hT).sub_const _

variable (G : Queries hv Y) (q : Z → Y) (hT : T ≠ 0)

include hT in
theorem mixed_free (r : Request hv Y) (hr : G.Supplies η r) (xs ys : List (Request hv Z)) :
    (G.along q).mixedNet A P a b L T η (xs ++ r.along q :: ys) =
      (G.along q).mixedNet A P a b L T η (xs ++ ys) := by
  have ht := (G.along q).mixedNet_tends A P a b L T η hT
  exact tendsto_nhds_unique ((ht _).congr' (.of_forall fun n =>
    G.pull_free q η r P a b _ _ (A.leftover_ne T n hT) hr xs ys)) (ht _)

include hT in
theorem mixed_directed (xs ys : List (Request hv Y)) (zs : List (Request hv Z))
    (h : ∀ r ∈ ys, (G.extend xs).Supplies η r) :
    (G.along q).mixedNet A P a b L T η (zs ++ ys.map (Request.along q)) ≤
      (G.along q).mixedNet A P a b L T η (zs ++ xs.map (Request.along q)) := by
  have ht := (G.along q).mixedNet_tends A P a b L T η hT
  exact le_of_tendsto_of_tendsto' (ht _) (ht _) fun n =>
    G.pull_directed q η P a b _ _ (A.leftover_ne T n hT) xs ys zs h

include hT in
theorem mixed_shear (r : Request hv Y) (hr : G.Supplies η r) (xs : List (Request hv Z))
    (g g' : Z → integers hv) (hs : ∀ z, η ∣ g' z - (g z + r.signal (q z))) :
    let ask := fun u => Request.mk r.weight r.pos r.small u
    (G.along q).mixedNet A P a b L T η (ask g' :: xs) =
      (G.along q).mixedNet A P a b L T η (ask g :: xs) := by
  intro ask
  have ht := (G.along q).mixedNet_tends A P a b L T η hT
  exact tendsto_nhds_unique ((ht _).congr' (.of_forall fun n =>
    G.pull_shear q η r P a b _ _ (A.leftover_ne T n hT) hr xs g g' hs)) (ht _)

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.couple_at
#print axioms FLT215.PowerShear.Jet.Queries.mixed_tends
#print axioms FLT215.PowerShear.Jet.Queries.mixedNet_tends
#print axioms FLT215.PowerShear.Jet.Queries.mixed_free
#print axioms FLT215.PowerShear.Jet.Queries.mixed_directed
#print axioms FLT215.PowerShear.Jet.Queries.mixed_shear
