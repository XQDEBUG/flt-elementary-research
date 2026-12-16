import MixedSupply215
import QueryRear215
import FrameRear215

/-! Extra records read functions of the same assignment, with independent
sites and cutoffs. Their price has a rear limit at the original drift. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.GridFinite Rectangle Filter Topology
open scoped Classical

variable {I V Z K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  [Fintype I] {E : I → Type} (A : Block hv Plane E)
  (P : PlanePrice v) (a b : Plane) (L : Layout Plane V)
  (T : V → Z → K) (f : Z → ∀ i, E i) (η : integers hv) (D : Queries hv Z)

def marked (t : V) (e : ∀ i, E i) (z : Z) := if e = f z then T t z else 0

theorem marked_ne (hT : T ≠ 0) : marked T f ≠ 0 := by
  intro h
  apply hT
  funext t z
  simpa [marked] using congrFun (congrFun (congrFun h t) (f z)) z

def tags (z : V × Z) : Rows E 0 := fun i => (0,f z.2 i,0)

variable [Finite V] [Finite Z] [∀ i, Finite (E i)]

theorem front_eq :
    P.real ((L.prod (A.atSites 0)).prod (Layout.atom a Z))
      (Function.uncurry (A.leftover (marked T f) 0)) =
    P.real ((L.prod (Layout.atom a Z)).prod (A.atSites 0))
      (FloorCopy.tagged (Function.uncurry T) (tags f)) := by
  let e : ((V × Rows E 0) × Z) ≃ ((V × Z) × Rows E 0) :=
    ⟨fun z => ((z.1.1,z.2),z.1.2),fun z => ((z.1.1,z.2),z.1.2),fun _ => rfl,fun _ => rfl⟩
  unfold FlexPrice.real
  apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
  refine P.val_equiv e (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) ?_
  rintro ⟨⟨t,r⟩,z⟩
  have equ : (fun i => (r i).2.1) = f z ↔ r = tags f (t,z) := by
    constructor
    · intro h
      funext i
      have hz (j : Idx ((0 : I → ℕ) i)) : j = 0 := Fin.ext
        (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      exact Prod.ext (hz _) (Prod.ext (congrFun h i) (hz _))
    · rintro rfl; rfl
  have hz (i : I) (j : Idx ((0 : I → ℕ) i)) : j.val = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ j.isLt)
  simp only [Function.uncurry,Block.leftover,Block.applyTo,table,marked,FloorCopy.tagged,
    e,Equiv.coe_fn_mk,equ]
  have h₁ (i : I) := hz i (r i).1
  have h₂ (i : I) := hz i (r i).2.2
  simp [h₁,h₂,row]

theorem marked_budget (hT : T ≠ 0) : ∃ c : ℝ, ∀ M : Layout Plane V,
    let base := P.real (M.prod (Layout.atom a Z)) (Function.uncurry T)
    let y := D.mixed A P a b M (marked T f) η
    base - c ≤ y ∧ y ≤ base + c + D.cap a b + A.tail (W := Flat.width) 0 := by
  obtain ⟨c,hc⟩ := FloorCopy.copy_budget (X := V × Z) P (A.atSites 0) a
  refine ⟨c,fun M => ?_⟩
  intro base y
  have vis : a ∈ FloorCopy.visible (M.prod (Layout.atom a Z)) (Function.uncurry T) (tags f) := by
    refine ⟨tags f,?_,fun _ _ => rfl⟩
    intro x x' h
    exact congrArg (fun z => fun i => ((0,f z i,0) : Slot (E i) 0)) (h.2 rfl)
  have h := hc _ _ _ vis
  rw [← front_eq A P a M T f] at h
  obtain ⟨l,u⟩ := abs_le.mp h
  have hmid := D.value_range P a b (M.prod (A.atSites 0)) _ η
    (A.leftover_ne _ 0 (marked_ne T f hT))
  have hh := A.joint_tail (D.asBlock a b η) P (M.prod (Layout.atom a Z)) _ 0
    (D.couple_ne _ (marked_ne T f hT))
  simp only [couple_at] at hh
  change 0 ≤ y - D.value P a b (M.prod (A.atSites 0)) (A.leftover (marked T f) 0) η ∧
    y - D.value P a b (M.prod (A.atSites 0)) (A.leftover (marked T f) 0) η ≤ _ at hh
  dsimp only at hmid
  unfold base
  constructor <;> linarith only [l,u,hmid.1,hmid.2,hh.1,hh.2]

variable (p q : Plane → Plane) (rate : ℝ)

private theorem append_two {X U : Type} [Finite X] [Finite U]
    (M : Layout Plane X) (N : Layout Plane U) (H : (V × X) × U → K) :
    ConvexOn ℝ Set.univ (fun R : ℝ => P.real (((L.map (p + R • q)).prod M).prod N) H) := by
  let e := Equiv.prodAssoc V X U
  have eq (R : ℝ) : P.real (((L.map (p + R • q)).prod M).prod N) H =
      P.real ((L.map (p + R • q)).prod (M.prod N)) (H ∘ e.symm) := by
    unfold FlexPrice.real
    apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
    exact P.val_equiv e (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun _ => rfl)
  simp only [eq]
  exact fixed_append _ _ _ _ _ _

private theorem cv_limit {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {g : ℝ → ℝ} {u : ι → ℝ → ℝ} (hc : ∀ i, ConvexOn ℝ Set.univ (u i))
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (g x))) : ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy α β hα hβ he
  exact le_of_tendsto_of_tendsto' (ht _) (((ht x).const_mul α).add ((ht y).const_mul β))
    (fun i => (hc i).2 hx hy hα hβ he)

theorem append_convex {X : Type} [Finite X] (M : Layout Plane X) (H : V × X → Z → K)
    (hH : H ≠ 0) : ConvexOn ℝ Set.univ (fun R : ℝ =>
      D.value P a b ((L.map (p + R • q)).prod M) H η) := by
  let U := array H (jets (integers hv).subtype η D.u D.signal)
  let u := fun (n : ℕ) (R : ℝ) => levels P a b ((L.map (p + R • q)).prod M) H D.u η
    D.signal (fun _ => n)
  apply cv_limit (u := u) _ (fun R => (uniform_levels P a b _ H D.u η D.signal hH
    (fun i => (D.col i).pos) (fun i => (D.col i).small)).1)
  intro n
  have he (R : ℝ) : u n R = P.real (((L.map (p + R • q)).prod M).prod (grid a b D.I Z n)) (U n) := by
    have h := level_eq P a b ((L.map (p + R • q)).prod M) H D.u η D.signal hH n
    unfold u FlexPrice.real
    unfold cost at h
    rw [show P.val _ (U n) = _ from h]
    rfl
  rw [funext he]
  exact append_two P L p q M _ _

def markedPath (R : ℝ) := D.mixed A P a b (L.map (p + R • q)) (marked T f) η - R * rate

theorem marked_convex (hT : T ≠ 0) : ConvexOn ℝ Set.univ (D.markedPath A P a b L T f η p q rate) := by
  have hm := marked_ne T f hT
  have hc := cv_limit (fun n => D.append_convex P a b L η p q (A.atSites n) _ (A.leftover_ne _ n hm))
    (fun R => D.mixed_tends A P a b (L.map (p + R • q)) _ η hm)
  refine ⟨convex_univ,?_⟩
  intro x hx y hy α β hα hβ he
  have h := hc.2 hx hy hα hβ he
  simp only [markedPath,smul_eq_mul] at h ⊢
  linarith only [h]

theorem marked_tends (hT : T ≠ 0) (G : Queries hv Z) {z : ℝ}
    (ht : Tendsto (G.path P a b L T η p q rate) atTop (𝓝 z)) :
    let g := D.markedPath A P a b L T f η p q rate
    Tendsto g atTop (𝓝 (limUnder atTop g)) := by
  obtain ⟨c,hc⟩ := D.marked_budget A P a b T f η hT
  refine (bounded_passage (lo := c + G.cap a b) (hi := c + D.cap a b + A.tail (W := Flat.width) 0)
    ht (D.marked_convex A P a b L T f η p q rate hT) ?_).1
  refine Eventually.of_forall fun R => ?_
  obtain ⟨l,u⟩ := hc (L.map (p + R • q))
  obtain ⟨l',u'⟩ := G.value_range P a b (L.map (p + R • q)) T η hT
  unfold path markedPath
  constructor <;> linarith only [l,u,l',u']

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.front_eq
#print axioms FLT215.PowerShear.Jet.Queries.marked_budget
#print axioms FLT215.PowerShear.Jet.Queries.marked_convex
#print axioms FLT215.PowerShear.Jet.Queries.marked_tends
