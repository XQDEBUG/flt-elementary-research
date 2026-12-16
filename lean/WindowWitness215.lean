import LabWitness215

/-! A witness on an enclosing sector may use any selected old letters
whose rear hulls contain its vertices. Their locations are obtained from
the actual support of the sampled window. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.Beal
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear Filter Topology
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)
  {H : Type} [Field H] [CharZero H] {p : Nat.Primes}
  (N : LocalModel H p) (k : LocalModel.ι H) (φ : RatField A r →+* H)
  (iso : ∀ z, N.av (φ z) = Q.av z)

theorem input_visible (R : ℝ) (j : D.all.blocks) :
    D.rearVertices S j ⊆ {u | R • u ∈ FloorCopy.visible ((S.actual R).prod
      (Layout.atom a D.all.Inputs)) (Function.uncurry (fun z y => φ (D.seed ι (w := w) d z y)))
      (fun z => z.2 j)} := by
  rintro _ ⟨i,hi,rfl⟩
  refine ⟨fun z => z.1.1 j i,fun _ _ e => e.1.1 j i (by simp only [hi,zero_add]),?_⟩
  rintro ⟨z,y⟩ hy
  have hn : D.seed ι (w := w) d z y ≠ 0 := fun e => hy (by simp [Function.uncurry,e])
  have ey : y = D.inputAt d z := by
    by_contra h
    exact hn (by simp [seed,h])
  subst y
  have ht : D.all.table A z.1 ≠ 0 := fun he => hn (by simp [seed,full,body,he])
  exact congrArg (fun t : D.all.Space => t j i)
    (D.all.copies_of_nonzero (D.action d).origin z.1 ht)

theorem input_hull (R : ℝ) (j : D.all.blocks) (u : Plane)
    (hu : u ∈ convexHull ℝ (D.rearVertices S j)) :
    R • u ∈ convexHull ℝ (FloorCopy.visible ((S.actual R).prod (Layout.atom a D.all.Inputs))
      (Function.uncurry (fun z y => φ (D.seed ι (w := w) d z y))) (fun z => z.2 j)) := by
  let A₀ := FloorCopy.visible ((S.actual R).prod (Layout.atom a D.all.Inputs))
    (Function.uncurry (fun z y => φ (D.seed ι (w := w) d z y))) (fun z => z.2 j)
  have inc : D.rearVertices S j ⊆ {x | R • x ∈ convexHull ℝ A₀} :=
    fun _ hx => subset_convexHull ℝ A₀ (D.input_visible ι S a φ R j hx)
  have cv : Convex ℝ {x | R • x ∈ convexHull ℝ A₀} := by
    intro x hx y hy α β hα hβ hab
    change R • (α • x + β • y) ∈ convexHull ℝ A₀
    rw [smul_add,smul_comm R α,smul_comm R β]
    exact convex_convexHull ℝ A₀ hx hy hα hβ hab
  exact convexHull_min inc cv hu

def witnesses : Prop :=
  let src := D.labSources ι Q B hv hw N k φ iso
  let path := (D.test d S.positions).path
  ∀ {C F : Type} [Fintype C] [Fintype F] (pick : C → D.all.blocks) (verts : F → Plane),
    (∀ i j, verts i ∈ convexHull ℝ (D.rearVertices S (pick j))) →
    src.Witnessed N k a b ((D.action d).labelled S.positions).layout
      (fun z y => φ (D.seed ι (w := w) d z y)) path.fixed path.drift D.all.rate verts
      (E := fun j => D.all.labels (pick j)) (fun z j => z (pick j))

theorem witnesses_of_limit {c : ℝ}
    (ht : Tendsto (D.labNet ι Q B hv hw S a b N k φ iso []) atTop (𝓝 c)) :
    D.witnesses ι Q B hv hw S a b N k φ iso := by
  intro C F _ _ pick verts hh
  let src := D.labSources ι Q B hv hw N k φ iso
  let path := (D.test d S.positions).path
  let L := ((D.action d).labelled S.positions).layout
  let seed := fun z y => φ (D.seed ι (w := w) d z y)
  let fee := (src.asBlock a b (Lab.level N k)).deduction N.price
  have hn : seed ≠ 0 := Jet.Transfer.image_ne φ _ (D.seed_ne ι)
  have inside (z : D.all.Inputs) (j : src.I) : (src.signal z j).val ∈ N.S k := N.lift_mem _
  have layout (R : ℝ) : S.actual R = L.map (path.fixed + R • path.drift) :=
    (S.exact_layout 0 (D.zero_row d) R).symm
  intro Y _ _ shift R _ G _ A' f xs rs
  refine src.realize_witness N k a b L seed path.fixed path.drift D.all.rate verts
    (E := fun j => D.all.labels (pick j)) (fun z j => z (pick j)) hn inside ?_
    (c := c + fee) ?_ shift A' f xs rs
  · refine .of_forall fun R => ?_
    rw [← layout R]
    exact fun i j => D.input_hull ι S a φ R (pick j) (verts i) (hh i j)
  · refine (ht.add_const fee).congr' (.of_forall fun R => ?_)
    unfold labNet Jet.Queries.net Jet.Queries.charge Jet.Queries.path
    rw [layout,List.map_nil,List.sum_nil,sub_zero]
    change src.value N.price a b _ seed _ - fee - R * D.all.rate + fee = _
    ring

end FLT215.Windows

#print axioms FLT215.Windows.input_visible
#print axioms FLT215.Windows.input_hull
#print axioms FLT215.Windows.witnesses_of_limit
