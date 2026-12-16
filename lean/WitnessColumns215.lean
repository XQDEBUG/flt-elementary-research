import FreshWitness215
import WitnessHull215

/-! Reindex a fresh summation variable and all its rear copies while
leaving every old coefficient in place. The hull condition is imposed
on the original support, independently of the degree and the queries. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite FloorCopy Filter Topology
open scoped Classical

variable {V Z Y K I J : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} [Fintype I] [Fintype J] {E : J → Type}
  [∀ j, Finite (E j)] [Finite V] [Finite Z] [Finite Y]
  (P : PlanePrice v) (a b : Plane) (L : Layout Plane V) (T : V → Z → K)
  (p : I → Plane) (g : Z → ∀ j, E j) (h : (∀ j, E j) → Equiv.Perm Y)
  (D : Queries hv (Z × Y)) (η : integers hv)

def copies (I : Type) (K : Type) [Field K] (w : I → Y) (y : Y) : K :=
  if ∀ i, w i = y then 1 else 0

theorem copies_ne [Nonempty Y] : copies (Y := Y) I K ≠ 0 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  intro hh
  simpa [copies] using congrFun (congrFun hh (fun _ => y)) y

def accessible := ∀ i j, p i ∈ convexHull ℝ
  (visible (L.prod (Layout.atom a Z)) (Function.uncurry T) (fun z => g z.2 j))

def fibre (z : Z × Y) : Z × Y := (z.1,h (g z.1) z.2)

private abbrev Space (V Z Y B : Type) (n : ℕ) := V × Cube B n × (Z × Y) × Cube B n

private def flat (I B : Type) (n : ℕ) :
    ((V × (I → Y)) × Cube B n × (Z × Y) × Cube B n) ≃ Space V Z Y B n × (I → Y) where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def body (I : Type) (n : ℕ) (z : Space V Z Y D.I n × (I → Y)) :=
  array (cross T (copies I K)) (jets (integers hv).subtype η D.u D.signal) n
    ((z.1.1,z.2),z.1.2)

private theorem packed (n : ℕ) :
    cost P a b (L.prod (Layout.shared p Y)) (cross T (copies I K))
      (jets (integers hv).subtype η D.u D.signal) n =
    P.val ((L.prod (grid a b D.I (Z × Y) n)).prod (Layout.shared p Y)) (body T D η I n) := by
  exact P.val_equiv (flat I D.I n) (fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,e.1.2⟩) (fun _ => rfl)

private theorem seen_body (ha : accessible a L T p g) (n : ℕ) (i : I) (j : J) :
    p i ∈ convexHull ℝ (visible ((L.prod (grid a b D.I (Z × Y) n)).prod (Layout.shared p Y))
      (body T D η I n) (fun z => g z.1.2.2.1.1 j)) := by
  refine convexHull_mono ?_ (ha i j)
  rintro s ⟨q,hq,he⟩
  refine ⟨fun z => q (z.1.1,z.1.2.2.1.1),?_,fun z hz => he (z.1.1,z.1.2.2.1.1) ?_⟩
  · intro x y hxy
    exact hq (x.1.1,x.1.2.2.1.1) (y.1.1,y.1.2.2.1.1) ⟨hxy.1.1,fun e => congrArg (fun t : (Z × Y) × Cube D.I n => t.1.1)
      (hxy.1.2.2 e)⟩
  · intro e
    change T z.1.1 z.1.2.2.1.1 = 0 at e
    exact hz (by simp only [body,array,cross,e,zero_mul])

private def turn (V B : Type) (n : ℕ) : Equiv.Perm (Space V Z Y B n) where
  toFun z := (z.1,z.2.1,fibre g h z.2.2.1,z.2.2.2)
  invFun z := (z.1,z.2.1,(z.2.2.1.1,(h (g z.2.2.1.1)).symm z.2.2.1.2),z.2.2.2)
  left_inv _ := by simp [fibre]
  right_inv _ := by simp [fibre]

theorem fibre_cost (ha : accessible a L T p g) (n : ℕ) :
    let F := D.along (fibre g h)
    let U := cross T (copies I K (Y := Y))
    let M := L.prod (Layout.shared p Y)
    cost P a b M U (jets (integers hv).subtype η F.u F.signal) n =
      cost P a b M U (jets (integers hv).subtype η D.u D.signal) n := by
  intro F U M
  rw [packed,packed]
  refine reindex_sites P (L.prod (grid a b D.I (Z × Y) n)) p
    (fun z => g z.2.2.1.1) _ _ (turn g h V D.I n) ?_ (fun _ => rfl) h ?_ ?_
  · intro s x y e
    exact ⟨e.1,e.2.1,fun ha => congrArg (Prod.map (fibre g h) id) (e.2.2 ha)⟩
  · rintro ⟨t,k,⟨z,y⟩,l⟩ w
    have eq : copies I K (fun i => h (g z) (w i)) (h (g z) y) = copies I K w y := by
      simp [copies]
    change (T t z * copies I K w y) * _ =
      (T t z * copies I K (fun i => h (g z) (w i)) (h (g z) y)) * _
    rw [eq]
    rfl
  · intro H hH i j
    rcases Set.mem_insert_iff.mp hH with rfl|hr
    · exact seen_body a b L T p g F η ha n i j
    · rw [Set.mem_singleton_iff.mp hr]
      exact seen_body a b L T p g D η ha n i j

theorem fibre_value [Nonempty Y] (hT : T ≠ 0) (ha : accessible a L T p g) :
    (D.along (fibre g h)).value P a b (L.prod (Layout.shared p Y)) (cross T (copies I K)) η =
      D.value P a b (L.prod (Layout.shared p Y)) (cross T (copies I K)) η := by
  have hn := cross_ne T (copies I K (Y := Y)) hT copies_ne
  have ht (Q : Queries hv (Z × Y)) := (uniform_levels P a b (L.prod (Layout.shared p Y)) _
    Q.u η Q.signal hn (fun i => (Q.col i).pos) (fun i => (Q.col i).small)).1
  refine tendsto_nhds_unique ((ht (D.along (fibre g h))).congr' (.of_forall fun n => ?_)) (ht D)
  have he := fibre_cost P a b L T p g h D η ha n
  dsimp only at he
  rw [level_eq _ _ _ _ _ _ _ _ hn,level_eq _ _ _ _ _ _ _ _ hn,WithBot.coe_eq_coe] at he
  exact he

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.fibre_cost
#print axioms FLT215.PowerShear.Jet.Queries.fibre_value
