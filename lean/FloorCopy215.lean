import Placement215

/-! Add a copy inside the convex hull of existing locations. On each
nonzero entry, the label need only agree with a local coordinate. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FloorCopy
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X E : Type} [Field K] {v : AbsoluteValue K ℝ} (P : PlanePrice v)
  [Finite X] [Finite E] (L : Layout Plane X) (T : X → K) (f : X → E)

def tagged (z : X × E) : K := if z.2 = f z.1 then T z.1 else 0

def visible : Set Plane := {p | ∃ g : X → E, L.At p g ∧ ∀ x, T x ≠ 0 → f x = g x}

theorem erase (a : Plane) :
    P.val L T ≤ P.val (L.prod (Layout.atom a E)) (tagged T f) := by
  let _ := Fintype.ofFinite E
  have h := P.val_contract_le L (Layout.atom a E) (tagged T f)
  simpa [tagged] using h

theorem copy_at {a : Plane} (ha : a ∈ visible L T f) :
    P.val (L.prod (Layout.atom a E)) (tagged T f) ≤ P.val L T := by
  obtain ⟨g,hg,he⟩ := ha
  refine P.val_le_of_pull_mul (L.local_fst _) (g := fun z => if z.2 = g z.1 then 1 else 0) ?_ ?_ ?_
  · apply Layout.At.pure (s := a)
    intro x y h
    dsimp only
    rw [hg _ _ h.1,h.2 rfl]
  · intro z
    split <;> simp
  · rintro ⟨x,e⟩
    by_cases h : T x = 0
    · simp [tagged,h]
    · by_cases e' : e = g x <;> simp [tagged,he x h,e']

theorem convex_copy : Convex ℝ {a | P.real (L.prod (Layout.atom a E)) (tagged T f) ≤ P.real L T} := by
  let N := (L.map (@some Plane)).prod (Layout.atom none E)
  let place (a : Plane) : Option Plane → Plane := fun i => i.getD a
  have eq (a) : N.map (place a) = L.prod (Layout.atom a E) := by
    unfold N
    rw [Layout.map_prod,← Layout.map_comp,Layout.map_atom,
      show place a ∘ some = id from rfl,Layout.map_id]
    rfl
  intro x hx y hy a b ha hb hab
  have h := (P.convexOn_real N (tagged T f)).2 (Set.mem_univ (place x))
    (Set.mem_univ (place y)) ha hb hab
  have e : a • place x + b • place y = place (a • x + b • y) := by
    funext i
    cases i with
    | none => rfl
    | some z => change a • z + b • z = z; rw [← add_smul,hab,one_smul]
  simp only [e,eq,smul_eq_mul] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans_eq
    (by rw [← add_mul,hab,one_mul]))

theorem copy_hull {a : Plane} (ha : a ∈ convexHull ℝ (visible L T f)) :
    P.val (L.prod (Layout.atom a E)) (tagged T f) = P.val L T := by
  by_cases h : T = 0
  · subst T
    simp [show tagged (0 : X → K) f = 0 by ext; simp [tagged]]
  have hh : visible L T f ⊆ {b | P.real (L.prod (Layout.atom b E)) (tagged T f) ≤ P.real L T} := by
    intro b hb
    have e := le_antisymm (copy_at P L T f hb) (erase P L T f b)
    exact le_of_eq (congrArg (fun x : WithBot ℝ => x.unbotD 0) e)
  have he := convexHull_min hh (convex_copy P L T f) ha
  refine le_antisymm ((P.val_le_real _ _).trans ?_) (erase P L T f a)
  rw [P.val_eq_real _ h,WithBot.coe_le_coe]
  exact he

variable {I : Type} [Fintype I] {Y : I → Type} [∀ i, Finite (Y i)]

theorem copy_all (g : X → ∀ i, Y i) {a : Plane}
    (ha : ∀ i, a ∈ convexHull ℝ (visible L T (fun x => g x i))) :
    P.val (L.prod (Layout.atom a (∀ i, Y i))) (tagged T g) = P.val L T := by
  let N := L.prod (Layout.atom a (∀ i, Y i))
  let F (s : Finset I) (z : X × (∀ i, Y i)) := if ∀ i ∈ s, z.2 i = g z.1 i then T z.1 else 0
  have bound (s : Finset I) : P.val N (F s) ≤ P.val L T := by
    induction s using Finset.induction_on with
    | empty => exact P.val_le_of_pull (L.local_fst _) (by intro z; simp [F])
    | @insert i s _ ih =>
      let f' (z : X × (∀ i, Y i)) := g z.1 i
      have inc : visible L T (fun x => g x i) ⊆ visible N (F s) f' := by
        rintro p ⟨k,hk,he⟩
        refine ⟨k ∘ Prod.fst,fun _ _ h => hk _ _ h.1,fun z hz => he _ ?_⟩
        intro e
        exact hz (by simp [F,e])
      have e := copy_hull P N (F s) f' (convexHull_mono inc (ha i))
      refine le_trans ?_ (e.le.trans ih)
      refine P.val_le_of_pull (f := fun z => (z,z.2 i)) ?_ ?_
      · intro p x y h
        exact ⟨h,fun hp => congrFun (h.2 hp) i⟩
      · intro z
        by_cases h : z.2 i = g z.1 i <;> simp [tagged,F,f',h]
  have e : tagged T g = F Finset.univ := by
    funext z
    simp [tagged,F,funext_iff]
  refine le_antisymm ?_ (erase P L T g a)
  rw [e]
  exact bound Finset.univ

end FLT215.FloorCopy

#print axioms FLT215.FloorCopy.erase
#print axioms FLT215.FloorCopy.copy_at
#print axioms FLT215.FloorCopy.convex_copy
#print axioms FLT215.FloorCopy.copy_hull
#print axioms FLT215.FloorCopy.copy_all
