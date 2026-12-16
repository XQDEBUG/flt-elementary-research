import WitnessChange215

/-! The zero-input reading has its own independent summation variable.
Its fee is computed on that variable alone, including the rear copies. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Filter Topology
open scoped Classical

variable {V Z Y K I J W X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} (D : Queries hv Z) (F : Queries hv Y)

def blank (hv : IsNonarchimedean v) (Y : Type) : Queries hv Y := ⟨Empty,Empty.elim⟩

private def step (A B : Type) : Option (A ⊕ B) ≃ (A ⊕ Option B) where
  toFun
    | none => .inr none
    | some (.inl i) => .inl i
    | some (.inr j) => .inr (some j)
  invFun
    | .inl i => some (.inl i)
    | .inr none => none
    | .inr (some j) => some (.inr j)
  left_inv := by rintro (_|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|_)) <;> rfl

theorem same_fresh (ys : List (Request hv Y)) :
    ((D.along Prod.fst).extend (ys.map (Request.along Prod.snd))).Same
      (D.fresh ((blank hv Y).extend ys)) := by
  induction ys with
  | nil =>
    let e : D.I ≃ (D.I ⊕ Empty) := ⟨Sum.inl,Sum.elim id Empty.elim,fun _ => rfl,
      by rintro (i|j); rfl; exact j.elim⟩
    exact ⟨e,fun _ => rfl⟩
  | cons y ys ih =>
    let H := (blank hv Y).extend ys
    obtain ⟨e,he⟩ := same_push _ _ (y.along Prod.snd) ih
    refine ⟨e.trans (step D.I H.I),fun i => (he i).trans ?_⟩
    change ((D.fresh H).push (y.along Prod.snd)).col (e i) =
      (D.fresh (H.push y)).col (step D.I H.I (e i))
    generalize e i = x
    rcases x with _|(_|_) <;> rfl

variable [Finite V] [Finite Z] [Finite Y] (η : integers hv) (P : PlanePrice v) (a b : Plane)
  (L : Layout Plane V) (T : V → Z → K)

theorem split_zero [Finite X] (M : Layout Plane X) (U : X → Y → K)
    (hT : T ≠ 0) (hU : U ≠ 0) (ys : List (Request hv Y)) :
    (D.along Prod.fst).net η P a b (L.prod M) (cross T U) (ys.map (Request.along Prod.snd)) =
      D.value P a b L T η + (blank hv Y).net η P a b M U ys := by
  unfold net
  rw [value_same _ _ _ _ _ _ _ _ (cross_ne T U hT hU) (D.same_fresh ys),
    fresh_value _ _ _ _ _ _ _ _ _ _ hT hU,add_sub_assoc,charge,charge,List.map_map]
  rfl

variable [Fintype I] [Fintype J] {E : J → Type} [∀ j, Finite (E j)]
  (p : I → Plane) (g : Z → ∀ j, E j) (h : (∀ j, E j) → Equiv.Perm Y)

theorem witness_zero [Nonempty Y] (hT : T ≠ 0) (ha : accessible a L T p g)
    (r : W → Request hv Z) (s : W → Y → integers hv) (t : W → Z × Y → integers hv)
    (is : List W) (hs : ∀ i ∈ is, D.Supplies η (r i))
    (he : ∀ i ∈ is, ∀ z y, η ∣ t i (z,h (g z) y) - (s i y + (r i).signal z)) :
    let M := Layout.shared p Y
    let U := copies I K (Y := Y)
    let fee := (blank hv Y).net η P a b M U (is.map fun i => ask (r i) (s i))
    (D.along Prod.fst).net η P a b (L.prod M) (cross T U) (is.map fun i => ask (r i) (t i)) -
      D.value P a b L T η - fee = 0 := by
  intro M U fee
  have h₁ := D.witness_change η P a b L T p g h hT ha r (fun i => s i ∘ Prod.snd) t is hs he
  have h₂ := D.split_zero η P a b L T M U hT copies_ne (is.map fun i => ask (r i) (s i))
  rw [List.map_map] at h₂
  have h₃ : (D.along Prod.fst).net η P a b (L.prod M) (cross T U)
      (is.map fun i => ask (r i) (t i)) = D.value P a b L T η + fee := h₁.trans h₂
  rw [h₃,add_sub_cancel_left,sub_self]

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.same_fresh
#print axioms FLT215.PowerShear.Jet.Queries.split_zero
#print axioms FLT215.PowerShear.Jet.Queries.witness_zero
