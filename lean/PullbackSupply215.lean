import RetainedBatch215

/-! A supply certificate is a polynomial on the old coordinates. It
continues to work on every new assignment above them, with arbitrary
additional records. No hypothesis on the fibres of the map is needed. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision MvPolynomial
open scoped Classical

variable {Y Z X V S K : Type} [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} {W : Finset S → ℝ}

def Request.along (q : Z → Y) (r : Request hv Y) : Request hv Z :=
  ⟨r.weight,r.pos,r.small,r.signal ∘ q⟩

namespace Queries
variable (D : Queries hv Y) (q : Z → Y) (η : integers hv) (r : Request hv Y)

def along : Queries hv Z := ⟨D.I,Request.along q ∘ D.col⟩

theorem along_comp (p : X → Z) : (D.along q).along p = D.along (q ∘ p) := rfl

theorem along_supplies (hr : D.Supplies η r) : (D.along q).Supplies η (r.along q) := by
  obtain ⟨f,hf,h⟩ := hr
  exact ⟨f,hf,fun z => h (q z)⟩

theorem along_extend (xs : List (Request hv Y)) :
    (D.extend xs).along q = (D.along q).extend (xs.map (Request.along q)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons]
    change ((D.extend xs).push x).along q = ((D.along q).extend _).push _
    rw [← ih]
    unfold along push
    congr 1
    funext i
    cases i <;> rfl

theorem supplies_column (j : D.I) : D.Supplies η (D.col j) := by
  refine ⟨X j,?_,fun y => ?_⟩
  · intro m hm
    rw [support_X,Finset.mem_singleton] at hm
    subst m
    rw [coeff_X_same,Finset.prod_eq_single j]
    · simp [u]
    · intro i _ hi
      simp [Finsupp.single_apply,hi,Ne.symm hi]
    · simp
  · simp [signal]

variable [Finite V] [Finite Z] (P : Price W v) (a b : S) (L : Layout S V)
  (T : V → Z → K) (hT : T ≠ 0)

include hT in
theorem pull_free (hr : D.Supplies η r) (xs ys : List (Request hv Z)) :
    (D.along q).net η P a b L T (xs ++ r.along q :: ys) =
      (D.along q).net η P a b L T (xs ++ ys) := by
  have h := (D.along q).net_append η P a b L T hT ys [r.along q] xs (by
    simp only [List.mem_singleton,forall_eq]
    exact (D.along q).supplies_extend η _ (D.along_supplies q η r hr) ys)
  rw [(D.along q).net_perm η P a b L T hT
    (List.Perm.append_right ys (List.perm_append_comm (l₁ := [r.along q]) (l₂ := xs)))] at h
  simpa only [List.append_assoc,List.singleton_append] using h

include hT in
theorem pull_directed (xs ys : List (Request hv Y)) (zs : List (Request hv Z))
    (h : ∀ r ∈ ys, (D.extend xs).Supplies η r) :
    (D.along q).net η P a b L T (zs ++ ys.map (Request.along q)) ≤
      (D.along q).net η P a b L T (zs ++ xs.map (Request.along q)) := by
  apply net_le_of_supplies _ _ _ _ _ _ _ hT
  intro t ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  rw [← along_extend]
  exact (D.extend xs).along_supplies q η f (h f hf)

include hT in
theorem pull_shear (hr : D.Supplies η r) (xs : List (Request hv Z))
    (g g' : Z → integers hv) (hs : ∀ z, η ∣ g' z - (g z + r.signal (q z))) :
    let ask := fun u => Request.mk r.weight r.pos r.small u
    (D.along q).net η P a b L T (ask g' :: xs) =
      (D.along q).net η P a b L T (ask g :: xs) := by
  intro ask
  let G := (D.along q).extend xs
  obtain ⟨f,hf,h⟩ := (D.along q).supplies_extend η _ (D.along_supplies q η r hr) xs
  have hq (z : Z) : η ∣ g' z - (g z + eval (G.signal z) f) := by
    have he : η ∣ r.signal (q z) - eval (G.signal z) f := h z
    convert dvd_add (hs z) he using 1
    abel
  have eq := retained_limit P a b L T G.u η G.signal hT (fun j => (G.col j).pos)
    (fun j => (G.col j).small) r.weight r.pos r.small g g' f hf hq
  change (G.push (ask g')).value P a b L T η - _ = (G.push (ask g)).value P a b L T η - _
  rw [value_push,value_push]
  exact congrArg (fun x => x - charge η P a b (ask g :: xs)) eq

end Queries
end FLT215.PowerShear.Jet

#print axioms FLT215.PowerShear.Jet.Queries.along_comp
#print axioms FLT215.PowerShear.Jet.Queries.along_supplies
#print axioms FLT215.PowerShear.Jet.Queries.along_extend
#print axioms FLT215.PowerShear.Jet.Queries.supplies_column
#print axioms FLT215.PowerShear.Jet.Queries.pull_free
#print axioms FLT215.PowerShear.Jet.Queries.pull_directed
#print axioms FLT215.PowerShear.Jet.Queries.pull_shear
