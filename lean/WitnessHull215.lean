import FloorCopy215

/-! A controlled permutation of the new rear letters. The controls are
read separately at each rear site, from hulls that can differ from one
old coordinate to the next. Nothing is assumed about their joint law. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FloorCopy
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I J Y : Type} [Field K] {v : AbsoluteValue K ℝ} (P : PlanePrice v)
  [Finite X] [Fintype I] [Fintype J] {E : J → Type} [∀ j, Finite (E j)]
  (L : Layout Plane X) (p : I → Plane) (g : X → ∀ j, E j)

def repeatAt (I : Type) (x : X) := fun _ : I => g x

theorem copy_sites (T : X → K)
    (h : ∀ i j, p i ∈ convexHull ℝ (visible L T (fun x => g x j))) :
    P.val (L.prod (Layout.shared p (∀ j, E j))) (tagged T (repeatAt g I)) = P.val L T := by
  let M := Layout.shared p (∀ j, E j)
  let N := L.prod M
  let F (s : Finset I) (z : X × (I → ∀ j, E j)) := if ∀ i ∈ s, z.2 i = g z.1 then T z.1 else 0
  have bound (s : Finset I) : P.val N (F s) ≤ P.val L T := by
    induction s using Finset.induction_on with
    | empty => exact P.val_le_of_pull (L.local_fst _) (by intro z; simp [F])
    | @insert i s _ ih =>
      have seen (j : J) : visible L T (fun x => g x j) ⊆
          visible N (F s) (fun z => g z.1 j) := by
        rintro a ⟨k,hk,he⟩
        refine ⟨k ∘ Prod.fst,fun _ _ e => hk _ _ e.1,fun z hz => he _ ?_⟩
        intro e
        exact hz (by simp [F,e])
      have e := copy_all P N (F s) (fun z => g z.1) (a := p i)
        (fun j => convexHull_mono (seen j) (h i j))
      refine le_trans ?_ (e.le.trans ih)
      refine P.val_le_of_pull (f := fun z => (z,z.2 i)) ?_ ?_
      · intro a x y hxy
        exact ⟨hxy,fun ha => hxy.2 i ha⟩
      · intro z
        by_cases hz : z.2 i = g z.1 <;> simp [F,tagged,hz]
  have he : tagged T (repeatAt g I) = F Finset.univ := by
    funext z
    simp [tagged,F,funext_iff,repeatAt]
  let _ := Fintype.ofFinite (I → ∀ j, E j)
  have er := P.val_contract_le L M (tagged T (repeatAt g I))
  rw [he]
  refine le_antisymm (bound _) ?_
  rw [← he]
  simpa [tagged] using er

variable [Finite Y] (B C : X × (I → Y) → K)

def controlled (σ : Equiv.Perm X) (h : (∀ j, E j) → Equiv.Perm Y) :
    Equiv.Perm ((X × (I → Y)) × (I → ∀ j, E j)) where
  toFun z := ((σ z.1.1,fun i => h (z.2 i) (z.1.2 i)),z.2)
  invFun z := ((σ.symm z.1.1,fun i => (h (z.2 i)).symm (z.1.2 i)),z.2)
  left_inv z := by simp
  right_inv z := by simp

theorem reindex_sites (σ : Equiv.Perm X) (hσ : L.Local L σ) (hg : ∀ x, g (σ x) = g x)
    (h : (∀ j, E j) → Equiv.Perm Y)
    (eq : ∀ x y, B (x,y) = C (σ x,fun i => h (g x) (y i)))
    (seen : ∀ T ∈ ({B,C} : Set (X × (I → Y) → K)), ∀ i j,
      p i ∈ convexHull ℝ (visible (L.prod (Layout.shared p Y)) T (fun z => g z.1 j))) :
    P.val (L.prod (Layout.shared p Y)) B = P.val (L.prod (Layout.shared p Y)) C := by
  let N := L.prod (Layout.shared p Y)
  rw [← copy_sites P N p (g ∘ Prod.fst) B (seen _ (by simp)),
    ← copy_sites P N p (g ∘ Prod.fst) C (seen _ (by simp))]
  refine P.val_equiv (controlled (I := I) σ h) ?_ ?_
  · intro a x y e
    refine ⟨⟨hσ a e.1.1,fun i ha => ?_⟩,e.2⟩
    exact congrArg₂ (fun u w => h u w) (e.2 i ha) (e.1.2 i ha)
  · rintro ⟨⟨x,y⟩,z⟩
    have he : controlled σ h ((x,y),z) = ((σ x,fun i => h (z i) (y i)),z) := rfl
    rw [he]
    unfold tagged repeatAt
    by_cases hz : z = fun _ => g x
    · subst z
      simp [hg,eq]
    · simp [hg,hz]

end FLT215.FloorCopy

#print axioms FLT215.FloorCopy.copy_sites
#print axioms FLT215.FloorCopy.reindex_sites
