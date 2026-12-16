import WitnessMixed215

/-! Price the fresh rear labels directly. The extra assignment at the
floor moves a bounded distance from the origin, uniformly in the rear
parameter. The emission fee is subtracted at the same parameter. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.GridFinite Filter Topology
open scoped Classical

variable {I Y K : Type} [Fintype I] [Finite Y] [Nonempty Y] [Field K]
  {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  (P : PlanePrice v) (a b : Plane) (p : I → Plane) (η : integers hv)

def rearRate (Y : Type) := Flat.width (Finset.univ.image (addSlot p 0)) * Real.log (Nat.card Y)

theorem copies_origin (Y : Type) [Finite Y] [Nonempty Y] {R : ℝ} (hR : 0 < R) :
    P.real ((Layout.shared (fun i => R • p i) Y).prod (Layout.atom 0 Y))
      (Function.uncurry (copies I K)) = R * rearRate p Y := by
  let f := addSlot p 0
  let e : ((I → Y) × Y) ≃ (Option I → Y) :=
    ⟨fun z => addSlot z.1 z.2,fun z => (z ∘ some,z none),fun _ => rfl,by
      intro z; funext i; cases i <;> rfl⟩
  have eq : P.val ((Layout.shared (fun i => R • p i) Y).prod (Layout.atom 0 Y))
      (Function.uncurry (copies I K)) =
      P.val (Layout.shared (fun i => R • f i) Y) (shared (Option I) Y K) := by
    refine P.val_equiv e ?_ ?_
    · rintro s x y h (_|i) hs
      · exact h.2 (by simpa [f,addSlot] using hs)
      · exact h.1 i hs
    · rintro ⟨w,y⟩
      have iff : (∀ i j, addSlot w y i = addSlot w y j) ↔ ∀ i, w i = y := by
        constructor
        · exact fun h i => h (some i) none
        · intro h
          rintro (_|i) (_|j) <;> simp [addSlot,h]
      rw [show e (w,y) = addSlot w y from rfl]
      simp only [Function.uncurry,copies,shared,iff]
      by_cases hw : ∀ i, w i = y <;> simp [hw]
  have hd := Extension.Dilation.width_dilate hR (Finset.univ_nonempty.image f)
  rw [Finset.image_image] at hd
  unfold FlexPrice.real rearRate
  rw [eq,P.val_shared,← mul_assoc,← hd]
  rfl

def witnessNet (xs : List (Request hv Y)) (R : ℝ) :=
  (blank hv Y).net η P a b (Layout.shared (fun i => R • p i) Y) (copies I K) xs -
    R * rearRate p Y

theorem witness_tends (xs : List (Request hv Y)) :
    let f := witnessNet P a b p η xs
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  let D := (blank hv Y).extend xs
  let c := Flat.width {a,0} * Real.log (Nat.card Y)
  let L := Layout.shared p Y
  let U := copies I K (Y := Y)
  let path := D.path P a b L U η 0 id (rearRate p Y)
  have lay (R : ℝ) : L.map (0 + R • (id : Plane → Plane)) = Layout.shared (fun i => R • p i) Y := by
    simp [L,Layout.shared,Layout.map_pi,Layout.map_atom]
  have en : ∀ᶠ R : ℝ in atTop, (0 : ℝ) - c ≤ path R ∧ path R ≤ 0 + (c + D.cap a b) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
    have hm := P.move_leg (Layout.shared (fun i => R • p i) Y) (Function.uncurry U) a 0
    rw [copies_origin P p Y hr] at hm
    have he := D.value_range P a b (Layout.shared (fun i => R • p i) Y) U η copies_ne
    dsimp only at he
    unfold path Queries.path c
    rw [lay]
    obtain ⟨lb,ub⟩ := abs_le.mp hm
    constructor <;> linarith only [lb,ub,he.1,he.2]
  have ht := (bounded_passage (f := fun _ => (0 : ℝ)) tendsto_const_nhds
    (D.path_convex P a b L U η copies_ne 0 id (rearRate p Y)) en).1
  intro f
  have eq : f = fun R => path R - charge η P a b xs := by
    funext R
    unfold f witnessNet net path Queries.path
    rw [lay,sub_right_comm]
  rw [eq,(ht.sub_const _).limUnder_eq]
  exact ht.sub_const _

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.copies_origin
#print axioms FLT215.PowerShear.Jet.Queries.witness_tends
