import Placement215
import RearWord215
import PolynomialRear215

/-! Fixed planar records and moving rear copies. The origin maps at
distance one serve all distances, prices and admissible weights. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.GridFinite Filter Topology Set
open scoped Classical

namespace Tables.RearWord
variable (W : RearWord) {X A : Type} [Field A] {r : ℕ}

theorem dilate (R : ℝ) : (W.layout 1).map (R • ·) = W.layout R := by
  simp only [layout,Layout.shared,Layout.map_pi,Layout.map_atom,one_smul]

def scaled {L : Layout Plane X} {F : X → Poly A r} (g : Plane → Plane)
    (B : Origin (L.map g) (W.layout 1) F (W.table A)) (R : ℝ) :
    Origin (L.map (R • g)) (W.layout R) F (W.table A) where
  src := B.src
  sectionMap := B.sectionMap
  forward := by
    rw [← W.dilate R,show R • g = (R • ·) ∘ g from rfl,Layout.map_comp]
    exact B.forward.map _
  backward := by
    rw [← W.dilate R,show R • g = (R • ·) ∘ g from rfl,Layout.map_comp]
    exact B.backward.map _
  row := B.row
  at_zero := by
    rw [show R • g = (R • ·) ∘ g from rfl,Layout.map_comp]
    simpa only [smul_zero] using B.at_zero.map (R • ·)
  factor := B.factor
  recover := B.recover
end Tables.RearWord

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
  {ζ : A} {M : ℕ} [NeZero M] {r D : ℕ}

structure RearPath (F : LabelTable K ζ M X r) where
  fixed : Plane → Plane
  drift : Plane → Plane
  word : RearWord
  origin : Origin (F.layout.map drift) (word.layout 1) F.poly (word.table A)

namespace RearPath
variable {F : LabelTable K ζ M X r} (B : RearPath F)

def point (R : ℝ) : Plane → Plane := B.fixed + R • B.drift

def Valid (w : Fin r → ℝ) := ∀ x, IntegralRow w (B.origin.row x)

theorem affine (R S a b : ℝ) (hab : a + b = 1) :
    B.point (a * R + b * S) = a • B.point R + b • B.point S := by
  rw [point,point,point,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
    ← add_smul,hab,one_smul,add_smul]

variable [Finite X] {v : AbsoluteValue A ℝ} (P : PlanePrice v)

def net (D : ℕ) (w : Fin r → ℝ) (R : ℝ) := F.placed P D (B.point R) w - R * B.word.rate

def value (D : ℕ) (w : Fin r → ℝ) := limUnder atTop (B.net P D w)

theorem collapsed (D : ℕ) {w : Fin r → ℝ} (hw : B.Valid w) {R : ℝ} (hR : 0 < R) :
    F.placed P D (R • B.drift) w = R * B.word.rate :=
  B.word.collapsed P hR (B.word.scaled B.drift B.origin R) hw D

def radius := ∑ i ∈ F.layout.finite_supp.toFinset, ‖B.fixed i‖

theorem move (R : ℝ) (i : Plane) (hi : i ∈ F.layout.supp) :
    Flat.width {B.point R i,(R • B.drift) i} ≤ B.radius := by
  rw [Flat.Cap.width_pair,dist_eq_norm,point,Pi.add_apply,add_sub_cancel_right]
  exact Finset.single_le_sum (f := fun j => ‖B.fixed j‖) (fun _ _ => norm_nonneg _)
    (F.layout.finite_supp.mem_toFinset.mpr hi)

variable (hf : F.poly ≠ 0) (hd : Degree F.poly D) {w : Fin r → ℝ}
  (hw : B.Valid w) (hl : ∀ f, F.HasLimit P D f w)

include hf hd hw hl in
theorem bounded {R : ℝ} (hR : 0 < R) :
    |B.net P D w R| ≤ B.radius * Real.log (Nat.card X) := by
  unfold net
  rw [← B.collapsed P D hw hR]
  exact F.placed_move P hf hd _ _ w (B.move R) (hl _) (hl _)

include hf hd hl in
theorem convex : ConvexOn ℝ (Ioi 0) (B.net P D w) := by
  refine ⟨convex_Ioi _,?_⟩
  intro R _ S _ a b ha hb hab
  have hz : a • w + b • w = w := by rw [← add_smul,hab,one_smul]
  have hc := F.placed_between P hf hd (B.point R) (B.point S) w w ha hb hab (hl _) (hl _)
    (by rw [hz]; exact hl _)
  rw [hz,← B.affine R S a b hab] at hc
  simp only [net,smul_eq_mul]
  linarith only [hc]

include hf hd hw hl in
theorem decreasing : AntitoneOn (B.net P D w) (Ioi 0) :=
  decreasing_of_upper _ (B.convex P hf hd hl) ⟨_,fun _ hR => (abs_le.mp (B.bounded P hf hd hw hl hR)).2⟩

include hf hd hw hl in
theorem tends : Tendsto (B.net P D w) atTop (𝓝 (B.value P D w)) := by
  obtain ⟨x,hx⟩ := rear_limit _ _ _ (B.convex P hf hd hl)
    (fun _ hR => abs_le.mp (B.bounded P hf hd hw hl hR))
  unfold value
  rwa [hx.limUnder_eq]

end RearPath
end FLT215

#print axioms FLT215.Tables.RearWord.scaled
#print axioms FLT215.RearPath.collapsed
#print axioms FLT215.RearPath.bounded
#print axioms FLT215.RearPath.convex
#print axioms FLT215.RearPath.decreasing
#print axioms FLT215.RearPath.tends
