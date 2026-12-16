import FloorCopy215
import RawColumn215
import RecordedNorm215

/-! Recover the price of a raw power column from a tensor with no
explicit input at the floor. Each original coordinate may be recorded
on its own set of sites. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FloorCopy
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables PowerShear
open scoped Classical

variable {K X E : Type} [Field K] {v : AbsoluteValue K ℝ} (P : PlanePrice v)
  [Finite X] [Finite E] (a b : Plane) (L : Layout Plane X) (T : X → K) (f : X → E)
  (u : K) (l : E → K) (k : ℕ)

def raw (z : X × Idx k) := T z.1 * (u * l (f z.1)) ^ z.2.val

theorem raw_tag :
    gross P a b L (Function.curry (tagged T f)) u 0 l k =
      P.real ((L.prod (Layout.atom b (Idx k))).prod (Layout.atom a E))
        (tagged (raw T f u l k) (fun z => f z.1)) := by
  let N := L.prod (layout a b E k)
  let M := (L.prod (Layout.atom b (Idx k))).prod (Layout.atom a E)
  let F := column (Function.curry (tagged T f)) u 0 l k
  let G := tagged (raw T f u l k) (fun z => f z.1)
  have h₁ : P.val N F ≤ P.val M G := by
    refine P.val_le_of_pull_mul (f := fun z => ((z.1,z.2.1),z.2.2.1))
      (g := fun z => if z.2.2.2 = 0 then 1 else 0) ?_ ?_ ?_ ?_
    · intro p x y h
      exact ⟨⟨h.1,h.2.1⟩,fun e => congrArg Prod.fst (h.2.2 e)⟩
    · apply Layout.At.pure (s := a)
      intro x y h
      dsimp only
      rw [h.2.2 rfl]
    · intro z
      split <;> simp
    · rintro ⟨x,i,e,j⟩
      by_cases he : e = f x <;> by_cases hj : j = 0 <;>
        simp [F,G,Function.curry,column,tagged,raw,row_raw,he,hj,Fin.val_eq_zero_iff]
  have h₂ : P.val M G ≤ P.val N F := by
    refine P.val_le_of_pull (f := fun z => (z.1.1,z.1.2,z.2,0)) ?_ ?_
    · intro p x y h
      exact ⟨h.1.1,h.1.2,fun e => Prod.ext (h.2 e) rfl⟩
    · rintro ⟨⟨x,i⟩,e⟩
      by_cases he : e = f x <;> simp [F,G,Function.curry,column,tagged,raw,row_raw,he]
  exact congrArg (fun x : WithBot ℝ => x.unbotD 0) (le_antisymm h₁ h₂)

variable (W : RearWord) (o : ∀ j, W.copies j) (q : X → W.Space)
  (loc : ∀ j, W.copies j → Plane)

theorem recorded_raw (hL : ∀ j t, L.At (loc j t) (fun x => q x j t))
    (hT : ∀ x, T x ≠ 0 → W.table K (q x) ≠ 0)
    (ha : ∀ j, a ∈ convexHull ℝ (Set.range (loc j))) (l : W.Inputs → K) :
    let g := W.read o ∘ q
    gross P a b L (Function.curry (tagged T g)) u 0 l k =
      P.real (L.prod (Layout.atom b (Idx k))) (raw T g u l k) := by
  intro g
  rw [raw_tag]
  have e := copy_all P (L.prod (Layout.atom b (Idx k))) (raw T g u l k)
    (fun z => g z.1) (a := a) (fun j => convexHull_mono (s := Set.range (loc j)) (by
      rintro _ ⟨t,rfl⟩
      refine ⟨fun z => q z.1 j t,fun _ _ h => hL _ _ _ _ h.1,?_⟩
      intro z hz
      have ht : T z.1 ≠ 0 := left_ne_zero_of_mul hz
      exact congrArg (fun y : W.Space => y j t) (W.copies_of_nonzero o _ (hT _ ht))) (ha j))
  exact congrArg (fun x : WithBot ℝ => x.unbotD 0) e

theorem vertical (e : Plane) (s t r : ℝ) (hst : s ≤ t) (hrs : r ≤ s) (S : Set Plane)
    (ht : t • e ∈ S) (hr : r • e ∈ S) : s • e ∈ convexHull ℝ S := by
  rcases hrs.eq_or_lt with h | h
  · exact h ▸ subset_convexHull ℝ S hr
  have hrt := h.trans_le hst
  have hp := sub_pos.mpr hrt
  have hw : (t-s)/(t-r) + (s-r)/(t-r) = 1 := by
    rw [← add_div,sub_add_sub_cancel,div_self hp.ne']
  have he : (t-s)/(t-r) * r + (s-r)/(t-r) * t = s := by field_simp; ring
  have hc := convex_convexHull ℝ S (subset_convexHull ℝ S hr) (subset_convexHull ℝ S ht)
    (div_nonneg (sub_nonneg.mpr hst) hp.le) (div_nonneg (sub_nonneg.mpr hrs) hp.le) hw
  rwa [smul_smul,smul_smul,← add_smul,he] at hc

end FLT215.FloorCopy

#print axioms FLT215.FloorCopy.raw_tag
#print axioms FLT215.FloorCopy.recorded_raw
#print axioms FLT215.FloorCopy.vertical
