import WindowPeel215

/-! Keep the precision, the actual draw and the full background fixed.
The corrected net price has a rear limit by convexity and the finite
comparison. No separate limit for an unbounded gross price is used. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear Filter Topology Set
open scoped Classical NumberField

namespace Tables
theorem bounded_passage {f g : ℝ → ℝ} {x lo hi : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hc : ConvexOn ℝ univ g)
    (h : ∀ᶠ R in atTop, f R - lo ≤ g R ∧ g R ≤ f R + hi) :
    Tendsto g atTop (𝓝 (limUnder atTop g)) ∧
      x - lo ≤ limUnder atTop g ∧ limUnder atTop g ≤ x + hi := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.and (hf.eventually (Icc_mem_nhds
    (show x-1 < x by linarith) (show x < x+1 by linarith))))
  have hc' : ConvexOn ℝ (Ioi 0) (fun R => g (M+R)) := by
    refine ⟨convex_Ioi _,?_⟩
    intro r _ s _ a b ha hb hab
    have e : M+(a • r+b • s) = a • (M+r)+b • (M+s) := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
    dsimp only
    rw [e]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
  obtain ⟨y,hy⟩ := rear_limit _ (x-1-lo) (x+1+hi) hc' (by
    intro r hr
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hM (M+r) (le_add_of_nonneg_right hr.le)
    exact ⟨(sub_le_sub h₃ le_rfl).trans h₁,h₂.trans (add_le_add h₄ le_rfl)⟩)
  have hg : Tendsto g atTop (𝓝 y) := by
    have hs : Tendsto (fun R : ℝ => R-M) atTop atTop := tendsto_atTop.2
      fun r => (eventually_ge_atTop (r+M)).mono fun _ e => le_sub_iff_add_le.mpr e
    refine (hy.comp hs).congr' (.of_forall fun R => ?_)
    simp
  rw [hg.limUnder_eq]
  exact ⟨hg,le_of_tendsto_of_tendsto (hf.sub_const lo) hg (h.mono fun _ e => e.1),
    le_of_tendsto_of_tendsto hg (hf.add_const hi) (h.mono fun _ e => e.2)⟩

theorem fixed_append {A X Y : Type} [Field A] [Finite X] [Finite Y]
    {v : AbsoluteValue A ℝ} (P : PlanePrice v) (L : Layout Plane X) (M : Layout Plane Y)
    (p q : Plane → Plane) (T : X × Y → A) :
    ConvexOn ℝ univ (fun R : ℝ => P.real ((L.map (p + R • q)).prod M) T) := by
  let N := (L.map (Sum.inl : Plane → Plane ⊕ Plane)).prod (M.map Sum.inr)
  let f (R : ℝ) : Plane ⊕ Plane → Plane := Sum.elim (p + R • q) id
  have eq (R : ℝ) : N.map (f R) = (L.map (p + R • q)).prod M := by
    unfold N
    rw [Layout.map_prod,← Layout.map_comp,← Layout.map_comp,
      show f R ∘ Sum.inr = id from rfl,Layout.map_id]
    rfl
  refine ⟨convex_univ,?_⟩
  intro r _ s _ a b ha hb hab
  have he : a • f r + b • f s = f (a • r + b • s) := by
    funext z
    cases z with
    | inl i =>
      change a • (p i + r • q i) + b • (p i + s • q i) = p i + (a*r+b*s) • q i
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,smul_smul,smul_smul,← add_smul]
    | inr i => change a • i + b • i = i; rw [← add_smul,hab,one_smul]
  have h := (P.convexOn_real N T).2 (mem_univ (f r)) (mem_univ (f s)) ha hb hab
  simpa only [he,eq] using h

end Tables

namespace Windows
variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {η : integers Q.price.ultra} {F : SectionData η}
  (h : (D.batch ι Q B hv hw).Covered F)
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (i : I) (a b : Plane)

theorem atFloor_nz : D.atFloor ι (w := w) i d ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp (D.rest_nz ι (w := w) (d := d) i)
  intro he
  apply hz
  simpa [atFloor,Function.curry,FloorCopy.tagged] using congrFun (congrFun he z) (D.inputAt d z)

def correctedNet (R : ℝ) :=
  let u := D.scalar ι (w := w) i
  (⨆ n, gross Q.price a b (S.actual R) (D.atFloor ι (w := w) i d) u η.val
    (D.chosen ι Q B hv hw h i) n) - R * D.all.rate - (⨆ n, zeroCost Q.price a b u η.val n)

theorem corrected_convex : ConvexOn ℝ univ (D.correctedNet ι Q B hv hw h S i a b) := by
  let u := D.scalar ι (w := w) i
  let Z := ⨆ n, zeroCost Q.price a b u η.val n
  let g (n : ℕ) (R : ℝ) := gross Q.price a b (S.actual R) (D.atFloor ι (w := w) i d) u η.val
    (D.chosen ι Q B hv hw h i) n
  have cv (n : ℕ) : ConvexOn ℝ univ (g n) := by
    let L := ((D.action d).labelled S.positions).layout
    let H := (D.test d S.positions).path
    have he (R) : S.actual R = L.map (H.fixed + R • H.drift) :=
      (S.exact_layout 0 (D.zero_row d) R).symm
    unfold g gross
    simp only [he]
    exact fixed_append _ _ _ _ _ _
  obtain ⟨hu,hs,_⟩ := D.local_entry ι Q B hv hw i
  have lim (R) : Tendsto (fun n => g n R) atTop (𝓝 (⨆ n, g n R)) :=
    (gross_limit Q.price a b (S.actual R) (D.atFloor ι (w := w) i d)
      (integers Q.price.ultra).subtype (fun x => x.property) hu hs η
      (F.lift ∘ D.residue ι Q B hv hw h i) (D.atFloor_nz ι i)).1
  refine ⟨convex_univ,?_⟩
  intro x hx y hy α β hα hβ he
  have e := le_of_tendsto_of_tendsto' (lim (α • x + β • y))
    (((lim x).const_mul α).add ((lim y).const_mul β)) (fun n => (cv n).2 hx hy hα hβ he)
  change (⨆ n, g n (α*x+β*y)) - (α*x+β*y)*D.all.rate - Z ≤
    α*((⨆ n, g n x)-x*D.all.rate-Z)+β*((⨆ n, g n y)-y*D.all.rate-Z)
  simp only [smul_eq_mul] at e
  linarith only [e,congrArg (fun t => t*Z) he]

local instance : DecidableEq Plane := fun _ _ => Classical.propDecidable _

theorem corrected_passage (hη : 0 < Q.av η.val)
    (ha : ∀ᶠ R in atTop, D.Reaches S R a) (hb : S.rows.map S.rowsAt = Layout.atom b (Row I d))
    (allowed : ∀ i : I, (privateVars i).Allowed (w ∘ ι)) :
    let u := D.scalar ι (w := w) i
    let Δ := (D.test d S.positions).path.value P d (w ∘ ι)
    let g := D.correctedNet ι Q B hv hw h S i a b
    Tendsto g atTop (𝓝 (limUnder atTop g)) ∧
      Δ - geometric (Flat.width {a,b}) (Q.av (u * η.val)) ≤ limUnder atTop g ∧
      limUnder atTop g ≤ Δ + geometric (Flat.width {a,b}) (Q.av u ^ (d+1)) := by
  let V := D.test d S.positions
  have hl (f : Plane → Plane) : V.table.HasLimit P d f (w ∘ ι) :=
    ((polynomial_spec P hv (V.table.place f).sites_nonempty (V.table.place f).cover
      V.nz V.deg).2.2.1 (w ∘ ι)).tendsto
  have ht := V.path.tends P V.nz V.deg (V.valid (D.admissible d S.positions allowed)) hl
  apply bounded_passage ht (D.corrected_convex ι Q B hv hw h S i a b)
  filter_upwards [ha] with R hR
  have e := D.compare_row ι Q B hv hw h a b (S.actual R) (D.atFloor ι (w := w) i d) i
    (D.atFloor_nz ι i) hη (R * D.all.rate) d
  dsimp only at e
  rw [D.peel ι Q B S R i a b hR hb] at e
  exact e

end Windows
end FLT215

#print axioms FLT215.Tables.bounded_passage
#print axioms FLT215.Tables.fixed_append
#print axioms FLT215.Windows.atFloor_nz
#print axioms FLT215.Windows.corrected_convex
#print axioms FLT215.Windows.corrected_passage
