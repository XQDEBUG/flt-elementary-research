import WindowRectangle215

/-! Correct all columns in a window test on the same input, at the same
precision. Subtract a single rear fee and the joint zero-input price. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear PowerShear.Rectangle Filter Topology
open scoped Classical NumberField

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
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)

def allGross (R : ℝ) := amount Q.price (fun _ => a) (fun _ => b) (D.baseSites S R a)
  (D.seeded ι (w := w) d) (D.scalar ι (w := w)) (fun _ => η.val) (D.chosen ι Q B hv hw h)

def allNet (R : ℝ) :=
  (⨆ n, D.allGross ι Q B hv hw h S a b R n) -
    (⨆ n, bill Q.price (fun _ => a) (fun _ => b) (D.scalar ι (w := w)) (fun _ => η.val) n) -
    R * D.all.rate

theorem all_convex : ConvexOn ℝ Set.univ (D.allNet ι Q B hv hw h S a b) := by
  let g := D.allGross ι Q B hv hw h S a b
  let Z := ⨆ n, bill Q.price (fun _ => a) (fun _ => b) (D.scalar ι (w := w)) (fun _ => η.val) n
  have cv (n : I → ℕ) : ConvexOn ℝ Set.univ (fun R => g R n) := by
    let L := ((D.action d).labelled S.positions).layout
    let H := (D.test d S.positions).path
    have hh (R) : S.actual R = L.map (H.fixed + R • H.drift) :=
      (S.exact_layout 0 (D.zero_row d) R).symm
    let M := Layout.atom a D.all.Inputs
    let N := sites (fun _ => a) (fun _ => b) (fun _ : I => D.all.Inputs) n
    let T₁ := Rectangle.table (D.seeded ι (w := w) d) (D.scalar ι (w := w))
      (fun _ => η.val) (D.chosen ι Q B hv hw h) n
    let U₁ := T₁ ∘ (Equiv.prodAssoc (D.Format d) D.all.Inputs (Rows (fun _ => D.all.Inputs) n)).symm
    have e (R : ℝ) : g R n = Q.price.real ((L.map (H.fixed + R • H.drift)).prod (M.prod N)) U₁ := by
      rw [← hh]
      unfold g allGross amount FlexPrice.real
      apply congrArg (fun x : WithBot ℝ => x.unbotD 0)
      exact Q.price.val_equiv (Equiv.prodAssoc ..) (fun _ _ _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩) (fun _ => rfl)
    simp only [e]
    exact fixed_append _ _ _ _ _ _
  have hloc := D.local_entry ι Q B hv hw
  have lim (R) : Tendsto (g R) atTop (𝓝 (⨆ n, g R n)) :=
    (amount_limit Q.price (fun _ => a) (fun _ => b) (D.baseSites S R a)
      (D.seeded ι (w := w) d) (D.scalar ι (w := w)) (integers Q.price.ultra).subtype (fun _ => η)
      (fun i => F.lift ∘ D.residue ι Q B hv hw h i) (fun x => x.property)
      (fun i => (hloc i).1) (fun i => (hloc i).2.1) (D.seeded_ne ι)).1
  refine ⟨convex_univ,?_⟩
  intro x hx y hy α β hα hβ he
  have e := le_of_tendsto_of_tendsto' (lim (α • x + β • y))
    (((lim x).const_mul α).add ((lim y).const_mul β)) (fun n => (cv n).2 hx hy hα hβ he)
  change (⨆ n, g (α*x+β*y) n) - Z - (α*x+β*y)*D.all.rate ≤
    α*((⨆ n, g x n)-Z-x*D.all.rate)+β*((⨆ n, g y n)-Z-y*D.all.rate)
  simp only [smul_eq_mul] at e
  linarith only [e,congrArg (fun t => t*Z) he]

theorem all_passage (hη : 0 < Q.av η.val)
    (ha : ∀ᶠ R in atTop, D.Reaches S R a) (hb : S.rows.map S.rowsAt = Layout.atom b (Row I d))
    (allowed : ∀ i : I, (privateVars i).Allowed (w ∘ ι)) :
    let u := D.scalar ι (w := w)
    let Δ := (D.test d S.positions).path.value P d (w ∘ ι)
    let g := D.allNet ι Q B hv hw h S a b
    Tendsto g atTop (𝓝 (limUnder atTop g)) ∧
      Δ - liftFee Flat.width Q.av (fun _ => a) (fun _ => b) u (fun _ => η.val) ≤ limUnder atTop g ∧
      limUnder atTop g ≤ Δ + fee Flat.width Q.av (fun _ => a) (fun _ => b) u (fun _ => d) := by
  let V := D.test d S.positions
  have hl (f : Plane → Plane) : V.table.HasLimit P d f (w ∘ ι) :=
    ((polynomial_spec P hv (V.table.place f).sites_nonempty (V.table.place f).cover
      V.nz V.deg).2.2.1 (w ∘ ι)).tendsto
  have ht := V.path.tends P V.nz V.deg (V.valid (D.admissible d S.positions allowed)) hl
  apply bounded_passage ht (D.all_convex ι Q B hv hw h S a b)
  filter_upwards [ha] with R hR
  have hloc := D.local_entry ι Q B hv hw
  let x := D.localLift ι Q B hv hw
  let y (i) := F.lift ∘ D.residue ι Q B hv hw h i
  have diff (i) (z : D.all.Inputs) : ∃ t, y i z = x i z + η * t := F.discrepancy rfl
  choose t hdiff using diff
  have e := full_compare Q.price (fun _ => a) (fun _ => b) (D.baseSites S R a)
    (D.seeded ι (w := w) d) (D.scalar ι (w := w)) (integers Q.price.ultra).subtype
    (fun z => z.property) (fun i => (hloc i).1) (fun i => (hloc i).2.1)
    (fun _ => η) (fun _ => hη) x y t hdiff (D.seeded_ne ι) (fun _ => d)
  have eq := D.peel_all ι Q B S R a b hR hb
  constructor
  · refine (sub_le_sub eq.ge le_rfl).trans ?_
    rw [sub_right_comm]
    exact sub_le_sub e.1 le_rfl
  · refine le_trans ?_ (add_le_add eq.le le_rfl)
    rw [sub_add_eq_add_sub]
    exact sub_le_sub e.2 le_rfl

end FLT215.Windows

#print axioms FLT215.Windows.all_convex
#print axioms FLT215.Windows.all_passage
