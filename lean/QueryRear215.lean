import WindowBatch215

/-! A fixed floor label suffices for simultaneous passage of all finite
lists of corrected columns. The estimates are uniform in the rear distance. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet.Queries
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.GridFinite Tables.GridFinite.Precision Filter Topology
open scoped Classical

variable {Y V K : Type} [Finite V] [Finite Y] [Field K] {v : AbsoluteValue K ℝ}
  {hv : IsNonarchimedean v} (D E : Queries hv Y) (P : PlanePrice v) (a b : Plane)
  (L : Layout Plane V) (T : V → Y → K) (η : integers hv) (hT : T ≠ 0)

include hT in
theorem level_zero : levels P a b L T D.u η D.signal 0 =
    P.real (L.prod (Layout.atom a Y)) (Function.uncurry T) := by
  have hz (i : Idx 0) : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  have hc (k : Cube D.I 0) : k = 0 := funext fun i => Fin.ext (hz (k i))
  let e : (V × Cube D.I 0 × Y × Cube D.I 0) ≃ V × Y :=
    ⟨fun z => (z.1,z.2.2.1),fun z => (z.1,0,z.2,0),by
      rintro ⟨t,k,y,l⟩
      simp [hc k,hc l],fun _ => rfl⟩
  have he : (L.prod (grid a b D.I Y 0)).Local (L.prod (Layout.atom a Y)) e :=
    fun _ _ _ h => ⟨h.1,fun hp => congrArg Prod.fst (h.2.2 hp)⟩
  have hn : Function.uncurry T ≠ 0 := by
    intro hh
    exact hT (funext fun t => funext fun y => congrFun hh (t,y))
  rw [show (0 : D.I → ℕ) = fun _ => 0 from rfl,
    ← WithBot.coe_eq_coe (α := ℝ),← level_eq P a b L T D.u η D.signal hT 0,
    ← P.val_eq_real _ hn]
  refine P.val_equiv e he ?_
  rintro ⟨t,k,y,l⟩
  simp [array,entry,hz,row,e]

def cap := Rectangle.fee Flat.width v (fun _ => a) (fun _ => b) D.u 0

include hT in
theorem value_range :
    let base := P.real (L.prod (Layout.atom a Y)) (Function.uncurry T)
    0 ≤ D.value P a b L T η - base ∧ D.value P a b L T η - base ≤ D.cap a b := by
  intro base
  have hl := (Rectangle.amount_limit P (fun _ => a) (fun _ => b) (L.prod (Layout.atom a Y))
    (repeatLabel T) D.u (integers hv).subtype (fun _ => η) (fun i y => D.signal y i)
    (fun r => r.property) (fun i => (D.col i).pos) (fun i => (D.col i).small)
    (repeat_ne T hT)).2 0
  unfold base
  rw [← D.level_zero P a b L T η hT]
  exact hl

include hT in
theorem value_difference :
    D.value P a b L T η - D.cap a b ≤ E.value P a b L T η ∧
      E.value P a b L T η ≤ D.value P a b L T η + E.cap a b := by
  obtain ⟨h₁,h₂⟩ := D.value_range P a b L T η hT
  obtain ⟨h₃,h₄⟩ := E.value_range P a b L T η hT
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

variable (p q : Plane → Plane) (rate : ℝ)

def path (R : ℝ) := D.value P a b (L.map (p + R • q)) T η - R * rate

include hT in
theorem path_convex : ConvexOn ℝ Set.univ (D.path P a b L T η p q rate) := by
  let g (n : ℕ) (R : ℝ) := levels P a b (L.map (p + R • q)) T D.u η D.signal (fun _ => n)
  have cv (n : ℕ) : ConvexOn ℝ Set.univ (g n) := by
    let U := array T (jets (integers hv).subtype η D.u D.signal) n
    have he (R : ℝ) : g n R = P.real ((L.map (p + R • q)).prod (grid a b D.I Y n)) U := by
      have h := level_eq P a b (L.map (p + R • q)) T D.u η D.signal hT n
      unfold g FlexPrice.real
      unfold cost at h
      rw [show P.val _ U = _ from h]
      rfl
    rw [funext he]
    exact fixed_append _ _ _ _ _ _
  have ht (R : ℝ) : Tendsto (fun n => g n R) atTop
      (𝓝 (D.value P a b (L.map (p + R • q)) T η)) :=
    (uniform_levels _ _ _ _ _ _ _ _ hT (fun i => (D.col i).pos) (fun i => (D.col i).small)).1
  refine ⟨convex_univ,?_⟩
  intro x hx y hy α β hα hβ he
  have h := le_of_tendsto_of_tendsto' (ht (α • x + β • y))
    (((ht x).const_mul α).add ((ht y).const_mul β)) (fun n => (cv n).2 hx hy hα hβ he)
  simp only [path,smul_eq_mul] at h ⊢
  linarith only [h]

include hT in
theorem all_paths {z : ℝ} (ht : Tendsto (D.path P a b L T η p q rate) atTop (𝓝 z)) :
    let g := E.path P a b L T η p q rate
    Tendsto g atTop (𝓝 (limUnder atTop g)) ∧
      z - D.cap a b ≤ limUnder atTop g ∧ limUnder atTop g ≤ z + E.cap a b := by
  apply bounded_passage ht (E.path_convex P a b L T η hT p q rate)
  apply Eventually.of_forall
  intro R
  obtain ⟨h₁,h₂⟩ := D.value_difference E P a b (L.map (p + R • q)) T η hT
  unfold path
  constructor <;> linarith only [h₁,h₂]

end FLT215.PowerShear.Jet.Queries

#print axioms FLT215.PowerShear.Jet.Queries.level_zero
#print axioms FLT215.PowerShear.Jet.Queries.value_range
#print axioms FLT215.PowerShear.Jet.Queries.value_difference
#print axioms FLT215.PowerShear.Jet.Queries.path_convex
#print axioms FLT215.PowerShear.Jet.Queries.all_paths
