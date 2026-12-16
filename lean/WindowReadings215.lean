import QueryRear215

/-! Limit readings for the whole family above one corrected window.
The base bill and the rear rate stay fixed when the list is enlarged. -/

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

local notation "Req" => Jet.Request Q.price.ultra D.all.Inputs

def rear (xs : List Req) := limUnder atTop (D.batchNet ι Q B hv hw h S a b xs)

variable (ht : Tendsto (D.allNet ι Q B hv hw h S a b) atTop
  (𝓝 (limUnder atTop (D.allNet ι Q B hv hw h S a b))))

include ht in
theorem tends_batch (xs : List Req) : Tendsto (D.batchNet ι Q B hv hw h S a b xs)
    atTop (𝓝 (D.rear ι Q B hv hw h S a b xs)) := by
  let src := D.sources ι Q B hv hw h
  let L := ((D.action d).labelled S.positions).layout
  let H := (D.test d S.positions).path
  let T₀ := D.seed ι (w := w) d
  let path := fun (ys : List Req) => (src.extend ys).path Q.price a b L T₀ η
    H.fixed H.drift D.all.rate
  let Z := ⨆ n, bill Q.price (fun _ => a) (fun _ => b) (D.scalar ι (w := w)) (fun _ => η.val) n
  let fee := fun ys : List Req => Jet.Queries.charge η Q.price a b ys + Z
  have hp (ys : List Req) (R : ℝ) : D.batchNet ι Q B hv hw h S a b ys R = path ys R - fee ys := by
    have hh : S.actual R = L.map (H.fixed + R • H.drift) :=
      (S.exact_layout 0 (D.zero_row d) R).symm
    unfold batchNet Jet.Queries.net
    rw [hh]
    change _ - _ - Z - _ = _
    unfold path Jet.Queries.path fee T₀ src
    ring
  have ht₀ : Tendsto (path []) atTop
      (𝓝 (limUnder atTop (D.allNet ι Q B hv hw h S a b) + fee [])) := by
    refine (ht.add_const _).congr' (.of_forall fun R => ?_)
    rw [← D.batch_empty ι Q B hv hw h S a b,hp,sub_add_cancel]
  have he := (Jet.Queries.all_paths (src.extend []) (src.extend xs) Q.price a b L T₀ η
    (D.seed_ne ι) H.fixed H.drift D.all.rate ht₀).1
  have hu : Tendsto (D.batchNet ι Q B hv hw h S a b xs) atTop
      (𝓝 (limUnder atTop (path xs) - fee xs)) :=
    (he.sub_const _).congr' (.of_forall fun R => (hp xs R).symm)
  unfold rear
  rw [hu.limUnder_eq]
  exact hu

theorem rear_perm {xs ys : List Req} (hp : xs.Perm ys) :
    D.rear ι Q B hv hw h S a b xs = D.rear ι Q B hv hw h S a b ys := by
  unfold rear
  congr 1
  funext R
  unfold batchNet
  rw [Jet.Queries.net_perm _ _ _ _ _ _ _ (D.seed_ne ι) hp]

include ht in
theorem rear_directed (xs ys zs : List Req)
    (hs : ∀ q ∈ ys, ((D.sources ι Q B hv hw h).extend xs).Supplies η q) :
    D.rear ι Q B hv hw h S a b (zs ++ ys) ≤ D.rear ι Q B hv hw h S a b (zs ++ xs) := by
  refine le_of_tendsto_of_tendsto' (D.tends_batch ι Q B hv hw h S a b ht _)
    (D.tends_batch ι Q B hv hw h S a b ht _) fun R => ?_
  exact sub_le_sub (sub_le_sub (Jet.Queries.net_le_of_supplies _ η Q.price a b (S.actual R)
    _ (D.seed_ne ι) xs ys zs hs) le_rfl) le_rfl

def rearReadings (ht : Tendsto (D.allNet ι Q B hv hw h S a b) atTop
    (𝓝 (limUnder atTop (D.allNet ι Q B hv hw h S a b)))) : Readings (List Req) Req where
  gross xs := D.rear ι Q B hv hw h S a b xs + Jet.Queries.charge η Q.price a b xs
  attach xs q := q :: xs
  zeroCost q := Jet.Queries.deduction q Q.price a b η
  commute xs q r := by
    rw [D.rear_perm ι Q B hv hw h S a b (List.Perm.swap q r xs)]
    unfold Jet.Queries.charge
    rw [((List.Perm.swap q r xs).map _).sum_eq]
  nonneg xs q := by
    have hp := D.rear_directed ι Q B hv hw h S a b ht [q] [] xs (by simp)
    rw [List.append_nil,D.rear_perm ι Q B hv hw h S a b List.perm_append_comm] at hp
    simp only [List.cons_append,List.nil_append] at hp
    simp only [Jet.Queries.charge,List.map_cons,List.sum_cons]
    linarith only [hp]

theorem rear_free (op : D.Output ι Q F) (xs : List Req) :
    D.rear ι Q B hv hw h S a b (D.emit ι Q B hv hw h op :: xs) =
      D.rear ι Q B hv hw h S a b xs := by
  have he := D.insert_outputs ι Q B hv hw h S a b [op] [] xs
  simp only [List.nil_append,List.map_cons,List.map_nil,List.cons_append] at he
  unfold rear
  rw [he]

include ht in
theorem rear_bound (op : D.Output ι Q F) (xs : List Req) :
    (D.rearReadings ι Q B hv hw h S a b ht).Bound xs (D.emit ι Q B hv hw h op) 0 := by
  intro ys
  let R := D.rearReadings ι Q B hv hw h S a b ht
  let zs := ys.foldl R.attach xs
  change R.inc zs _ ≤ 0
  simp only [R,Readings.inc,rearReadings,D.rear_free,Jet.Queries.charge,List.map_cons,List.sum_cons]
  exact le_of_eq (by ring)

end FLT215.Windows

#print axioms FLT215.Windows.tends_batch
#print axioms FLT215.Windows.rear_perm
#print axioms FLT215.Windows.rear_directed
#print axioms FLT215.Windows.rearReadings
#print axioms FLT215.Windows.rear_free
#print axioms FLT215.Windows.rear_bound
