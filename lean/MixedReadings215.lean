import MixedRear215

/-! Signed comparisons in a common rear limit. Each block pays its own
zero-input fee, including when the two blocks use different moduli. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
open Tables Tables.GridFinite Rectangle Filter Topology
open scoped Classical

variable {I V Z Y K : Type} [Field K] {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v}
  [Fintype I] {E : I → Type} (A : Block hv Plane E) (P : PlanePrice v)
  (a b : Plane) (L : Layout Plane V) (T : V → Z → K) (f : Z → ∀ i, E i)
  (η : integers hv) (D : Jet.Queries hv Z)

def Rectangle.Block.deduction := ⨆ n, bill P A.floor A.target A.u (fun i => (A.t i).val) n

namespace Jet.Queries
variable [Finite V] [Finite Z] [∀ i, Finite (E i)]
  (p q : Plane → Plane) (rate : ℝ) (xs : List (Request hv Z))

def withRecords (R : ℝ) :=
  D.mixedNet A P a b (L.map (p + R • q)) (marked T f) η xs - A.deduction P -
    (D.asBlock a b η).deduction P - R * rate

def reading := limUnder atTop (D.withRecords A P a b L T f η p q rate xs)

variable (hT : T ≠ 0) (G : Queries hv Z) {z : ℝ}
  (ht : Tendsto (G.path P a b L T η p q rate) atTop (𝓝 z))

include hT ht in
theorem reading_tends : Tendsto (D.withRecords A P a b L T f η p q rate xs)
    atTop (𝓝 (D.reading A P a b L T f η p q rate xs)) := by
  have hh := (D.extend xs).marked_tends A P a b L T f η p q rate hT G ht
  let fee := charge η P a b xs + A.deduction P + (D.asBlock a b η).deduction P
  have he : D.withRecords A P a b L T f η p q rate xs =
      fun R => (D.extend xs).markedPath A P a b L T f η p q rate R - fee := by
    funext R
    unfold withRecords mixedNet markedPath fee
    ring
  unfold reading
  rw [he,(hh.sub_const fee).limUnder_eq]
  exact hh.sub_const fee

theorem reading_perm {us vs : List (Request hv Z)} (h : us.Perm vs) (hT : T ≠ 0) :
    D.reading A P a b L T f η p q rate us = D.reading A P a b L T f η p q rate vs := by
  unfold reading
  congr 1
  funext R
  have h₀ := marked_ne T f hT
  have hl := D.mixedNet_tends A P a b (L.map (p + R • q)) (marked T f) η h₀
  have he := tendsto_nhds_unique ((hl us).congr' (.of_forall fun n =>
    D.net_perm η P a b _ _ (A.leftover_ne _ n h₀) h)) (hl vs)
  unfold withRecords
  rw [he]

include hT ht in
theorem reading_directed (ys zs : List (Request hv Z))
    (hs : ∀ r ∈ ys, (D.extend xs).Supplies η r) :
    D.reading A P a b L T f η p q rate (zs ++ ys) ≤
      D.reading A P a b L T f η p q rate (zs ++ xs) := by
  have hr := fun us => D.reading_tends A P a b L T f η p q rate us hT G ht
  refine le_of_tendsto_of_tendsto' (hr _) (hr _) fun R => ?_
  have h₀ := marked_ne T f hT
  have hl := D.mixedNet_tends A P a b (L.map (p + R • q)) (marked T f) η h₀
  refine sub_le_sub (sub_le_sub (sub_le_sub ?_ le_rfl) le_rfl) le_rfl
  exact le_of_tendsto_of_tendsto' (hl _) (hl _) fun n =>
    D.net_le_of_supplies η P a b _ _ (A.leftover_ne _ n h₀) xs ys zs hs

def measured (hT : T ≠ 0) (G : Queries hv Z) {z : ℝ}
    (ht : Tendsto (G.path P a b L T η p q rate) atTop (𝓝 z)) :
    Readings (List (Request hv Z)) (Request hv Z) where
  gross ys := D.reading A P a b L T f η p q rate ys + charge η P a b ys
  attach ys r := r :: ys
  zeroCost r := deduction r P a b η
  commute ys r s := by
    rw [D.reading_perm A P a b L T f η p q rate (List.Perm.swap r s ys) hT]
    unfold charge
    rw [((List.Perm.swap r s ys).map _).sum_eq]
  nonneg ys r := by
    have h := D.reading_directed A P a b L T f η p q rate [r] hT G ht [] ys (by simp)
    rw [List.append_nil,D.reading_perm A P a b L T f η p q rate List.perm_append_comm hT] at h
    simp only [List.cons_append,List.nil_append] at h
    simp only [charge,List.map_cons,List.sum_cons]
    linarith only [h]

variable (U : Queries hv Y) (ρ : Z → Y) (r : Request hv Y) (hr : U.Supplies η r)

include hT hr in
theorem reading_free (ys : List (Request hv Z)) :
    (U.along ρ).reading A P a b L T f η p q rate (xs ++ r.along ρ :: ys) =
      (U.along ρ).reading A P a b L T f η p q rate (xs ++ ys) := by
  unfold reading
  congr 1
  funext R
  unfold withRecords
  rw [U.mixed_free A P a b _ _ η ρ (marked_ne T f hT) r hr xs ys]

include hr in
theorem measured_free :
    ((U.along ρ).measured A P a b L T f η p q rate hT G ht).Bound xs (r.along ρ) 0 := by
  intro ys
  let M := (U.along ρ).measured A P a b L T f η p q rate hT G ht
  let zs := ys.foldl M.attach xs
  have he := U.reading_free A P a b L T f η p q rate [] hT ρ r hr zs
  change M.inc zs (r.along ρ) ≤ 0
  simp only [List.nil_append] at he
  simp only [M,Readings.inc,measured,he,charge,List.map_cons,List.sum_cons]
  exact le_of_eq (by ring)

include hT hr in
theorem reading_shear (g g' : Z → integers hv) (hs : ∀ z, η ∣ g' z - (g z + r.signal (ρ z))) :
    let ask := fun u => Request.mk r.weight r.pos r.small u
    (U.along ρ).reading A P a b L T f η p q rate (ask g' :: xs) =
      (U.along ρ).reading A P a b L T f η p q rate (ask g :: xs) := by
  intro ask
  have he (R : ℝ) : (U.along ρ).withRecords A P a b L T f η p q rate (ask g' :: xs) R =
      (U.along ρ).withRecords A P a b L T f η p q rate (ask g :: xs) R := by
    have h := U.mixed_shear A P a b (L.map (p + R • q)) (marked T f) η ρ
      (marked_ne T f hT) r hr xs g g' hs
    exact congrArg (fun x => x - A.deduction P - ((U.along ρ).asBlock a b η).deduction P - R * rate) h
  exact congrArg (limUnder atTop) (funext he)

end Jet.Queries
end FLT215.PowerShear

#print axioms FLT215.PowerShear.Jet.Queries.reading_tends
#print axioms FLT215.PowerShear.Jet.Queries.reading_perm
#print axioms FLT215.PowerShear.Jet.Queries.reading_directed
#print axioms FLT215.PowerShear.Jet.Queries.measured
#print axioms FLT215.PowerShear.Jet.Queries.reading_free
#print axioms FLT215.PowerShear.Jet.Queries.measured_free
#print axioms FLT215.PowerShear.Jet.Queries.reading_shear
