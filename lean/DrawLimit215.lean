import FixedPlaces215
import PolynomialPrice215

/-! Simultaneous limits of the underlying temperature-one draws. The
same limit handles all fixed positions, temperatures and coefficients. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.FixedPlaces
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology
open scoped Classical

variable {I : Type*} (u : Ultrafilter I) {K : Subfield ℂ} [NumberField K]
  {A : Type} [Field A] [Algebra K A] {H : ColdPrice K} (C : FixedPlaces H A)
  {s : Finset (FinPlace K)}

private theorem identityModel (F : Type) [Field F] :
    Price.Model (F := fun _ : I => F) (u : Filter I) (fun _ => @id F) :=
  ⟨.of_forall fun _ => rfl,.of_forall fun _ => rfl,
    fun _ _ => .of_forall fun _ => rfl, fun _ _ => .of_forall fun _ => rfl⟩

def Converges (P : I → C.Draw s) (Q : C.Draw s) : Prop :=
  ∀ (v : s) {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
    Tendsto (fun i => (P i v).2.price.real L T) u (𝓝 ((Q v).2.price.real L T))

theorem limit (P : I → C.Draw s) : ∃ Q, C.Converges u P Q := by
  have one (v : s) : ∃ q : Σ D : H.Sample (RingHom.id K) 1 v, Lifted D (C.av v),
      ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → A),
        Tendsto (fun i => (P i v).2.price.real L T) u (𝓝 (q.2.price.real L T)) := by
    have eq (i : I) (x : K) : (P i v).1.av x = v.val.abv x := by
      simpa only [RingHom.id_apply, Real.rpow_one] using (P i v).1.av_map x
    obtain ⟨B,hB⟩ := (identityModel u K).price_limit (v := v.val.abv)
      (fun x => .of_forall fun i => eq i x) (fun i => (P i v).1.price)
    obtain ⟨R,hR⟩ := (identityModel u A).price_limit (v := C.av v)
      (fun x => .of_forall fun _ => rfl) (fun i => (P i v).2.price)
    have dom {X : Type} [Finite X] (L : Layout Plane X) {T : X → K}
        (h : ∀ x, v.val.abv (T x) ≤ 1) : B.val L T ≤ H.val L T := by
      refine le_of_tendsto (hB L T) (.of_forall fun i => ?_)
      exact (P i v).1.upper L (T := T) (fun x => (eq i (T x)).trans_le (h x))
    let D : H.Sample (RingHom.id K) 1 v := ⟨v.val.abv,B,fun x => (Real.rpow_one _).symm,dom⟩
    have fixed {X : Type} [Finite X] (L : Layout Plane X) (T : X → K) :
        R.val L (algebraMap K A ∘ T) = D.price.val L T :=
      tendsto_nhds_unique_of_eventuallyEq (hR L (algebraMap K A ∘ T)) (hB L T)
        (.of_forall fun i => (P i v).2.fixed L T)
    exact ⟨⟨D,⟨R,fixed⟩⟩,fun L T => hR.real (identityModel u A) L T⟩
  choose Q hQ using one
  exact ⟨Q,fun v => hQ v⟩

variable {C u} {P : I → C.Draw s} {Q : C.Draw s}
  {t : ℝ} {X : Type} [Finite X]

theorem Converges.thermal (h : C.Converges u P Q) (v : s) (ht : 0 < t)
    (L : Layout Plane X) (T : X → A) :
    Tendsto (fun i => (Temperature.price (P i v).2.price ht).real L T) u
      (𝓝 ((Temperature.price (Q v).2.price ht).real L T)) := by
  simp only [Temperature.real_price]
  exact (h v (L.map (t⁻¹ • ·)) T).const_mul t

variable [IsGalois K A]

theorem thermal_nontrivial (C : FixedPlaces H A) (p : C.Draw s) (v : s) (ht : 0 < t) :
    (Temperature.av (p v).2.price ht).IsNontrivial := by
  obtain ⟨x,hx⟩ := (C.nontrivial v).exists_abv_gt_one
  have hb : 1 < Temperature.av (p v).2.price ht x := Real.one_lt_rpow hx ht
  refine ⟨x,?_,hb.ne'⟩
  intro hz
  rw [hz,map_zero] at hb
  exact (not_lt_of_ge zero_le_one) hb

open Tables.GridFinite

theorem Converges.polynomial [IsAlgClosed A] (h : C.Converges u P Q) (v : s) (ht : 0 < t)
    (L : Layout Plane X) {m D : ℕ} {F : X → Poly A m} (hf : F ≠ 0) (hd : Degree F D)
    {w : I → Fin m → ℝ} {z : Fin m → ℝ} (hw : Tendsto w u (𝓝 z)) :
    Tendsto (fun i => polynomialPrice (Temperature.price (P i v).2.price ht).toFlexPrice L F D (w i)) u
      (𝓝 (polynomialPrice (Temperature.price (Q v).2.price ht).toFlexPrice L F D z)) := by
  let r := insert (0 : Plane) L.finite_supp.toFinset
  have hr : r.Nonempty := Finset.insert_nonempty ..
  have hl : L.supp ⊆ r := fun _ hx => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hx)
  exact polynomial_tendsto (Temperature.price (Q v).2.price ht) (C.thermal_nontrivial Q v ht)
    hr hl hf hd (fun i => Temperature.price (P i v).2.price ht)
    (fun i => C.thermal_nontrivial (P i) v ht) w z hw (fun k _ e => h.thermal v ht _ _)

end FLT215.FixedPlaces

#print axioms FLT215.FixedPlaces.limit
#print axioms FLT215.FixedPlaces.Converges.thermal
#print axioms FLT215.FixedPlaces.Converges.polynomial
