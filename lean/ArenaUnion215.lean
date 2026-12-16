import WindowRing215

/-! Directed union of finite weighted rational function fields. Both the
numerator and denominator are carried along by a single injection. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Union
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Entry MvPolynomial Filter Topology
open scoped Classical

abbrev FieldOf (σ A : Type) [Field A] := FractionRing (MvPolynomial σ A)

variable {σ A : Type} [Field A] {r s : ℕ}

def embed (A : Type) [Field A] (j : Fin r ↪ σ) : RatField A r →+* FieldOf σ A :=
  IsFractionRing.lift (show Function.Injective
    ((algebraMap (MvPolynomial σ A) (FieldOf σ A)).comp (rename j).toRingHom) from
      (IsFractionRing.injective _ _).comp (rename_injective j j.injective))

theorem embed_poly (j : Fin r ↪ σ) (f : Poly A r) :
    embed A j (algebraMap (Poly A r) (RatField A r) f) =
      algebraMap (MvPolynomial σ A) (FieldOf σ A) (rename j f) := by
  unfold embed
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem embed_compat (j : Fin r ↪ σ) (k : Fin s ↪ σ) (i : Fin r ↪ Fin s)
    (h : ∀ z, k (i z) = j z) (x : RatField A r) :
    embed A k (inclusion i A x) = embed A j x := by
  obtain ⟨f,g,_,he⟩ := IsFractionRing.div_surjective (Poly A r) x
  have he' : k ∘ i = j := funext h
  rw [← he]
  simp only [map_div₀,inclusion_apply,embed_poly,rename_rename,he']

def index (F : Finset σ) : Fin (Fintype.card F) ↪ σ :=
  (Fintype.equivFin F).symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem chart (x : FieldOf σ A) : ∃ (F : Finset σ) (y : RatField A (Fintype.card F)),
    x = embed A (index F) y := by
  obtain ⟨f,g,_,he⟩ := IsFractionRing.div_surjective (MvPolynomial σ A) x
  obtain ⟨F,h,k,hf,hg⟩ := exists_finset_rename₂ f g
  let e := Fintype.equivFin F
  let i := algebraMap (Poly A (Fintype.card F)) (RatField A (Fintype.card F))
  refine ⟨F,i (rename e h) / i (rename e k),?_⟩
  have hid : (index F) ∘ e = (Subtype.val : F → σ) := by
    funext z
    change (e.symm (e z)).val = _
    rw [Equiv.symm_apply_apply]
  unfold i
  rw [← he,hf,hg,map_div₀,embed_poly,embed_poly,rename_rename,rename_rename,hid]

def back (F : Finset σ) : FieldOf σ A → RatField A (Fintype.card F) :=
  Function.invFun (embed A (index F))

theorem back_embed (F : Finset σ) (y : RatField A (Fintype.card F)) :
    back F (embed A (index F) y) = y :=
  Function.leftInverse_invFun (embed A (index F)).injective y

abbrev large (σ : Type) := Ultrafilter.of (atTop : Filter (Finset σ))

theorem bigger (j : Fin r ↪ σ) : ∀ᶠ (F : Finset σ) in large σ,
    ∃ i : Fin r ↪ Fin (Fintype.card F), ∀ z, index F (i z) = j z := by
  filter_upwards [(eventually_ge_atTop (Finset.univ.image j)).filter_mono
    (Ultrafilter.of_le atTop)] with F hF
  let k : Fin r → F := fun z => ⟨j z,hF (Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩)⟩
  have hk : Function.Injective k := fun _ _ e => j.injective (congrArg Subtype.val e)
  let e := Fintype.equivFin F
  refine ⟨⟨e ∘ k,e.injective.comp hk⟩,fun z => ?_⟩
  change (e.symm (e (k z))).val = j z
  rw [Equiv.symm_apply_apply]

theorem eventually_back (x : FieldOf σ A) : ∀ᶠ F in large σ, embed A (index F) (back F x) = x := by
  obtain ⟨t,y,rfl⟩ := chart x
  filter_upwards [bigger (index t)] with F hF
  obtain ⟨i,hi⟩ := hF
  rw [← embed_compat (index t) (index F) i hi,back_embed]

theorem model : Price.Model (large σ).toFilter (back (A := A) (σ := σ)) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (eventually_back 0).mono fun F h => (embed A (index F)).injective (h.trans (map_zero _).symm)
  · exact (eventually_back 1).mono fun F h => (embed A (index F)).injective (h.trans (map_one _).symm)
  · intro x y
    filter_upwards [eventually_back (x+y),eventually_back x,eventually_back y] with F h hx hy
    exact (embed A (index F)).injective (by rw [h,map_add,hx,hy])
  · intro x y
    filter_upwards [eventually_back (x*y),eventually_back x,eventually_back y] with F h hx hy
    exact (embed A (index F)).injective (by rw [h,map_mul,hx,hy])

end FLT215.Tables.GridFinite.Union

#print axioms FLT215.Tables.GridFinite.Union.embed_compat
#print axioms FLT215.Tables.GridFinite.Union.chart
#print axioms FLT215.Tables.GridFinite.Union.bigger
#print axioms FLT215.Tables.GridFinite.Union.eventually_back
#print axioms FLT215.Tables.GridFinite.Union.model
