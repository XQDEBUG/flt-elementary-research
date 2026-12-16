import ArenaUnion215

/-! Every finite chart of the same weighted field carries its prescribed
price. The directed limit is stationary on each fixed tensor. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite.Union
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Entry MvPolynomial Filter Topology
open scoped Classical

variable {σ A : Type} [Field A] {v : AbsoluteValue A ℝ} {P : PlanePrice v}
  {r : ℕ} (w : σ → ℝ) (Q : ∀ F : Finset σ, RationalPrice P (w ∘ index F))
  (j : Fin r ↪ σ) (B : RationalPrice P (w ∘ j))

theorem stable_av (x : RatField A r) : ∀ᶠ (F : Finset σ) in large σ,
    (Q F).av (back F (embed A j x)) = B.av x := by
  filter_upwards [bigger j] with F hF
  obtain ⟨i,hi⟩ := hF
  rw [← embed_compat j (index F) i hi,back_embed]
  have he : j = i.trans (index F) := Function.Embedding.ext fun z => (hi z).symm
  subst j
  exact (Q F).inclusion_av i B x

theorem stable_table {X : Type} [Finite X] (L : Layout Plane X) (T : X → RatField A r) :
    ∀ᶠ (F : Finset σ) in large σ,
      (Q F).price.real L (back F ∘ (embed A j ∘ T)) = B.price.real L T := by
  filter_upwards [bigger j] with F hF
  obtain ⟨i,hi⟩ := hF
  have h (x : X) : back F (embed A j (T x)) = inclusion i A (T x) := by
    rw [← embed_compat j (index F) i hi,back_embed]
  rw [show back F ∘ (embed A j ∘ T) = inclusion i A ∘ T from funext h]
  have he : j = i.trans (index F) := Function.Embedding.ext fun z => (hi z).symm
  subst j
  exact (Q F).overlap i B L T

structure Extension (P : PlanePrice v) (w : σ → ℝ) where
  av : AbsoluteValue (FieldOf σ A) ℝ
  price : PlanePrice av
  scalar {r : ℕ} (j : Fin r ↪ σ) (B : RationalPrice P (w ∘ j)) (x : RatField A r) :
    av (embed A j x) = B.av x
  table {r : ℕ} (j : Fin r ↪ σ) (B : RationalPrice P (w ∘ j))
    {X : Type} [Finite X] (L : Layout Plane X) (T : X → RatField A r) :
    price.real L (embed A j ∘ T) = B.price.real L T

include Q in
theorem extend : Nonempty (Extension P w) := by
  have h (x : FieldOf σ A) : ∃ b, ∀ᶠ F in large σ, (Q F).av (back F x) ≤ b := by
    obtain ⟨F,y,rfl⟩ := chart x
    exact ⟨(Q F).av y,(stable_av w Q (index F) (Q F) y).mono fun _ he => he.le⟩
  have m := model (σ := σ) (A := A)
  obtain ⟨a,G,ha,hG⟩ := OAI.NumberTheory.Beal.Gauss.price_limit (u := large σ) m h
    (fun F => (Q F).price)
  refine ⟨⟨a,G,?_,?_⟩⟩
  · intro r j B x
    exact tendsto_nhds_unique_of_eventuallyEq (ha _) tendsto_const_nhds (stable_av w Q j B x)
  · intro r j B X _ L T
    exact tendsto_nhds_unique_of_eventuallyEq (hG.real m L _) tendsto_const_nhds
      (stable_table w Q j B L T)

theorem exists_extension [IsAlgClosed A] (hv : v.IsNontrivial) : Nonempty (Extension P w) :=
  extend w (fun F => Classical.choice (rational_price P hv (w ∘ index F)))

namespace Extension
variable {w} (G : Extension P w) [IsAlgClosed A] (hv : v.IsNontrivial)

def variableAt (i : σ) := algebraMap (MvPolynomial σ A) (FieldOf σ A) (MvPolynomial.X i)

include hv in
theorem variable_value (i : σ) : G.av (variableAt (A := A) i) = Real.exp (-w i) := by
  let k : Fin 1 ↪ σ := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim ..⟩
  obtain ⟨B⟩ := rational_price P hv (w ∘ k)
  have h := G.scalar k B (algebraMap (Poly A 1) (RatField A 1) (MvPolynomial.X 0))
  rw [embed_poly,rename_X,B.variable_abs hv] at h
  exact h

include hv in
theorem onto (hw : Function.Surjective w) (x : ℝ) (hx : 0 < x) : ∃ y, G.av y = x := by
  obtain ⟨i,hi⟩ := hw (-Real.log x)
  exact ⟨variableAt i,by rw [G.variable_value hv,hi,neg_neg,Real.exp_log hx]⟩

end Extension
end FLT215.Tables.GridFinite.Union

#print axioms FLT215.Tables.GridFinite.Union.stable_av
#print axioms FLT215.Tables.GridFinite.Union.stable_table
#print axioms FLT215.Tables.GridFinite.Union.extend
#print axioms FLT215.Tables.GridFinite.Union.exists_extension
#print axioms FLT215.Tables.GridFinite.Union.Extension.variable_value
#print axioms FLT215.Tables.GridFinite.Union.Extension.onto
