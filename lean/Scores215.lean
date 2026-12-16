import Scales215
import WireRules215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Relay
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close

/-! Joint sampling over the original field. The price and its exponent
gap are fixed before the lists, temperatures and places are chosen. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope
open OAI.NumberTheory.Transcendence Tensor Arith
open Set
open scoped Classical

variable {K : Subfield ℂ} [NumberField K] {I : Type} [Fintype I] [Nonempty I]

theorem PowerGap.localFormula {H : ColdPrice K} (hi : Complex.I ∈ K)
    (gap : PowerGap H (.mk K.subtype)) : H.ProductFormulaAt (RingHom.id K) :=
  thermalize H (Price.Height.archOnly_height gap.archOnly) (gap.tpUpper hi)

namespace JointScores
variable (C : Setting K)

abbrev Tight := {p : C.Space // ∀ v, WireTight C.H (p v).val}

theorem compact_tight : CompactSpace (Tight C) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {p : C.Space | ∀ v, WireTight C.H (p v).val}
  simp only [WireTight, Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  exact isClosed_eq ((FlexPrice.continuous_val ..).comp
    (continuous_subtype_val.comp (continuous_apply _))) continuous_const

def loss (f : C.scores) (p : Tight C) : ℝ := -(f.val p.val)

theorem win (f : C.scores) : ∃ p : Tight C, loss C f p ≤ 0 := by
  obtain ⟨f,hf⟩ := f
  obtain ⟨X,_,L,T,hT,hI,he⟩ := hf
  obtain ⟨p,hp,hw⟩ := C.exists_wire_tight L hT hI
  rw [he] at hp
  exact ⟨⟨p,hw⟩,neg_nonpos.mpr hp⟩

theorem continuous_loss (f : C.scores) : Continuous (loss C f) := by
  have hc : Continuous f.val := by
    obtain ⟨X,_,L,T,_,_,he⟩ := f.property
    rw [← he]
    exact C.continuous_score L T
  exact (hc.comp continuous_subtype_val).neg

theorem draw (f : I → C.scores) :
    ∃ P : Mixture (Tight C) (Fintype.card I), ∀ i, P.mean (loss C (f i)) ≤ 0 := by
  let := compact_tight C
  refine finite_mixture (loss C) ?_ ?_ (win C) f ?_
  · exact ⟨0,fun p => neg_zero⟩
  · exact fun a b => ⟨a+b,fun p => neg_add _ _⟩
  · exact isCompact_range (continuous_pi fun i => continuous_loss C (f i))

/-- Use the tight point itself for the price so all of its tensor readings
survive the passage to the direct sum law. -/
def sample (htp : C.H.tpUpper) (p : Tight C) (v : C.s) :
    C.H.Sample (RingHom.id K) C.t v where
  av := C.av v
  price := {
    toFlexPrice := (p.val v).val
    width_nonneg := C.H.width_nonneg
    width_singleton := C.H.width_singleton
    direct := by
      intro X A _ _ s L T hs hL hb
      exact le_antisymm ((p.val v).property.2 _ hs hL _)
        ((p.val v).val.le_block_of_shared hs (C.H.width_nonneg _ hs)
          (fun J _ _ => le_shared J htp (p.val v).property.1 (p.property v) hs) hL hb) }
  av_map := C.av_apply v
  upper L _ h := upper (p.val v).property.1 L h

theorem simultaneous (htp : C.H.tpUpper) {X : I → Type} [∀ i, Finite (X i)]
    (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → K) (hn : ∀ i, T i ≠ 0)
    (ht : ∀ i x, IsIntegral ℤ (T i x)) :
    ∃ P : Mixture ((v : C.s) → C.H.Sample (RingHom.id K) C.t v) (Fintype.card I),
      ∀ i, P.mean (fun p => ∑ v : C.s, v.val.place.weight *
        (C.H.real (L i) (T i) - (p v).price.real (L i) (T i))) ≤ C.t * Price.arch (T i) := by
  let f : I → C.scores := fun i => ⟨_,C.score_mem (L i) (hn i) (ht i)⟩
  obtain ⟨P,hP⟩ := draw C f
  refine ⟨⟨P.n,P.size,P.weight,P.pos,P.total,fun d => sample C htp (P.point d)⟩,fun i => ?_⟩
  let cost (p : Tight C) := ∑ v : C.s, v.val.place.weight *
    (C.H.real (L i) (T i) - (p.val v).val.real (L i) (T i))
  have he (p : Tight C) : loss C (f i) p = cost p - C.t * Price.arch (T i) := by
    change -(C.balance (L i) (T i) p.val + C.t * Price.arch (T i)) = _
    rw [neg_add, ← sub_eq_add_neg]
    simp only [Setting.balance, Setting.gap, cost, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]
  have h := hP i
  unfold Mixture.mean at h
  simp only [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.total, one_mul] at h
  exact sub_nonpos.mp h

end JointScores

/-- One tuple distribution for all tests. This statement is over K,
prior to the separate extension of scalars used for the window labels. -/
theorem PowerGap.common_samples {H : ColdPrice K} (hi : Complex.I ∈ K)
    (gap : PowerGap H (.mk K.subtype)) (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t)
    {X : I → Type} [∀ i, Finite (X i)] (L : ∀ i, Layout Plane (X i))
    (T : ∀ i, X i → K) (hn : ∀ i, T i ≠ 0) (hint : ∀ i x, IsIntegral ℤ (T i x)) :
    ∃ P : Mixture ((v : s) → H.Sample (RingHom.id K) t v) (Fintype.card I),
      ∀ i, P.mean (fun p => ∑ v : s, v.val.place.weight *
        (H.real (L i) (T i) - (p v).price.real (L i) (T i))) ≤ t * Price.arch (T i) :=
  JointScores.simultaneous (K := K) ⟨H,Price.Height.archOnly_height gap.archOnly,s,t,ht⟩
    (gap.tpUpper hi) L T hn hint

end FLT215

#print axioms FLT215.PowerGap.localFormula
#print axioms FLT215.JointScores.draw
#print axioms FLT215.PowerGap.common_samples
