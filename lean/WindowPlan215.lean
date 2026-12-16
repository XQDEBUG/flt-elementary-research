import WindowRadii215

/-! Input data for a finite request before choosing the auxiliary
alphabet, truncation, sample or precision. -/

set_option autoImplicit false
noncomputable section
namespace FLT215
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Radii Filter
open scoped Classical NumberField

structure WindowPlan (K : Subfield ℂ) [NumberField K] where
  W : RearWord
  origin : ∀ j, W.copies j
  atOrigin : ∀ j, W.position j (origin j) = 0
  T : Type
  [finiteT : Finite T]
  O : Type
  [finiteO : Fintype O]
  oldLayout : Layout O T
  oldAt : O → Plane
  old : W.Inputs → T
  I : Type
  [finiteI : Fintype I]
  U : I → Type
  [finiteU : ∀ i, Fintype (U i)]
  [pieces : ∀ i, Nonempty (U i)]
  copies : Copies (Σ i, Option (U i))
  height : ∀ i, U i → ℝ
  nonneg : ∀ i j, 0 ≤ height i j
  signal : W.Inputs → I → 𝓞 K
  denom : I → 𝓞 K
  denom_ne : ∀ i, denom i ≠ 0
  formal : I → Bool
  band : Band I
  integral : ∀ i, formal i = false → band.τ i = 0 ∧ denom i = 1

attribute [instance] WindowPlan.finiteT WindowPlan.finiteO WindowPlan.finiteI
  WindowPlan.finiteU WindowPlan.pieces

namespace WindowPlan
variable {K : Subfield ℂ} [NumberField K] {A : Type} [Field A] [Algebra K A]
  {M : ℕ} [NeZero M] {ζ : A} (B : WindowPlan K) (E : Letters ζ M) (ρ : A →+* ℂ)

def windows : Windows K E B.W B.T B.U where
  origin := B.origin
  ho := B.atOrigin
  copies := B.copies
  old := B.old
  signal := B.signal
  denom := B.denom
  formal := B.formal

def bound (i : B.I) :=
  let _ := Fintype.ofFinite B.W.Inputs
  Finset.univ.sup' Finset.univ_nonempty (fun x => ‖ρ (Lifted.coeffMap K A (B.signal x i))‖)

theorem signal_bound (x : B.W.Inputs) (i : B.I) :
    ‖ρ (Lifted.coeffMap K A (B.signal x i))‖ ≤ B.bound ρ i := by
  let _ := Fintype.ofFinite B.W.Inputs
  exact Finset.le_sup' (f := fun z => ‖ρ (Lifted.coeffMap K A (B.signal z i))‖) (Finset.mem_univ x)

def radius (i : B.I) := B.bound ρ i + Real.exp (-B.band.τ i) *
  ‖ρ (Lifted.coeffMap K A (B.denom i))‖ * Fintype.card (B.U i)

theorem radius_pos (i : B.I) : 0 < B.radius ρ i := by
  have hn : (algebraMap (𝓞 K) K) (B.denom i) ≠ 0 := by
    change (B.denom i).val ≠ 0
    exact fun h => B.denom_ne i (Subtype.ext h)
  have hd : ρ (Lifted.coeffMap K A (B.denom i)) ≠ 0 :=
    (map_ne_zero_iff ρ ρ.injective).mpr
      ((map_ne_zero_iff (algebraMap K A) (algebraMap K A).injective).mpr hn)
  have hs := (norm_nonneg _).trans (B.signal_bound ρ (Classical.arbitrary B.W.Inputs) i)
  exact add_pos_of_nonneg_of_pos hs (mul_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hd))
    (Nat.cast_pos.mpr Fintype.card_pos))

def logRadii := triple
  (fun i => Real.log ((1-B.band.ratio i)/B.radius ρ i))
  (fun i => if B.formal i then -B.band.τ i else 0)
  (fun i => Real.log (B.band.ratio i * B.radius ρ i / (1-B.band.ratio i)))

theorem ceiling_eq (i : B.I) :
    (B.windows E).ceiling ρ (B.bound ρ) (B.logRadii ρ) i = B.radius ρ i := by
  simp only [Windows.ceiling,windows,logRadii,triple_e,radius]
  cases hf : B.formal i
  · simp [(B.integral i hf).1]
  · simp

variable (δ S : ℝ)

def Ready : Prop := ∀ i q, B.band.Good B.formal δ S (B.logRadii ρ) i q

theorem eventually_ready (hδ : 0 < δ)
    (avoid : ∀ i, B.formal i → δ ≠ B.band.κ * B.band.τ i) :
    ∀ᶠ S : ℝ in atTop, B.Ready ρ δ S :=
  B.band.eventually_good B.formal δ (B.logRadii ρ) hδ avoid (fun i => triple_e _ _ _ _)

def originLevel (j : (B.windows E).all.blocks) : ℝ :=
  match j with
  | .inl _ => 0
  | .inr ⟨_,none⟩ => -S
  | .inr ⟨i,some u⟩ => B.height i u

theorem level_ge (hs : 0 ≤ S) (j : (B.windows E).all.blocks) : -S ≤ B.originLevel E S j := by
  rcases j with k|⟨i,_|u⟩
  · exact neg_nonpos.mpr hs
  · exact le_rfl
  · exact (neg_nonpos.mpr hs).trans (B.nonneg i u)

def sites (e : Plane) (d : ℕ) : LabelAction.Sites ((B.windows E).action d) B.O Unit where
  old := B.oldLayout
  rows := Layout.atom () _
  stable := fun _ _ _ _ h => h
  anchor j c := if c = ((B.windows E).action d).origin j then B.originLevel E S j • e else 0
  oldAt := B.oldAt
  rowsAt _ := S^2 • e

def occurrence (e : Plane) (n d : ℕ) (hn : 0 < (n : ℝ)) (h : B.Ready ρ δ S) :
    Occurrence K E ρ d where
  W := B.W
  T := B.T
  I := B.I
  U := B.U
  D := B.windows E
  O := B.O
  P := Unit
  sites := B.sites E S e d
  t := B.band.κ / n
  ht := div_pos B.band.scale hn
  w := (n : ℝ)⁻¹ • B.band.raw B.formal δ S
  y := B.logRadii ρ
  s := B.bound ρ
  z := B.band.ratio
  hx := B.signal_bound ρ
  hL i := (B.radius_pos ρ i).trans_eq (B.ceiling_eq E ρ i).symm
  hz i := (B.band.ratio_range i).1
  hz' i := (B.band.ratio_range i).2
  hu i := by rw [B.ceiling_eq]; exact triple_u _ _ _ _
  hv i := by rw [B.ceiling_eq]; exact triple_v _ _ _ _
  hw i := (B.band.strict_shift B.formal δ S n (B.logRadii ρ) hn (h i false)).2
  hy i := (B.band.strict_shift B.formal δ S n (B.logRadii ρ) hn (h i true)).2

end WindowPlan
end FLT215

#print axioms FLT215.WindowPlan.signal_bound
#print axioms FLT215.WindowPlan.radius_pos
#print axioms FLT215.WindowPlan.ceiling_eq
#print axioms FLT215.WindowPlan.eventually_ready
#print axioms FLT215.WindowPlan.level_ge
#print axioms FLT215.WindowPlan.occurrence
