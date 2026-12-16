import LabelTable215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement

/-! Joint placement and weight convexity at finite power. The movement
bound after normalization is independent of the power and of the price. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.LabelTable
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Filter Topology Set
open scoped Classical

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Algebra K A]
  {ζ : A} {M : ℕ} [NeZero M] {r D k : ℕ} (F : LabelTable K ζ M X r)

def place (f : Plane → Plane) : LabelTable K ζ M X r where
  layout := F.layout.map f
  raw := F.raw
  perm := F.perm
  local_perm := fun h => (F.local_perm h).map f
  action := F.action

variable [Finite X] {v : AbsoluteValue A ℝ} (P : PlanePrice v)
  (hf : F.poly ≠ 0) (hd : Degree F.poly D)

def atPower (D k : ℕ) (f : Plane → Plane) (z : Fin r → ℝ) :=
  score P.toFlexPrice (F.layout.map f) F.poly D k z

def placed (D : ℕ) (f : Plane → Plane) (z : Fin r → ℝ) :=
  polynomialPrice P.toFlexPrice (F.layout.map f) F.poly D z

omit [Finite X] in
theorem position_power (f : Plane → Plane) (k : ℕ) :
    (F.layout.map f).pow k = (F.layout.pow k).map f := (Layout.map_pi ..).symm

include hf hd in
theorem power_between (f g : Plane → Plane) (z y : Fin r → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (k : ℕ) :
    F.atPower P D k (a • f + b • g) (a • z + b • y) ≤
      a * F.atPower P D k f z + b * F.atPower P D k g y := by
  let h := a • f + b • g
  obtain ⟨e,he⟩ := (F.place h).maximizing P.toFlexPrice (a • z + b • y) hf hd k
  have h₁ := (F.place f).term_le P.toFlexPrice z (D := D) (k := k) e
  have h₂ := (F.place g).term_le P.toFlexPrice y (D := D) (k := k) e
  have hc := (P.convexOn_real (F.layout.pow k) (col (power F.poly k) e.val)).2
    (mem_univ f) (mem_univ g) ha hb hab
  have hw : charge (a • z + b • y) e.val = a * charge z e.val + b * charge y e.val := by
    simp only [charge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      Finset.sum_add_distrib,Finset.mul_sum]
  unfold atPower score
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb))
  refine he.symm.trans_le ?_
  change P.real ((F.layout.map h).pow k) (col (power F.poly k) e.val) - charge _ e.val ≤
    a * (P.real ((F.layout.map f).pow k) (col (power F.poly k) e.val) - charge z e.val) +
    b * (P.real ((F.layout.map g).pow k) (col (power F.poly k) e.val) - charge y e.val)
  rw [hw,F.position_power,F.position_power,F.position_power]
  refine (sub_le_sub hc le_rfl).trans_eq ?_
  simp only [smul_eq_mul]
  ring

include hf hd in
theorem power_move (f g : Plane → Plane) (z : Fin r → ℝ) {d : ℝ}
    (hm : ∀ i ∈ F.layout.supp, Flat.width {f i,g i} ≤ d) (hk : 0 < k) :
    F.atPower P D k f z - F.atPower P D k g z ≤ d * Real.log (Nat.card X) := by
  obtain ⟨e,he⟩ := (F.place f).maximizing P.toFlexPrice z hf hd k
  have h := (F.place g).term_le P.toFlexPrice z (D := D) (k := k) e
  have hmove := (abs_le.mp (P.move_le (F.layout.pow k) (col (power F.poly k) e.val) f g
    (fun i hi => hm i (F.layout.supp_pow k hi)))).2
  unfold atPower score
  rw [← sub_div,div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)]
  refine (sub_le_sub he.ge h).trans ?_
  change (P.real ((F.layout.map f).pow k) (col (power F.poly k) e.val) - charge z e.val) -
    (P.real ((F.layout.map g).pow k) (col (power F.poly k) e.val) - charge z e.val) ≤ _
  rw [sub_sub_sub_cancel_right,F.position_power,F.position_power]
  refine hmove.trans_eq ?_
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]
  ring

def HasLimit (D : ℕ) (f : Plane → Plane) (z : Fin r → ℝ) : Prop :=
  Tendsto (fun k => F.atPower P D k f z) atTop (𝓝 (F.placed P D f z))

include hf hd in
theorem placed_between (f g : Plane → Plane) (z y : Fin r → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (h₁ : F.HasLimit P D f z) (h₂ : F.HasLimit P D g y)
    (h₃ : F.HasLimit P D (a • f + b • g) (a • z + b • y)) :
    F.placed P D (a • f + b • g) (a • z + b • y) ≤
      a * F.placed P D f z + b * F.placed P D g y := by
  unfold HasLimit at *
  exact le_of_tendsto_of_tendsto' h₃ ((h₁.const_mul a).add (h₂.const_mul b))
    (F.power_between P hf hd f g z y ha hb hab)

include hf hd in
theorem placed_move (f g : Plane → Plane) (z : Fin r → ℝ) {d : ℝ}
    (hm : ∀ i ∈ F.layout.supp, Flat.width {f i,g i} ≤ d)
    (h₁ : F.HasLimit P D f z) (h₂ : F.HasLimit P D g z) :
    |F.placed P D f z - F.placed P D g z| ≤ d * Real.log (Nat.card X) := by
  unfold HasLimit at h₁ h₂
  apply le_of_tendsto (h₁.sub h₂).abs
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact abs_sub_le_iff.mpr ⟨F.power_move P hf hd f g z hm hk,
    F.power_move P hf hd g f z (fun i hi => by rw [Finset.pair_comm]; exact hm i hi) hk⟩

end FLT215.LabelTable

#print axioms FLT215.LabelTable.power_between
#print axioms FLT215.LabelTable.power_move
#print axioms FLT215.LabelTable.placed_between
#print axioms FLT215.LabelTable.placed_move
