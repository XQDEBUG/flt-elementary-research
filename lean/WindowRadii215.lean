import CommonWindows215

/-! The three private weights in the two states of a window. The
threshold on S is chosen independently of the power parameter n.
The formal E weight is allowed to change sign. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Radii
open Tables.GridFinite Tables.GridFinite.Window Filter
open scoped Classical

variable {I : Type} [Fintype I]

def triple (u e v : I → ℝ) (k : Fin (width I)) :=
  let ij := (Fintype.equivFin (I × Fin 3)).symm k
  if ij.2 = 0 then u ij.1 else if ij.2 = 1 then e ij.1 else v ij.1

@[simp] theorem triple_u (u e v : I → ℝ) (i : I) :
    triple u e v (privateVars i).u = u i := by simp [triple,privateVars,index]

@[simp] theorem triple_e (u e v : I → ℝ) (i : I) :
    triple u e v (privateVars i).e = e i := by simp [triple,privateVars,index]

@[simp] theorem triple_v (u e v : I → ℝ) (i : I) :
    triple u e v (privateVars i).v = v i := by simp [triple,privateVars,index]

structure Band (I : Type) where
  lo : I → ℝ
  hi : I → ℝ
  pos : ∀ i, 0 < lo i
  lt : ∀ i, lo i < hi i
  κ : ℝ
  scale : 0 < κ
  τ : I → ℝ

namespace Band
variable (B : Band I) (formal : I → Bool) (δ S n : ℝ) (y : Fin (width I) → ℝ)

def ratio (i : I) := B.lo i / B.hi i

theorem ratio_range (i : I) : 0 < B.ratio i ∧ B.ratio i < 1 := by
  have hp := (B.pos i).trans (B.lt i)
  exact ⟨div_pos (B.pos i) hp,(div_lt_one hp).mpr (B.lt i)⟩

def raw := triple (fun i => S^2 * B.lo i) (fun i => if formal i then δ else 0)
  (fun i => S * B.hi i)

def num (q : Bool) := B.raw formal δ S + (if q then B.κ else 0) • y

def shifted (q : Bool) := if q then
  n⁻¹ • B.raw formal δ S + (B.κ / n) • y else n⁻¹ • B.raw formal δ S

theorem scale_eq (q : Bool) : B.shifted formal δ S n y q = n⁻¹ • B.num formal δ S y q := by
  cases q <;> simp [shifted,num,smul_add,smul_smul,div_eq_mul_inv,mul_comm]

def Good (i : I) (q : Bool) : Prop :=
  let w := B.num formal δ S y q
  (privateVars i).Strict (formal i) w ∧ (privateVars i).Allowed w

private theorem grows {l : ℝ} (hl : 0 < l) (a : ℝ) :
    ∀ᶠ S : ℝ in atTop, 0 < S * l + a ∧ 0 < S^2 * l + a := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_gt_atTop (-a/l)] with S hs ht
  have h : -a < S*l := (div_lt_iff₀ hl).mp ht
  have hs' : S ≤ S^2 := by nlinarith
  constructor <;> linarith only [h,mul_le_mul_of_nonneg_right hs' hl.le]

theorem eventually_good (hδ : 0 < δ) (avoid : ∀ i, formal i → δ ≠ B.κ * B.τ i)
    (hy : ∀ i, y (privateVars i).e = if formal i then -B.τ i else 0) :
    ∀ᶠ S : ℝ in atTop, ∀ i q, B.Good formal δ S y i q := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun q => ?_
  let t := if q then B.κ else (0 : ℝ)
  let e := (if formal i then δ else 0) + t * (if formal i then -B.τ i else 0)
  have he : formal i → e ≠ 0 := by
    intro hi
    unfold e t
    cases q
    · simpa [hi] using hδ.ne'
    · simpa [hi,mul_neg,← sub_eq_add_neg] using sub_ne_zero.mpr (avoid i hi)
  filter_upwards [grows (B.pos i) (t * y (privateVars i).u),
    grows ((B.pos i).trans (B.lt i)) (t * y (privateVars i).v),
    grows (B.pos i) (t * y (privateVars i).u + e)] with S hu hv hue
  have h₁ : 0 < B.num formal δ S y q (privateVars i).u := by
    simpa only [num,raw,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,triple_u] using hu.2
  have h₂ : 0 < B.num formal δ S y q (privateVars i).v := by
    simpa only [num,raw,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,triple_v] using hv.1
  have h₃ : B.num formal δ S y q (privateVars i).e = e := by
    simp only [num,raw,hy,t,e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,triple_e]
  have h₄ : 0 < B.num formal δ S y q (privateVars i).u + B.num formal δ S y q (privateVars i).e := by
    rw [h₃]
    simpa only [num,raw,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,triple_u,add_assoc] using hue.2
  exact ⟨⟨h₁,h₂,fun _ => h₄,fun hi => h₃.trans_ne (he hi)⟩,⟨h₁.le,h₄.le,(add_pos h₁ h₂).le⟩⟩

theorem strict_shift {i : I} {q : Bool} (hn : 0 < n) (h : B.Good formal δ S y i q) :
    (privateVars i).Strict (formal i) (B.shifted formal δ S n y q) ∧
    (privateVars i).Allowed (B.shifted formal δ S n y q) := by
  rw [B.scale_eq]
  have hp := inv_pos.mpr hn
  refine ⟨⟨mul_pos hp h.1.u,mul_pos hp h.1.v,fun hi => ?_,fun hi => mul_ne_zero hp.ne' (h.1.e hi)⟩,
    ⟨mul_nonneg hp.le h.2.signal,?_,?_⟩⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,mul_add] using mul_pos hp (h.1.ue hi)
  · simpa only [Pi.smul_apply,smul_eq_mul,mul_add] using mul_nonneg hp.le h.2.upper
  · simpa only [Pi.smul_apply,smul_eq_mul,mul_add] using mul_nonneg hp.le h.2.lower

theorem effective_scale (i : I) (q : Bool) (hn : 0 < n) :
    n * (privateVars i).effective (formal i) (B.shifted formal δ S n y q) =
      (privateVars i).effective (formal i) (B.num formal δ S y q) := by
  rw [B.scale_eq]
  simp only [effective,Pi.smul_apply,smul_eq_mul,mul_sub,mul_inv_cancel_left₀ hn.ne']
  split
  · rw [mul_max_of_nonneg _ _ hn.le,mul_neg,mul_inv_cancel_left₀ hn.ne',mul_zero]
  · rw [mul_zero]

end Band
end FLT215.Radii

#print axioms FLT215.Radii.Band.ratio_range
#print axioms FLT215.Radii.Band.eventually_good
#print axioms FLT215.Radii.Band.strict_shift
#print axioms FLT215.Radii.Band.effective_scale
