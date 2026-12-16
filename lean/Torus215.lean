import LabelTable215

/-! Coefficient extraction with the Euclidean norm of the entire table.
Use two phase evaluations to eliminate one other monomial at a time. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open scoped Classical

variable {A X : Type} [Field A] [IsAlgClosed A] (ρ : A →+* ℂ) {s n : ℕ}

include ρ in
private theorem opposite_pow (m l : ℕ) (h : m ≠ l) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ m = -(u ^ l) := by
  wlog hl : l < m generalizing m l
  · obtain ⟨u,hu,he⟩ := this l m h.symm ((le_of_not_gt hl).lt_of_ne h)
    exact ⟨u,hu,by rw [he, neg_neg]⟩
  have hp : 0 < m-l := Nat.sub_pos_of_lt hl
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) hp
  have he : (ρ x) ^ (m-l) = -1 := by rw [← map_pow,hx,map_neg,map_one]
  refine ⟨ρ x,?_,?_⟩
  · apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne').mp
    rw [← norm_pow,he]
    simp
  · calc
      _ = (ρ x) ^ (m-l+l) := by rw [Nat.sub_add_cancel hl.le]
      _ = _ := by rw [pow_add,he,neg_one_mul]

include ρ in
private theorem opposite (d e : Box s n) (hne : d ≠ e) :
    ∃ u : Fin s → ℂ, (∀ i, ‖u i‖ = 1) ∧ mono u d = -(mono u e) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  obtain ⟨z,hz,he⟩ := opposite_pow ρ (d i).val (e i).val (fun h => hi (Fin.ext h))
  let u (j : Fin s) := if j = i then z else 1
  have eq (m : Box s n) : mono u m = z ^ (m i).val := by
    rw [mono,Finset.prod_eq_single i]
    · simp [u]
    · intro j _ hj
      simp [u,hj]
    · simp
  exact ⟨u,fun j => by unfold u; split <;> simp [hz],by rw [eq,eq,he]⟩

private theorem norm_mono_radius (r : Fin s → ℝ) (z : Fin s → ℂ)
    (hz : ∀ j, ‖z j‖ = Real.exp (r j)) (d : Box s n) :
    ‖mono z d‖ = Real.exp (charge r d) := by
  simp only [mono,charge,norm_prod,norm_pow,hz,Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm,Real.exp_nat_mul]

private theorem square_pair (u a b : ℂ) (hu : ‖u‖ = 1) :
    ‖u * a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le (u*a) b
  rw [norm_mul,hu,one_mul] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖ - ‖b‖)]

variable [Fintype X]

include ρ in
theorem coefficient_sq (r : Fin s → ℝ) (d : Box s n) (S : Finset (Box s n)) (hd : d ∈ S)
    (a : Box s n → X → ℂ) (B : ℝ)
    (bound : ∀ z : Fin s → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖∑ e ∈ S, mono z e * a e x‖ ^ 2 ≤ B) :
    Real.exp (charge r d) ^ 2 * (∑ x, ‖a d x‖ ^ 2) ≤ B := by
  induction S using Finset.strongInductionOn generalizing a B with
  | _ S ih =>
    by_cases h : ∃ e ∈ S, e ≠ d
    · obtain ⟨e,he,hed⟩ := h
      obtain ⟨u,hu,hopp⟩ := opposite ρ e d hed
      let b (m : Box s n) (x : X) := (mono u d + mono u m) * a m x
      have hn : ‖mono u d‖ = 1 := by simp [mono,norm_prod,hu]
      have hb (x) : ‖b d x‖ ^ 2 = 4 * ‖a d x‖ ^ 2 := by
        unfold b
        rw [← two_mul,norm_mul,norm_mul,hn]
        norm_num
        ring
      have hs : Real.exp (charge r d) ^ 2 * (∑ x, ‖b d x‖ ^ 2) ≤ 4 * B := by
        refine ih _ (Finset.erase_ssubset he) (Finset.mem_erase.mpr ⟨hed.symm,hd⟩) b _ ?_
        intro z hz
        have hu' (j) : ‖(u*z) j‖ = Real.exp (r j) := by simp [hu,hz]
        have eq (x : X) : (∑ m ∈ S.erase e, mono z m * b m x) =
            mono u d * (∑ m ∈ S, mono z m * a m x) + ∑ m ∈ S, mono (u*z) m * a m x := by
          rw [Finset.sum_erase_eq_sub he,show b e x = 0 by simp [b,hopp],mul_zero,sub_zero,
            Finset.mul_sum,← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hmul : mono (u*z) m = mono u m * mono z m := by
            simp only [mono,Pi.mul_apply,mul_pow,Finset.prod_mul_distrib]
          rw [hmul]
          unfold b
          ring
        simp only [eq]
        refine (Finset.sum_le_sum (fun x _ => square_pair (mono u d)
          (∑ m ∈ S, mono z m * a m x) (∑ m ∈ S, mono (u*z) m * a m x) hn)).trans ?_
        rw [← Finset.mul_sum,Finset.sum_add_distrib]
        linarith only [bound z hz,bound _ hu']
      simp only [hb,← Finset.mul_sum] at hs
      linarith only [hs]
    · push Not at h
      have e : S = {d} := by ext x; simp only [Finset.mem_singleton]; exact ⟨h x,by rintro rfl; exact hd⟩
      subst S
      let z (j : Fin s) : ℂ := Real.exp (r j)
      have hz (j) : ‖z j‖ = Real.exp (r j) := by simp [z]
      simpa only [Finset.sum_singleton,norm_mul,norm_mono_radius r z hz,mul_pow,
        ← Finset.mul_sum] using bound z hz

variable {D k : ℕ} {F : X → Poly A s}

omit [Fintype X] [IsAlgClosed A] in
theorem eval_box (hd : Degree F D) (x : X) (z : Fin s → ℂ) :
    MvPolynomial.eval₂Hom ρ z (F x) = ∑ e : Box s (D+1), mono z e * ρ (col F e x) := by
  let f (m : Exp s) := ρ ((F x).coeff m) * ∏ j, z j ^ m j
  have hs : (F x).support ⊆ Finset.univ.image (exponent (s := s) (n := D + 1)) := by
    intro m hm
    obtain ⟨e,he⟩ := support_box (hd x) hm
    exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  change ∑ m ∈ (F x).support, f m = _
  rw [Finset.sum_subset hs (f := f) (fun m _ hm => by
    simp [f,MvPolynomial.notMem_support_iff.mp hm]),Finset.sum_image exponent_injective.injOn]
  exact Finset.sum_congr rfl fun e _ => mul_comm _ _

end FLT215.Tables.GridFinite

namespace FLT215
open Tables.GridFinite
open scoped Classical

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Algebra K A] [IsAlgClosed A]
  [Finite X] {ζ : A} {M : ℕ} [NeZero M] {s D k : ℕ} (ρ : A →+* ℂ)

def TorusBound (F : X → Poly A s) (r : Fin s → ℝ) (L : ℝ) : Prop :=
  ∀ z : Fin s → ℂ, (∀ j, ‖z j‖ = Real.exp (r j)) →
    Real.sqrt (∑ᶠ x, ‖MvPolynomial.eval₂Hom ρ z (F x)‖ ^ 2) ≤ Real.exp L

theorem LabelTable.coefficient_bound (F : LabelTable K ζ M X s) (hζ : IsPrimitiveRoot ζ M)
    (hd : Degree F.poly D) {r : Fin s → ℝ} {L : ℝ} (hb : TorusBound ρ F.poly r L)
    (e : F.Index D k) :
    Real.log ((F.orbit hζ e).magnitude ρ) + charge r e.val ≤ k * L := by
  let _ := Fintype.ofFinite X
  let a (d : Box s (k*D+1)) (x : Fin k → X) := ρ (col (power F.poly k) d x)
  have h : Real.exp (charge r e.val) ^ 2 * (∑ x, ‖a e.val x‖ ^ 2) ≤ Real.exp (k * L) ^ 2 := by
    refine coefficient_sq ρ r e.val Finset.univ (Finset.mem_univ _) a _ ?_
    intro z hz
    let T (x : X) := MvPolynomial.eval₂Hom ρ z (F.poly x)
    have he (x : Fin k → X) : (∑ d, mono z d * a d x) = ∏ i, T (x i) := by
      unfold a
      rw [← eval_box ρ (power_degree hd k),power,map_prod]
    simp only [he,Fourier.tensor_sq_sum,Real.exp_nat_mul,pow_right_comm (Real.exp L) k 2]
    have hz' := hb z hz
    rw [finsum_eq_sum_of_fintype] at hz'
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Real.sqrt_le_left (Real.exp_pos _).le).mp hz') k
  have ha : 0 < ∑ x, ‖a e.val x‖ ^ 2 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp e.property
    have hn : a e.val x ≠ 0 := (map_ne_zero_iff ρ ρ.injective).mpr hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨x,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)⟩
  unfold Fourier.Orbit.magnitude
  rw [F.orbit_one,finsum_eq_sum_of_fintype]
  change Real.log (Real.sqrt (∑ x, ‖a e.val x‖ ^ 2)) + _ ≤ _
  rw [← Real.exp_le_exp,Real.exp_add,Real.exp_log (Real.sqrt_pos.mpr ha)]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le).mp
  rw [mul_pow,Real.sq_sqrt ha.le,mul_comm]
  exact h

end FLT215

#print axioms FLT215.Tables.GridFinite.coefficient_sq
#print axioms FLT215.Tables.GridFinite.eval_box
#print axioms FLT215.LabelTable.coefficient_bound
