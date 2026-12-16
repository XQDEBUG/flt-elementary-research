import Fourier215
import Tables215
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum

/-! The two finite projection inequalities of Section 13. The inverse
keeps the local modulus of M. The forward estimate applies to every
projection, including the one selected with the cold price. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Fourier
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {X S F : Type} [Field F] [Finite X] {M : ℕ} [NeZero M]
  {ζ : F} (hζ : IsPrimitiveRoot ζ M) (A : (ZMod M)ˣ → X → F)
  (L : Layout S X) {W : Finset S → ℝ} {v : AbsoluteValue F ℝ}
  (P : Price W v) {s : Finset S} (hs : s.Nonempty) (hl : L.supp ⊆ s)

include hζ in
theorem root_unit (w : AbsoluteValue F ℝ) : w ζ = 1 := by
  apply (pow_left_inj₀ (w.nonneg ζ) zero_le_one (NeZero.ne M)).mp
  rw [← map_pow, hζ.pow_eq_one, map_one, one_pow]

include hζ hs hl in
theorem projection_upper (hn : A 1 ≠ 0)
    (perm : ∀ h, ∃ e : Equiv.Perm X, L.Local L e ∧ ∀ x, A h x = A 1 (e x))
    (N j : ℕ) :
    P.val (L.pow N) (tensorProjection ζ A N j) ≤
      ↑((N : ℝ) * P.real L (A 1) + W s * Real.log M) := by
  have hg (h : (ZMod M)ˣ) : P.val L (A h) = P.val L (A 1) := by
    obtain ⟨e,he,ha⟩ := perm h
    exact P.val_equiv e he ha
  have hb (h : (ZMod M)ˣ) :
      P.val (L.pow N) (ζ ^ ((h : ZMod M).val * j) • tpow (A h) N) ≤
        ↑((N : ℝ) * P.real L (A 1)) := by
    rw [P.val_smul, map_pow, root_unit hζ, one_pow, logBot_one, zero_add, P.val_tpow,
      hg, P.val_eq_real _ hn, ← WithBot.coe_nsmul, nsmul_eq_mul]
  rw [projection_table, WithBot.coe_add]
  refine (P.val_sum_le hs ((L.supp_pow N).trans hl) hb).trans (add_le_add le_rfl ?_)
  apply WithBot.coe_le_coe.mpr
  apply mul_le_mul_of_nonneg_left _ (P.width_nonneg _ hs)
  apply Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
  rw [ZMod.card_units_eq_totient]
  exact Nat.cast_le.mpr (Nat.totient_le M)

include hζ hs hl in
theorem projection_lower (hn : A 1 ≠ 0) (N : ℕ) :
    ∃ j : Fin M, tensorProjection ζ A N j ≠ 0 ∧
      (N : ℝ) * P.real L (A 1) + Real.log (v M) - W s * Real.log M ≤
        P.real (L.pow N) (tensorProjection ζ A N j) := by
  have : NeZero (M : F) := hζ.neZero'
  let B (j : ℕ) := ζ⁻¹ ^ j • tensorProjection ζ A N j
  have hi : (∑ j : Fin M, B j) = (M : F) • tpow (A 1) N := by
    rw [Fin.sum_univ_eq_sum_range B]
    change _ = (M : F) • (fun x : Fin N → X => ∏ i, A 1 (x i))
    rw [inverse_table hζ A N, smul_inv_smul₀ (NeZero.ne (M : F))]
  obtain ⟨j,hj⟩ := P.exists_term hs ((L.supp_pow N).trans hl) (fun j : Fin M => B j)
  rw [hi, P.val_smul, logBot_of_ne_zero (v.pos (NeZero.ne (M : F))).ne',
    P.val_tpow, P.val_eq_real _ hn, ← WithBot.coe_nsmul, nsmul_eq_mul, ← WithBot.coe_add,
    Fintype.card_fin] at hj
  unfold B at hj
  rw [P.val_smul, map_pow, map_inv₀, root_unit hζ, inv_one, one_pow, logBot_one, zero_add] at hj
  have hjn : tensorProjection ζ A N j ≠ 0 := by
    intro hz
    rw [hz, P.val_zero, WithBot.bot_add] at hj
    exact WithBot.coe_ne_bot (le_bot_iff.mp hj)
  rw [P.val_eq_real _ hjn, ← WithBot.coe_add, WithBot.coe_le_coe] at hj
  exact ⟨j,hjn,by linarith only [hj]⟩

include hζ hs hl in
theorem projected_dominance (H : Price W (trivAV F)) (hn : A 1 ≠ 0)
    (perm : ∀ h, ∃ e : Equiv.Perm X, L.Local L e ∧ ∀ x, A h x = A 1 (e x))
    (old : ∀ (N : ℕ) (j : Fin M), P.val (L.pow N) (tensorProjection ζ A N j) ≤
      H.val (L.pow N) (tensorProjection ζ A N j)) : P.real L (A 1) ≤ H.real L (A 1) := by
  apply Tables.projected_upper _ _ (W s * Real.log M) (Real.log (v M))
  intro N _
  obtain ⟨j,hj,h⟩ := projection_lower hζ A L P hs hl hn N
  have ha := old N j
  have hb := projection_upper hζ A L H hs hl hn perm N j
  rw [P.val_eq_real _ hj, H.val_eq_real _ hj, WithBot.coe_le_coe] at ha
  rw [H.val_eq_real _ hj, WithBot.coe_le_coe] at hb
  exact ⟨_,_,h,ha,hb⟩

end FLT215.Fourier

#print axioms FLT215.Fourier.projection_upper
#print axioms FLT215.Fourier.projection_lower
#print axioms FLT215.Fourier.projected_dominance
