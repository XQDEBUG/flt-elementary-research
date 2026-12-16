import TriangularPrice215
import WindowOutput215

/-! Project just the newly appended slot. All retained coefficients,
including any correlated labels on the old rows, are left untouched. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.PowerShear.Jet
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Tables.GridFinite Tables.GridFinite.Precision
open Filter Topology
open scoped Classical

variable {I V Y S K : Type} [Fintype I] [Field K] [Finite Y] [Finite V]
  {v : AbsoluteValue K ℝ} {hv : IsNonarchimedean v} {W : Finset S → ℝ}
  (P : Price W v) (a b : S) (L : Layout S V) (T : V → Y → K)
  (u : I → K) (η : integers hv) (x : Y → I → integers hv) (w : K)

theorem project_slot (p : Y → integers hv) (n : ℕ) :
    cost P a b L T (bundle u w η x 0) n ≤ cost P a b L T (bundle u w η x p) n := by
  refine triangular_price P a b (L.prod (grid a b (Option I) Y n)) _ _
    (fun z => z.2.1 none) (fun z => z.2.2.2 none)
    (fun _ _ h => congrFun (h.2.1 rfl) none)
    (fun _ _ h => congrFun (congrArg Prod.snd (h.2.2 rfl)) none) ?_ ?_
  · rintro ⟨t,k,y,l⟩ h
    by_contra! he
    have hlt : (k none).val < (l none).val := he
    exact h (by simp [array,bundle,entry,Fintype.prod_option,addSlot,row_binomial,
      Nat.choose_eq_zero_of_lt hlt])
  · rintro ⟨t,k,y,l⟩
    simp only [array,bundle,entry,Fintype.prod_option,addSlot,Pi.zero_apply,map_zero]
    by_cases he : l none = k none
    · simp [he,row_binomial]
    · have hz : (row w ((integers hv).subtype η) 0 (k none).val).coeff (l none).val = 0 := by
        simp only [row,map_zero,zero_add,← mul_assoc,← map_mul,mul_pow,← map_pow,
          Polynomial.coeff_C_mul_X_pow,Fin.val_inj,if_neg he]
      simp only [he,hz,zero_mul,mul_zero,ite_false]

theorem net_nonneg (hT : T ≠ 0) (hu : ∀ i, 0 < v (u i)) (hs : ∀ i, v (u i) < 1)
    (hw : 0 < v w) (hw' : v w < 1) (p : Y → integers hv) :
    total P a b L T u η x ≤ expanded P a b L T u η x w p -
      (⨆ n, zeroCost P a b w η.val n) := by
  have h₀ := extended_levels P a b L T u η x hT hu hs w hw hw' 0
  have h₁ := extended_levels P a b L T u η x hT hu hs w hw hw' p
  rw [← zero_limit P a b L T u η x hT hu hs w hw hw',le_sub_comm,sub_le_sub_iff_right]
  refine le_of_tendsto' h₀.1 fun n => ?_
  have h := project_slot P a b L T u η x w p n
  unfold bundle at h
  rw [level_eq _ _ _ _ _ _ _ _ hT,level_eq _ _ _ _ _ _ _ _ hT,WithBot.coe_le_coe] at h
  exact h.trans (h₁.2 n)

end FLT215.PowerShear.Jet

namespace FLT215.Windows
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Tables Tables.RearWord Tables.GridFinite Tables.GridFinite.Window Tables.GridFinite.Entry
open Tables.GridFinite.Precision PowerShear PowerShear.Rectangle Filter Topology
open scoped Classical NumberField

variable {A : Type} [Field A] {ζ : A} {M : ℕ} [NeZero M] {E : Letters ζ M}
  {K : Type} [Field K] [NumberField K] [Algebra K A]
  {I T : Type} [Fintype I] [Finite T] {W : RearWord} {U : I → Type} [∀ i, Fintype (U i)]
  (D : Windows K E W T U) {v : AbsoluteValue A ℝ} {P : PlanePrice v} [IsAlgClosed A]
  {r : ℕ} (ι : Fin (width I) ↪ Fin r) {w : Fin r → ℝ}
  (Q : RationalPrice P w) (B : RationalPrice P (w ∘ ι)) (hv : v.IsNontrivial)
  (hw : ∀ i : I, (privateVars i).Strict (D.formal i) (w ∘ ι))
  {η : integers Q.price.ultra} {F : SectionData η}
  (h : (D.batch ι Q B hv hw).Covered F)
  {d : ℕ} {O J : Type} [Fintype O] [Fintype J]
  (S : LabelAction.Sites (D.action d) O J) (a b : Plane)

theorem output_mono (u : RatField A r) (hu : 0 < Q.av u) (hu' : Q.av u < 1)
    (q : D.all.Inputs → F.B) :
    D.allNet ι Q B hv hw h S a b ≤ D.outputNet ι Q B hv hw h S a b u q := by
  intro R
  have he := Jet.net_nonneg Q.price a b (S.actual R) (D.seed ι (w := w) d)
    (D.scalar ι (w := w)) η (fun y i => F.lift (D.readings ι Q B hv hw h y i)) u
    (D.seed_ne ι) (fun i => (D.local_entry ι Q B hv hw i).1)
    (fun i => (D.local_entry ι Q B hv hw i).2.1) hu hu' (F.lift ∘ q)
  unfold Jet.total Jet.levels at he
  rw [D.repeat_seed] at he
  exact sub_le_sub (sub_le_sub he le_rfl) le_rfl

end FLT215.Windows

#print axioms FLT215.PowerShear.Jet.project_slot
#print axioms FLT215.PowerShear.Jet.net_nonneg
#print axioms FLT215.Windows.output_mono
