import GridBridge215

/-! Nonzero polynomial tables with general coefficients. The price is the
limit of the actual power scores, with no choice of evaluation tuple. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology Set
open scoped Classical

variable {S X K : Type} [Finite X] [Field K] {s D : ℕ} {F : X → Poly K s}
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} {t : Finset S} {M : Layout S X}

def polynomialPrice (P : FlexPrice S v) (M : Layout S X) (F : X → Poly K s)
    (D : ℕ) (w : Fin s → ℝ) : ℝ := limUnder atTop (fun k => score P M F D k w)

theorem score_continuous (P : FlexPrice S v) (M : Layout S X) (hf : F ≠ 0)
    (hd : Degree F D) (k : ℕ) : Continuous (score P M F D k) := by
  let _ := active_nonempty (power_ne hf k) (power_degree hd k)
  let f (e : Active (power F k) (k*D)) (w : Fin s → ℝ) :=
    P.real (M.pow k) (col (power F k) e.val) - charge w e.val
  have hc (e) : Continuous (f e) := continuous_const.sub
    (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const)
  have he : score P M F D k = fun w =>
      (Finset.univ.sup' Finset.univ_nonempty (fun e => f e w)) / (k : ℝ) := by
    funext w
    rw [Finset.sup'_univ_eq_ciSup]
    rfl
  rw [he]
  exact (Continuous.finset_sup'_apply (f := f) Finset.univ_nonempty (fun i _ => hc i)).div_const _

variable [IsAlgClosed K] (P : Price W v) (hv : v.IsNontrivial) (ht : t.Nonempty)
  (hl : M.supp ⊆ t) (hf : F ≠ 0) (hd : Degree F D)

include hv ht hl hf hd in
theorem polynomial_spec :
    let z := polynomialPrice P.toFlexPrice M F D
    Continuous z ∧ TendstoUniformly (score P.toFlexPrice M F D) z atTop ∧
      (∀ w, GridLimit (fun k => score P.toFlexPrice M F D k w) (gridError (W t) s D) (z w)) ∧
      ∀ b, (∀ j, b j ≠ 0) → z (weight v b) = center P.toFlexPrice M F b := by
  let _ := infinite_residue P.ultra
  intro z
  obtain ⟨p,hp,hu,hg⟩ := grid_limit_of_dense (attainable_dense hv s)
    (score P.toFlexPrice M F D) (fun k _ => score_continuous P.toFlexPrice M hf hd k)
    (gridError_tendsto (W t) s D) (by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨center P.toFlexPrice M F b,fun k hk => finite_grid P ht hl hf hd hb hk⟩)
  have hzp : z = p := funext fun w => (hg w).tendsto.limUnder_eq
  rw [hzp]
  exact ⟨hp,hu,hg,fun b hb => (hg _).eq_of_bound (gridError_tendsto _ _ _)
    (fun _ hk => finite_grid P ht hl hf hd hb hk)⟩

variable {I : Type*} {l : Filter I} [l.NeBot]

include hv ht hl hf hd in
/-- The coefficients and the weights can converge on the same filter.
No common rate in the power index or convergence of unit maximizers is used. -/
theorem polynomial_tendsto {av : I → AbsoluteValue K ℝ} (Q : ∀ i, Price W (av i))
    (hq : ∀ i, (av i).IsNontrivial) (w : I → Fin s → ℝ) (z : Fin s → ℝ)
    (hw : Tendsto w l (𝓝 z))
    (coeff : ∀ k : ℕ, 0 < k → ∀ e : Active (power F k) (k * D),
      Tendsto (fun i => (Q i).real (M.pow k) (col (power F k) e.val)) l
        (𝓝 (P.real (M.pow k) (col (power F k) e.val)))) :
    Tendsto (fun i => polynomialPrice (Q i).toFlexPrice M F D (w i)) l
      (𝓝 (polynomialPrice P.toFlexPrice M F D z)) := by
  let B (i : I) (k : ℕ) := score (Q i).toFlexPrice M F D k (w i)
  let C (i : I) := polynomialPrice (Q i).toFlexPrice M F D (w i)
  have fixed (k : ℕ) (hk : 0 < k) : Tendsto (fun i => B i k) l
      (𝓝 (score P.toFlexPrice M F D k z)) := by
    let _ := active_nonempty (power_ne hf k) (power_degree hd k)
    let f (e : Active (power F k) (k*D)) (i : I) :=
      (Q i).real (M.pow k) (col (power F k) e.val) - charge (w i) e.val
    let g (e : Active (power F k) (k*D)) :=
      P.real (M.pow k) (col (power F k) e.val) - charge z e.val
    have hc (e) : Tendsto (f e) l (𝓝 (g e)) :=
      (coeff k hk e).sub (tendsto_finsetSum _ fun j _ =>
        ((tendsto_pi_nhds.mp hw) j).mul_const _)
    have ht' := (Tendsto.finset_sup'_nhds_apply (f := f) (g := g) Finset.univ_nonempty
      (fun e _ => hc e)).div_const (k : ℝ)
    simp only [Finset.sup'_univ_eq_ciSup] at ht'
    exact ht'
  obtain ⟨y,hy,hy',_⟩ := grid_limit_of_fixed_powers B C (gridError_tendsto (W t) s D)
    (fun k hk => Eventually.of_forall fun i =>
      ((polynomial_spec (Q i) (hq i) ht hl hf hd).2.2.1 (w i)).bound k hk) fixed
  have he : polynomialPrice P.toFlexPrice M F D z = y := hy.tendsto.limUnder_eq
  rw [he]
  exact hy'

end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.score_continuous
#print axioms FLT215.Tables.GridFinite.polynomial_spec
#print axioms FLT215.Tables.GridFinite.polynomial_tendsto
