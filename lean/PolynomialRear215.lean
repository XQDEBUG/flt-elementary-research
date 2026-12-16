import PolynomialPrice215

/-! Passage to changing samples for one polynomial table, with no
uniform grid bound as the rear distance varies. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Tables.GridFinite
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology Set

variable {I D : Type} {l : Filter I} [l.NeBot] [Fintype D]

/-- Only an upper bound for each separate draw is needed for the
one-sided step. The common lower bound is used for the limiting draw. -/
theorem decreasing_of_upper (f : ℝ → ℝ) (hc : ConvexOn ℝ (Ioi 0) f)
    (hu : ∃ C, ∀ r, 0 < r → f r ≤ C) : AntitoneOn f (Ioi 0) := by
  obtain ⟨C,hC⟩ := hu
  intro a ha b hb hab
  rcases hab.eq_or_lt with h | h
  · exact (congrArg f h).ge
  by_contra! bad
  let s := (f b - f a) / (b - a)
  have hs : 0 < s := div_pos (sub_pos.mpr bad) (sub_pos.mpr h)
  obtain ⟨u,hu⟩ := exists_gt (max 0 ((C - f b) / s))
  have hbu := lt_add_of_pos_right b ((le_max_left _ _).trans_lt hu)
  have hp : 0 < b + u := lt_trans hb hbu
  have ht := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hu)
  have hz : s ≤ (f (b+u) - f b) / (b+u-b) := hc.slope_mono_adjacent ha hp h hbu
  linarith only [(le_div_iff₀ (sub_pos.mpr hbu)).mp hz,ht,hC _ hp]

theorem limit_of_rear_draws (B : I → ℝ → ℝ) (F : ℝ → ℝ)
    (dec : ∀ i, AntitoneOn (B i) (Ioi 0))
    (fixed : ∀ r, 0 < r → Tendsto (fun i => B i r) l (𝓝 (F r)))
    (low : ∃ C, ∀ r, 0 < r → ∀ᶠ i in l, C ≤ B i r) :
    Tendsto F atTop (𝓝 (limUnder atTop F)) := by
  obtain ⟨C,hC⟩ := low
  let g (r : ℝ) := F (max 1 r)
  have pos (r : ℝ) : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have anti : Antitone g := fun a b h => le_of_tendsto_of_tendsto'
    (fixed _ (pos b)) (fixed _ (pos a)) (fun i => dec i (pos a) (pos b) (max_le_max_left _ h))
  have hl : BddBelow (range g) := by
    refine ⟨C,?_⟩
    rintro _ ⟨r,rfl⟩
    exact ge_of_tendsto (fixed _ (pos r)) (hC _ (pos r))
  have h : Tendsto F atTop (𝓝 (⨅ r, g r)) := by
    refine (tendsto_atTop_ciInf anti hl).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact congrArg F (max_eq_right hr)
  rwa [h.limUnder_eq]

variable {S X K : Type} [Finite X] [Field K] [IsAlgClosed K] {s n : ℕ}
  {W : Finset S → ℝ} {F : X → Poly K s}

def rearPrice {v : AbsoluteValue K ℝ} (P : Price W v) (M : ℝ → Layout S X)
    (F : X → Poly K s) (n : ℕ) (z : Fin s → ℝ) (rear : ℝ → ℝ) (r : ℝ) : ℝ :=
  polynomialPrice P.toFlexPrice (M r) F n z - rear r

/-- In the application D indexes pairs of a draw and a place. Only
constant coefficient tables need converge for each fixed distance. -/
theorem polynomial_rear (M : ℝ → Layout S X) (t : ℝ → Finset S)
    (ht : ∀ r, 0 < r → (t r).Nonempty) (hm : ∀ r, 0 < r → (M r).supp ⊆ t r)
    (hf : F ≠ 0) (hd : Degree F n) (rear : ℝ → ℝ)
    {v : I → D → AbsoluteValue K ℝ} {av : D → AbsoluteValue K ℝ}
    (P : ∀ i d, Price W (v i d)) (Q : ∀ d, Price W (av d))
    (hp : ∀ i d, (v i d).IsNontrivial) (hq : ∀ d, (av d).IsNontrivial)
    (z : I → D → Fin s → ℝ) (y : D → Fin s → ℝ)
    (hz : ∀ d, Tendsto (fun i => z i d) l (𝓝 (y d)))
    (coeff : ∀ d r, 0 < r → ∀ k : ℕ, 0 < k → ∀ e : Active (power F k) (k * n),
      Tendsto (fun i => (P i d).real ((M r).pow k) (col (power F k) e.val)) l
        (𝓝 ((Q d).real ((M r).pow k) (col (power F k) e.val))))
    (R H : I → ℝ) (w : I → D → ℝ) (mass : D → ℝ) (a c : ℝ)
    (hR : Tendsto R l atTop) (hH : Tendsto H l (𝓝 a))
    (hw : ∀ i d, 0 ≤ w i d) (hwlim : ∀ d, Tendsto (fun i => w i d) l (𝓝 (mass d))) :
    let B := fun i d => rearPrice (P i d) M F n (z i d) rear
    let A := fun d => rearPrice (Q d) M F n (y d) rear
    (∀ i d, ConvexOn ℝ (Ioi 0) (B i d)) →
    (∀ i d, ∃ C, ∀ r, 0 < r → B i d r ≤ C) →
    (∀ d, ∃ C, ∀ r, 0 < r → ∀ᶠ i in l, C ≤ B i d r) →
    (∀ᶠ i in l, H i - ∑ d, w i d * B i d (R i) ≤ c) →
    (∀ d, Tendsto (A d) atTop (𝓝 (limUnder atTop (A d)))) ∧
      a - ∑ d, mass d * limUnder atTop (A d) ≤ c := by
  intro B A conv upper lower bound
  have dec (i d) := decreasing_of_upper (B i d) (conv i d) (upper i d)
  have fixed (d r) (hr : 0 < r) : Tendsto (fun i => B i d r) l (𝓝 (A d r)) :=
    (polynomial_tendsto (Q d) (hq d) (ht r hr) (hm r hr) hf hd (fun i => P i d)
      (fun i => hp i d) (fun i => z i d) (y d) (hz d) (coeff d r hr)).sub_const (rear r)
  have net (d) := limit_of_rear_draws (fun i => B i d) (A d)
    (fun i => dec i d) (fixed d) (lower d)
  exact ⟨net,moving_rear R H w B mass A _ a c hR hH hw hwlim dec fixed net bound⟩

end FLT215.Tables.GridFinite

#print axioms FLT215.Tables.GridFinite.decreasing_of_upper
#print axioms FLT215.Tables.GridFinite.limit_of_rear_draws
#print axioms FLT215.Tables.GridFinite.polynomial_rear
