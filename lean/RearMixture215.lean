import MixtureLimit215

/-! A single limiting mixture chosen before the tests. The signed
expression retains the cold comparison at the running distance, while
the local term can first be evaluated at a smaller fixed distance. -/

set_option autoImplicit false
noncomputable section
namespace FLT215.Mixture
open Filter Topology Set
open scoped Classical

variable {Ω : Type*} {m : ℕ} {V : Type} (P : ℝ → Mixture Ω m) (Q : Mixture Ω m)
  (R : (ℝ → Ω) → Ω → Prop) {u : Ultrafilter ℝ}

theorem rear_passage (hu : (u : Filter ℝ) ≤ atTop)
    (hQ : ∀ (f : ℝ → Ω → ℝ) (g : Ω → ℝ),
      (∀ p q, R p q → Tendsto (fun i => f i (p i)) u (𝓝 (g q))) →
      Tendsto (fun i => (P i).mean (f i)) u (𝓝 (Q.mean g)))
    (s : Finset V) (w : V → ℝ) (hw : ∀ a, 0 ≤ w a)
    (B : Ω → V → ℝ → ℝ) (b : Ω → V → ℝ) (C D : ℝ → ℝ) (c d z : ℝ)
    (hC : Tendsto C atTop (𝓝 c)) (hD : Tendsto D atTop (𝓝 d))
    (dec : ∀ p a, AntitoneOn (B p a) (Ioi 0))
    (fixed : ∀ p q, R p q → ∀ a r, 0 < r →
      Tendsto (fun i => B (p i) a r) u (𝓝 (B q a r)))
    (hB : ∀ p a, Tendsto (B p a) atTop (𝓝 (b p a)))
    (bound : ∀ i, 0 < i → (P i).mean (fun p => ∑ a ∈ s, w a * (C i - B p a i)) +
      (C i - D i) ≤ z) :
    Q.mean (fun p => ∑ a ∈ s, w a * (c - b p a)) + (c - d) ≤ z := by
  have hlim : Tendsto (fun r => Q.mean (fun p => ∑ a ∈ s, w a * (c - B p a r))) atTop
      (𝓝 (Q.mean (fun p => ∑ a ∈ s, w a * (c - b p a)))) :=
    tendsto_finsetSum Finset.univ fun j _ => (tendsto_finsetSum s fun a _ =>
      ((hB (Q.point j) a).const_sub c).const_mul (w a)).const_mul (Q.weight j)
  refine le_of_tendsto (hlim.add_const (c - d)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hc := hC.mono_left hu
  have hx := hQ (fun i p => ∑ a ∈ s, w a * (C i - B p a r))
    (fun p => ∑ a ∈ s, w a * (c - B p a r)) (fun p q hp =>
      tendsto_finsetSum s fun a _ => (hc.sub (fixed p q hp a r hr)).const_mul (w a))
  refine le_of_tendsto (hx.add (hc.sub (hD.mono_left hu))) ?_
  filter_upwards [(eventually_ge_atTop r).filter_mono hu] with i hi
  have hip := hr.trans_le hi
  refine le_trans (add_le_add ?_ le_rfl) (bound i hip)
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ((P i).pos j).le
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (dec ((P i).point j) a hr hip hi) _) (hw a)

end FLT215.Mixture

#print axioms FLT215.Mixture.rear_passage
