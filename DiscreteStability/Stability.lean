/-
Copyright (c) 2026 B. J. Ridenhour. Released under Apache 2.0 license as described in the file LICENSE.

# Stability and asymptotic stability (Section 5): Theorem 5.1 and Corollary 5.3

Main statements use the matrix step condition (`CurvBound g A (closedBall x̄ r₀)` and
`StepCurv (P k) A (κ k)`), with suffix `_mat`; the isotropic statements (`A = L • id`,
`κ k = L λₙ(P_k)`) follow as corollaries.

Terminology (v1.1): `UniformlyStableAttractive` is the property called uniform asymptotic
stability in v1.0 (Hartman's convention: uniform stability plus attraction from a ball whose
radius does not depend on `k₀`; the rate may depend on `k₀`). `UniformlyAsympStable` now
denotes the stronger standard notion, which also asks for a uniform attraction time.
-/
import DiscreteStability.Ascent

open scoped RealInnerProductSpace Topology
open Set Metric Filter

namespace DiscreteStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **H0_Δ** (on the ball `B̄_{r₀}(x̄)`): `f` has gradient `g` there and `g` is `L`-Lipschitz there. -/
structure LocalHyp (f : E → ℝ) (g : E → E) (xbar : E) (r₀ L : ℝ) : Prop where
  r₀_pos : 0 < r₀
  L_nonneg : 0 ≤ L
  grad : ∀ z ∈ closedBall xbar r₀, HasFDerivAt f (innerSL ℝ (g z)) z
  lip : ∀ u ∈ closedBall xbar r₀, ∀ v ∈ closedBall xbar r₀, ‖g u - g v‖ ≤ L * ‖u - v‖

/-- **H1**: `x̄` is an isolated (strict) local maximum of `f`. -/
def IsolatedMax (f : E → ℝ) (xbar : E) : Prop :=
  ∃ r > 0, ∀ x, x ≠ xbar → dist x xbar ≤ r → f x < f xbar

/-- **H2**: `x̄` is an isolated critical point of `f` (gradient `g`). -/
def IsolatedCrit (g : E → E) (xbar : E) : Prop :=
  ∃ r > 0, ∀ x, x ≠ xbar → dist x xbar ≤ r → g x ≠ 0

/-- Uniform stability of `x̄` for (Δ): `δ` does not depend on the starting index `k₀`. -/
def UniformlyStable (P : ℕ → E →L[ℝ] E) (g : E → E) (xbar : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (k₀ : ℕ) (x : ℕ → E), IsOrbit P g k₀ x →
    dist (x k₀) xbar < δ → ∀ k ≥ k₀, dist (x k) xbar < ε

/-- Uniform stability and attractivity (Hartman's "uniform asymptotic stability", used in
RR2018 and in v1.0 under the name `UniformlyAsympStable`): uniform stability plus a uniform
`δ` of attraction; the speed of convergence may depend on `k₀`. -/
def UniformlyStableAttractive (P : ℕ → E →L[ℝ] E) (g : E → E) (xbar : E) : Prop :=
  UniformlyStable P g xbar ∧
    ∃ δ > 0, ∀ (k₀ : ℕ) (x : ℕ → E), IsOrbit P g k₀ x →
      dist (x k₀) xbar < δ → Tendsto x atTop (𝓝 xbar)

/-- Uniform asymptotic stability in the standard sense (e.g. Khalil 2002, §4.5): uniform
stability plus uniform attractivity, i.e. a time `T(ε)` independent of `k₀` and of the
starting point in `B_δ(x̄)`. -/
def UniformlyAsympStable (P : ℕ → E →L[ℝ] E) (g : E → E) (xbar : E) : Prop :=
  UniformlyStable P g xbar ∧
    ∃ δ > 0, ∀ ε > 0, ∃ T : ℕ, ∀ (k₀ : ℕ) (x : ℕ → E), IsOrbit P g k₀ x →
      dist (x k₀) xbar < δ → ∀ k ≥ k₀ + T, dist (x k) xbar < ε

/-- The standard notion implies Hartman's. -/
theorem UniformlyAsympStable.stableAttractive {P : ℕ → E →L[ℝ] E} {g : E → E} {xbar : E}
    (h : UniformlyAsympStable P g xbar) : UniformlyStableAttractive P g xbar := by
  obtain ⟨hs, δ, hδ, hT⟩ := h
  refine ⟨hs, δ, hδ, fun k₀ x hx hx0 => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := hT ε hε
  exact ⟨k₀ + T, fun n hn => hT k₀ x hx hx0 n hn⟩

variable {f : E → ℝ} {g : E → E} {xbar : E} {r₀ L Λ : ℝ}
  {P : ℕ → E →L[ℝ] E} {lo hi : ℕ → ℝ}

theorem LocalHyp.continuousOn (hH : LocalHyp f g xbar r₀ L) : ContinuousOn f (closedBall xbar r₀) :=
  fun z hz => (hH.grad z hz).continuousAt.continuousWithinAt

theorem LocalHyp.continuousOn_grad (hH : LocalHyp f g xbar r₀ L) :
    ContinuousOn g (closedBall xbar r₀) :=
  continuousOn_of_lip hH.L_nonneg hH.lip

/-- At an interior local maximum the gradient vanishes. -/
theorem LocalHyp.grad_xbar_eq_zero (hH : LocalHyp f g xbar r₀ L) (hH1 : IsolatedMax f xbar) :
    g xbar = 0 := by
  obtain ⟨r, hr, hmax⟩ := hH1
  have hloc : IsLocalMax f xbar := by
    filter_upwards [Metric.ball_mem_nhds xbar hr] with y hy
    by_cases hyx : y = xbar
    · rw [hyx]
    · exact (hmax y hyx (le_of_lt (mem_ball.mp hy))).le
  have h0 := hloc.hasFDerivAt_eq_zero (hH.grad xbar (mem_closedBall_self hH.r₀_pos.le))
  have : ⟪g xbar, g xbar⟫ = 0 := by
    have := congrArg (fun φ => φ (g xbar)) h0
    simpa [innerSL_apply_apply] using this
  exact inner_self_eq_zero.mp this

variable [FiniteDimensional ℝ E]

/-- The barrier construction in the proof of Theorem 5.1(i), matrix form: for every `R > 0`
there are `0 < ρ ≤ R` and `δ > 0` such that every orbit started in `B_δ(x̄)` stays in
`B_ρ(x̄)`, and every step satisfies the weighted ascent inequality. -/
theorem trap_mat (hH : LocalHyp f g xbar r₀ L) {A : E →L[ℝ] E}
    (hA : CurvBound g A (closedBall xbar r₀)) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) {κ : ℕ → ℝ} (hκ : ∀ k, StepCurv (P k) A (κ k))
    (hS1 : ∀ k, κ k ≤ 2) (hH1 : IsolatedMax f xbar) {R : ℝ} (hR : 0 < R) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ R ∧ ρ ≤ r₀ ∧ (∀ y, y ≠ xbar → dist y xbar ≤ ρ → f y < f xbar) ∧
      ∃ δ > 0, ∀ (k₀ : ℕ) (x : ℕ → E), IsOrbit P g k₀ x → dist (x k₀) xbar < δ →
        ∀ k ≥ k₀, dist (x k) xbar < ρ ∧
          f (x k) + lo k * (2 - κ k) / 2 * ‖g (x k)‖ ^ 2 ≤ f (x (k + 1)) := by
  obtain ⟨r₁, hr₁, hmax⟩ := hH1
  have hgx := hH.grad_xbar_eq_zero ⟨r₁, hr₁, hmax⟩
  have hL := hH.L_nonneg
  set r := min R (min r₀ r₁) with hrdef
  have hr : 0 < r := lt_min hR (lt_min hH.r₀_pos hr₁)
  have hrR : r ≤ R := min_le_left _ _
  have hrr₀ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hrr₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hΛ0 : 0 ≤ Λ := (hP 0).hi_nonneg.trans (hΛ 0)
  set c := 1 + L * Λ with hcdef
  have hc1 : 1 ≤ c := by have := mul_nonneg hL hΛ0; linarith
  have hc0 : 0 < c := by linarith
  set ρ := r / (2 * c) with hρdef
  have hρ : 0 < ρ := by positivity
  have hcρ : c * ρ = r / 2 := by rw [hρdef]; field_simp
  have hρr : ρ ≤ r / 2 := by nlinarith
  -- each step from `B_ρ` stays in `B_r`
  have hseg : ∀ y k, dist y xbar < ρ → ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (y + τ • P k (g y)) xbar < r := by
    intro y k hy τ hτ
    have hyb : y ∈ closedBall xbar r₀ := mem_closedBall.mpr (by linarith)
    have hxb : xbar ∈ closedBall xbar r₀ := mem_closedBall_self hH.r₀_pos.le
    have h1 : ‖g y‖ ≤ L * ‖y - xbar‖ := by
      have := hH.lip y hyb xbar hxb
      rwa [hgx, sub_zero] at this
    have h2 : ‖P k (g y)‖ ≤ Λ * ‖g y‖ :=
      ((hP k).norm_le _).trans (mul_le_mul_of_nonneg_right (hΛ k) (norm_nonneg _))
    have h3 : ‖P k (g y)‖ ≤ (L * Λ) * ‖y - xbar‖ := by
      calc ‖P k (g y)‖ ≤ Λ * ‖g y‖ := h2
        _ ≤ Λ * (L * ‖y - xbar‖) := mul_le_mul_of_nonneg_left h1 hΛ0
        _ = (L * Λ) * ‖y - xbar‖ := by ring
    rw [dist_eq_norm] at hy ⊢
    have e : y + τ • P k (g y) - xbar = (y - xbar) + τ • P k (g y) := by abel
    rw [e]
    have hcy : c * ‖y - xbar‖ < c * ρ := mul_lt_mul_of_pos_left hy hc0
    calc ‖(y - xbar) + τ • P k (g y)‖ ≤ ‖y - xbar‖ + ‖τ • P k (g y)‖ := norm_add_le _ _
      _ = ‖y - xbar‖ + τ * ‖P k (g y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      _ ≤ ‖y - xbar‖ + 1 * ((L * Λ) * ‖y - xbar‖) := by
          gcongr
          · exact hτ.2
      _ = c * ‖y - xbar‖ := by rw [hcdef]; ring
      _ < r := by linarith
  -- weighted ascent at every point of `B_ρ`
  have hasc : ∀ y k, dist y xbar < ρ →
      f y + lo k * (2 - κ k) / 2 * ‖g y‖ ^ 2 ≤ f (y + P k (g y)) := by
    intro y k hy
    exact step_weighted_mat (S := closedBall xbar r₀) (hP k) (hκ k) (hS1 k)
      (fun τ hτ => mem_closedBall.mpr ((hseg y k hy τ hτ).le.trans hrr₀)) hH.grad hA
  -- the annulus `B̄_r \ B_ρ` and `m = min V > 0` there
  have hA' : IsCompact (closedBall xbar r \ ball xbar ρ) :=
    (isCompact_closedBall xbar r).diff isOpen_ball
  have hVc : ContinuousOn (fun y => f xbar - f y) (closedBall xbar r \ ball xbar ρ) :=
    continuousOn_const.sub (hH.continuousOn.mono
      (sdiff_subset.trans (closedBall_subset_closedBall hrr₀)))
  have hVpos : ∀ y ∈ closedBall xbar r \ ball xbar ρ, 0 < f xbar - f y := by
    intro y hy
    have hy1 : dist y xbar ≤ r := mem_closedBall.mp hy.1
    have hy2 : ρ ≤ dist y xbar := not_lt.mp (fun h => hy.2 (mem_ball.mpr h))
    have hne : y ≠ xbar := by
      intro h; rw [h, dist_self] at hy2; linarith
    linarith [hmax y hne (hy1.trans hrr₁)]
  obtain ⟨m, hm, hmA⟩ := exists_pos_lower_bound hA' hVc hVpos
  have hfc : ContinuousAt f xbar :=
    (hH.grad xbar (mem_closedBall_self hH.r₀_pos.le)).continuousAt
  obtain ⟨δ', hδ', hδ'f⟩ := Metric.continuousAt_iff.mp hfc m hm
  refine ⟨ρ, hρ, by linarith, by linarith,
    fun y hy hyd => hmax y hy (hyd.trans (by linarith)), min δ' ρ, lt_min hδ' hρ, ?_⟩
  intro k₀ x hx hx0
  have hinv : ∀ k ≥ k₀, dist (x k) xbar < ρ ∧ f xbar - f (x k) < m := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      refine ⟨hx0.trans_le (min_le_right _ _), ?_⟩
      have := hδ'f (hx0.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this
      linarith [neg_abs_le (f (x k₀) - f xbar)]
    | succ k hk ih =>
      have hstep := hasc (x k) k ih.1
      rw [← hx k hk] at hstep
      have hw : 0 ≤ lo k * (2 - κ k) / 2 * ‖g (x k)‖ ^ 2 := by
        have : 0 ≤ lo k * (2 - κ k) := mul_nonneg (hP k).lo_nonneg (by linarith [hS1 k])
        positivity
      have hV : f xbar - f (x (k + 1)) < m := by linarith [ih.2]
      refine ⟨?_, hV⟩
      have hr' : dist (x (k + 1)) xbar < r := by
        have := hseg (x k) k ih.1 1 ⟨zero_le_one, le_rfl⟩
        rwa [one_smul, ← hx k hk] at this
      by_contra hcon
      have hmem : x (k + 1) ∈ closedBall xbar r \ ball xbar ρ :=
        ⟨mem_closedBall.mpr hr'.le, fun h => hcon (mem_ball.mp h)⟩
      linarith [hmA _ hmem]
  intro k hk
  refine ⟨(hinv k hk).1, ?_⟩
  have := hasc (x k) k (hinv k hk).1
  rwa [← hx k hk] at this

/-- **Theorem 5.1(i), matrix form.** Under H0_Δ, H1 and `κ_k ≤ 2` (S1ᴬ), `x̄` is uniformly
stable. -/
theorem stable_mat (hH : LocalHyp f g xbar r₀ L) {A : E →L[ℝ] E}
    (hA : CurvBound g A (closedBall xbar r₀)) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) {κ : ℕ → ℝ} (hκ : ∀ k, StepCurv (P k) A (κ k))
    (hS1 : ∀ k, κ k ≤ 2) (hH1 : IsolatedMax f xbar) :
    UniformlyStable P g xbar := by
  intro ε hε
  obtain ⟨ρ, hρ, hρε, -, -, δ, hδ, htrap⟩ := trap_mat hH hA hP hΛ hκ hS1 hH1 hε
  exact ⟨δ, hδ, fun k₀ x hx hx0 k hk => ((htrap k₀ x hx hx0 k hk).1).trans_le hρε⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The convergence half of the proofs of Theorem 5.1(ii), Corollary 5.3 and Theorem 6.1:
if the iterates stay in a compact set `T` on which `x̄` is the unique maximizer of `f` and the
unique zero of `g`, and each step gains at least `w k ‖g (x k)‖²` with `∑ w k = ∞`,
then `x k → x̄`. -/
theorem tendsto_of_weighted_ascent {T : Set E} (hT : IsCompact T) (hxbarT : xbar ∈ T)
    (hf : ContinuousOn f T) (hg : ContinuousOn g T)
    (hflt : ∀ y ∈ T, y ≠ xbar → f y < f xbar) (hgne : ∀ y ∈ T, y ≠ xbar → g y ≠ 0)
    {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw : Tendsto (fun N => ∑ k ∈ Finset.range N, w k) atTop atTop)
    {x : ℕ → E} {k₀ : ℕ} (hxT : ∀ k ≥ k₀, x k ∈ T)
    (hasc : ∀ k ≥ k₀, f (x k) + w k * ‖g (x k)‖ ^ 2 ≤ f (x (k + 1))) :
    Tendsto x atTop (𝓝 xbar) := by
  set v : ℕ → ℝ := fun k => f xbar - f (x k) with hvdef
  have hfle : ∀ y ∈ T, f y ≤ f xbar := by
    intro y hy
    by_cases h : y = xbar
    · rw [h]
    · exact (hflt y hy h).le
  have hv0 : ∀ k ≥ k₀, 0 ≤ v k := fun k hk => by
    simp only [hvdef]; linarith [hfle _ (hxT k hk)]
  have hvstep : ∀ k ≥ k₀, v (k + 1) ≤ v k - w k * ‖g (x k)‖ ^ 2 := fun k hk => by
    simp only [hvdef]; linarith [hasc k hk]
  have hvanti : ∀ k ≥ k₀, ∀ n ≥ k, v n ≤ v k := by
    intro k hk n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := hvstep n (hk.trans hn)
      have := mul_nonneg (hw0 n) (sq_nonneg ‖g (x n)‖)
      linarith
  -- `V_k` gets arbitrarily small
  have hsmall : ∀ c > 0, ∃ k ≥ k₀, v k < c := by
    intro c hc
    by_contra hcon
    push Not at hcon
    obtain ⟨δ₁, hδ₁, hδ₁f⟩ := Metric.continuousWithinAt_iff.mp (hf xbar hxbarT) c hc
    have hfar : ∀ k ≥ k₀, δ₁ ≤ dist (x k) xbar := by
      intro k hk
      by_contra h
      push Not at h
      have := hδ₁f (hxT k hk) h
      rw [Real.dist_eq] at this
      have := hcon k hk
      simp only [hvdef] at this
      linarith [neg_abs_le (f (x k) - f xbar)]
    have hK : IsCompact (T \ ball xbar δ₁) := hT.diff isOpen_ball
    have hgc : ContinuousOn (fun y => ‖g y‖ ^ 2) (T \ ball xbar δ₁) :=
      ((hg.mono sdiff_subset).norm).pow 2
    have hgpos : ∀ y ∈ T \ ball xbar δ₁, 0 < ‖g y‖ ^ 2 := by
      intro y hy
      have hne : y ≠ xbar := fun h => hy.2 (h ▸ mem_ball_self hδ₁)
      have := norm_pos_iff.mpr (hgne y hy.1 hne)
      positivity
    obtain ⟨m₁, hm₁, hm₁K⟩ := exists_pos_lower_bound hK hgc hgpos
    have hdesc : ∀ N, v (k₀ + N) ≤ v k₀ - m₁ * ∑ j ∈ Finset.range N, w (k₀ + j) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        have hk : k₀ + N ≥ k₀ := Nat.le_add_right _ _
        have h1 := hvstep (k₀ + N) hk
        have h2 : m₁ ≤ ‖g (x (k₀ + N))‖ ^ 2 :=
          hm₁K _ ⟨hxT _ hk, fun h => by
            have := hfar _ hk; rw [mem_ball] at h; linarith⟩
        have h3 := mul_le_mul_of_nonneg_left h2 (hw0 (k₀ + N))
        rw [Finset.sum_range_succ, ← add_assoc]
        nlinarith [h1, h3, ih]
    have hshift : Tendsto (fun N => ∑ j ∈ Finset.range N, w (k₀ + j)) atTop atTop := by
      refine (Filter.tendsto_atTop_add_const_right _ (-(∑ k ∈ Finset.range k₀, w k))
        (hw.comp (Filter.tendsto_add_atTop_nat k₀))).congr ?_
      intro N
      simp only [Function.comp_apply]
      rw [Nat.add_comm N k₀, Finset.sum_range_add]
      ring
    obtain ⟨N, hN⟩ := (hshift.eventually_gt_atTop (v k₀ / m₁)).exists
    rw [div_lt_iff₀ hm₁] at hN
    have := hdesc N
    have := hv0 (k₀ + N) (Nat.le_add_right _ _)
    nlinarith
  -- conclude `x k → x̄`
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hK : IsCompact (T \ ball xbar ε) := hT.diff isOpen_ball
  have hVc : ContinuousOn (fun y => f xbar - f y) (T \ ball xbar ε) :=
    continuousOn_const.sub (hf.mono sdiff_subset)
  have hVpos : ∀ y ∈ T \ ball xbar ε, 0 < f xbar - f y := by
    intro y hy
    have hne : y ≠ xbar := fun h => hy.2 (h ▸ mem_ball_self hε)
    linarith [hflt y hy.1 hne]
  obtain ⟨m', hm', hm'K⟩ := exists_pos_lower_bound hK hVc hVpos
  obtain ⟨k₁, hk₁, hvk₁⟩ := hsmall m' hm'
  refine ⟨k₁, fun n hn => ?_⟩
  by_contra hcon
  have hmem : x n ∈ T \ ball xbar ε := ⟨hxT n (hk₁.trans hn), fun h => hcon (mem_ball.mp h)⟩
  have := hm'K _ hmem
  have := hvanti k₁ hk₁ n hn
  simp only [hvdef] at *
  linarith

/-- **Corollary 5.3, matrix form.** Under H0_Δ, H1, H2, `κ_k ≤ 2` and the weighted divergence
condition `∑ λ₁(P_k) (2 - κ_k) = ∞`, `x̄` is uniformly stable and attractive. -/
theorem stableAttractive_weighted_mat (hH : LocalHyp f g xbar r₀ L) {A : E →L[ℝ] E}
    (hA : CurvBound g A (closedBall xbar r₀)) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) {κ : ℕ → ℝ} (hκ : ∀ k, StepCurv (P k) A (κ k))
    (hS1 : ∀ k, κ k ≤ 2) (hH1 : IsolatedMax f xbar) (hH2 : IsolatedCrit g xbar)
    (hW : Tendsto (fun N => ∑ k ∈ Finset.range N, lo k * (2 - κ k)) atTop atTop) :
    UniformlyStableAttractive P g xbar := by
  refine ⟨stable_mat hH hA hP hΛ hκ hS1 hH1, ?_⟩
  obtain ⟨r₂, hr₂, hcrit⟩ := hH2
  obtain ⟨ρ, hρ, hρR, hρr₀, hρmax, δ, hδ, htrap⟩ := trap_mat hH hA hP hΛ hκ hS1 hH1 hr₂
  refine ⟨δ, hδ, fun k₀ x hx hx0 => ?_⟩
  refine tendsto_of_weighted_ascent (T := closedBall xbar ρ) (isCompact_closedBall xbar ρ)
    (mem_closedBall_self hρ.le)
    (hH.continuousOn.mono (closedBall_subset_closedBall hρr₀))
    (hH.continuousOn_grad.mono (closedBall_subset_closedBall hρr₀))
    (fun y hy hne => hρmax y hne (mem_closedBall.mp hy))
    (fun y hy hne => hcrit y hne ((mem_closedBall.mp hy).trans hρR))
    (w := fun k => lo k * (2 - κ k) / 2)
    (fun k => by have := mul_nonneg (hP k).lo_nonneg (by linarith [hS1 k] : 0 ≤ 2 - κ k)
                 positivity)
    ?_ (fun k hk => mem_closedBall.mpr (htrap k₀ x hx hx0 k hk).1.le)
    (fun k hk => (htrap k₀ x hx hx0 k hk).2)
  have : Tendsto (fun N => (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, lo k * (2 - κ k))
      atTop atTop := hW.const_mul_atTop (by norm_num)
  refine this.congr fun N => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Theorem 5.1(ii), matrix form.** Under H0_Δ, H1, H2, H3_Δ and `κ_k ≤ 2 - η` (S2ᴬ),
`x̄` is uniformly stable and attractive. -/
theorem stableAttractive_mat (hH : LocalHyp f g xbar r₀ L) {A : E →L[ℝ] E}
    (hA : CurvBound g A (closedBall xbar r₀)) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) {κ : ℕ → ℝ} (hκ : ∀ k, StepCurv (P k) A (κ k))
    {η : ℝ} (hη : 0 < η) (hS2 : ∀ k, κ k ≤ 2 - η)
    (hH1 : IsolatedMax f xbar) (hH2 : IsolatedCrit g xbar)
    (hH3 : Tendsto (fun N => ∑ k ∈ Finset.range N, lo k) atTop atTop) :
    UniformlyStableAttractive P g xbar := by
  apply stableAttractive_weighted_mat hH hA hP hΛ hκ (fun k => by linarith [hS2 k]) hH1 hH2
  have h1 : Tendsto (fun N => η * ∑ k ∈ Finset.range N, lo k) atTop atTop :=
    hH3.const_mul_atTop hη
  refine tendsto_atTop_mono (fun N => ?_) h1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  nlinarith [(hP k).lo_nonneg, hS2 k]

/-- **Theorem 5.1(iii) (uniform asymptotic stability), matrix form.** Under H0_Δ, H1, H2,
`κ_k ≤ 2 - η` (S2ᴬ) and the uniform divergence condition
`inf_{k₀} ∑_{j < N} λ₁(P_{k₀ + j}) → ∞` as `N → ∞`, `x̄` is uniformly asymptotically stable in
the standard sense: the attraction time does not depend on `k₀`. -/
theorem asympStable_uniform (hH : LocalHyp f g xbar r₀ L) {A : E →L[ℝ] E}
    (hA : CurvBound g A (closedBall xbar r₀)) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) {κ : ℕ → ℝ} (hκ : ∀ k, StepCurv (P k) A (κ k))
    {η : ℝ} (hη : 0 < η) (hS2 : ∀ k, κ k ≤ 2 - η)
    (hH1 : IsolatedMax f xbar) (hH2 : IsolatedCrit g xbar)
    (hU : ∀ M : ℝ, ∃ N : ℕ, ∀ k₀ : ℕ, M ≤ ∑ j ∈ Finset.range N, lo (k₀ + j)) :
    UniformlyAsympStable P g xbar := by
  have hS1 : ∀ k, κ k ≤ 2 := fun k => by linarith [hS2 k]
  refine ⟨stable_mat hH hA hP hΛ hκ hS1 hH1, ?_⟩
  obtain ⟨r₂, hr₂, hcrit⟩ := hH2
  obtain ⟨ρ, hρ, hρR, hρr₀, hρmax, δ, hδ, htrap⟩ := trap_mat hH hA hP hΛ hκ hS1 hH1 hr₂
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have hfcont : ContinuousOn f (closedBall xbar ρ) :=
    hH.continuousOn.mono (closedBall_subset_closedBall hρr₀)
  have hgcont : ContinuousOn g (closedBall xbar ρ) :=
    hH.continuousOn_grad.mono (closedBall_subset_closedBall hρr₀)
  have hVnn : ∀ y ∈ closedBall xbar ρ, 0 ≤ f xbar - f y := by
    intro y hy
    by_cases h : y = xbar
    · rw [h]; simp
    · linarith [hρmax y h (mem_closedBall.mp hy)]
  -- an upper bound `B` for `V` on `B̄_ρ`
  obtain ⟨B, hB⟩ := (isCompact_closedBall xbar ρ).bddAbove_image
    (continuousOn_const.sub hfcont : ContinuousOn (fun y => f xbar - f y) (closedBall xbar ρ))
  have hVB : ∀ y ∈ closedBall xbar ρ, f xbar - f y ≤ B := fun y hy => hB ⟨y, hy, rfl⟩
  -- `m' = min V` on the annulus `B̄_ρ \ B_{ε'}`
  set ε' := min ε ρ with hε'def
  have hε' : 0 < ε' := lt_min hε hρ
  have hK1 : IsCompact (closedBall xbar ρ \ ball xbar ε') :=
    (isCompact_closedBall xbar ρ).diff isOpen_ball
  have hV1 : ∀ y ∈ closedBall xbar ρ \ ball xbar ε', 0 < f xbar - f y := by
    intro y hy
    have hne : y ≠ xbar := fun h => hy.2 (h ▸ mem_ball_self hε')
    linarith [hρmax y hne (mem_closedBall.mp hy.1)]
  obtain ⟨m', hm', hm'K⟩ := exists_pos_lower_bound hK1
    (continuousOn_const.sub (hfcont.mono sdiff_subset)) hV1
  -- `δc` with `V < m'` on `B_{δc}`
  have hfc : ContinuousAt f xbar :=
    (hH.grad xbar (mem_closedBall_self hH.r₀_pos.le)).continuousAt
  obtain ⟨δc, hδc, hδcf⟩ := Metric.continuousAt_iff.mp hfc m' hm'
  -- `m₁ = min ‖g‖²` on `B̄_ρ \ B_{δc}`
  have hK2 : IsCompact (closedBall xbar ρ \ ball xbar δc) :=
    (isCompact_closedBall xbar ρ).diff isOpen_ball
  have hg2 : ∀ y ∈ closedBall xbar ρ \ ball xbar δc, 0 < ‖g y‖ ^ 2 := by
    intro y hy
    have hne : y ≠ xbar := fun h => hy.2 (h ▸ mem_ball_self hδc)
    have := norm_pos_iff.mpr (hcrit y hne ((mem_closedBall.mp hy.1).trans hρR))
    positivity
  obtain ⟨m₁, hm₁, hm₁K⟩ := exists_pos_lower_bound hK2 ((hgcont.mono sdiff_subset).norm.pow 2) hg2
  -- the uniform time `N`
  have hcoef : 0 < η / 2 * m₁ := by positivity
  obtain ⟨N, hN⟩ := hU ((B + 1) / (η / 2 * m₁))
  refine ⟨N, fun k₀ x hx hx0 k hk => ?_⟩
  set V : ℕ → ℝ := fun j => f xbar - f (x j) with hVdef
  have hin : ∀ j ≥ k₀, x j ∈ closedBall xbar ρ := fun j hj =>
    mem_closedBall.mpr (htrap k₀ x hx hx0 j hj).1.le
  have hstep : ∀ j ≥ k₀, V (j + 1) ≤ V j - η / 2 * lo j * ‖g (x j)‖ ^ 2 := by
    intro j hj
    have h1 := (htrap k₀ x hx hx0 j hj).2
    have h2 : η / 2 * lo j * ‖g (x j)‖ ^ 2 ≤ lo j * (2 - κ j) / 2 * ‖g (x j)‖ ^ 2 := by
      have := mul_nonneg (hP j).lo_nonneg (sq_nonneg ‖g (x j)‖)
      nlinarith [hS2 j]
    simp only [hVdef]; linarith
  have hmono : ∀ j ≥ k₀, ∀ n ≥ j, V n ≤ V j := by
    intro j hj n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have := hstep n (hj.trans hn)
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ η / 2) (hP n).lo_nonneg)
        (sq_nonneg ‖g (x n)‖)
      linarith
  -- while `V ≥ m'`, each step lowers `V` by at least `(η/2) m₁ λ₁(P_j)`
  have hdesc : ∀ i, (∀ j ≤ i, m' ≤ V (k₀ + j)) →
      V (k₀ + i) ≤ V k₀ - η / 2 * m₁ * ∑ j ∈ Finset.range i, lo (k₀ + j) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hall
      have ih' := ih (fun j hj => hall j (hj.trans (Nat.le_succ i)))
      have hVi := hall i (Nat.le_succ i)
      have hfar : x (k₀ + i) ∈ closedBall xbar ρ \ ball xbar δc := by
        refine ⟨hin _ (Nat.le_add_right _ _), fun hb => ?_⟩
        have := hδcf (mem_ball.mp hb)
        rw [Real.dist_eq] at this
        simp only [hVdef] at hVi
        linarith [neg_abs_le (f (x (k₀ + i)) - f xbar)]
      have hg : m₁ ≤ ‖g (x (k₀ + i))‖ ^ 2 := hm₁K _ hfar
      have hs := hstep (k₀ + i) (Nat.le_add_right _ _)
      have hlo := (hP (k₀ + i)).lo_nonneg
      have h3 : η / 2 * m₁ * lo (k₀ + i) ≤ η / 2 * lo (k₀ + i) * ‖g (x (k₀ + i))‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hg (mul_nonneg (by linarith : (0 : ℝ) ≤ η / 2) hlo)
        nlinarith [this]
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      nlinarith [ih', hs, h3]
  -- some `j ≤ N` has `V (k₀ + j) < m'`
  have hex : ∃ j ≤ N, V (k₀ + j) < m' := by
    by_contra hcon
    push Not at hcon
    have h1 := hdesc N hcon
    have h2 := hN k₀
    rw [div_le_iff₀ hcoef] at h2
    have h3 : V k₀ ≤ B := hVB _ (hin k₀ le_rfl)
    have h4 : 0 ≤ V (k₀ + N) := hVnn _ (hin _ (Nat.le_add_right _ _))
    nlinarith
  obtain ⟨j, hjN, hVj⟩ := hex
  have hVk : V k < m' := lt_of_le_of_lt (hmono (k₀ + j) (Nat.le_add_right _ _) k (by omega)) hVj
  by_contra hcon
  have hmem : x k ∈ closedBall xbar ρ \ ball xbar ε' := by
    refine ⟨hin k (by omega), fun hb => hcon ?_⟩
    exact (mem_ball.mp hb).trans_le (min_le_left _ _)
  have hmk : m' ≤ f xbar - f (x k) := hm'K _ hmem
  simp only [hVdef] at hVk
  linarith

/-! ### Isotropic versions (v1.0 statements): `A = L • id`, `κ_k = L λₙ(P_k)` -/

/-- **Theorem 5.1(i).** Under H0_Δ, H1 and S1, `x̄` is uniformly stable. -/
theorem stable (hH : LocalHyp f g xbar r₀ L) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) (hS1 : L * Λ ≤ 2) (hH1 : IsolatedMax f xbar) :
    UniformlyStable P g xbar :=
  stable_mat hH (curvBound_of_lip hH.lip) hP hΛ (fun k => (hP k).stepCurv hH.L_nonneg)
    (fun k => (mul_le_mul_of_nonneg_left (hΛ k) hH.L_nonneg).trans hS1) hH1

/-- **Corollary 5.3.** Under H0_Δ, H1, H2, S1 and `∑ λ₁(P_k) (2 - L λₙ(P_k)) = ∞`,
`x̄` is uniformly stable and attractive. -/
theorem stableAttractive_weighted (hH : LocalHyp f g xbar r₀ L)
    (hP : ∀ k, StepBound (P k) (lo k) (hi k)) (hΛ : ∀ k, hi k ≤ Λ) (hS1 : L * Λ ≤ 2)
    (hH1 : IsolatedMax f xbar) (hH2 : IsolatedCrit g xbar)
    (hW : Tendsto (fun N => ∑ k ∈ Finset.range N, lo k * (2 - L * hi k)) atTop atTop) :
    UniformlyStableAttractive P g xbar :=
  stableAttractive_weighted_mat hH (curvBound_of_lip hH.lip) hP hΛ
    (fun k => (hP k).stepCurv hH.L_nonneg)
    (fun k => (mul_le_mul_of_nonneg_left (hΛ k) hH.L_nonneg).trans hS1) hH1 hH2 hW

/-- **Theorem 5.1(ii).** Under H0_Δ, H1, H2, H3_Δ and S2, `x̄` is uniformly stable and
attractive. -/
theorem stableAttractive (hH : LocalHyp f g xbar r₀ L) (hP : ∀ k, StepBound (P k) (lo k) (hi k))
    (hΛ : ∀ k, hi k ≤ Λ) {η : ℝ} (hη : 0 < η) (hS2 : L * Λ ≤ 2 - η)
    (hH1 : IsolatedMax f xbar) (hH2 : IsolatedCrit g xbar)
    (hH3 : Tendsto (fun N => ∑ k ∈ Finset.range N, lo k) atTop atTop) :
    UniformlyStableAttractive P g xbar :=
  stableAttractive_mat hH (curvBound_of_lip hH.lip) hP hΛ
    (fun k => (hP k).stepCurv hH.L_nonneg) hη
    (fun k => (mul_le_mul_of_nonneg_left (hΛ k) hH.L_nonneg).trans hS2) hH1 hH2 hH3

/-- **Theorem 5.1(iii), isotropic form.** Under H0_Δ, H1, H2, S2 and uniform divergence,
`x̄` is uniformly asymptotically stable. -/
theorem asympStable_uniform_lip (hH : LocalHyp f g xbar r₀ L)
    (hP : ∀ k, StepBound (P k) (lo k) (hi k)) (hΛ : ∀ k, hi k ≤ Λ) {η : ℝ} (hη : 0 < η)
    (hS2 : L * Λ ≤ 2 - η) (hH1 : IsolatedMax f xbar) (hH2 : IsolatedCrit g xbar)
    (hU : ∀ M : ℝ, ∃ N : ℕ, ∀ k₀ : ℕ, M ≤ ∑ j ∈ Finset.range N, lo (k₀ + j)) :
    UniformlyAsympStable P g xbar :=
  asympStable_uniform hH (curvBound_of_lip hH.lip) hP hΛ
    (fun k => (hP k).stepCurv hH.L_nonneg) hη
    (fun k => (mul_le_mul_of_nonneg_left (hΛ k) hH.L_nonneg).trans hS2) hH1 hH2 hU

end DiscreteStability
