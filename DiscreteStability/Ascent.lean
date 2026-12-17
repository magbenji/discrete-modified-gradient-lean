/-
Copyright (c) 2026 B. J. Ridenhour. Released under Apache 2.0 license as described in the file LICENSE.

# Discrete Lyapunov decrease (Section 4): Lemma 4.1 and consequences (C1)–(C3)

The main statements use the matrix step condition (`CurvBound g A S` and `StepCurv P A κ`);
the isotropic versions of v1.0 (`L`-Lipschitz gradient, `L λₙ(P) ≤ 2`) follow by taking
`A = L • id` and `κ = L hi`, and keep their v1.0 names.
-/
import DiscreteStability.Basic

open scoped RealInnerProductSpace
open Set

namespace DiscreteStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 4.1 (one-step ascent), matrix form.** Let `d = P (g x)`. If `∇f = g` satisfies the
curvature bound `∇²f ⪰ -A` on a set `S` containing the segment `{x + τ d : τ ∈ [0, t]}`, and
`P A P ⪯ κ P`, then for every `s ∈ [0, t]`,
`f x + s (1 - s κ / 2) ⟪P g, g⟫ ≤ f (x + s d)`. -/
theorem ascent_mat {f : E → ℝ} {g : E → E} {S : Set E} {A P : E →L[ℝ] E} {κ : ℝ}
    (hκ : StepCurv P A κ) {x : E} {t : ℝ}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) t, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hA : CurvBound g A S) :
    ∀ s ∈ Icc (0 : ℝ) t,
      f x + s * (1 - s * κ / 2) * ⟪P (g x), g x⟫ ≤ f (x + s • P (g x)) := by
  intro s hs
  have hqk : ⟪A (P (g x)), P (g x)⟫ ≤ κ * ⟪P (g x), g x⟫ := hκ (g x)
  set d := P (g x) with hd
  set a := ⟪d, g x⟫ with ha
  set q := ⟪A d, d⟫ with hq
  have hxS : x ∈ S := by simpa using hseg 0 ⟨le_rfl, hs.1.trans hs.2⟩
  -- derivative of φ(τ) = f (x + τ d)
  have hφ : ∀ τ ∈ Icc (0 : ℝ) t,
      HasDerivAt (fun τ : ℝ => f (x + τ • d)) ⟪g (x + τ • d), d⟫ τ := by
    intro τ hτ
    have hl : HasDerivAt (fun τ : ℝ => x + τ • d) d τ := by
      simpa using ((hasDerivAt_id' τ).smul_const d).const_add x
    have := (hgrad _ (hseg τ hτ)).comp_hasDerivAt τ hl
    simpa [Function.comp_def, innerSL_apply_apply] using this
  -- ψ(τ) = φ(τ) - τ a + (q/2) τ² is monotone on [0, t]
  set ψ : ℝ → ℝ := fun τ => f (x + τ • d) - τ * a + q / 2 * τ ^ 2 with hψdef
  have hψ : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt ψ
      (⟪g (x + τ • d), d⟫ - 1 * a + q / 2 * ((2 : ℕ) * τ ^ (2 - 1))) τ := by
    intro τ hτ
    exact ((hφ τ hτ).sub ((hasDerivAt_id' τ).mul_const a)).add
      ((hasDerivAt_pow 2 τ).const_mul (q / 2))
  have hmono : MonotoneOn ψ (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
    · exact fun τ hτ => (hψ τ hτ).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact (hψ τ (Ioo_subset_Icc_self hτ)).hasDerivWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have hτ' : τ ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hτ
      have h1 := hA _ (hseg τ hτ') _ hxS
      have e1 : (x + τ • d) - x = τ • d := add_sub_cancel_left x (τ • d)
      rw [e1] at h1
      have e2 : ⟪A (τ • d), τ • d⟫ = τ * τ * q := by
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, hq]; ring
      have e3 : ⟪g (x + τ • d) - g x, τ • d⟫ = τ * (⟪g (x + τ • d), d⟫ - a) := by
        rw [real_inner_smul_right, inner_sub_left, ha, real_inner_comm d (g x)]
      rw [e2, e3] at h1
      have hτpos : 0 < τ := hτ.1
      have key : -(τ * q) ≤ ⟪g (x + τ • d), d⟫ - a := by
        by_contra hc
        push Not at hc
        have := mul_lt_mul_of_pos_left hc hτpos
        nlinarith
      norm_num
      nlinarith [key]
  have hψs := hmono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  simp only [hψdef, zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hψs
  have h6 := mul_le_mul_of_nonneg_left hqk (by positivity : (0 : ℝ) ≤ s ^ 2 / 2)
  nlinarith [hψs, h6]

section MatrixConsequences

variable {f : E → ℝ} {g : E → E} {S : Set E} {A P : E →L[ℝ] E} {κ lo hi : ℝ}

/-- The full step `[x, x + P g x]`, matrix form. -/
theorem ascent_step_mat (hκ : StepCurv P A κ) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z) (hA : CurvBound g A S) :
    f x + (1 - κ / 2) * ⟪P (g x), g x⟫ ≤ f (x + P (g x)) := by
  have := ascent_mat hκ hseg hgrad hA 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, one_mul] at this
  exact this

/-- **(C3), matrix form.** Under `κ ≤ 2`, `f` does not fall below `f x` along the step. -/
theorem segment_ge_mat (hP : StepBound P lo hi) (hκ : StepCurv P A κ)
    (hS1 : κ ≤ 2) {x : E} {t : ℝ} (ht : t ≤ 1)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) t, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z) (hA : CurvBound g A S) :
    ∀ s ∈ Icc (0 : ℝ) t, f x ≤ f (x + s • P (g x)) := by
  intro s hs
  have h := ascent_mat hκ hseg hgrad hA s hs
  have hs1 : s ≤ 1 := hs.2.trans ht
  have hcoef : 0 ≤ s * (1 - s * κ / 2) := by
    apply mul_nonneg hs.1
    have : s * κ ≤ 2 := by
      rcases le_or_gt 0 κ with h0 | h0
      · nlinarith [hs.1]
      · nlinarith [hs.1]
    linarith
  have := mul_nonneg hcoef (hP.psd (g x))
  linarith

/-- **(C1), matrix form.** Under `κ ≤ 2`, `f x ≤ f (x + P g x)`. -/
theorem step_mono_mat (hP : StepBound P lo hi) (hκ : StepCurv P A κ)
    (hS1 : κ ≤ 2) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z) (hA : CurvBound g A S) :
    f x ≤ f (x + P (g x)) := by
  simpa using segment_ge_mat hP hκ hS1 le_rfl hseg hgrad hA 1 ⟨zero_le_one, le_rfl⟩

/-- Weighted decrease, matrix form: `f x + ½ λ₁(P) (2 - κ) ‖g x‖² ≤ f (x + P g x)` for
`κ ≤ 2`. This is the inequality used in Corollary 5.3. -/
theorem step_weighted_mat (hP : StepBound P lo hi) (hκ : StepCurv P A κ) (hS1 : κ ≤ 2) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z) (hA : CurvBound g A S) :
    f x + lo * (2 - κ) / 2 * ‖g x‖ ^ 2 ≤ f (x + P (g x)) := by
  have h := ascent_step_mat hκ hseg hgrad hA
  have hc : 0 ≤ 1 - κ / 2 := by linarith
  have := mul_le_mul_of_nonneg_left (hP.lower (g x)) hc
  nlinarith [this, h]

/-- **(C2), matrix form.** Under `κ ≤ 2 - η`,
`V(x_{k+1}) ≤ V(x_k) - (η/2) λ₁(P) ‖∇f(x_k)‖²`. -/
theorem step_strict_mat (hP : StepBound P lo hi) (hκ : StepCurv P A κ) {η : ℝ}
    (hS2 : κ ≤ 2 - η) (hη : 0 ≤ η) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z) (hA : CurvBound g A S) :
    f x + η / 2 * lo * ‖g x‖ ^ 2 ≤ f (x + P (g x)) := by
  have h := step_weighted_mat hP hκ (by linarith) hseg hgrad hA
  have h1 : η / 2 * lo * ‖g x‖ ^ 2 ≤ lo * (2 - κ) / 2 * ‖g x‖ ^ 2 := by
    have := mul_nonneg hP.lo_nonneg (sq_nonneg ‖g x‖)
    nlinarith
  linarith

end MatrixConsequences

/-! ### Isotropic versions (v1.0 statements): `A = L • id`, `κ = L λₙ(P)` -/

/-- **Lemma 4.1 (one-step ascent), isotropic form.** If `∇f = g` is `L`-Lipschitz on a set `S`
containing the segment `{x + τ d : τ ∈ [0, t]}`, then for every `s ∈ [0, t]`,
`f x + s (1 - (s/2) L λₙ(P)) ⟪P g, g⟫ ≤ f (x + s d)`. -/
theorem ascent {f : E → ℝ} {g : E → E} {S : Set E} {L lo hi : ℝ} {P : E →L[ℝ] E}
    (hP : StepBound P lo hi) (hL : 0 ≤ L) {x : E} {t : ℝ}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) t, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ∀ s ∈ Icc (0 : ℝ) t,
      f x + s * (1 - s / 2 * L * hi) * ⟪P (g x), g x⟫ ≤ f (x + s • P (g x)) := by
  intro s hs
  have h := ascent_mat (hP.stepCurv hL) hseg hgrad (curvBound_of_lip hlip) s hs
  have e : s * (1 - s * (L * hi) / 2) = s * (1 - s / 2 * L * hi) := by ring
  rwa [e] at h

section Consequences

variable {f : E → ℝ} {g : E → E} {S : Set E} {L lo hi : ℝ} {P : E →L[ℝ] E}

/-- The full step `[x, x + P g x]`, used with `t = 1`. -/
theorem ascent_step (hP : StepBound P lo hi) (hL : 0 ≤ L) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    f x + (1 - L * hi / 2) * ⟪P (g x), g x⟫ ≤ f (x + P (g x)) :=
  ascent_step_mat (hP.stepCurv hL) hseg hgrad (curvBound_of_lip hlip)

/-- **(C3)** Under S1 (`L λₙ(P) ≤ 2`), `f` does not fall below `f x` anywhere along the step. -/
theorem segment_ge (hP : StepBound P lo hi) (hL : 0 ≤ L) (hS1 : L * hi ≤ 2) {x : E} {t : ℝ}
    (ht : t ≤ 1)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) t, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ∀ s ∈ Icc (0 : ℝ) t, f x ≤ f (x + s • P (g x)) :=
  segment_ge_mat hP (hP.stepCurv hL) hS1 ht hseg hgrad
    (curvBound_of_lip hlip)

/-- **(C1)** Under S1, `V(x_{k+1}) ≤ V(x_k)`, i.e. `f x ≤ f (x + P g x)`. -/
theorem step_mono (hP : StepBound P lo hi) (hL : 0 ≤ L) (hS1 : L * hi ≤ 2) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    f x ≤ f (x + P (g x)) :=
  step_mono_mat hP (hP.stepCurv hL) hS1 hseg hgrad
    (curvBound_of_lip hlip)

/-- Weighted decrease: `f x + ½ λ₁(P) (2 - L λₙ(P)) ‖g x‖² ≤ f (x + P g x)` under S1. -/
theorem step_weighted (hP : StepBound P lo hi) (hL : 0 ≤ L) (hS1 : L * hi ≤ 2) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    f x + lo * (2 - L * hi) / 2 * ‖g x‖ ^ 2 ≤ f (x + P (g x)) :=
  step_weighted_mat hP (hP.stepCurv hL) hS1 hseg hgrad (curvBound_of_lip hlip)

/-- **(C2)** Under S2 (`L λₙ(P) ≤ 2 - η`),
`V(x_{k+1}) ≤ V(x_k) - (η/2) λ₁(P) ‖∇f(x_k)‖²`. -/
theorem step_strict (hP : StepBound P lo hi) (hL : 0 ≤ L) {η : ℝ} (hS2 : L * hi ≤ 2 - η)
    (hη : 0 ≤ η) {x : E}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, x + τ • P (g x) ∈ S)
    (hgrad : ∀ z ∈ S, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    f x + η / 2 * lo * ‖g x‖ ^ 2 ≤ f (x + P (g x)) :=
  step_strict_mat hP (hP.stepCurv hL) hS2 hη hseg hgrad (curvBound_of_lip hlip)

end Consequences

end DiscreteStability
