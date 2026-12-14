/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Selection

/-!
# Threshold games with interdependent costs

Paper: Proposition 2.3, Table 1, Theorem 2(c).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory intervalIntegral

/-- The payoff of a threshold game with interdependent costs. -/
noncomputable def thresholdPayoff (κ : ℝ) (m : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (c : ℝ) (β : ℝ → ℝ)
    (z : ℝ) : ℝ :=
  ∫ s in impliedType β z..1, (κ * z - m c s) * g s

theorem thresholdPayoff_eq_interimPayoff (κ : ℝ) (m : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    thresholdPayoff κ m g =
      interimPayoff (fun c z s ↦ κ * z - m c s) (fun _ _ _ ↦ 0) (fun _ s ↦ g s) := by
  funext c β z
  simp [thresholdPayoff, interimPayoff]

section Membership

variable {κ : ℝ} {m : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

theorem threshold_regular (hg : ContinuousOn g (Icc 0 1)) {c : ℝ}
    (hmc : ContinuousOn (m c) (Icc 0 1)) :
    PayoffRegular (fun c z s ↦ κ * z - m c s) (fun _ _ _ ↦ 0) (fun _ s ↦ g s) c := by
  refine PayoffRegular.of_hasDerivAt (Wz := fun _ _ _ ↦ κ) (Lz := fun _ _ _ ↦ 0)
    (fun z s _ ↦ ?_) (fun z _ _ ↦ hasDerivAt_const z (0:ℝ)) ?_ continuousOn_const
    continuousOn_const continuousOn_const hg
  · simpa using ((hasDerivAt_id z).const_mul κ).sub_const (m c s)
  · exact (continuous_const.mul continuous_fst).continuousOn.sub
      (hmc.comp continuousOn_snd fun p hp ↦ hp.2)

private theorem deriv_affine' (κ b z : ℝ) : deriv (fun w ↦ κ * w - b) z = κ := by
  have h := ((hasDerivAt_id z).const_mul κ).sub_const b
  simp only [id, mul_one] at h
  exact h.deriv

/-- **Membership**: `A c = κ ∫_c^1 g`, `B = κ g`, `μ c = m c c / κ` (`κ ≠ 0`, `g` continuous on
`[0,1]`, `m c` continuous on `[0,1]` at interior types). -/
theorem thresholdPayoff_isMobius (hκ : κ ≠ 0) (hg : ContinuousOn g (Icc 0 1))
    (hmc : ∀ c ∈ Ioo (0:ℝ) 1, ContinuousOn (m c) (Icc 0 1)) :
    IsMobiusPricingGame (thresholdPayoff κ m g) (fun c ↦ κ * ∫ s in c..1, g s)
      (fun c ↦ κ * g c) (fun c ↦ m c c / κ) := by
  rw [thresholdPayoff_eq_interimPayoff, isMobiusPricingGame_iff fun c hc ↦
    threshold_regular hg (hmc c hc)]
  intro c _
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · simp only [priceChannel, deriv_affine', deriv_const', zero_mul,
      intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_const_mul]
  · simp only [allocationChannel, sub_zero]
    field_simp

end Membership

/-! ### Sufficiency -/

section Sufficiency

variable {κ : ℝ} {m : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {β β' : ℝ → ℝ}

/-- The deviation payoff of mimicking type `x`: `κ β(x) ∫_x^1 g − ∫_x^1 m c s g s ds`. -/
noncomputable def thresholdMimic (κ : ℝ) (m : ℝ → ℝ → ℝ) (g β : ℝ → ℝ) (c x : ℝ) : ℝ :=
  κ * β x * (∫ s in x..1, g s) - ∫ s in x..1, m c s * g s

theorem thresholdPayoff_eq_mimic (hg : ContinuousOn g (Icc 0 1)) {c : ℝ}
    (hmc : ContinuousOn (m c) (Icc 0 1)) (hβc : ContinuousOn β (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Icc (β 0) (β 1)) :
    thresholdPayoff κ m g c β z = thresholdMimic κ m g β c (impliedType β z) := by
  have hx := impliedType_mem_Icc hβc z
  have hxz := impliedType_spec hβc hz
  have hsub : uIcc (impliedType β z) 1 ⊆ Icc (0:ℝ) 1 := uIcc_subset_Icc hx (right_mem_Icc.2 zero_le_one)
  have hgi : IntervalIntegrable g volume (impliedType β z) 1 := (hg.mono hsub).intervalIntegrable
  have hmgi : IntervalIntegrable (fun s ↦ m c s * g s) volume (impliedType β z) 1 :=
    ((hmc.mul hg).mono hsub).intervalIntegrable
  have e : (fun s ↦ (κ * z - m c s) * g s) = fun s ↦ κ * z * g s - m c s * g s := by
    funext s
    ring
  rw [thresholdPayoff, e, intervalIntegral.integral_sub (hgi.const_mul _) hmgi,
    intervalIntegral.integral_const_mul, thresholdMimic, hxz]

theorem thresholdMimic_continuousOn (hg : ContinuousOn g (Icc 0 1)) {c : ℝ}
    (hmc : ContinuousOn (m c) (Icc 0 1)) (hβc : ContinuousOn β (Icc 0 1)) :
    ContinuousOn (thresholdMimic κ m g β c) (Icc 0 1) := by
  have hG : ContinuousOn (fun x ↦ ∫ s in x..1, g s) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0:ℝ)) (b := 1)
      (f := g) (μ := volume) (by rw [uIcc_of_le zero_le_one]; exact hg.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at h
  have hI : ContinuousOn (fun x ↦ ∫ s in x..1, m c s * g s) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0:ℝ)) (b := 1)
      (f := fun s ↦ m c s * g s) (μ := volume)
      (by rw [uIcc_of_le zero_le_one]; exact (hmc.mul hg).integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at h
  exact ((continuousOn_const.mul hβc).mul hG).sub hI

/-- **The key identity.**  If `β` solves the rest identity `A β' = B (β − μ)` on `(0,1)`, i.e.
`κ (∫_x^1 g) β' x = κ g x (β x − m x x / κ)`, the deviation payoff of mimicking `x` has
derivative `g x (m c x − m x x)` at interior `x`. -/
theorem thresholdMimic_hasDerivAt (hκ : κ ≠ 0) (hg : ContinuousOn g (Icc 0 1)) {c : ℝ}
    (hmc : ContinuousOn (m c) (Icc 0 1)) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hβd : HasDerivAt β (β' x) x)
    (hrest : κ * (∫ s in x..1, g s) * β' x = κ * g x * (β x - m x x / κ)) :
    HasDerivAt (thresholdMimic κ m g β c) (g x * (m c x - m x x)) x := by
  have hxI : x ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self hx
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hnhds : Icc (0:ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hG : HasDerivAt (fun y ↦ ∫ s in y..1, g s) (-g x) x :=
    integral_hasDerivAt_left ((hg.mono (uIcc_subset_Icc hxI h1)).intervalIntegrable)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg.continuousAt hnhds)
  have hI : HasDerivAt (fun y ↦ ∫ s in y..1, m c s * g s) (-(m c x * g x)) x :=
    integral_hasDerivAt_left (((hmc.mul hg).mono (uIcc_subset_Icc hxI h1)).intervalIntegrable)
      (((hmc.mul hg).mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      ((hmc.mul hg).continuousAt hnhds)
  have h := ((hβd.const_mul κ).fun_mul hG).fun_sub hI
  refine h.congr_deriv ?_
  have e : κ * β' x * (∫ s in x..1, g s) = κ * g x * β x - g x * m x x := by
    rw [mul_right_comm, hrest]
    field_simp
  linear_combination e

/-- **Single-peakedness of the deviation payoff** for nondecreasing `m(·, s)`. -/
theorem thresholdMimic_le (hκ : κ ≠ 0) (hg : ContinuousOn g (Icc 0 1))
    (hg0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s) (hmc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (m c) (Icc 0 1))
    (hmono : ∀ s ∈ Icc (0:ℝ) 1, MonotoneOn (fun c ↦ m c s) (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) (hβd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt β (β' x) x)
    (hrest : ∀ x ∈ Ioo (0:ℝ) 1,
      κ * (∫ s in x..1, g s) * β' x = κ * g x * (β x - m x x / κ))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    ∀ x ∈ Icc (0:ℝ) 1, thresholdMimic κ m g β c x ≤ thresholdMimic κ m g β c c :=
  le_of_hasDerivAt_sign hc (thresholdMimic_continuousOn hg (hmc c hc) hβc)
    (fun x hx ↦ thresholdMimic_hasDerivAt hκ hg (hmc c hc) hx (hβd x hx) (hrest x hx))
    (fun x hx hxc ↦ mul_nonneg (hg0 x (Ioo_subset_Icc_self hx))
      (sub_nonneg.2 (hmono x (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx) hc hxc.le)))
    (fun x hx hcx ↦ mul_nonpos_of_nonneg_of_nonpos (hg0 x (Ioo_subset_Icc_self hx))
      (sub_nonpos.2 (hmono x (Ioo_subset_Icc_self hx) hc (Ioo_subset_Icc_self hx) hcx.le)))

/-- **Theorem 2(c) against all prices.**  If `κ > 0`, `g ≥ 0` is continuous on `[0,1]`, every `m c` is
continuous and every `m(·, s)` nondecreasing on `[0,1]`, then a continuous strictly increasing
solution `β` of the rest identity on `(0,1)` leaves no type a profitable deviation to any
price. -/
theorem threshold_payoff_le (hκ : 0 < κ) (hg : ContinuousOn g (Icc 0 1))
    (hg0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s) (hmc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (m c) (Icc 0 1))
    (hmono : ∀ s ∈ Icc (0:ℝ) 1, MonotoneOn (fun c ↦ m c s) (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt β (β' x) x)
    (hrest : ∀ x ∈ Ioo (0:ℝ) 1,
      κ * (∫ s in x..1, g s) * β' x = κ * g x * (β x - m x x / κ))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    thresholdPayoff κ m g c β z ≤ thresholdPayoff κ m g c β (β c) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmim := thresholdMimic_le hκ.ne' hg hg0 hmc hmono hβc hβd hrest hc
  have hon : thresholdPayoff κ m g c β (β c) = thresholdMimic κ m g β c c := by
    rw [thresholdPayoff_eq_mimic hg (hmc c hc) hβc
      ⟨hβm.monotoneOn h0 hc hc.1, hβm.monotoneOn hc h1 hc.2⟩, impliedType_apply hβm hc]
  rw [hon]
  rcases lt_or_ge z (β 0) with hlo | hlo
  · -- below the range: the payoff is nondecreasing in the price
    have hG0 : 0 ≤ ∫ s in (0:ℝ)..1, g s := integral_nonneg zero_le_one hg0
    have hval : thresholdPayoff κ m g c β z =
        κ * z * (∫ s in (0:ℝ)..1, g s) - ∫ s in (0:ℝ)..1, m c s * g s := by
      have e : (fun s ↦ (κ * z - m c s) * g s) = fun s ↦ κ * z * g s - m c s * g s := by
        funext s
        ring
      have hmgi : IntervalIntegrable (fun s ↦ m c s * g s) volume 0 1 :=
        (show ContinuousOn (fun s ↦ m c s * g s) (Icc 0 1) from (hmc c hc).mul hg)
          |>.intervalIntegrable_of_Icc zero_le_one
      rw [thresholdPayoff, impliedType_of_le hlo.le, e,
        intervalIntegral.integral_sub ((hg.intervalIntegrable_of_Icc zero_le_one).const_mul _)
          hmgi, intervalIntegral.integral_const_mul]
    calc thresholdPayoff κ m g c β z ≤ thresholdMimic κ m g β c 0 := by
          rw [hval, thresholdMimic]
          have : κ * z * (∫ s in (0:ℝ)..1, g s) ≤ κ * β 0 * (∫ s in (0:ℝ)..1, g s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo.le hκ.le) hG0
          linarith
      _ ≤ thresholdMimic κ m g β c c := hmim 0 h0
  rcases le_or_gt z (β 1) with hhi | hhi
  · rw [thresholdPayoff_eq_mimic hg (hmc c hc) hβc ⟨hlo, hhi⟩]
    exact hmim _ (impliedType_mem_Icc hβc z)
  · -- above the range: never winning
    have hval : thresholdPayoff κ m g c β z = 0 := by
      rw [thresholdPayoff, impliedType_of_ge hβm hhi.le, integral_same]
    have hm1 : thresholdMimic κ m g β c 1 = 0 := by simp [thresholdMimic]
    rw [hval, ← hm1]
    exact hmim 1 h1

/-- **Theorem 2(c).**  Under the hypotheses of `threshold_payoff_le`, `β` is a symmetric Bayes–Nash
equilibrium of the threshold game with feasible deviations (anchor `μ c = m c c / κ`). -/
theorem threshold_isSymmetricBNE (hκ : 0 < κ) (hg : ContinuousOn g (Icc 0 1))
    (hg0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s) (hmc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (m c) (Icc 0 1))
    (hmono : ∀ s ∈ Icc (0:ℝ) 1, MonotoneOn (fun c ↦ m c s) (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt β (β' x) x)
    (hrest : ∀ x ∈ Ioo (0:ℝ) 1,
      κ * (∫ s in x..1, g s) * β' x = κ * g x * (β x - m x x / κ)) :
    IsSymmetricBNE (thresholdPayoff κ m g) (fun c ↦ m c c / κ) β :=
  isSymmetricBNE_of_forall fun _ hc z ↦
    threshold_payoff_le hκ hg hg0 hmc hmono hβc hβm hβd hrest hc z

end Sufficiency

/-! ### The rest point of the game -/

/-- **Theorem 2(c) for the rest point, with uniqueness.**  Let `G` be a `PricingGame` with the coefficients
of the threshold game on `[0,1]` (`A c = κ ∫_c^1 g`, `B = κ g`, `μ c = m c c / κ`).  If `m(·, s)`
is nondecreasing for every `s` and the rest point is strictly increasing, it is a symmetric
Bayes–Nash equilibrium, and every regular symmetric equilibrium equals it on `[0,1]`. -/
theorem PricingGame.threshold_rest (G : PricingGame) {κ : ℝ} {m : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hκ : 0 < κ) (hg : ContinuousOn g (Icc 0 1)) (hg0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g s)
    (hmc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (m c) (Icc 0 1))
    (hmono : ∀ s ∈ Icc (0:ℝ) 1, MonotoneOn (fun c ↦ m c s) (Icc 0 1))
    (hA : ∀ c ∈ Icc (0:ℝ) 1, G.A c = κ * ∫ s in c..1, g s)
    (hB : ∀ c ∈ Icc (0:ℝ) 1, G.B c = κ * g c) (hμ : ∀ c ∈ Icc (0:ℝ) 1, G.μ c = m c c / κ)
    (hrm : StrictMonoOn G.rest (Icc 0 1)) :
    IsSymmetricBNE (thresholdPayoff κ m g) G.μ G.rest ∧
      ∀ β, IsRegularStrategy G.μ β → IsSymmetricBNE (thresholdPayoff κ m g) G.μ β →
        EqOn β G.rest (Icc 0 1) := by
  have hμ' : ∀ c ∈ Icc (0:ℝ) 1, m c c / κ = G.μ c := fun c hc ↦ (hμ c hc).symm
  refine ⟨?_, fun β hβ hNE ↦ ?_⟩
  · refine (threshold_isSymmetricBNE hκ hg hg0 hmc hmono G.rest_continuous.continuousOn hrm
      (fun x hx ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hx)) fun x hx ↦ ?_).congr_anchor hμ'
    have hxI := Ioo_subset_Icc_self hx
    rw [← hA x hxI, ← hB x hxI, ← hμ x hxI]
    exact G.rest_identity hx
  · have hπ : IsMobiusPricingGame (thresholdPayoff κ m g) G.A G.B G.μ :=
      IsMobiusPricingGame.congr_coeff
        (thresholdPayoff_isMobius hκ.ne' hg fun c hc ↦ hmc c (Ioo_subset_Icc_self hc))
        (fun c hc ↦ (hA c (Ioo_subset_Icc_self hc)).symm)
        (fun c hc ↦ (hB c (Ioo_subset_Icc_self hc)).symm)
        (fun c hc ↦ (hμ c (Ioo_subset_Icc_self hc)).symm)
    exact G.bne_eq_rest_of_regular hπ hβ hNE

end MobiusPricingGames
