/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Selection

/-!
# First-price auctions with affiliated costs

Paper: Proposition 2.3, Table 1, Theorem 2(c).
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory intervalIntegral

/-- The first-price procurement payoff when the lowest rival type has density `g c`. -/
noncomputable def affiliatedPayoff (g : ℝ → ℝ → ℝ) : ℝ → (ℝ → ℝ) → ℝ → ℝ :=
  interimPayoff (fun c z _ ↦ z - c) (fun _ _ _ ↦ 0) g

/-- The tail mass `G_c(x) = ∫_x^1 g_c`. -/
noncomputable def tailMass (g : ℝ → ℝ → ℝ) (c x : ℝ) : ℝ := ∫ s in x..1, g c s

/-- The hazard rate `h_c(x) = g_c(x) / G_c(x)`. -/
noncomputable def hazard (g : ℝ → ℝ → ℝ) (c x : ℝ) : ℝ := g c x / tailMass g c x

variable {g : ℝ → ℝ → ℝ}

theorem affiliatedPayoff_eq (g : ℝ → ℝ → ℝ) (c : ℝ) (β : ℝ → ℝ) (z : ℝ) :
    affiliatedPayoff g c β z = (z - c) * tailMass g c (impliedType β z) := by
  simp [affiliatedPayoff, interimPayoff, tailMass, intervalIntegral.integral_const_mul]

/-- **Membership**: `A c = G_c(c)`, `B c = g_c(c)`, `μ = id`. -/
theorem affiliated_isMobius (hgc : ∀ c ∈ Ioo (0:ℝ) 1, ContinuousOn (g c) (Icc 0 1)) :
    IsMobiusPricingGame (affiliatedPayoff g) (fun c ↦ tailMass g c c) (fun c ↦ g c c) id := by
  have hreg : ∀ c ∈ Ioo (0:ℝ) 1, PayoffRegular (fun c z _ ↦ z - c) (fun _ _ _ ↦ 0) g c :=
    fun c hc ↦ PayoffRegular.of_hasDerivAt (Wz := fun _ _ _ ↦ 1) (Lz := fun _ _ _ ↦ 0)
      (fun z _ _ ↦ (hasDerivAt_id z).sub_const c) (fun z _ _ ↦ hasDerivAt_const z (0:ℝ))
      (continuous_fst.sub continuous_const).continuousOn continuousOn_const continuousOn_const
      continuousOn_const (hgc c hc)
  rw [affiliatedPayoff, isMobiusPricingGame_iff hreg]
  intro c _
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · have hd : deriv (fun w ↦ w - c) z = 1 := ((hasDerivAt_id z).sub_const c).deriv
    simp only [priceChannel, deriv_const', zero_mul, intervalIntegral.integral_zero, zero_add,
      hd, one_mul, tailMass]
  · simp only [allocationChannel, sub_zero, id]

theorem tailMass_continuousOn {c : ℝ} (hgc : ContinuousOn (g c) (Icc 0 1)) :
    ContinuousOn (tailMass g c) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval_left (a := (0:ℝ)) (b := 1)
    (f := g c) (μ := volume) (by rw [uIcc_of_le zero_le_one]; exact hgc.integrableOn_Icc)
  rwa [uIcc_of_le zero_le_one] at h

theorem tailMass_hasDerivAt {c x : ℝ} (hgc : ContinuousOn (g c) (Icc 0 1))
    (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (tailMass g c) (-g c x) x :=
  integral_hasDerivAt_left
    ((hgc.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one))).intervalIntegrable)
    ((hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hgc.continuousAt (Icc_mem_nhds hx.1 hx.2))

theorem tailMass_one (g : ℝ → ℝ → ℝ) (c : ℝ) : tailMass g c 1 = 0 := integral_same

/-- **The sign of the deviation derivative.**  With `a = g_x(x) G_c(x) ≥ 0`,
`b = g_c(x) G_x(x) ≥ 0` and `β(x) ≥ x`: left of `c`, `b ≤ a` (hazard nonincreasing in the own
type) gives `a (β(x) − x) − b (β(x) − c) ≥ 0`; right of `c`, `a ≤ b` gives `≤ 0`. -/
theorem affiliated_sign {a b βx x c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ : x ≤ βx) :
    (x < c → b ≤ a → 0 ≤ a * (βx - x) - b * (βx - c)) ∧
      (c < x → a ≤ b → a * (βx - x) - b * (βx - c) ≤ 0) := by
  constructor
  · intro hxc hab
    rcases le_total c βx with hcβ | hβc
    · have e : a * (βx - x) - b * (βx - c) = a * (c - x) + (a - b) * (βx - c) := by ring
      rw [e]
      exact add_nonneg (mul_nonneg ha (by linarith)) (mul_nonneg (by linarith) (by linarith))
    · exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos hb (by linarith)).trans
        (mul_nonneg ha (by linarith)))
  · intro hcx hab
    have e : a * (βx - x) - b * (βx - c) = (a - b) * (βx - x) + b * (c - x) := by ring
    rw [e]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos hb (by linarith))

/-- **Theorem 2(c) against all prices.**  If the hazard rate `h_c(x)` is nonincreasing in the own type `c`,
every `g c` is continuous and nonnegative on `[0,1]` with positive tail mass below `1`, and `β`
is continuous, strictly increasing, `β ≥ id` on `(0,1)`, and solves the rest identity
`G_x(x) β'(x) = g_x(x) (β(x) − x)` on `(0,1)`, then no type gains by deviating to any price. -/
theorem affiliated_payoff_le (hgc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (g c) (Icc 0 1))
    (hg0 : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    (hG : ∀ c ∈ Icc (0:ℝ) 1, ∀ x ∈ Ico (0:ℝ) 1, 0 < tailMass g c x)
    (hhaz : ∀ x ∈ Ioo (0:ℝ) 1, AntitoneOn (fun c ↦ hazard g c x) (Icc 0 1))
    {β β' : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt β (β' x) x) (hβx : ∀ x ∈ Ioo (0:ℝ) 1, x ≤ β x)
    (hrest : ∀ x ∈ Ioo (0:ℝ) 1, tailMass g x x * β' x = g x x * (β x - x))
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (z : ℝ) :
    affiliatedPayoff g c β z ≤ affiliatedPayoff g c β (β c) := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the deviation payoff of mimicking `x`
  set P : ℝ → ℝ := fun x ↦ (β x - c) * tailMass g c x with hP
  have hPc : ContinuousOn P (Icc 0 1) :=
    (hβc.sub continuousOn_const).mul (tailMass_continuousOn (hgc c hc))
  have hPd : ∀ x ∈ Ioo (0:ℝ) 1,
      HasDerivAt P (β' x * tailMass g c x + (β x - c) * -g c x) x := fun x hx ↦
    ((hβd x hx).sub_const c).fun_mul (tailMass_hasDerivAt (hgc c hc) hx)
  -- its derivative has the sign of `c − x`
  have hsign : ∀ x ∈ Ioo (0:ℝ) 1,
      (β' x * tailMass g c x + (β x - c) * -g c x) * tailMass g x x =
        g x x * tailMass g c x * (β x - x) - g c x * tailMass g x x * (β x - c) := by
    intro x hx
    have := hrest x hx
    linear_combination tailMass g c x * this
  have hcross : ∀ x ∈ Ioo (0:ℝ) 1, ∀ c' ∈ Icc (0:ℝ) 1,
      hazard g c' x ≤ hazard g x x →
        g c' x * tailMass g x x ≤ g x x * tailMass g c' x := by
    intro x hx c' hc' hle
    have hGc := hG c' hc' x ⟨hx.1.le, hx.2⟩
    have hGx := hG x (Ioo_subset_Icc_self hx) x ⟨hx.1.le, hx.2⟩
    unfold hazard at hle
    rw [div_le_div_iff₀ hGc hGx] at hle
    linarith
  have hmax : ∀ x ∈ Icc (0:ℝ) 1, P x ≤ P c := by
    refine le_of_hasDerivAt_sign hc hPc hPd (fun x hx hxc ↦ ?_) (fun x hx hcx ↦ ?_)
    · have hxI := Ioo_subset_Icc_self hx
      have hGx := hG x hxI x ⟨hx.1.le, hx.2⟩
      have hab := hcross x hx c hc (hhaz x hx hxI hc hxc.le)
      have := (affiliated_sign (mul_nonneg (hg0 x hxI x hxI) (hG c hc x ⟨hx.1.le, hx.2⟩).le)
        (mul_nonneg (hg0 c hc x hxI) hGx.le) (hβx x hx)).1 hxc hab
      rw [← hsign x hx] at this
      exact nonneg_of_mul_nonneg_left this hGx
    · have hxI := Ioo_subset_Icc_self hx
      have hGx := hG x hxI x ⟨hx.1.le, hx.2⟩
      have hGc := hG c hc x ⟨hx.1.le, hx.2⟩
      -- right of `c` the hazard of `c` is at least that of `x`
      have hab : g x x * tailMass g c x ≤ g c x * tailMass g x x := by
        have hle := hhaz x hx hc hxI hcx.le
        unfold hazard at hle
        rw [div_le_div_iff₀ hGx hGc] at hle
        linarith
      have := (affiliated_sign (mul_nonneg (hg0 x hxI x hxI) hGc.le)
        (mul_nonneg (hg0 c hc x hxI) hGx.le) (hβx x hx)).2 hcx hab
      rw [← hsign x hx] at this
      exact nonpos_of_mul_nonpos_left this hGx
  -- the on-path payoff and the three price ranges
  have hon : affiliatedPayoff g c β (β c) = P c := by
    rw [affiliatedPayoff_eq, impliedType_apply hβm hc]
  rw [hon]
  rcases lt_or_ge z (β 0) with hlo | hlo
  · rw [affiliatedPayoff_eq, impliedType_of_le hlo.le]
    calc (z - c) * tailMass g c 0 ≤ (β 0 - c) * tailMass g c 0 :=
          mul_le_mul_of_nonneg_right (by linarith) (hG c hc 0 ⟨le_rfl, zero_lt_one⟩).le
      _ ≤ P c := hmax 0 h0
  rcases le_or_gt z (β 1) with hhi | hhi
  · have hx := impliedType_mem_Icc hβc z
    have hxz := impliedType_spec hβc ⟨hlo, hhi⟩
    calc affiliatedPayoff g c β z = P (impliedType β z) := by
          rw [affiliatedPayoff_eq, hP]
          simp only [hxz]
      _ ≤ P c := hmax _ hx
  · rw [affiliatedPayoff_eq, impliedType_of_ge hβm hhi.le, tailMass_one, mul_zero]
    have := hmax 1 h1
    simpa [hP, tailMass_one] using this

/-- **Theorem 2(c).**  Under the hypotheses of `affiliated_payoff_le`, `β` is a symmetric Bayes–Nash
equilibrium with feasible deviations (anchor `μ = id`). -/
theorem affiliated_isSymmetricBNE (hgc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (g c) (Icc 0 1))
    (hg0 : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    (hG : ∀ c ∈ Icc (0:ℝ) 1, ∀ x ∈ Ico (0:ℝ) 1, 0 < tailMass g c x)
    (hhaz : ∀ x ∈ Ioo (0:ℝ) 1, AntitoneOn (fun c ↦ hazard g c x) (Icc 0 1))
    {β β' : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβd : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt β (β' x) x) (hβx : ∀ x ∈ Ioo (0:ℝ) 1, x ≤ β x)
    (hrest : ∀ x ∈ Ioo (0:ℝ) 1, tailMass g x x * β' x = g x x * (β x - x)) :
    IsSymmetricBNE (affiliatedPayoff g) id β :=
  isSymmetricBNE_of_forall fun _ hc z ↦
    affiliated_payoff_le hgc hg0 hG hhaz hβc hβm hβd hβx hrest hc z

/-! ### The rest point of the game -/

/-- With the anchor `μ = id`, the rest point lies strictly above the anchor below the top: at a
type where `β* = id`, the markup `β* − id` would have derivative `−1`. -/
theorem PricingGame.lt_rest_of_id (G : PricingGame) (hμ : ∀ c ∈ Icc (0:ℝ) 1, G.μ c = c)
    {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) : c < G.rest c := by
  have hcI := Ico_subset_Icc_self hc
  have hle : c ≤ G.rest c := by
    have := (G.rest_bounds hcI).1
    rwa [hμ c hcI] at this
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  -- the markup has derivative `−1` at `c` and vanishes there
  have hd : HasDerivAt (fun x ↦ G.rest x - x) (-1) c := by
    have h := (G.rest_hasDerivAt hc).sub (hasDerivAt_id c)
    rw [← heq, hμ c hcI, sub_self, mul_zero, zero_sub] at h
    exact h
  have hlim : Tendsto (slope (fun x ↦ G.rest x - x) c) (𝓝[>] c) (𝓝 (-1)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun x hx ↦ (show c < x from hx).ne')
  have hev : ∀ᶠ x in 𝓝[>] c, slope (fun x ↦ G.rest x - x) c x < 0 ∧ x ∈ Ioo c 1 :=
    (hlim.eventually (gt_mem_nhds (by norm_num))).and (Ioo_mem_nhdsGT hc.2)
  obtain ⟨x, hx, hxI⟩ := hev.exists
  have hx01 : x ∈ Icc (0:ℝ) 1 := ⟨hc.1.trans hxI.1.le, hxI.2.le⟩
  have hxle : x ≤ G.rest x := by
    have := (G.rest_bounds hx01).1
    rwa [hμ x hx01] at this
  rw [slope_def_field, ← heq, sub_self, sub_zero] at hx
  have : G.rest x - x < 0 := by
    by_contra hnn
    exact absurd hx (not_lt.2 (div_nonneg (le_of_not_gt hnn) (sub_pos.2 hxI.1).le))
  linarith

/-- With the anchor `μ = id`, the rest point is strictly increasing on `[0,1]`. -/
theorem PricingGame.rest_strictMonoOn_of_id (G : PricingGame)
    (hμ : ∀ c ∈ Icc (0:ℝ) 1, G.μ c = c) : StrictMonoOn G.rest (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) G.rest_continuous.continuousOn fun x hx ↦ by
    rw [interior_Icc] at hx
    have hx' : x ∈ Ico (0:ℝ) 1 := Ioo_subset_Ico_self hx
    rw [(G.rest_hasDerivAt hx').deriv, hμ x (Ico_subset_Icc_self hx')]
    exact mul_pos (div_pos (G.hBpos x hx') (G.hApos x hx')) (sub_pos.2 (G.lt_rest_of_id hμ hx'))

/-- **Theorem 2(c) for the rest point, with uniqueness.**  Let `G` be a `PricingGame` with `A c = G_c(c)`,
`B c = g_c(c)` and `μ = id` on `[0,1]`.  If the hazard rate is nonincreasing in the own type, the
rest point is a symmetric Bayes–Nash equilibrium, and every regular symmetric equilibrium equals
it on `[0,1]`. -/
theorem PricingGame.affiliated_rest (G : PricingGame)
    (hgc : ∀ c ∈ Icc (0:ℝ) 1, ContinuousOn (g c) (Icc 0 1))
    (hg0 : ∀ c ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ g c s)
    (hG : ∀ c ∈ Icc (0:ℝ) 1, ∀ x ∈ Ico (0:ℝ) 1, 0 < tailMass g c x)
    (hhaz : ∀ x ∈ Ioo (0:ℝ) 1, AntitoneOn (fun c ↦ hazard g c x) (Icc 0 1))
    (hA : ∀ c ∈ Icc (0:ℝ) 1, G.A c = tailMass g c c) (hB : ∀ c ∈ Icc (0:ℝ) 1, G.B c = g c c)
    (hμ : ∀ c ∈ Icc (0:ℝ) 1, G.μ c = c) :
    IsSymmetricBNE (affiliatedPayoff g) G.μ G.rest ∧
      ∀ β, IsRegularStrategy G.μ β → IsSymmetricBNE (affiliatedPayoff g) G.μ β →
        EqOn β G.rest (Icc 0 1) := by
  have hμ' : ∀ c ∈ Icc (0:ℝ) 1, id c = G.μ c := fun c hc ↦ (hμ c hc).symm
  refine ⟨?_, fun β hβ hNE ↦ ?_⟩
  · refine (affiliated_isSymmetricBNE hgc hg0 hG hhaz G.rest_continuous.continuousOn
      (G.rest_strictMonoOn_of_id hμ) (fun x hx ↦ G.rest_hasDerivAt (Ioo_subset_Ico_self hx))
      (fun x hx ↦ (G.lt_rest_of_id hμ (Ioo_subset_Ico_self hx)).le) fun x hx ↦ ?_).congr_anchor
      hμ'
    have hxI := Ioo_subset_Icc_self hx
    have := G.rest_identity hx
    rw [hA x hxI, hB x hxI, hμ x hxI] at this ⊢
    exact this
  · have hπ : IsMobiusPricingGame (affiliatedPayoff g) G.A G.B G.μ :=
      IsMobiusPricingGame.congr_coeff
        (affiliated_isMobius fun c hc ↦ hgc c (Ioo_subset_Icc_self hc))
        (fun c hc ↦ (hA c (Ioo_subset_Icc_self hc)).symm)
        (fun c hc ↦ (hB c (Ioo_subset_Icc_self hc)).symm)
        (fun c hc ↦ (hμ c (Ioo_subset_Icc_self hc)).symm)
    exact G.bne_eq_rest_of_regular hπ hβ hNE

end MobiusPricingGames
