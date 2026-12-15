/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.Duopoly.Invariance

/-!
# Quasilinear characteristics and the PDE-level gradient catastrophe
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology Metric

open scoped NNReal

/-! ### (a) Quantitative markup window from a slope window -/

section MarkupBounds

/-- **FTC representation of the markup.**  If the cost slice `c ↦ β t c` has
derivative `u t c` on `[0,1]` with continuous slope and boundary value
`β t 1 = 1`, then `β t c − c = ∫_c^1 (1 − u t x) dx`. -/
theorem markup_integral_identity
    (β u : ℝ → ℝ → ℝ) (t : ℝ)
    (hβc : ∀ c ∈ Icc (0:ℝ) 1, HasDerivAt (fun x ↦ β t x) (u t c) c)
    (hucont : ContinuousOn (fun x ↦ u t x) (Icc 0 1))
    (hβ1 : β t 1 = 1) :
    ∀ c ∈ Icc (0:ℝ) 1, β t c - c = ∫ x in c..1, (1 - u t x) := by
  intro c hc
  have huIcc : uIcc c 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hc.2]
    exact Icc_subset_Icc hc.1 le_rfl
  have hderiv : ∀ x ∈ uIcc c 1,
      HasDerivAt (fun y ↦ y - β t y) (1 - u t x) x := fun x hx ↦
    (hasDerivAt_id x).fun_sub (hβc x (huIcc hx))
  have hint : IntervalIntegrable (fun x ↦ 1 - u t x) MeasureTheory.volume c 1 :=
    ((continuousOn_const.sub hucont).mono huIcc).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h, hβ1]
  ring

/-- **Quantitative markup lower bound (part (a)).**  A slope ceiling
`u t ≤ M` on `[0,1]` together with the boundary condition `β t 1 = 1` forces
`β t c − c ≥ (1−M)(1−c)`.

This is the quantitative version of `markup_nonneg_invariance`
(`MobiusPricingGames.Foundations.Duopoly.MaximumPrinciple`): for `M < 1` the markup is strictly positive in the
interior `c < 1`, which feeds the forcing coefficient of the Riccati blow-up
(`quasilinearLifespan_bound`).  No hypothesis `M < 1` is needed for the
inequality itself. -/
theorem markup_lower_bound
    (β u : ℝ → ℝ → ℝ) (t M : ℝ)
    (hβc : ∀ c ∈ Icc (0:ℝ) 1, HasDerivAt (fun x ↦ β t x) (u t c) c)
    (hucont : ContinuousOn (fun x ↦ u t x) (Icc 0 1))
    (hβ1 : β t 1 = 1)
    (hM : ∀ c ∈ Icc (0:ℝ) 1, u t c ≤ M) :
    ∀ c ∈ Icc (0:ℝ) 1, (1 - M) * (1 - c) ≤ β t c - c := by
  intro c hc
  rw [markup_integral_identity β u t hβc hucont hβ1 c hc]
  have huIcc : uIcc c 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hc.2]
    exact Icc_subset_Icc hc.1 le_rfl
  have hint : IntervalIntegrable (fun x ↦ 1 - u t x) MeasureTheory.volume c 1 :=
    ((continuousOn_const.sub hucont).mono huIcc).intervalIntegrable
  have hmono : ∫ x in c..1, (1 - M) ≤ ∫ x in c..1, (1 - u t x) :=
    intervalIntegral.integral_mono_on hc.2 (intervalIntegrable_const) hint
      (fun x hx ↦ by have := hM x ⟨hc.1.trans hx.1, hx.2⟩; linarith)
  calc (1 - M) * (1 - c) = ∫ x in c..1, (1 - M) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ ∫ x in c..1, (1 - u t x) := hmono

/-- **Quantitative markup upper bound.**  Symmetrically, a slope floor
`m ≤ u t` forces `β t c − c ≤ (1−m)(1−c)`; in particular the characteristic
speed `r/u²` is at most `(1−m)/m²`, which is the exit-time guard used in
`quasilinearLifespan_bound`. -/
theorem markup_upper_bound
    (β u : ℝ → ℝ → ℝ) (t m : ℝ)
    (hβc : ∀ c ∈ Icc (0:ℝ) 1, HasDerivAt (fun x ↦ β t x) (u t c) c)
    (hucont : ContinuousOn (fun x ↦ u t x) (Icc 0 1))
    (hβ1 : β t 1 = 1)
    (hm : ∀ c ∈ Icc (0:ℝ) 1, m ≤ u t c) :
    ∀ c ∈ Icc (0:ℝ) 1, β t c - c ≤ (1 - m) * (1 - c) := by
  intro c hc
  rw [markup_integral_identity β u t hβc hucont hβ1 c hc]
  have huIcc : uIcc c 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le hc.2]
    exact Icc_subset_Icc hc.1 le_rfl
  have hint : IntervalIntegrable (fun x ↦ 1 - u t x) MeasureTheory.volume c 1 :=
    ((continuousOn_const.sub hucont).mono huIcc).intervalIntegrable
  have hmono : ∫ x in c..1, (1 - u t x) ≤ ∫ x in c..1, (1 - m) :=
    intervalIntegral.integral_mono_on hc.2 hint (intervalIntegrable_const)
      (fun x hx ↦ by have := hm x ⟨hc.1.trans hx.1, hx.2⟩; linarith)
  calc ∫ x in c..1, (1 - u t x) ≤ ∫ x in c..1, (1 - m) := hmono
    _ = (1 - m) * (1 - c) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end MarkupBounds

/-! ### (b) The Riccati attachment along a characteristic -/

section RiccatiAttachment

/-- **PDE-level Riccati attachment (part (b)).**  Let `q = β_cc` be the
curvature field of a classical solution on the box, with partial-derivative
fields `qt`, `qc` that are genuine derivatives on the open box and continuous
there, satisfying the twice-differentiated equation (see the module docstring;
any `C³` solution satisfies it literally, a `C²` solution via Schwarz)

`q_t = (r/u²)·q_c + ((u−2)/u²)·q − (2r/u³)·q²`.

If `χ` is differentiable at an interior time `s` with `χ s` interior in cost
and satisfies the characteristic ODE `χ' = −r/u²` there, then the transport
terms cancel exactly and `Q(τ) = q(τ, χ(τ))` satisfies the **Riccati
equation** `Q̇ = ((u−2)/u²)·Q − (2r/u³)·Q²` at `s`, with coefficients
evaluated along the characteristic.  These are the coefficients
`A = −(u−2)/u² > 0`, `B = 2r/u³ > 0` of `riccati_reciprocal_blowup`
(`MobiusPricingGames.Foundations.Duopoly.Invariance`), now attached to the solution field.

The joint differentiability of `q` at `(s, χ s)` is assembled from the two
continuous partials via `hasStrictFDerivAt_uncurry_coprod`, following the
standard pattern for strict Fréchet derivatives. -/
theorem charODE_riccati_attachment
    (u r q qt qc : ℝ → ℝ → ℝ) (χ χ' : ℝ → ℝ) (T : ℝ)
    (hqdt : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s ↦ q s c) (qt t c) t)
    (hqdc : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x ↦ q t x) (qc t c) c)
    (hqtcont : ContinuousOn (fun p : ℝ × ℝ ↦ qt p.1 p.2) (Ioo 0 T ×ˢ Ioo 0 1))
    (hqccont : ContinuousOn (fun p : ℝ × ℝ ↦ qc p.1 p.2) (Ioo 0 T ×ˢ Ioo 0 1))
    (hq_pde : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      qt t c = r t c / u t c ^ 2 * qc t c + (u t c - 2) / u t c ^ 2 * q t c
        - 2 * r t c / u t c ^ 3 * q t c ^ 2)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) T) (hχs : χ s ∈ Ioo (0:ℝ) 1)
    (hχd : HasDerivAt χ (χ' s) s)
    (hχode : χ' s = -(r s (χ s)) / u s (χ s) ^ 2) :
    HasDerivAt (fun τ ↦ q τ (χ τ))
      ((u s (χ s) - 2) / u s (χ s) ^ 2 * q s (χ s)
        - 2 * r s (χ s) / u s (χ s) ^ 3 * q s (χ s) ^ 2) s := by
  have hbox : Ioo (0:ℝ) T ×ˢ Ioo (0:ℝ) 1 ∈ 𝓝 (s, χ s) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs, hχs⟩
  -- Strict Fréchet differentiability of the uncurried curvature field.
  have hstrict : HasStrictFDerivAt (fun p : ℝ × ℝ ↦ q p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (qt s (χ s))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (qc s (χ s)))) (s, χ s) :=
    hasStrictFDerivAt_uncurry_coprod
      (f₁ := fun a b ↦ ContinuousLinearMap.toSpanSingleton ℝ (qt a b))
      (f₂ := fun a b ↦ ContinuousLinearMap.toSpanSingleton ℝ (qc a b))
      (by filter_upwards [hbox] with v hv
          exact (hqdt v.1 hv.1 v.2 hv.2).hasFDerivAt)
      (by filter_upwards [hbox] with v hv
          exact (hqdc v.1 hv.1 v.2 hv.2).hasFDerivAt)
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
        (E := ℝ)).continuous.continuousAt.comp (hqtcont.continuousAt hbox))
      ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)
        (E := ℝ)).continuous.continuousAt.comp (hqccont.continuousAt hbox))
  -- Chain rule along `τ ↦ (τ, χ τ)`.
  have hcomp := (hstrict.hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk hχd)
  have heq : ((ContinuousLinearMap.toSpanSingleton ℝ (qt s (χ s))).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (qc s (χ s)))) (1, χ' s)
      = qt s (χ s) + qc s (χ s) * χ' s := by
    simp [ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
  rw [heq] at hcomp
  -- The transport terms cancel exactly along the characteristic.
  have hval : qt s (χ s) + qc s (χ s) * χ' s
      = (u s (χ s) - 2) / u s (χ s) ^ 2 * q s (χ s)
        - 2 * r s (χ s) / u s (χ s) ^ 3 * q s (χ s) ^ 2 := by
    rw [hq_pde s hs (χ s) hχs, hχode]
    ring
  rw [hval] at hcomp
  exact hcomp

end RiccatiAttachment

/-! ### The linear comparison fence -/

section LinearComparison

/-- **Linear comparison from below (integrating-factor fence).**  If `w` is
continuous on `[0,b]`, differentiable inside with `ẇ ≥ A·w + B`, and `v`
solves `v̇ = A·v + B` exactly with `v 0 ≤ w 0`, then `v ≤ w` on `[0,b]`.
The proof shows `s ↦ (w−v)·e^{−As}` is monotone via
`monotoneOn_of_hasDerivWithinAt_nonneg`, a Grönwall-style fencing argument. -/
theorem charODE_linear_comparison
    (A B b : ℝ) (w w' v : ℝ → ℝ) (hb : 0 ≤ b)
    (hwcont : ContinuousOn w (Icc 0 b))
    (hw : ∀ s ∈ Ioo (0:ℝ) b, HasDerivAt w (w' s) s)
    (hwineq : ∀ s ∈ Ioo (0:ℝ) b, A * w s + B ≤ w' s)
    (hv : ∀ s : ℝ, HasDerivAt v (A * v s + B) s)
    (h0 : v 0 ≤ w 0) :
    ∀ s ∈ Icc (0:ℝ) b, v s ≤ w s := by
  have hvcont : Continuous v :=
    continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt
  set g : ℝ → ℝ := fun s ↦ (w s - v s) * Real.exp (-A * s) with hgdef
  have hgcont : ContinuousOn g (Icc 0 b) :=
    (hwcont.sub hvcont.continuousOn).mul
      (Continuous.continuousOn (by fun_prop))
  have hgmono : MonotoneOn g (Icc 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hgcont
      (f' := fun s ↦ (w' s - (A * v s + B)) * Real.exp (-A * s)
        + (w s - v s) * (Real.exp (-A * s) * -A)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-A * x))
          (Real.exp (-A * s) * -A) s := by
        simpa using ((hasDerivAt_id s).const_mul (-A)).exp
      exact (((hw s hs).sub (hv s)).mul hexp).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have h1 := hwineq s hs
      have h2 : (0:ℝ) < Real.exp (-A * s) := Real.exp_pos _
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2.le]
  intro s hs
  have hstep : (0:ℝ) ≤ (w s - v s) * Real.exp (-A * s) := by
    have h1 : (0:ℝ) ≤ g 0 := by
      have hg0 : g 0 = w 0 - v 0 := by simp [hgdef]
      rw [hg0]
      linarith
    have h2 : g 0 ≤ g s := hgmono (left_mem_Icc.mpr hb) hs hs.1
    calc (0:ℝ) ≤ g 0 := h1
      _ ≤ g s := h2
      _ = (w s - v s) * Real.exp (-A * s) := rfl
  nlinarith [hstep, Real.exp_pos (-A * s)]

end LinearComparison

/-! ### (b′) The explicit lifespan bound -/

section Lifespan

/-- Damping ceiling `α₊ = (2−m)/m²` for the Riccati attachment: along the
characteristic, `(2−u)/u² ∈ (0, α₊]` whenever `m ≤ u ≤ M < 1`. -/
noncomputable def quasilinearLifespanA (m : ℝ) : ℝ := (2 - m) / m ^ 2

/-- Forcing floor `B₋ = 2(1−M)(1−c₀)/M³` for the Riccati attachment: along a
characteristic starting at `c₀`, `2r/u³ ≥ B₋` by the markup window. -/
noncomputable def quasilinearLifespanB (M c₀ : ℝ) : ℝ :=
  2 * (1 - M) * (1 - c₀) / M ^ 3

/-- **Explicit classical-lifespan bound** for the uniform duopoly:
`t* = riccatiBlowupTime α₊ B₋ (1/q₀)`, where `q₀ = β_cc(0, c₀)` is the
initial curvature at the foot of the characteristic.  Any `C²` classical
solution with slope window `[m, M]`, `M < 1`, and `q₀` below the threshold
`−α₊/B₋` exists at most up to time `< t*` (`quasilinearLifespan_bound`). -/
noncomputable def quasilinearLifespan (m M c₀ q₀ : ℝ) : ℝ :=
  riccatiBlowupTime (quasilinearLifespanA m) (quasilinearLifespanB M c₀) (1 / q₀)

theorem quasilinearLifespanA_pos {m : ℝ} (hm : 0 < m) (hm2 : m < 2) :
    0 < quasilinearLifespanA m :=
  div_pos (by linarith) (pow_pos hm 2)

theorem quasilinearLifespanB_pos {M c₀ : ℝ} (hM0 : 0 < M) (hM1 : M < 1)
    (hc₀1 : c₀ < 1) : 0 < quasilinearLifespanB M c₀ :=
  div_pos (mul_pos (mul_pos two_pos (by linarith)) (by linarith)) (pow_pos hM0 3)

/-- The damping coefficient `(2−x)/x²` is positive and at most
`α₊ = (2−m)/m²` for `x ∈ [m, M]` with `0 < m`, `M < 1`
(the map is decreasing on `(0,4)`: `(2−m)x² − (2−x)m² = (x−m)(2(x+m)−mx) ≥ 0`). -/
theorem charODE_damping_bounds {m M x : ℝ} (hm : 0 < m) (hM1 : M < 1)
    (hmx : m ≤ x) (hxM : x ≤ M) :
    0 < (2 - x) / x ^ 2 ∧ (2 - x) / x ^ 2 ≤ quasilinearLifespanA m := by
  have hx : 0 < x := hm.trans_le hmx
  have hx2 : x < 2 := by linarith
  refine ⟨div_pos (by linarith) (pow_pos hx 2), ?_⟩
  rw [quasilinearLifespanA, div_le_div_iff₀ (pow_pos hx 2) (pow_pos hm 2)]
  have hkey : 0 ≤ (x - m) * (2 * (x + m) - m * x) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_pos (show (0:ℝ) < 1 - m by linarith) hx]
  nlinarith [hkey]

/-- The forcing coefficient `2R/x³` is at least `B₋ = 2(1−M)(1−c₀)/M³`
whenever `R ≥ (1−M)(1−c₀)` and `0 < x ≤ M`. -/
theorem charODE_forcing_bound {M c₀ x R : ℝ} (hM1 : M < 1) (hc₀1 : c₀ < 1)
    (hxM : x ≤ M) (hx : 0 < x) (hR : (1 - M) * (1 - c₀) ≤ R) :
    quasilinearLifespanB M c₀ ≤ 2 * R / x ^ 3 := by
  have hM0 : 0 < M := hx.trans_le hxM
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  have hM3 : 0 < M ^ 3 := pow_pos hM0 3
  have hN : 0 ≤ (1 - M) * (1 - c₀) := mul_nonneg (by linarith) (by linarith)
  rw [quasilinearLifespanB, div_le_div_iff₀ hM3 hx3]
  have hxM3 : x ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hx.le hxM 3
  have h1 : 2 * ((1 - M) * (1 - c₀)) * x ^ 3 ≤ 2 * ((1 - M) * (1 - c₀)) * M ^ 3 :=
    mul_le_mul_of_nonneg_left hxM3 (by linarith)
  have h2 : 2 * ((1 - M) * (1 - c₀)) * M ^ 3 ≤ 2 * R * M ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hM3.le
  nlinarith [h1, h2]

/-- **PDE-level gradient catastrophe: explicit upper bound on the classical
lifespan (headline).**

Let `β` be a `C²` classical solution of the uniform-duopoly mean dynamics on
`[0,T] × [0,1]` with slope field `u = β_c` in the window `[m, M]`,
`0 < m ≤ M < 1` (the invariant window of `slope_interval_invariance`),
boundary `β(t,1) = 1`, and curvature field
`q = β_cc` with genuine partial derivatives satisfying the
twice-differentiated equation `hq_pde` on the open box.  Let `χ` be a
characteristic (`χ̇ = −(β−c)/u²`) through `χ 0 = c₀ < 1` staying in `[0,1]`.

If the initial curvature `q₀ = q(0, c₀)` is steeper than the explicit
threshold — `1/q₀ ∈ (−B₋/α₊, 0)`, i.e. `q₀ < −α₊/B₋`, with
`α₊ = (2−m)/m²` and `B₋ = 2(1−M)(1−c₀)/M³` — and the exit-time guard
`(1−m)·t* < c₀·m²` holds (the characteristic cannot reach `c = 0` before
`t*`, since its speed is at most `(1−m)/m²` by `markup_upper_bound`), then

`T < t* = quasilinearLifespan m M c₀ q₀`.

In words: **no `C²` classical solution with these data can exist on a horizon
`≥ t*`** — the curvature `q(s, χ(s))` would satisfy the attached Riccati
equation (`charODE_riccati_attachment`) and be driven to `−∞` strictly before
`t*` by comparison with `riccatiLinearSolution` (`MobiusPricingGames.Foundations.Duopoly.Invariance`),
contradicting its continuity on the compact box.  This upgrades the ODE-level
`riccati_reciprocal_blowup` to the PDE statement and shows that the
finite-time gradient catastrophe genuinely triggers. -/
theorem quasilinearLifespan_bound
    (β u q qt qc : ℝ → ℝ → ℝ) (χ χ' : ℝ → ℝ) (T m M c₀ q₀ : ℝ)
    (hT : 0 ≤ T) (hm : 0 < m) (hmM : m ≤ M) (hM1 : M < 1) (hc₀1 : c₀ < 1)
    -- the classical-solution layer: slope window, slope field, boundary
    (hslope : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ∈ Icc m M)
    (hβc : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun x ↦ β t x) (u t c) c)
    (hucont : ∀ t ∈ Icc (0:ℝ) T, ContinuousOn (fun x ↦ u t x) (Icc 0 1))
    (hβ1 : ∀ t ∈ Icc (0:ℝ) T, β t 1 = 1)
    -- the curvature layer
    (hqcont : ContinuousOn (fun p : ℝ × ℝ ↦ q p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hqdt : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s ↦ q s c) (qt t c) t)
    (hqdc : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x ↦ q t x) (qc t c) c)
    (hqtcont : ContinuousOn (fun p : ℝ × ℝ ↦ qt p.1 p.2) (Ioo 0 T ×ˢ Ioo 0 1))
    (hqccont : ContinuousOn (fun p : ℝ × ℝ ↦ qc p.1 p.2) (Ioo 0 T ×ˢ Ioo 0 1))
    (hq_pde : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      qt t c = (β t c - c) / u t c ^ 2 * qc t c
        + (u t c - 2) / u t c ^ 2 * q t c
        - 2 * (β t c - c) / u t c ^ 3 * q t c ^ 2)
    -- the characteristic
    (hχcont : ContinuousOn χ (Icc 0 T))
    (hχd : ∀ s ∈ Ioo (0:ℝ) T, HasDerivAt χ (χ' s) s)
    (hχode : ∀ s ∈ Ioo (0:ℝ) T, χ' s = -(β s (χ s) - χ s) / u s (χ s) ^ 2)
    (hχmem : ∀ s ∈ Icc (0:ℝ) T, χ s ∈ Icc (0:ℝ) 1)
    (hχ0 : χ 0 = c₀)
    -- steepness threshold and exit-time guard
    (hq0 : q 0 c₀ = q₀) (hq₀neg : q₀ < 0)
    (hthr : -(quasilinearLifespanB M c₀ / quasilinearLifespanA m) < 1 / q₀)
    (hguard : (1 - m) * quasilinearLifespan m M c₀ q₀ < c₀ * m ^ 2) :
    T < quasilinearLifespan m M c₀ q₀ := by
  have hA : 0 < quasilinearLifespanA m := quasilinearLifespanA_pos hm (by linarith)
  have hM0 : 0 < M := hm.trans_le hmM
  have hB : 0 < quasilinearLifespanB M c₀ := quasilinearLifespanB_pos hM0 hM1 hc₀1
  have hw0' : 1 / q₀ < 0 := by
    rw [one_div]
    exact inv_lt_zero'.mpr hq₀neg
  have htpos : 0 < quasilinearLifespan m M c₀ q₀ :=
    riccati_blowupTime_pos _ _ _ hA hB hthr hw0'
  by_contra hcon
  rw [not_lt] at hcon
  -- markup window on the box (part (a))
  have hrlow : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      (1 - M) * (1 - c) ≤ β t c - c := fun t ht c hc ↦
    markup_lower_bound β u t M (hβc t ht) (hucont t ht) (hβ1 t ht)
      (fun x hx ↦ (hslope t ht x hx).2) c hc
  have hrhigh : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      β t c - c ≤ (1 - m) * (1 - c) := fun t ht c hc ↦
    markup_upper_bound β u t m (hβc t ht) (hucont t ht) (hβ1 t ht)
      (fun x hx ↦ (hslope t ht x hx).1) c hc
  -- the characteristic moves left, at speed at most (1−m)/m²
  have hχle : ∀ s ∈ Icc (0:ℝ) T, χ s ≤ c₀ := by
    have hanti : AntitoneOn χ (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hχcont
        (f' := χ') ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (hχd s hs).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsI : s ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hs
        have hr := hrlow s hsI (χ s) (hχmem s hsI)
        have hr0 : 0 ≤ β s (χ s) - χ s :=
          le_trans (mul_nonneg (by linarith)
            (by linarith [(hχmem s hsI).2])) hr
        rw [hχode s hs, neg_div]
        have hdiv : 0 ≤ (β s (χ s) - χ s) / u s (χ s) ^ 2 :=
          div_nonneg hr0 (sq_nonneg _)
        linarith
    intro s hs
    have h := hanti (left_mem_Icc.mpr hT) hs hs.1
    rwa [hχ0] at h
  have hχge : ∀ s ∈ Icc (0:ℝ) T, c₀ - s * ((1 - m) / m ^ 2) ≤ χ s := by
    have hmono : MonotoneOn (fun s ↦ χ s + s * ((1 - m) / m ^ 2)) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (hχcont.add (Continuous.continuousOn (by fun_prop)))
        (f' := fun s ↦ χ' s + (1 - m) / m ^ 2) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have h1 : HasDerivAt (fun x : ℝ ↦ x * ((1 - m) / m ^ 2))
            ((1 - m) / m ^ 2) s := by
          simpa using (hasDerivAt_id s).mul_const ((1 - m) / m ^ 2)
        exact ((hχd s hs).add h1).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsI : s ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hs
        have hu := hslope s hsI (χ s) (hχmem s hsI)
        have hupos : 0 < u s (χ s) := hm.trans_le hu.1
        have hr := hrhigh s hsI (χ s) (hχmem s hsI)
        have hrle : β s (χ s) - χ s ≤ 1 - m := by
          have h1 : 0 ≤ (1 - m) * χ s :=
            mul_nonneg (by linarith) (hχmem s hsI).1
          nlinarith [hr]
        have hdiv : (β s (χ s) - χ s) / u s (χ s) ^ 2 ≤ (1 - m) / m ^ 2 := by
          have hm2 : m ^ 2 ≤ u s (χ s) ^ 2 := by nlinarith [hu.1]
          rw [div_le_div_iff₀ (pow_pos hupos 2) (pow_pos hm 2)]
          have e1 : 0 ≤ (1 - m) * (u s (χ s) ^ 2 - m ^ 2) :=
            mul_nonneg (by linarith) (by linarith)
          have e2 : 0 ≤ ((1 - m) - (β s (χ s) - χ s)) * m ^ 2 :=
            mul_nonneg (by linarith) (sq_nonneg m)
          nlinarith [e1, e2]
        rw [hχode s hs, neg_div]
        linarith
    intro s hs
    have h := hmono (left_mem_Icc.mpr hT) hs hs.1
    simp only [hχ0, zero_mul, add_zero] at h
    linarith
  -- interiority of the characteristic before the blow-up time
  have hIccsub : Icc (0:ℝ) (quasilinearLifespan m M c₀ q₀) ⊆ Icc 0 T :=
    Icc_subset_Icc le_rfl hcon
  have hk : 0 < (1 - m) / m ^ 2 := div_pos (by linarith) (pow_pos hm 2)
  have hχIoo : ∀ s ∈ Ioo (0:ℝ) (quasilinearLifespan m M c₀ q₀),
      χ s ∈ Ioo (0:ℝ) 1 := by
    intro s hs
    have hsI : s ∈ Icc (0:ℝ) T := hIccsub (Ioo_subset_Icc_self hs)
    constructor
    · have h3 : s * ((1 - m) / m ^ 2)
          < quasilinearLifespan m M c₀ q₀ * ((1 - m) / m ^ 2) :=
        mul_lt_mul_of_pos_right hs.2 hk
      have h4 : quasilinearLifespan m M c₀ q₀ * ((1 - m) / m ^ 2) < c₀ := by
        have he : quasilinearLifespan m M c₀ q₀ * ((1 - m) / m ^ 2)
            = (1 - m) * quasilinearLifespan m M c₀ q₀ / m ^ 2 := by ring
        rw [he, div_lt_iff₀ (pow_pos hm 2)]
        linarith [hguard]
      linarith [hχge s hsI]
    · linarith [hχle s hsI]
  -- the attached curvature and its Riccati derivative
  set Q : ℝ → ℝ := fun s ↦ q s (χ s) with hQdef
  have hQcont : ContinuousOn Q (Icc 0 T) :=
    hqcont.comp (continuousOn_id.prodMk hχcont)
      (fun s hs ↦ mk_mem_prod hs (hχmem s hs))
  have hQ0 : Q 0 = q₀ := by
    show q 0 (χ 0) = q₀
    rw [hχ0, hq0]
  have hQderiv : ∀ s ∈ Ioo (0:ℝ) (quasilinearLifespan m M c₀ q₀),
      HasDerivAt Q ((u s (χ s) - 2) / u s (χ s) ^ 2 * Q s
        - 2 * (β s (χ s) - χ s) / u s (χ s) ^ 3 * Q s ^ 2) s := by
    intro s hs
    have hsT : s ∈ Ioo (0:ℝ) T := ⟨hs.1, lt_of_lt_of_le hs.2 hcon⟩
    exact charODE_riccati_attachment u (fun t c ↦ β t c - c) q qt qc χ χ' T
      hqdt hqdc hqtcont hqccont hq_pde hsT (hχIoo s hs) (hχd s hsT)
      (hχode s hsT)
  -- the explicit linear fence
  set v : ℝ → ℝ := riccatiLinearSolution (quasilinearLifespanA m)
    (quasilinearLifespanB M c₀) (1 / q₀) with hvdef
  have hvderiv : ∀ s : ℝ,
      HasDerivAt v (quasilinearLifespanA m * v s + quasilinearLifespanB M c₀) s :=
    fun s ↦ riccati_solution_hasDerivAt _ _ _ hA.ne' s
  have hv0 : v 0 = 1 / q₀ := riccati_solution_apply_zero _ _ _
  -- the comparison engine: as long as Q < 0, w = 1/Q is fenced below by v
  have hcompare : ∀ b, 0 ≤ b → b ≤ quasilinearLifespan m M c₀ q₀ →
      (∀ s ∈ Icc (0:ℝ) b, Q s < 0) → ∀ s ∈ Icc (0:ℝ) b, v s ≤ (Q s)⁻¹ := by
    intro b hb0 hbt hQneg
    have hsubT : Icc (0:ℝ) b ⊆ Icc 0 T :=
      Icc_subset_Icc le_rfl (hbt.trans hcon)
    refine charODE_linear_comparison (quasilinearLifespanA m)
      (quasilinearLifespanB M c₀) b (fun s ↦ (Q s)⁻¹)
      (fun s ↦ (2 - u s (χ s)) / u s (χ s) ^ 2 * (Q s)⁻¹
        + 2 * (β s (χ s) - χ s) / u s (χ s) ^ 3) v hb0
      ((hQcont.mono hsubT).inv₀ (fun s hs ↦ (hQneg s hs).ne)) ?_ ?_ hvderiv ?_
    · -- derivative of the reciprocal along the characteristic
      intro s hs
      have hsts : s ∈ Ioo (0:ℝ) (quasilinearLifespan m M c₀ q₀) :=
        ⟨hs.1, lt_of_lt_of_le hs.2 hbt⟩
      have hsI : s ∈ Icc (0:ℝ) T := hsubT (Ioo_subset_Icc_self hs)
      have hQne : Q s ≠ 0 := (hQneg s (Ioo_subset_Icc_self hs)).ne
      have hu := hslope s hsI (χ s) (hχmem s hsI)
      have hupos : 0 < u s (χ s) := hm.trans_le hu.1
      have hd := (hQderiv s hsts).fun_inv hQne
      have hval : -((u s (χ s) - 2) / u s (χ s) ^ 2 * Q s
            - 2 * (β s (χ s) - χ s) / u s (χ s) ^ 3 * Q s ^ 2) / Q s ^ 2
          = (2 - u s (χ s)) / u s (χ s) ^ 2 * (Q s)⁻¹
            + 2 * (β s (χ s) - χ s) / u s (χ s) ^ 3 := by
        field_simp
        ring
      rw [hval] at hd
      exact hd
    · -- the derivative dominates the linear field while Q < 0
      intro s hs
      have hsI : s ∈ Icc (0:ℝ) T := hsubT (Ioo_subset_Icc_self hs)
      have hQs := hQneg s (Ioo_subset_Icc_self hs)
      have hu := hslope s hsI (χ s) (hχmem s hsI)
      have hupos : 0 < u s (χ s) := hm.trans_le hu.1
      have hwneg : (Q s)⁻¹ < 0 := inv_lt_zero'.mpr hQs
      obtain ⟨hapos, haA⟩ := charODE_damping_bounds hm hM1 hu.1 hu.2
      have hrc : (1 - M) * (1 - c₀) ≤ β s (χ s) - χ s := by
        have hrl := hrlow s hsI (χ s) (hχmem s hsI)
        have h1 : 0 ≤ (1 - M) * (c₀ - χ s) :=
          mul_nonneg (by linarith) (by linarith [hχle s hsI])
        nlinarith [hrl]
      have hbB : quasilinearLifespanB M c₀
          ≤ 2 * (β s (χ s) - χ s) / u s (χ s) ^ 3 :=
        charODE_forcing_bound hM1 hc₀1 hu.2 hupos hrc
      have hAw : quasilinearLifespanA m * (Q s)⁻¹
          ≤ (2 - u s (χ s)) / u s (χ s) ^ 2 * (Q s)⁻¹ :=
        mul_le_mul_of_nonpos_right haA hwneg.le
      linarith
    · -- matching initial values
      rw [hv0, hQ0, one_div]
  -- the two-regime contradiction
  set S : Set ℝ :=
    {s ∈ Icc (0:ℝ) (quasilinearLifespan m M c₀ q₀) | 0 ≤ Q s} with hSdef
  rcases Set.eq_empty_or_nonempty S with hSemp | hSne
  · -- regime 1: Q stays negative up to t*, so w(t*) ≥ v(t*) = 0, absurd
    have hQneg : ∀ s ∈ Icc (0:ℝ) (quasilinearLifespan m M c₀ q₀), Q s < 0 := by
      intro s hs
      by_contra hge
      rw [not_lt] at hge
      exact Set.notMem_empty s (hSemp ▸ (⟨hs, hge⟩ : s ∈ S))
    have hwt := hcompare (quasilinearLifespan m M c₀ q₀) htpos.le le_rfl hQneg
      (quasilinearLifespan m M c₀ q₀) (right_mem_Icc.mpr htpos.le)
    have hvt : v (quasilinearLifespan m M c₀ q₀) = 0 :=
      riccati_solution_blowupTime _ _ _ hA hB hthr
    have hQt : Q (quasilinearLifespan m M c₀ q₀) < 0 :=
      hQneg _ (right_mem_Icc.mpr htpos.le)
    have hinv : (Q (quasilinearLifespan m M c₀ q₀))⁻¹ < 0 :=
      inv_lt_zero'.mpr hQt
    rw [hvt] at hwt
    linarith
  · -- regime 2: Q reaches 0 first at s₀ > 0, but the fence forces
    -- Q ≤ 1/v(s₀/2) < 0 up to s₀, contradicting continuity
    have hQcont' : ContinuousOn Q (Icc 0 (quasilinearLifespan m M c₀ q₀)) :=
      hQcont.mono hIccsub
    have hSclosed : IsClosed S :=
      hQcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hSsub : S ⊆ Icc (0:ℝ) (quasilinearLifespan m M c₀ q₀) := fun x hx ↦ hx.1
    have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed hSsub
    have hs₀S : sInf S ∈ S := hScpt.sInf_mem hSne
    have hs₀Icc : sInf S ∈ Icc (0:ℝ) (quasilinearLifespan m M c₀ q₀) := hs₀S.1
    have hs₀pos : 0 < sInf S := by
      rcases eq_or_lt_of_le hs₀Icc.1 with h0 | h
      · exfalso
        have h1 := hs₀S.2
        rw [← h0, hQ0] at h1
        linarith
      · exact h
    have hQneg' : ∀ x ∈ Ico (0:ℝ) (sInf S), Q x < 0 := by
      intro x hx
      by_contra hge
      rw [not_lt] at hge
      have hxS : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hs₀Icc.2⟩, hge⟩
      exact absurd (csInf_le ⟨0, fun y hy ↦ hy.1.1⟩ hxS) (not_le.mpr hx.2)
    have hσlt : sInf S / 2 < sInf S := half_lt_self hs₀pos
    have hσ0 : 0 ≤ sInf S / 2 := by linarith [hs₀Icc.1]
    have hσt : sInf S / 2 < quasilinearLifespan m M c₀ q₀ :=
      lt_of_lt_of_le hσlt hs₀Icc.2
    have hvσ : v (sInf S / 2) < 0 :=
      riccati_solution_neg_of_lt _ _ _ hA hB hthr hσt
    -- the fence caps Q strictly below 0 on [s₀/2, s₀)
    have hkey : ∀ b ∈ Ico (sInf S / 2) (sInf S), Q b ≤ (v (sInf S / 2))⁻¹ := by
      intro b hb
      have hb0 : 0 ≤ b := le_trans hσ0 hb.1
      have hbt : b ≤ quasilinearLifespan m M c₀ q₀ :=
        le_trans hb.2.le hs₀Icc.2
      have hQnegb : ∀ x ∈ Icc (0:ℝ) b, Q x < 0 :=
        fun x hx ↦ hQneg' x ⟨hx.1, lt_of_le_of_lt hx.2 hb.2⟩
      have hcmp := hcompare b hb0 hbt hQnegb b (right_mem_Icc.mpr hb0)
      have hQb : Q b < 0 := hQnegb b (right_mem_Icc.mpr hb0)
      have hvb : v b < 0 := riccati_solution_neg_of_lt _ _ _ hA hB hthr
        (lt_of_lt_of_le hb.2 hs₀Icc.2)
      have hvmono : v (sInf S / 2) ≤ v b := by
        have hcoef : 0 < 1 / q₀
            + quasilinearLifespanB M c₀ / quasilinearLifespanA m := by
          linarith [hthr]
        rw [hvdef]
        unfold riccatiLinearSolution
        have hexp : Real.exp (quasilinearLifespanA m * (sInf S / 2))
            ≤ Real.exp (quasilinearLifespanA m * b) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb.1 hA.le)
        have hmul := mul_le_mul_of_nonneg_left hexp hcoef.le
        linarith [hmul]
      have h1 : ((Q b)⁻¹)⁻¹ ≤ (v b)⁻¹ :=
        (inv_le_inv_of_neg (inv_lt_zero'.mpr hQb) hvb).mpr hcmp
      rw [inv_inv] at h1
      have h2 : (v b)⁻¹ ≤ (v (sInf S / 2))⁻¹ :=
        (inv_le_inv_of_neg hvb hvσ).mpr hvmono
      linarith
    -- pass to the limit b → s₀⁻ inside [s₀/2, s₀)
    have hQs₀ : Q (sInf S) ≤ (v (sInf S / 2))⁻¹ := by
      have hne : (𝓝[Ico (sInf S / 2) (sInf S)] (sInf S)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt hσlt)]
        exact right_mem_Icc.mpr hσlt.le
      have htend : Tendsto Q (𝓝[Ico (sInf S / 2) (sInf S)] (sInf S))
          (𝓝 (Q (sInf S))) :=
        (hQcont' (sInf S) hs₀Icc).mono_left
          (nhdsWithin_mono (sInf S)
            (fun x hx ↦ ⟨le_trans hσ0 hx.1, hx.2.le.trans hs₀Icc.2⟩))
      exact le_of_tendsto htend
        (eventually_mem_nhdsWithin.mono (fun b hb ↦ hkey b hb))
    have hinvσ : (v (sInf S / 2))⁻¹ < 0 := inv_lt_zero'.mpr hvσ
    linarith [hs₀S.2]

end Lifespan

/-! ### (c) Constructing the characteristic via Picard–Lindelöf -/

section CharacteristicConstruction

/-- **Trajectory confinement (first-exit argument).**  A solution of
`α̇ = V(s, α)` on `[0,τ]` starting at the centre of a closed ball on which
`|V| ≤ L` stays in the ball provided `L·τ < a`.  (The public mathlib
Picard–Lindelöf statement does not expose the confinement its construction
guarantees, so we recover it via the mean-value inequality
`norm_image_sub_le_of_norm_deriv_le_segment'`.) -/
theorem charODE_trajectory_mem
    (V : ℝ → ℝ → ℝ) (α : ℝ → ℝ) (τ c₀ a L : ℝ)
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hLτ : L * τ < a)
    (hα0 : α 0 = c₀)
    (hd : ∀ s ∈ Icc (0:ℝ) τ, HasDerivWithinAt α (V s (α s)) (Icc 0 τ) s)
    (hbound : ∀ s ∈ Icc (0:ℝ) τ, ∀ x ∈ Metric.closedBall c₀ a, |V s x| ≤ L) :
    ∀ s ∈ Icc (0:ℝ) τ, α s ∈ Metric.closedBall c₀ a := by
  have ha : 0 < a := lt_of_le_of_lt (mul_nonneg hL hτ) hLτ
  have hacont : ContinuousOn α (Icc 0 τ) :=
    fun s hs ↦ (hd s hs).continuousWithinAt
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨s₂, hs₂, hout⟩ := hcon
  set S : Set ℝ := {s ∈ Icc (0:ℝ) τ | a ≤ |α s - c₀|} with hSdef
  have hfcont : ContinuousOn (fun s ↦ |α s - c₀|) (Icc 0 τ) :=
    (hacont.sub continuousOn_const).abs
  have hSne : S.Nonempty := by
    refine ⟨s₂, hs₂, ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hout
    exact hout.le
  have hSclosed : IsClosed S :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSsub : S ⊆ Icc (0:ℝ) τ := fun x hx ↦ hx.1
  have hScpt : IsCompact S := isCompact_Icc.of_isClosed_subset hSclosed hSsub
  have hs₁S : sInf S ∈ S := hScpt.sInf_mem hSne
  have hs₁Icc : sInf S ∈ Icc (0:ℝ) τ := hs₁S.1
  have hs₁f : a ≤ |α (sInf S) - c₀| := hs₁S.2
  -- the first-exit time is positive
  have hs₁pos : 0 < sInf S := by
    rcases eq_or_lt_of_le hs₁Icc.1 with h0 | h
    · exfalso
      rw [← h0, hα0, sub_self, abs_zero] at hs₁f
      linarith
    · exact h
  -- strictly before it, the trajectory is inside the ball
  have hin : ∀ x ∈ Ico (0:ℝ) (sInf S), |α x - c₀| ≤ a := by
    intro x hx
    by_contra hgt
    rw [not_le] at hgt
    have hxS : x ∈ S := ⟨⟨hx.1, hx.2.le.trans hs₁Icc.2⟩, hgt.le⟩
    exact absurd (csInf_le ⟨0, fun y hy ↦ hy.1.1⟩ hxS) (not_le.mpr hx.2)
  -- mean-value inequality on [0, sInf S]
  have hmvi := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := α) (f' := fun s ↦ V s (α s)) (a := 0) (b := sInf S) (C := L)
    (fun x hx ↦ (hd x (Icc_subset_Icc le_rfl hs₁Icc.2 hx)).mono
      (Icc_subset_Icc le_rfl hs₁Icc.2))
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      exact hbound x ⟨hx.1, hx.2.le.trans hs₁Icc.2⟩ (α x)
        (by rw [Metric.mem_closedBall, Real.dist_eq]; exact hin x hx))
    (sInf S) (right_mem_Icc.mpr hs₁Icc.1)
  rw [hα0, Real.norm_eq_abs] at hmvi
  have hstep : L * (sInf S - 0) ≤ L * τ := by
    have := mul_le_mul_of_nonneg_left hs₁Icc.2 hL
    linarith
  linarith [hs₁f, hmvi, hstep, hLτ]

/-- **Existence of a confined characteristic via Picard–Lindelöf (part (c)).**
Given Lipschitz, continuity, and bound data for the velocity field `V` on a
closed ball `closedBall c₀ a ⊆ [0,1]` with `L·τ < a`, the pinned mathlib
Picard–Lindelöf theorem
(`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) produces a
curve `χ` on `[0,τ]` with `χ 0 = c₀`, solving `χ̇ = V(s, χ)` (within `[0,τ]`
everywhere and in the two-sided sense in the interior), and staying in
`[0,1]` by `charODE_trajectory_mem`. -/
theorem charODE_exists_characteristic
    (V : ℝ → ℝ → ℝ) (τ c₀ : ℝ) (a L K : ℝ≥0) (hτ : 0 ≤ τ)
    (hball : Metric.closedBall c₀ (a:ℝ) ⊆ Icc (0:ℝ) 1)
    (hlip : ∀ s ∈ Icc (0:ℝ) τ, LipschitzOnWith K (V s)
      (Metric.closedBall c₀ (a:ℝ)))
    (hVcont : ∀ x ∈ Metric.closedBall c₀ (a:ℝ),
      ContinuousOn (fun s ↦ V s x) (Icc (0:ℝ) τ))
    (hVbound : ∀ s ∈ Icc (0:ℝ) τ, ∀ x ∈ Metric.closedBall c₀ (a:ℝ),
      |V s x| ≤ (L:ℝ))
    (hLτ : (L:ℝ) * τ < (a:ℝ)) :
    ∃ χ : ℝ → ℝ, χ 0 = c₀ ∧
      (∀ s ∈ Icc (0:ℝ) τ, HasDerivWithinAt χ (V s (χ s)) (Icc 0 τ) s) ∧
      (∀ s ∈ Ioo (0:ℝ) τ, HasDerivAt χ (V s (χ s)) s) ∧
      (∀ s ∈ Icc (0:ℝ) τ, χ s ∈ Icc (0:ℝ) 1) := by
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) τ := left_mem_Icc.mpr hτ
  have hpl : IsPicardLindelof V (⟨0, h0mem⟩ : Icc (0:ℝ) τ) c₀ a 0 L K :=
    { lipschitzOnWith := hlip
      continuousOn := hVcont
      norm_le := fun t ht x hx ↦ by
        rw [Real.norm_eq_abs]
        exact hVbound t ht x hx
      mul_max_le := by
        have hmax : max (τ - 0) ((0:ℝ) - 0) = τ := by
          rw [sub_zero, sub_zero, max_eq_left hτ]
        show (L:ℝ) * max (τ - 0) ((0:ℝ) - 0) ≤ (a:ℝ) - ((0:ℝ≥0):ℝ)
        rw [hmax, NNReal.coe_zero, sub_zero]
        exact hLτ.le }
  obtain ⟨χ, hχ0, hχd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hmem : ∀ s ∈ Icc (0:ℝ) τ, χ s ∈ Metric.closedBall c₀ (a:ℝ) :=
    charODE_trajectory_mem V χ τ c₀ a L hτ L.2 hLτ hχ0 hχd hVbound
  exact ⟨χ, hχ0, hχd,
    fun s hs ↦ (hχd s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2),
    fun s hs ↦ hball (hmem s hs)⟩

/-- **Characteristic-free lifespan bound.**  The headline
`quasilinearLifespan_bound` with the characteristic *constructed* by
Picard–Lindelöf from Lipschitz data for the velocity field
`V(s,x) = −(β(s,x) − x)/u(s,x)²` on a closed ball `closedBall c₀ a ⊆ [0,1]`:
any `C²` classical solution whose initial curvature at `c₀` meets the
steepness threshold satisfies `T < quasilinearLifespan m M c₀ q₀`.

The Lipschitz constant `K`, sup bound `L`, and ball radius `a` are data; for
a `C²` solution they exist by compactness, but extracting them from the
pointwise fields would only obscure the statement.  The symmetric ball is an
artifact of the pinned Picard–Lindelöf API (see the module docstring). -/
theorem quasilinearLifespan_bound_of_lipschitz
    (β u q qt qc : ℝ → ℝ → ℝ) (T m M c₀ q₀ : ℝ) (a L K : ℝ≥0)
    (hT : 0 ≤ T) (hm : 0 < m) (hmM : m ≤ M) (hM1 : M < 1) (hc₀1 : c₀ < 1)
    (hslope : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, u t c ∈ Icc m M)
    (hβc : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun x ↦ β t x) (u t c) c)
    (hucont : ∀ t ∈ Icc (0:ℝ) T, ContinuousOn (fun x ↦ u t x) (Icc 0 1))
    (hβ1 : ∀ t ∈ Icc (0:ℝ) T, β t 1 = 1)
    (hqcont : ContinuousOn (fun p : ℝ × ℝ ↦ q p.1 p.2) (Icc 0 T ×ˢ Icc 0 1))
    (hqdt : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun s ↦ q s c) (qt t c) t)
    (hqdc : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      HasDerivAt (fun x ↦ q t x) (qc t c) c)
    (hqtcont : ContinuousOn (fun p : ℝ × ℝ ↦ qt p.1 p.2) (Ioo 0 T ×ˢ Ioo 0 1))
    (hqccont : ContinuousOn (fun p : ℝ × ℝ ↦ qc p.1 p.2) (Ioo 0 T ×ˢ Ioo 0 1))
    (hq_pde : ∀ t ∈ Ioo (0:ℝ) T, ∀ c ∈ Ioo (0:ℝ) 1,
      qt t c = (β t c - c) / u t c ^ 2 * qc t c
        + (u t c - 2) / u t c ^ 2 * q t c
        - 2 * (β t c - c) / u t c ^ 3 * q t c ^ 2)
    -- Picard–Lindelöf data for the characteristic velocity field
    (hball : Metric.closedBall c₀ (a:ℝ) ⊆ Icc (0:ℝ) 1)
    (hlip : ∀ s ∈ Icc (0:ℝ) T, LipschitzOnWith K
      (fun x ↦ -(β s x - x) / u s x ^ 2) (Metric.closedBall c₀ (a:ℝ)))
    (hVcont : ∀ x ∈ Metric.closedBall c₀ (a:ℝ),
      ContinuousOn (fun s ↦ -(β s x - x) / u s x ^ 2) (Icc (0:ℝ) T))
    (hVbound : ∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ Metric.closedBall c₀ (a:ℝ),
      |-(β s x - x) / u s x ^ 2| ≤ (L:ℝ))
    (hLτ : (L:ℝ) * min T (quasilinearLifespan m M c₀ q₀) < (a:ℝ))
    -- steepness threshold and exit-time guard
    (hq0 : q 0 c₀ = q₀) (hq₀neg : q₀ < 0)
    (hthr : -(quasilinearLifespanB M c₀ / quasilinearLifespanA m) < 1 / q₀)
    (hguard : (1 - m) * quasilinearLifespan m M c₀ q₀ < c₀ * m ^ 2) :
    T < quasilinearLifespan m M c₀ q₀ := by
  have hA : 0 < quasilinearLifespanA m := quasilinearLifespanA_pos hm (by linarith)
  have hM0 : 0 < M := hm.trans_le hmM
  have hB : 0 < quasilinearLifespanB M c₀ := quasilinearLifespanB_pos hM0 hM1 hc₀1
  have hw0' : 1 / q₀ < 0 := by
    rw [one_div]
    exact inv_lt_zero'.mpr hq₀neg
  have htpos : 0 < quasilinearLifespan m M c₀ q₀ :=
    riccati_blowupTime_pos _ _ _ hA hB hthr hw0'
  set τ := min T (quasilinearLifespan m M c₀ q₀) with hτdef
  have hτ0 : 0 ≤ τ := le_min hT htpos.le
  have hτT : τ ≤ T := min_le_left _ _
  have hIccτ : Icc (0:ℝ) τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτT
  have hIooτ : Ioo (0:ℝ) τ ⊆ Ioo 0 T := Ioo_subset_Ioo le_rfl hτT
  -- construct the characteristic on [0, τ]
  obtain ⟨χ, hχ0, hχdW, hχdI, hχmem⟩ := charODE_exists_characteristic
    (fun s x ↦ -(β s x - x) / u s x ^ 2) τ c₀ a L K hτ0 hball
    (fun s hs ↦ hlip s (hIccτ hs))
    (fun x hx ↦ (hVcont x hx).mono hIccτ)
    (fun s hs x hx ↦ hVbound s (hIccτ hs) x hx)
    hLτ
  -- apply the core lifespan bound on the horizon τ
  have hcore := quasilinearLifespan_bound β u q qt qc χ
    (fun s ↦ -(β s (χ s) - χ s) / u s (χ s) ^ 2) τ m M c₀ q₀
    hτ0 hm hmM hM1 hc₀1
    (fun t ht c hc ↦ hslope t (hIccτ ht) c hc)
    (fun t ht c hc ↦ hβc t (hIccτ ht) c hc)
    (fun t ht ↦ hucont t (hIccτ ht))
    (fun t ht ↦ hβ1 t (hIccτ ht))
    (hqcont.mono (prod_mono hIccτ Subset.rfl))
    (fun t ht c hc ↦ hqdt t (hIooτ ht) c hc)
    (fun t ht c hc ↦ hqdc t (hIooτ ht) c hc)
    (hqtcont.mono (prod_mono hIooτ Subset.rfl))
    (hqccont.mono (prod_mono hIooτ Subset.rfl))
    (fun t ht c hc ↦ hq_pde t (hIooτ ht) c hc)
    (fun s hs ↦ (hχdW s hs).continuousWithinAt)
    hχdI
    (fun s _ ↦ rfl)
    hχmem hχ0 hq0 hq₀neg hthr hguard
  -- τ = min T t* < t* forces T < t*
  rcases min_lt_iff.mp hcore with h | h
  · exact h
  · exact absurd h (lt_irrefl _)

end CharacteristicConstruction

end MobiusPricingGames.Foundations
