/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import OptimizationDynamics.Dynamics.TransportDamping.Floor
import MobiusPricingGames.Foundations.Duopoly.MaximumPrinciple
import MobiusPricingGames.Foundations.Viscosity.Basic

/-!
# The floor-clamped Hamiltonian of the transport–damping class

The gradient-learning dynamics of the class studied in this programme is

`β_t = A(c) − B(c) (β − μ(c)) / β_c`,

with a *loss weight* `A ≥ 0`, a *damping* `B > 0` on `[0,1)`, an *anchor* `μ`, and the
coordinate `X` with `X' = B` ("loss probability").  Written as `β_t + H(c, β, β_c) = 0`, the
natural Hamiltonian `−A + B (z − μ)/u` is singular at `u = 0`.  The global theory replaces it
by the **floor-clamped Hamiltonian**

`H_ℓ(c, z, u) = −A(c) + B(c) (z − μ(c)) / max(u, ℓ B(c))`,

which floors the slope at `ℓ B(c)`, i.e. the slope `dβ/dX` in the coordinate `X` at `ℓ`.
Where `u ≥ ℓ B(c)` it *is* the Hamiltonian of the dynamics
(`floorHamiltonian_of_floor_le`); at or below the floor it is affine in `z` with the
constant gain `1/ℓ` (`floorHamiltonian_of_le_floor`, `floorHamiltonian_at_floor`).

## Contents

* `floorHamiltonian`, `XChordBound` — the definitions.
* **Pointwise structure**: monotone in `z`, continuity at every `c` where
  `B(c) > 0`, the quantitative cost estimate `floorHamiltonian_sub_le` and the local
  uniform modulus `floorHamiltonian_localModulus`, antitone in the slope above the
  anchor, the two-sided bounds, and antitone in the floor parameter.
* **Test slopes and floor independence**: a function whose `X`-chords rise
  at rate `≥ ℓ` can only be touched (from above anywhere in `[0,1)`, from below in the
  interior) by test functions of slope `≥ ℓ B(c)` (`slope_ge_of_isMaxOn_chord`,
  `slope_ge_of_isMinOn_chord`).  Hence a viscosity solution with floor `ℓ₁` and `X`-chord
  bound `ℓ₁` is a viscosity solution for every smaller floor `ℓ₂`
  (`isViscositySolution_floor_mono`): the floor is invisible to such solutions.
* **Barriers**: the one-sided time and cost tests at a box extremum
  (`time_le_of_isMaxOn_box`, …), the generic datum barriers `β₀ ∓ C t`, generic stationary
  subsolutions, the anchor `μ` as subsolution, the top line `μ(1) − ℓ (X(1) − X(c))` as
  supersolution under the class conditions (i)–(ii) of the transport–damping class, and the mirror bottom line
  `μ(1) − Λ (X(1) − X(c))` as subsolution.
* A non-vacuity check on the uniform duopoly.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-! ### The shared Hamiltonian and pricing-strip chord bound -/

export OptimizationDynamics.TransportDamping
  (floorHamiltonian floor_max_pos floorHamiltonian_mono floorHamiltonian_of_floor_le
   floorHamiltonian_of_le_floor floorHamiltonian_at_floor floorHamiltonian_le_of_le_anchor
   floorHamiltonian_le floorHamiltonian_ge floorHamiltonian_antitone_slope floorHamiltonian_floor_anti
   floorHamiltonian_continuousAt floorHamiltonian_sub_le)

/-- **`X`-chord bound**: `b` rises at least at rate `ℓ` against the weight `X` on `[0,1]`. -/
def XChordBound (X : ℝ → ℝ) (ℓ : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 → ℓ * (X c - X c') ≤ b c - b c'

/-! ### Spatial modulus on truncated pricing strips -/

section Pointwise

variable {ℓ : ℝ} {A B μ : ℝ → ℝ} {c z u : ℝ}

/-- A continuous function, positive on `[0,1)`, has a positive lower bound on `[0, 1−δ]`. -/
theorem exists_pos_le_on_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < f c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ y ∈ Icc (0:ℝ) (1 - δ), m ≤ f y := by
  have hsub : Icc (0:ℝ) (1 - δ) ⊆ Ico 0 1 := fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
  rcases (Icc (0:ℝ) (1 - δ)).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun y hy ↦ by rw [he] at hy; exact hy.elim⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne
      (hf.mono (hsub.trans Ico_subset_Icc_self))
    exact ⟨f y₀, hpos y₀ (hsub hy₀), fun y hy ↦ hmin hy⟩

/-- **The local uniform cost modulus, The local uniform cost modulus** of `H_ℓ` (the body of `LocalCostModulus`):
on `[0, 1−δ]` the Hamiltonian is uniformly continuous in the cost, uniformly in the slope
and in values `|z| ≤ R`. -/
theorem floorHamiltonian_localModulus {R : ℝ} (hA : ContinuousOn A (Icc 0 1))
    (hB : ContinuousOn B (Icc 0 1)) (hμ : ContinuousOn μ (Icc 0 1))
    (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ) (hR : 0 ≤ R) :
    ∀ δ > 0, ∀ η > 0, ∃ ρ > 0, ∀ c x : ℝ, c ∈ Icc (0:ℝ) (1 - δ) → x ∈ Icc (0:ℝ) (1 - δ) →
      |c - x| < ρ → ∀ z p : ℝ, |z| ≤ R →
        floorHamiltonian ℓ A B μ c z p - floorHamiltonian ℓ A B μ x z p ≤ η := by
  intro δ hδ η hη
  obtain ⟨m, hm, hmB⟩ := exists_pos_le_on_Icc hB hBpos hδ
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hμ
  set M := max M₀ 0 with hMdef
  have hM : ∀ y ∈ Icc (0:ℝ) 1, |μ y| ≤ M := fun y hy ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ y hy) (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set K := (R + M) / (ℓ * m) with hKdef
  have hK : 0 ≤ K := div_nonneg (by linarith) (mul_pos hℓ hm).le
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨ρA, hρA, hAuc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hA) (η / 3) hη3
  obtain ⟨ρB, hρB, hBuc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hB) (η / 3 / (K + 1)) (by positivity)
  obtain ⟨ρμ, hρμ, hμuc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hμ) (η / 3 * ℓ) (by positivity)
  refine ⟨min ρA (min ρB ρμ), lt_min hρA (lt_min hρB hρμ), ?_⟩
  intro c x hc hx hcx z p hz
  have hsub : Icc (0:ℝ) (1 - δ) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith)
  have hc1 := hsub hc
  have hx1 := hsub hx
  have hdist : dist c x < min ρA (min ρB ρμ) := by rwa [Real.dist_eq]
  have hdA : |A c - A x| < η / 3 := by
    have := hAuc c hc1 x hx1 (lt_of_lt_of_le hdist (min_le_left _ _))
    rwa [Real.dist_eq] at this
  have hdB : |B c - B x| < η / 3 / (K + 1) := by
    have := hBuc c hc1 x hx1
      (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at this
  have hdμ : |μ c - μ x| < η / 3 * ℓ := by
    have := hμuc c hc1 x hx1
      (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [Real.dist_eq] at this
  have hmain := floorHamiltonian_sub_le (A := A) (μ := μ) (z := z) (p := p) hℓ hm
    (hmB c hc) (hmB x hx) hz (hM c hc1)
  have e2 : (R + M) * (|B c - B x| / (ℓ * m)) = K * |B c - B x| := by
    rw [hKdef]; ring
  have hB2 : K * |B c - B x| ≤ η / 3 := by
    have hK1 : 0 < K + 1 := by linarith
    have h := (lt_div_iff₀ hK1).mp hdB
    nlinarith [abs_nonneg (B c - B x)]
  have hμ2 : |μ c - μ x| / ℓ < η / 3 := by
    rw [div_lt_iff₀ hℓ]; linarith
  linarith

end Pointwise

/-! ### Test slopes against an `X`-chord bound, and floor independence -/

section FloorIndependence

/-- **Test slope from above.**  If `b` has `X`-chords `≥ ℓ` and `b − φ` attains its maximum
over `[0,1]` at `c ∈ [0,1)`, then the slope of `φ` at `c` is at least `ℓ X'(c)`: compare
right chords `y ↓ c`. -/
theorem slope_ge_of_isMaxOn_chord {X b φ : ℝ → ℝ} {ℓ c x' d : ℝ} (hb : XChordBound X ℓ b)
    (hc : c ∈ Ico (0:ℝ) 1) (hX : HasDerivAt X x' c) (hφ : HasDerivAt φ d c)
    (hmax : ∀ y ∈ Icc (0:ℝ) 1, b y - φ y ≤ b c - φ c) :
    ℓ * x' ≤ d := by
  have hmaxOn : IsMaxOn (fun y ↦ ℓ * X y - φ y) (Icc c 1) c := by
    intro y hy
    have h1 := hb c y hc.1 hy.1 hy.2
    have h2 := hmax y ⟨le_trans hc.1 hy.1, hy.2⟩
    show ℓ * X y - φ y ≤ ℓ * X c - φ c
    linarith
  have h := deriv_nonpos_of_isMaxOn_Icc_left hc.2 hmaxOn ((hX.const_mul ℓ).sub hφ)
  linarith

/-- **Test slope from below.**  If `b` has `X`-chords `≥ ℓ` and `b − φ` attains its minimum
over `[0,1]` at `c ∈ (0,1]`, then the slope of `φ` at `c` is at least `ℓ X'(c)`: compare
left chords `y ↑ c`. -/
theorem slope_ge_of_isMinOn_chord {X b φ : ℝ → ℝ} {ℓ c x' d : ℝ} (hb : XChordBound X ℓ b)
    (hc : c ∈ Ioc (0:ℝ) 1) (hX : HasDerivAt X x' c) (hφ : HasDerivAt φ d c)
    (hmin : ∀ y ∈ Icc (0:ℝ) 1, b c - φ c ≤ b y - φ y) :
    ℓ * x' ≤ d := by
  have hmaxOn : IsMaxOn (fun y ↦ φ y - ℓ * X y) (Icc 0 c) c := by
    intro y hy
    have h1 := hb y c hy.1 hy.2 hc.2
    have h2 := hmin y ⟨hy.1, le_trans hy.2 hc.2⟩
    show φ y - ℓ * X y ≤ φ c - ℓ * X c
    linarith
  have h := deriv_nonneg_of_isMaxOn_Icc_right hc.1 hmaxOn (hφ.sub (hX.const_mul ℓ))
  linarith

/-- **Floor independence (Lemma F).**  A viscosity solution of `H_{ℓ₁}` whose time slices
have `X`-chords `≥ ℓ₁` and which lies above the anchor at `c = 0` is a viscosity solution of
`H_{ℓ₂}` for every floor `0 < ℓ₂ ≤ ℓ₁`.  Subsolution tests and interior supersolution tests
have slope `≥ ℓ₁ B ≥ ℓ₂ B`, where both Hamiltonians are the unclamped one; a supersolution
test at `c = 0` transfers because `H_{ℓ₁} ≤ H_{ℓ₂}` above the anchor. -/
theorem isViscositySolution_floor_mono {X A B μ : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {ℓ₁ ℓ₂ T : ℝ}
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c)
    (hB : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ₂ : 0 < ℓ₂) (hℓ : ℓ₂ ≤ ℓ₁)
    (hsol : IsViscositySolution (floorHamiltonian ℓ₁ A B μ) T β)
    (hchord : ∀ t ∈ Icc (0:ℝ) T, XChordBound X ℓ₁ (β t))
    (hanchor : ∀ t ∈ Ioc (0:ℝ) T, μ 0 ≤ β t 0) :
    IsViscositySolution (floorHamiltonian ℓ₂ A B μ) T β := by
  constructor
  · intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
    have hsub := hsol.1 φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
    have hslice : ∀ y ∈ Icc (0:ℝ) 1, β t y - φ t y ≤ β t c - φ t c := fun y hy ↦
      hmax (show ((t, y) : ℝ × ℝ) ∈ parabolicBox T from ⟨⟨ht.1.le, ht.2⟩, hy⟩)
    have hslope : ℓ₁ * B c ≤ φc t c :=
      slope_ge_of_isMaxOn_chord (hchord t ⟨ht.1.le, ht.2⟩) hc (hX c hc) (hφc t c) hslice
    have hslope₂ : ℓ₂ * B c ≤ φc t c :=
      le_trans (mul_le_mul_of_nonneg_right hℓ (hB c hc).le) hslope
    rw [floorHamiltonian_of_floor_le hslope] at hsub
    rw [floorHamiltonian_of_floor_le hslope₂]
    exact hsub
  · intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
    have hsup := hsol.2 φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
    rcases eq_or_lt_of_le hc.1 with hc0 | hc0
    · -- the outflow end: the larger floor gives the smaller Hamiltonian above the anchor
      subst hc0
      have h := floorHamiltonian_floor_anti (A := A) (u := φc t 0) hℓ₂ hℓ (hB 0 hc) (hanchor t ht)
      linarith
    · -- interior: the test slope is above both floors
      have hslice : ∀ y ∈ Icc (0:ℝ) 1, β t c - φ t c ≤ β t y - φ t y := fun y hy ↦
        hmin (show ((t, y) : ℝ × ℝ) ∈ parabolicBox T from ⟨⟨ht.1.le, ht.2⟩, hy⟩)
      have hslope : ℓ₁ * B c ≤ φc t c :=
        slope_ge_of_isMinOn_chord (hchord t ⟨ht.1.le, ht.2⟩) ⟨hc0, hc.2.le⟩ (hX c hc)
          (hφc t c) hslice
      have hslope₂ : ℓ₂ * B c ≤ φc t c :=
        le_trans (mul_le_mul_of_nonneg_right hℓ (hB c hc).le) hslope
      rw [floorHamiltonian_of_floor_le hslope] at hsup
      rw [floorHamiltonian_of_floor_le hslope₂]
      exact hsup

end FloorIndependence

/-! ### One-sided tests at a box extremum

At a tested point `(t,c) ∈ (0,T] × [0,1)` only the past `[0,t]` and the right costs
`[c,1]` are certainly inside the box, so the generic information a box extremum of `u − φ`
yields is one-sided: comparison of time derivatives from the left and of cost derivatives
from the right.  These four lemmas are all that the barriers below use. -/

section OneSidedTests

variable {T t c d : ℝ} {u φ : ℝ → ℝ → ℝ}

/-- **Time test from above**: at a box maximum of `u − φ`, `φ_t ≤ u_t`. -/
theorem time_le_of_isMaxOn_box {ut : ℝ} (ht : t ∈ Ioc (0:ℝ) T) (hc : c ∈ Icc (0:ℝ) 1)
    (hu : HasDerivAt (fun s ↦ u s c) ut t) (hφ : HasDerivAt (fun s ↦ φ s c) d t)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c)) :
    d ≤ ut := by
  have hmaxt : IsMaxOn (fun s ↦ u s c - φ s c) (Icc 0 t) t := fun s hs ↦
    hmax (show ((s, c) : ℝ × ℝ) ∈ parabolicBox T from ⟨⟨hs.1, le_trans hs.2 ht.2⟩, hc⟩)
  have h := deriv_nonneg_of_isMaxOn_Icc_right ht.1 hmaxt (hu.sub hφ)
  linarith

/-- **Time test from below**: at a box minimum of `u − φ`, `u_t ≤ φ_t`. -/
theorem le_time_of_isMinOn_box {ut : ℝ} (ht : t ∈ Ioc (0:ℝ) T) (hc : c ∈ Icc (0:ℝ) 1)
    (hu : HasDerivAt (fun s ↦ u s c) ut t) (hφ : HasDerivAt (fun s ↦ φ s c) d t)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c)) :
    ut ≤ d := by
  have hmaxt : IsMaxOn (fun s ↦ φ s c - u s c) (Icc 0 t) t := fun s hs ↦ by
    have h : u t c - φ t c ≤ u s c - φ s c :=
      hmin (show ((s, c) : ℝ × ℝ) ∈ parabolicBox T from ⟨⟨hs.1, le_trans hs.2 ht.2⟩, hc⟩)
    show φ s c - u s c ≤ φ t c - u t c
    linarith
  have h := deriv_nonneg_of_isMaxOn_Icc_right ht.1 hmaxt (hφ.sub hu)
  linarith

/-- **Cost test from above**: at a box maximum of `u − φ` with `c < 1`, `u_c ≤ φ_c`
(right chords). -/
theorem cost_le_of_isMaxOn_box {uc : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hc : c ∈ Ico (0:ℝ) 1)
    (hu : HasDerivAt (fun y ↦ u t y) uc c) (hφ : HasDerivAt (fun y ↦ φ t y) d c)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c)) :
    uc ≤ d := by
  have hmaxc : IsMaxOn (fun y ↦ u t y - φ t y) (Icc c 1) c := fun y hy ↦
    hmax (show ((t, y) : ℝ × ℝ) ∈ parabolicBox T from ⟨ht, ⟨le_trans hc.1 hy.1, hy.2⟩⟩)
  have h := deriv_nonpos_of_isMaxOn_Icc_left hc.2 hmaxc (hu.sub hφ)
  linarith

/-- **Cost test from below**: at a box minimum of `u − φ` with `c < 1`, `φ_c ≤ u_c`
(right chords). -/
theorem le_cost_of_isMinOn_box {uc : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hc : c ∈ Ico (0:ℝ) 1)
    (hu : HasDerivAt (fun y ↦ u t y) uc c) (hφ : HasDerivAt (fun y ↦ φ t y) d c)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) (parabolicBox T) (t, c)) :
    d ≤ uc := by
  have hmaxc : IsMaxOn (fun y ↦ φ t y - u t y) (Icc c 1) c := fun y hy ↦ by
    have h : u t c - φ t c ≤ u t y - φ t y :=
      hmin (show ((t, y) : ℝ × ℝ) ∈ parabolicBox T from ⟨ht, ⟨le_trans hc.1 hy.1, hy.2⟩⟩)
    show φ t y - u t y ≤ φ t c - u t c
    linarith
  have h := deriv_nonpos_of_isMaxOn_Icc_left hc.2 hmaxc (hφ.sub hu)
  linarith

end OneSidedTests

/-! ### Barriers -/

section Barriers

variable {T : ℝ}

/-- **The lower datum barrier** (generic Hamiltonian).  `β₀(c) − C t` is a viscosity
subsolution as soon as `H ≤ C` along it: at a touching point the time derivative of the
test function is `≤ −C` (one-sided test in time).  No regularity of `β₀` is used. -/
theorem datumLower_isViscositySubsolution {H : ℝ → ℝ → ℝ → ℝ} {β₀ : ℝ → ℝ} {C : ℝ}
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) T, ∀ p, H c (β₀ c - C * t) p ≤ C) :
    IsViscositySubsolution H T (fun t c ↦ β₀ c - C * t) := by
  intro φ φt φc t c ht hc hφt _ _ _ hmax
  have hu : HasDerivAt (fun s ↦ β₀ c - C * s) (-C) t := by
    simpa using ((hasDerivAt_id t).const_mul C).const_sub (β₀ c)
  have h := time_le_of_isMaxOn_box (u := fun t c ↦ β₀ c - C * t) ht ⟨hc.1, hc.2.le⟩ hu
    (hφt t c) hmax
  have hH' := hH c hc t ht (φc t c)
  show φt t c + H c (β₀ c - C * t) (φc t c) ≤ 0
  linarith

/-- **The upper datum barrier** (generic Hamiltonian).  `β₀(c) + C t` is a viscosity
supersolution as soon as `H ≥ −C` along it. -/
theorem datumUpper_isViscositySupersolution {H : ℝ → ℝ → ℝ → ℝ} {β₀ : ℝ → ℝ} {C : ℝ}
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) T, ∀ p, -C ≤ H c (β₀ c + C * t) p) :
    IsViscositySupersolution H T (fun t c ↦ β₀ c + C * t) := by
  intro φ φt φc t c ht hc hφt _ _ _ hmin
  have hu : HasDerivAt (fun s ↦ β₀ c + C * s) C t := by
    simpa using ((hasDerivAt_id t).const_mul C).const_add (β₀ c)
  have h := le_time_of_isMinOn_box (u := fun t c ↦ β₀ c + C * t) ht ⟨hc.1, hc.2.le⟩ hu
    (hφt t c) hmin
  have hH' := hH c hc t ht (φc t c)
  show 0 ≤ φt t c + H c (β₀ c + C * t) (φc t c)
  linarith

/-- **Stationary subsolutions** (generic Hamiltonian): a time-independent `w` with
`H(c, w(c), p) ≤ 0` for all slopes is a viscosity subsolution. -/
theorem stationary_isViscositySubsolution {H : ℝ → ℝ → ℝ → ℝ} {w : ℝ → ℝ}
    (hH : ∀ c ∈ Ico (0:ℝ) 1, ∀ p, H c (w c) p ≤ 0) :
    IsViscositySubsolution H T (fun _ c ↦ w c) := by
  intro φ φt φc t c ht hc hφt _ _ _ hmax
  have h := time_le_of_isMaxOn_box ht ⟨hc.1, hc.2.le⟩ (hasDerivAt_const t (w c)) (hφt t c) hmax
  have hH' := hH c hc (φc t c)
  show φt t c + H c (w c) (φc t c) ≤ 0
  linarith

/-- **The anchor is a subsolution**: `H_ℓ(c, μ(c), p) = −A(c) ≤ 0`. -/
theorem anchor_isViscositySubsolution {ℓ : ℝ} {A B μ : ℝ → ℝ}
    (hA : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c) :
    IsViscositySubsolution (floorHamiltonian ℓ A B μ) T (fun _ c ↦ μ c) := by
  refine stationary_isViscositySubsolution fun c hc p ↦ ?_
  have h := hA c hc
  simp only [floorHamiltonian, sub_self, mul_zero, zero_div, add_zero]
  linarith

/-- A weight with derivative `B ≥ 0` on `[0,1)`, continuous on `[0,1]`, is monotone on
`[0,1]`. -/
theorem monotoneOn_of_hasDerivAt_nonneg_Ico {X B : ℝ → ℝ} (hXc : ContinuousOn X (Icc 0 1))
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c) (hB : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ B c) :
    MonotoneOn X (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := B) (convex_Icc 0 1) hXc ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hX x ⟨hx.1.le, hx.2⟩).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hB x ⟨hx.1.le, hx.2⟩

end Barriers

/-! ### Non-vacuity: the uniform duopoly -/

end MobiusPricingGames.Foundations
