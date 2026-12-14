/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.Hamiltonian
import MobiusPricingGames.Foundations.Floor.SlopeFloor

/-!
# Exact compatibility for an invariant positive slope cone

The condition below is necessary and sufficient for the ordered Hamiltonian
inequality at the floor. This is sharpness for the specified cone and boundary
framework, not a classification of every convergent Möbius game.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

/-- Exact compatibility of the coefficients with the `X`-chord floor `ℓ`. -/
def MobiusFloorCompatible (A μ X : ℝ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ c' c : ℝ, 0 ≤ c' → c' ≤ c → c ≤ 1 →
    ℓ * (X c - X c') ≤ μ c - μ c' + ℓ * (A c - A c')

theorem mobiusFloorCompatible_iff_monotone (A μ X : ℝ → ℝ) (ℓ : ℝ) :
    MobiusFloorCompatible A μ X ℓ ↔
      MonotoneOn (fun c ↦ μ c + ℓ * A c - ℓ * X c) (Icc 0 1) := by
  constructor
  · intro h a ha b hb hab
    have := h a b ha.1 hab hb.2
    linarith
  · intro h a b ha hab hb
    have := h ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
    linarith

theorem floorHamiltonian_gap_compatible {A B μ X : ℝ → ℝ} {ℓ σ c' c z' z : ℝ}
    (hℓ : 0 < ℓ) (hB' : 0 < B c') (hB : 0 < B c)
    (hcompat : ℓ * (X c - X c') ≤ μ c - μ c' + ℓ * (A c - A c'))
    (hgap : σ ≤ z' - z + ℓ * (X c - X c')) :
    σ / ℓ ≤ floorHamiltonian ℓ A B μ c' z' (ℓ * B c') -
      floorHamiltonian ℓ A B μ c z (ℓ * B c) := by
  rw [floorHamiltonian_at_floor hℓ hB', floorHamiltonian_at_floor hℓ hB]
  have heq : -A c' + (z' - μ c') / ℓ - (-A c + (z - μ c) / ℓ) =
      (ℓ * (A c - A c') + z' - z + μ c - μ c') / ℓ := by
    field_simp
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by nlinarith) hℓ.le

/-- Invariance under the exact combined condition. -/
theorem xChord_floor_invariant_compatible {A B μ X : ℝ → ℝ} {β : ℝ → ℝ → ℝ} {ℓ T : ℝ}
    (hX : ∀ c : ℝ, HasDerivAt X (B c) c) (hBcont : Continuous B)
    (hB : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ)
    (hcompat : MobiusFloorCompatible A μ X ℓ)
    (hβ : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T))
    (hsol : IsViscositySolution (floorHamiltonian ℓ A B μ) T β)
    (hinit : XChordBound X ℓ (β 0))
    (htop : ∀ t ∈ Icc (0:ℝ) T, ∀ c ∈ Icc (0:ℝ) 1, β t c ≤ β t 1 - ℓ * (X 1 - X c)) :
    ∀ t ∈ Icc (0:ℝ) T, XChordBound X ℓ (β t) := by
  intro t₀ ht₀ c₀' c₀ hc₀' hc₀'c₀ hc₀
  by_contra hcon
  rw [not_le] at hcon
  set σ : ℝ := ℓ * (X c₀ - X c₀') - (β t₀ c₀ - β t₀ c₀') with hσdef
  have hσ : 0 < σ := by rw [hσdef]; linarith
  -- regularity of the weight
  have hXcont : Continuous X := continuous_iff_continuousAt.2 fun c ↦ (hX c).continuousAt
  have hXmono : MonotoneOn X (Icc 0 1) :=
    monotoneOn_of_hasDerivAt_nonneg_Ico hXcont.continuousOn (fun c _ ↦ hX c)
      (fun c hc ↦ (hB c hc).le)
  -- compactness constants
  have hQc : IsCompact (parabolicBox T) := isCompact_parabolicBox T
  obtain ⟨ρ, hρ, hβuc⟩ := Metric.uniformContinuousOn_iff.mp
    (hQc.uniformContinuousOn_of_continuous hβ) (σ / 2) (by linarith)
  obtain ⟨Cβ₀, hCβ₀⟩ := hQc.exists_bound_of_continuousOn hβ
  obtain ⟨CX₀, hCX₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hXcont.continuousOn (s := Icc (0:ℝ) 1))
  set Cβ : ℝ := max Cβ₀ 0 with hCβdef
  set CX : ℝ := max CX₀ 0 with hCXdef
  have hCβ : ∀ a y : ℝ, ((a, y) : ℝ × ℝ) ∈ parabolicBox T → |β a y| ≤ Cβ := fun a y h ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCβ₀ (a, y) h) (le_max_left _ _)
  have hCX : ∀ y ∈ Icc (0:ℝ) 1, |X y| ≤ CX := fun y h ↦
    le_trans (by simpa [Real.norm_eq_abs] using hCX₀ y h) (le_max_left _ _)
  have hCβ0 : 0 ≤ Cβ := le_max_right _ _
  have hCX0 : 0 ≤ CX := le_max_right _ _
  set K : ℝ := 2 * Cβ + ℓ * (2 * CX) with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hK : ∀ a y b x : ℝ, ((a, y) : ℝ × ℝ) ∈ parabolicBox T →
      ((b, x) : ℝ × ℝ) ∈ parabolicBox T → β a y - β b x + (ℓ * X x - ℓ * X y) ≤ K := by
    intro a y b x h1 h2
    have e1 := abs_le.mp (hCβ a y h1)
    have e2 := abs_le.mp (hCβ b x h2)
    have e3 := abs_le.mp (hCX y h1.2)
    have e4 := abs_le.mp (hCX x h2.2)
    have e5 : ℓ * (X x - X y) ≤ ℓ * (2 * CX) :=
      mul_le_mul_of_nonneg_left (by linarith) hℓ.le
    rw [hKdef]
    linarith [mul_sub ℓ (X x) (X y)]
  set ε : ℝ := ρ ^ 2 / (4 * K + 4) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  have hεK : 2 * ε * K < ρ ^ 2 := by
    rw [hεdef]
    have h4 : (0:ℝ) < 4 * K + 4 := by linarith
    rw [show 2 * (ρ ^ 2 / (4 * K + 4)) * K = ρ ^ 2 * (2 * K / (4 * K + 4)) by ring]
    have h5 : 2 * K / (4 * K + 4) < 1 := by rw [div_lt_one h4]; linarith
    nlinarith [pow_pos hρ 2]
  -- the ordered doubling and its maximiser
  set D : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (parabolicBox T ×ˢ parabolicBox T) ∩ {w | w.1.2 ≤ w.2.2} with hDdef
  have hDc : IsCompact D :=
    (hQc.prod hQc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have hΘcont : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
      β w.1.1 w.1.2 - β w.2.1 w.2.2 + (ℓ * X w.2.2 - ℓ * X w.1.2)
        - (w.1.1 - w.2.1) ^ 2 / (2 * ε)) D := by
    have h1 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ β w.1.1 w.1.2) D :=
      hβ.comp continuousOn_fst fun w hw ↦ hw.1.1
    have h2 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ β w.2.1 w.2.2) D :=
      hβ.comp continuousOn_snd fun w hw ↦ hw.1.2
    exact ((h1.sub h2).add (by fun_prop)).sub (by fun_prop)
  have ht₀Q : ((t₀, c₀') : ℝ × ℝ) ∈ parabolicBox T := ⟨ht₀, ⟨hc₀', hc₀'c₀.trans hc₀⟩⟩
  have ht₀Q' : ((t₀, c₀) : ℝ × ℝ) ∈ parabolicBox T := ⟨ht₀, ⟨hc₀'.trans hc₀'c₀, hc₀⟩⟩
  obtain ⟨w, hwD, hwmax⟩ := hDc.exists_isMaxOn
    ⟨((t₀, c₀'), (t₀, c₀)), ⟨⟨ht₀Q, ht₀Q'⟩, hc₀'c₀⟩⟩ hΘcont
  obtain ⟨⟨tb, cb'⟩, ⟨sb, cb⟩⟩ := w
  obtain ⟨⟨hwQ1, hwQ2⟩, hwle⟩ := hwD
  change cb' ≤ cb at hwle
  change ((tb, cb') : ℝ × ℝ) ∈ parabolicBox T at hwQ1
  change ((sb, cb) : ℝ × ℝ) ∈ parabolicBox T at hwQ2
  have hmax : ∀ t c' s c : ℝ, ((t, c') : ℝ × ℝ) ∈ parabolicBox T →
      ((s, c) : ℝ × ℝ) ∈ parabolicBox T → c' ≤ c →
      β t c' - β s c + (ℓ * X c - ℓ * X c') - (t - s) ^ 2 / (2 * ε)
        ≤ β tb cb' - β sb cb + (ℓ * X cb - ℓ * X cb') - (tb - sb) ^ 2 / (2 * ε) :=
    fun t c' s c h1 h2 h3 ↦ hwmax ⟨Set.mk_mem_prod h1 h2, h3⟩
  -- the maximum is at least the violation
  have hΘσ : σ ≤ β tb cb' - β sb cb + (ℓ * X cb - ℓ * X cb') - (tb - sb) ^ 2 / (2 * ε) := by
    have h := hmax t₀ c₀' t₀ c₀ ht₀Q ht₀Q' hc₀'c₀
    have hz : (t₀ - t₀) ^ 2 / (2 * ε) = 0 := by simp
    rw [hz] at h
    rw [hσdef]
    linarith [mul_sub ℓ (X c₀) (X c₀')]
  have hpen0 : 0 ≤ (tb - sb) ^ 2 / (2 * ε) := by positivity
  have hgap : σ ≤ β tb cb' - β sb cb + ℓ * (X cb - X cb') := by
    linarith [mul_sub ℓ (X cb) (X cb')]
  -- the penalisation estimate: the two times are `ρ`-close
  have hclose : ∀ x ∈ Icc (0:ℝ) 1, |β tb x - β sb x| < σ / 2 := by
    have hpenK : (tb - sb) ^ 2 / (2 * ε) ≤ K := by
      have h := hK tb cb' sb cb hwQ1 hwQ2
      linarith
    have hsq : (tb - sb) ^ 2 < ρ ^ 2 := by
      have h2e : (0:ℝ) < 2 * ε := by linarith
      have h := (div_le_iff₀ h2e).mp hpenK
      linarith
    have habs : |tb - sb| < ρ := by
      rw [← abs_of_pos hρ]
      exact sq_lt_sq.mp hsq
    intro x hx
    have hxQ1 : ((tb, x) : ℝ × ℝ) ∈ parabolicBox T := ⟨hwQ1.1, hx⟩
    have hxQ2 : ((sb, x) : ℝ × ℝ) ∈ parabolicBox T := ⟨hwQ2.1, hx⟩
    have hd : dist ((tb, x) : ℝ × ℝ) ((sb, x) : ℝ × ℝ) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt habs hρ
    have h := hβuc (tb, x) hxQ1 (sb, x) hxQ2 hd
    rwa [Real.dist_eq] at h
  have hcbI : cb ∈ Icc (0:ℝ) 1 := hwQ2.2
  have hcb'I : cb' ∈ Icc (0:ℝ) 1 := hwQ1.2
  -- exclusions
  have hlt : cb' < cb := by
    rcases eq_or_lt_of_le hwle with h | h
    · exfalso
      rw [h, sub_self, mul_zero] at hgap
      have := abs_lt.mp (hclose cb hcbI)
      linarith
    · exact h
  have htb : tb ∈ Ioc (0:ℝ) T := by
    refine ⟨?_, hwQ1.1.2⟩
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ tb from hwQ1.1.1) with h | h
    · exfalso
      rw [← h] at hgap hclose
      have h0 := hinit cb' cb hcb'I.1 hwle hcbI.2
      have := abs_lt.mp (hclose cb hcbI)
      linarith
    · exact h
  have hsb : sb ∈ Ioc (0:ℝ) T := by
    refine ⟨?_, hwQ2.1.2⟩
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ sb from hwQ2.1.1) with h | h
    · exfalso
      rw [← h] at hgap hclose
      have h0 := hinit cb' cb hcb'I.1 hwle hcbI.2
      have := abs_lt.mp (hclose cb' hcb'I)
      linarith
    · exact h
  have hcb : cb < 1 := by
    rcases eq_or_lt_of_le hcbI.2 with h | h
    · exfalso
      rw [h] at hgap
      have h1 := htop tb hwQ1.1 cb' hcb'I
      have := abs_lt.mp (hclose 1 ⟨zero_le_one, le_rfl⟩)
      linarith
    · exact h
  -- the doubled inequality at the floor slopes
  have hdouble := viscosity_doubling_ordered (H := floorHamiltonian ℓ A B μ) (K := K)
    (W := fun y ↦ ℓ * X y) (W' := fun y ↦ ℓ * B y) hsol.1 hsol.2
    (fun y ↦ (hX y).const_mul ℓ) (continuous_const.mul hBcont) hε htb hsb hcb'I.1 hlt hcb
    hmax (by linarith) hK
  have hfinal := floorHamiltonian_gap_compatible (A := A) (μ := μ) hℓ
    (hB cb' ⟨hcb'I.1, hlt.trans hcb⟩) (hB cb ⟨hcbI.1, hcb⟩)
    (hcompat cb' cb hcb'I.1 hlt.le hcbI.2) hgap
  have hσℓ : 0 < σ / ℓ := div_pos hσ hℓ
  linarith

end MobiusPricingGames.Foundations
