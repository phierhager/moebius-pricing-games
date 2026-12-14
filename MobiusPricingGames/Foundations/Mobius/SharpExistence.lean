/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Foundations.Floor.PerronContinuityLocal
import MobiusPricingGames.Foundations.Floor.WellPosed

/-!
# Global existence from the exact top barrier inequality

This removes the separate `α, κ` estimates from the Perron construction.
The only top-barrier requirement is its actual Hamiltonian inequality.
The exact cone compatibility implies it when `A(1)=0`.
-/

namespace MobiusPricingGames.Foundations

open Set Filter Topology

variable {ℓ C T : ℝ} {A B μ X β₀ : ℝ → ℝ}

theorem floorTop_isViscositySupersolution_of_gap
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c)
    (hB : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c) (hℓ : 0 < ℓ)
    (htop : ∀ c ∈ Ico (0:ℝ) 1, ℓ * A c ≤ μ 1 - ℓ * (X 1 - X c) - μ c) :
    IsViscositySupersolution (floorHamiltonian ℓ A B μ) T
      (fun _ c ↦ μ 1 - ℓ * (X 1 - X c)) := by
  intro φ φt φc t c ht hc hφt hφc _ _ hmin
  have htime : 0 ≤ φt t c :=
    le_time_of_isMinOn_box (u := fun _ c ↦ μ 1 - ℓ * (X 1 - X c)) ht ⟨hc.1, hc.2.le⟩
      (hasDerivAt_const t _) (hφt t c) hmin
  have hcost : φc t c ≤ ℓ * B c :=
    le_cost_of_isMinOn_box (u := fun _ c ↦ μ 1 - ℓ * (X 1 - X c)) ⟨ht.1.le, ht.2⟩ hc
      (by
        convert! (((hX c hc).const_sub (X 1)).const_mul ℓ).const_sub (μ 1) using 1
        ring) (hφc t c) hmin
  have hH : 0 ≤ floorHamiltonian ℓ A B μ c (μ 1 - ℓ * (X 1 - X c)) (φc t c) := by
    rw [floorHamiltonian_of_le_floor hℓ (hB c hc) hcost]
    have h := (le_div_iff₀ hℓ).mpr (show A c * ℓ ≤ μ 1 - ℓ * (X 1 - X c) - μ c by
      nlinarith [htop c hc])
    linarith
  show 0 ≤ φt t c + floorHamiltonian ℓ A B μ c (μ 1 - ℓ * (X 1 - X c)) (φc t c)
  linarith

theorem floor_perron_barriers_of_gap (hβ₀c : ContinuousOn β₀ (Icc 0 1))
    (hμc : ContinuousOn μ (Icc 0 1)) (hXc : ContinuousOn X (Icc 0 1))
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c)
    (hℓ : 0 < ℓ) (hA0 : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c)
    (htop : ∀ c ∈ Ico (0:ℝ) 1, ℓ * A c ≤ μ 1 - ℓ * (X 1 - X c) - μ c)
    (hβ₀ : ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β₀ c ∧ β₀ c ≤ μ 1 - ℓ * (X 1 - X c))
    (hC : 0 ≤ C) (hCA : ∀ c ∈ Ico (0:ℝ) 1, A c ≤ C)
    (hCβ : ∀ c ∈ Ico (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ) :
    IsViscositySubsolution (floorHamiltonian ℓ A B μ) T (floorBarrierLow μ β₀ C) ∧
    IsViscositySupersolution (floorHamiltonian ℓ A B μ) T (floorBarrierUp ℓ μ X β₀ C) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ floorBarrierLow μ β₀ C q.1 q.2) (parabolicBox T) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ floorBarrierUp ℓ μ X β₀ C q.1 q.2) (parabolicBox T) ∧
    (∀ q ∈ parabolicBox T, μ q.2 ≤ floorBarrierLow μ β₀ C q.1 q.2 ∧
      floorBarrierLow μ β₀ C q.1 q.2 ≤ floorBarrierUp ℓ μ X β₀ C q.1 q.2 ∧
      floorBarrierUp ℓ μ X β₀ C q.1 q.2 ≤ μ 1 - ℓ * (X 1 - X q.2)) ∧
    (∀ c ∈ Icc (0:ℝ) 1,
      floorBarrierLow μ β₀ C 0 c = β₀ c ∧ floorBarrierUp ℓ μ X β₀ C 0 c = β₀ c) ∧
    (∀ t : ℝ, 0 ≤ t →
      floorBarrierLow μ β₀ C t 1 = μ 1 ∧ floorBarrierUp ℓ μ X β₀ C t 1 = μ 1) := by
  have hIco : ∀ c ∈ Ico (0:ℝ) 1, c ∈ Icc (0:ℝ) 1 := fun c hc ↦ ⟨hc.1, hc.2.le⟩
  have hone : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hβ₁ : β₀ 1 = μ 1 := by
    have h := hβ₀ 1 hone
    simp only [sub_self, mul_zero, sub_zero] at h
    exact le_antisymm h.2 h.1
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ q.2) (parabolicBox T) (Icc 0 1) := fun _ hq ↦ hq.2
  have hβ₀q : ContinuousOn (fun q : ℝ × ℝ ↦ β₀ q.2) (parabolicBox T) :=
    hβ₀c.comp continuousOn_snd hmaps
  have hμq : ContinuousOn (fun q : ℝ × ℝ ↦ μ q.2) (parabolicBox T) :=
    hμc.comp continuousOn_snd hmaps
  have hVq : ContinuousOn (fun q : ℝ × ℝ ↦ μ 1 - ℓ * (X 1 - X q.2)) (parabolicBox T) :=
    continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_const.sub (hXc.comp continuousOn_snd hmaps)))
  have hCt : ContinuousOn (fun q : ℝ × ℝ ↦ C * q.1) (parabolicBox T) :=
    continuousOn_const.mul continuousOn_fst
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := max_isViscositySubsolution _ _ _ _
      (floorDatumLower_isViscositySubsolution (T := T) hℓ hBpos hA0 hC hCβ)
      (anchor_isViscositySubsolution (B := B) (ℓ := ℓ) hA0)
    exact h
  · have h := min_isViscositySupersolution _ _ _ _
      (floorDatumUpper_isViscositySupersolution (T := T) hℓ hBpos hC hCA
        fun c hc ↦ (hβ₀ c (hIco c hc)).1)
      (floorTop_isViscositySupersolution_of_gap (T := T) hX hBpos hℓ htop)
    exact h
  · exact (hβ₀q.sub hCt).sup hμq
  · exact (hβ₀q.add hCt).inf hVq
  · intro q hq
    have hb := hβ₀ q.2 hq.2
    have hCq : 0 ≤ C * q.1 := mul_nonneg hC hq.1.1
    refine ⟨le_max_right _ _, max_le (le_min ?_ ?_) (le_min ?_ ?_), min_le_right _ _⟩ <;>
      linarith
  · intro c hc
    have hb := hβ₀ c hc
    simp only [floorBarrierLow, floorBarrierUp, mul_zero, sub_zero, add_zero]
    exact ⟨max_eq_left hb.1, min_eq_left hb.2⟩
  · intro t ht
    have hCt : 0 ≤ C * t := mul_nonneg hC ht
    simp only [floorBarrierLow, floorBarrierUp, hβ₁, sub_self, mul_zero, sub_zero]
    exact ⟨max_eq_right (by linarith), min_eq_right (by linarith)⟩

theorem floorPerron_wellposed_of_gap (hAc : ContinuousOn A (Icc 0 1))
    (hBc : ContinuousOn B (Icc 0 1)) (hμc : ContinuousOn μ (Icc 0 1))
    (hXc : ContinuousOn X (Icc 0 1)) (hβ₀c : ContinuousOn β₀ (Icc 0 1))
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c)
    (hℓ : 0 < ℓ) (hA0 : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c)
    (htop : ∀ c ∈ Ico (0:ℝ) 1, ℓ * A c ≤ μ 1 - ℓ * (X 1 - X c) - μ c)
    (hβ₀ : ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β₀ c ∧ β₀ c ≤ μ 1 - ℓ * (X 1 - X c))
    (hC : 0 ≤ C) (hCA : ∀ c ∈ Ico (0:ℝ) 1, A c ≤ C)
    (hCβ : ∀ c ∈ Ico (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ) (hT : 0 ≤ T) :
    ContinuousOn (fun q : ℝ × ℝ ↦ floorPerron ℓ A B μ X β₀ C T q.1 q.2) (parabolicBox T) ∧
    IsViscositySolution (floorHamiltonian ℓ A B μ) T (floorPerron ℓ A B μ X β₀ C T) ∧
    (∀ c ∈ Icc (0:ℝ) 1, floorPerron ℓ A B μ X β₀ C T 0 c = β₀ c) ∧
    (∀ t ∈ Icc (0:ℝ) T, floorPerron ℓ A B μ X β₀ C T t 1 = μ 1) ∧
    (∀ q ∈ parabolicBox T, μ q.2 ≤ floorPerron ℓ A B μ X β₀ C T q.1 q.2 ∧
      floorPerron ℓ A B μ X β₀ C T q.1 q.2 ≤ μ 1 - ℓ * (X 1 - X q.2)) := by
  obtain ⟨hsub, hsup, hlc, huc, hord, h0, h1⟩ := floor_perron_barriers_of_gap (T := T) hβ₀c hμc hXc
    hX hBpos hℓ hA0 htop hβ₀ hC hCA hCβ
  -- a bound `R` for the barriers: they lie between `μ` and `V`
  have hVc : ContinuousOn (fun c ↦ μ 1 - ℓ * (X 1 - X c)) (Icc 0 1) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub hXc))
  obtain ⟨Rμ, hRμ⟩ := isCompact_Icc.exists_bound_of_continuousOn hμc
  obtain ⟨RV, hRV⟩ := isCompact_Icc.exists_bound_of_continuousOn hVc
  have hR : 0 ≤ max Rμ RV :=
    (norm_nonneg _).trans ((hRμ 0 ⟨le_rfl, zero_le_one⟩).trans (le_max_left _ _))
  have hbd : ∀ q ∈ parabolicBox T, ∀ x : ℝ, μ q.2 ≤ x → x ≤ μ 1 - ℓ * (X 1 - X q.2) →
      |x| ≤ max Rμ RV := by
    intro q hq x hx1 hx2
    have ha := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hRμ q.2 hq.2))
    have hb := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le (hRV q.2 hq.2))
    have hm1 := le_max_left Rμ RV
    have hm2 := le_max_right Rμ RV
    rw [abs_le]
    constructor <;> linarith [ha.1, hb.2]
  have hΦR : ∀ q ∈ parabolicBox T, |floorBarrierLow μ β₀ C q.1 q.2| ≤ max Rμ RV ∧
      |floorBarrierUp ℓ μ X β₀ C q.1 q.2| ≤ max Rμ RV := by
    intro q hq
    obtain ⟨ho1, ho2, ho3⟩ := hord q hq
    exact ⟨hbd q hq _ ho1 (ho2.trans ho3), hbd q hq _ (ho1.trans ho2) ho3⟩
  -- the structural hypotheses on the clamped Hamiltonian
  have h0mem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hanti : ∀ z : ℝ, μ 0 ≤ z → ∀ p q : ℝ, p ≤ q →
      floorHamiltonianC ℓ A B μ 0 z q ≤ floorHamiltonianC ℓ A B μ 0 z p := by
    intro z hz p q hpq
    rw [floorHamiltonianC_eq h0mem, floorHamiltonianC_eq h0mem]
    exact floorHamiltonian_antitone_slope hℓ (hBpos 0 ⟨le_rfl, zero_lt_one⟩) hz hpq
  have hB0 := nonneg_on_Icc_of_pos_on_Ico hBc hBpos
  obtain ⟨hcont, hsol, hbetween, -, hinit, hright, -⟩ :=
    perron_wellposed_local (H := floorHamiltonianC ℓ A B μ) (T := T) μ hT
      (floorHamiltonianC_continuousAt hAc hBc hμc hBpos hℓ) hanti hlc huc
      (isViscositySubsolution_floorC_iff.mpr hsub) (isViscositySupersolution_floorC_iff.mpr hsup)
      (fun q hq ↦ (hord q hq).2.1) (fun q hq ↦ (hord q hq).1) hR
      (fun c z z' p _ _ h ↦ floorHamiltonianC_mono hℓ hB0 c z z' p h)
      (floorHamiltonianC_localCostModulus hAc hBc hμc hBpos hℓ _) hΦR
      (fun c hc ↦ ((h0 c hc).2.trans (h0 c hc).1.symm).le)
      (fun t ht ↦ ((h1 t ht.1).2.trans (h1 t ht.1).1.symm).le)
  refine ⟨hcont, isViscositySolution_floorC_iff.mp hsol, fun c hc ↦ ?_, fun t ht ↦ ?_,
    fun q hq ↦ ?_⟩
  · exact (hinit c hc).trans (h0 c hc).1
  · exact (hright t ht).trans (h1 t ht.1).1
  · exact ⟨(hord q hq).1.trans (hbetween q hq).1, (hbetween q hq).2.trans (hord q hq).2.2⟩

theorem floorPerron_restrict_of_gap (hAc : ContinuousOn A (Icc 0 1))
    (hBc : ContinuousOn B (Icc 0 1)) (hμc : ContinuousOn μ (Icc 0 1))
    (hXc : ContinuousOn X (Icc 0 1)) (hβ₀c : ContinuousOn β₀ (Icc 0 1))
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c)
    (hℓ : 0 < ℓ) (hA0 : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c)
    (htop : ∀ c ∈ Ico (0:ℝ) 1, ℓ * A c ≤ μ 1 - ℓ * (X 1 - X c) - μ c)
    (hβ₀ : ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β₀ c ∧ β₀ c ≤ μ 1 - ℓ * (X 1 - X c))
    (hC : 0 ≤ C) (hCA : ∀ c ∈ Ico (0:ℝ) 1, A c ≤ C)
    (hCβ : ∀ c ∈ Ico (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ) {T T' : ℝ} (hT' : 0 ≤ T') (hTT' : T' ≤ T) :
    ∀ q ∈ parabolicBox T',
      floorPerron ℓ A B μ X β₀ C T q.1 q.2 = floorPerron ℓ A B μ X β₀ C T' q.1 q.2 := by
  obtain ⟨hc, hs, h0, h1, -⟩ := floorPerron_wellposed_of_gap hAc hBc hμc hXc hβ₀c hX hBpos hℓ hA0 htop hβ₀ hC hCA hCβ (hT'.trans hTT')
  obtain ⟨hc', hs', h0', h1', -⟩ := floorPerron_wellposed_of_gap hAc hBc hμc hXc hβ₀c hX hBpos hℓ hA0
    htop hβ₀ hC hCA hCβ hT'
  intro q hq
  exact (floor_cauchy_restrict hAc hBc hμc hBpos hℓ hT' hTT' hc hs hc' hs'
    (fun c hc ↦ (h0 c hc).trans (h0' c hc).symm)
    (fun t ht ↦ (h1 t ⟨ht.1, ht.2.trans hTT'⟩).trans (h1' t ht).symm)).2 q.1 hq.1 q.2 hq.2

theorem floorGlobal_eq_floorPerron_of_gap (hAc : ContinuousOn A (Icc 0 1))
    (hBc : ContinuousOn B (Icc 0 1)) (hμc : ContinuousOn μ (Icc 0 1))
    (hXc : ContinuousOn X (Icc 0 1)) (hβ₀c : ContinuousOn β₀ (Icc 0 1))
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c)
    (hℓ : 0 < ℓ) (hA0 : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c)
    (htop : ∀ c ∈ Ico (0:ℝ) 1, ℓ * A c ≤ μ 1 - ℓ * (X 1 - X c) - μ c)
    (hβ₀ : ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β₀ c ∧ β₀ c ≤ μ 1 - ℓ * (X 1 - X c))
    (hC : 0 ≤ C) (hCA : ∀ c ∈ Ico (0:ℝ) 1, A c ≤ C)
    (hCβ : ∀ c ∈ Ico (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ) {T : ℝ} :
    ∀ q ∈ parabolicBox T,
      floorGlobal ℓ A B μ X β₀ C q.1 q.2 = floorPerron ℓ A B μ X β₀ C T q.1 q.2 := by
  intro q hq
  exact (floorPerron_restrict_of_gap hAc hBc hμc hXc hβ₀c hX hBpos hℓ hA0 htop hβ₀ hC hCA hCβ
    hq.1.1 hq.1.2 q ⟨⟨hq.1.1, le_rfl⟩, hq.2⟩).symm

theorem floor_global_solution_of_gap (hAc : ContinuousOn A (Icc 0 1))
    (hBc : ContinuousOn B (Icc 0 1)) (hμc : ContinuousOn μ (Icc 0 1))
    (hXc : ContinuousOn X (Icc 0 1)) (hβ₀c : ContinuousOn β₀ (Icc 0 1))
    (hX : ∀ c ∈ Ico (0:ℝ) 1, HasDerivAt X (B c) c) (hBpos : ∀ c ∈ Ico (0:ℝ) 1, 0 < B c)
    (hℓ : 0 < ℓ) (hA0 : ∀ c ∈ Ico (0:ℝ) 1, 0 ≤ A c)
    (htop : ∀ c ∈ Ico (0:ℝ) 1, ℓ * A c ≤ μ 1 - ℓ * (X 1 - X c) - μ c)
    (hβ₀ : ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β₀ c ∧ β₀ c ≤ μ 1 - ℓ * (X 1 - X c)) :
    ∃ β : ℝ → ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ T → ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (parabolicBox T) ∧
        IsViscositySolution (floorHamiltonian ℓ A B μ) T β) ∧
      (∀ c ∈ Icc (0:ℝ) 1, β 0 c = β₀ c) ∧
      (∀ t : ℝ, 0 ≤ t → β t 1 = μ 1) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ c ∈ Icc (0:ℝ) 1, μ c ≤ β t c ∧ β t c ≤ μ 1 - ℓ * (X 1 - X c)) := by
  obtain ⟨C, hC, hCA', hCβ'⟩ := exists_floorBarrierConst hAc hμc hβ₀c hℓ
  have hCA : ∀ c ∈ Ico (0:ℝ) 1, A c ≤ C := fun c hc ↦ hCA' c ⟨hc.1, hc.2.le⟩
  have hCβ : ∀ c ∈ Ico (0:ℝ) 1, β₀ c - μ c ≤ C * ℓ := fun c hc ↦ hCβ' c ⟨hc.1, hc.2.le⟩
  have hwp := fun (T : ℝ) (hT : 0 ≤ T) ↦ floorPerron_wellposed_of_gap hAc hBc hμc hXc hβ₀c hX hBpos
    hℓ hA0 htop hβ₀ hC hCA hCβ hT
  have heq := fun (T : ℝ) ↦ floorGlobal_eq_floorPerron_of_gap (T := T) hAc hBc hμc hXc hβ₀c hX hBpos
    hℓ hA0 htop hβ₀ hC hCA hCβ
  refine ⟨floorGlobal ℓ A B μ X β₀ C, fun T hT ↦ ⟨?_, ?_, ?_⟩, fun c hc ↦ ?_, fun t ht ↦ ?_,
    fun t ht c hc ↦ ?_⟩
  · exact (hwp T hT).1.congr fun q hq ↦ heq T q hq
  · exact IsViscositySubsolution.congr (hwp T hT).2.1.1 fun q hq ↦ (heq T q hq).symm
  · exact IsViscositySupersolution.congr (hwp T hT).2.1.2 fun q hq ↦ (heq T q hq).symm
  · have hq : ((0, c) : ℝ × ℝ) ∈ parabolicBox 0 := ⟨⟨le_rfl, le_rfl⟩, hc⟩
    exact (heq 0 _ hq).trans ((hwp 0 le_rfl).2.2.1 c hc)
  · have hq : ((t, 1) : ℝ × ℝ) ∈ parabolicBox t := ⟨⟨ht, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
    exact (heq t _ hq).trans ((hwp t ht).2.2.2.1 t ⟨ht, le_rfl⟩)
  · have hq : ((t, c) : ℝ × ℝ) ∈ parabolicBox t := ⟨⟨ht, le_rfl⟩, hc⟩
    rw [heq t _ hq]
    exact (hwp t ht).2.2.2.2 _ hq

end MobiusPricingGames.Foundations
