/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.Transport.Primitives
import MobiusPricingGames.Model.Game
import MobiusPricingGames.Model.Members.EconomicExamples

/-!
# Members and non-members

Paper: Proposition 2.3, Table 1, Proposition A.1, Corollary 1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations
open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Independent types -/

section IndependentTypes

variable {f : ℝ → ℝ} {n : ℕ} {fm : ℝ}

/-- The density `(n − 1) S(s)^(n−2) f(s)` of the lowest of `n − 1` independent rival types
with density `f`; it does not depend on the own type `c`. -/
noncomputable def lowestRivalDensity (f : ℝ → ℝ) (n : ℕ) (_c s : ℝ) : ℝ :=
  primitiveB f n s

/-- The lowest-rival density integrates to the win probability: `∫_c^1 B = A c`. -/
theorem integral_primitiveB (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∫ s in c..1, primitiveB f n s = primitiveA f n c := by
  have hsub : Icc c 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hc.1 le_rfl
  have h := integral_eq_sub_of_hasDerivAt_of_le (f' := fun x ↦ -primitiveB f n x) hc.2
    ((primitiveA_continuousOn (by omega) hf).mono hsub)
    (fun x hx ↦ primitiveA_hasDerivAt (by omega) hf ⟨hc.1.trans_lt hx.1, hx.2⟩)
    (((primitiveB_continuousOn hf).mono hsub).intervalIntegrable_of_Icc hc.2).neg
  rw [intervalIntegral.integral_neg, primitiveA_one hn hF1] at h
  linarith

/-! #### Exactly when the coefficient positivity holds -/

/-- With two players the lowest-rival density is the type density. -/
theorem primitiveB_two (f : ℝ → ℝ) (c : ℝ) : primitiveB f 2 c = f c := by
  simp only [primitiveB, Nat.cast_ofNat, Nat.sub_self, pow_zero]
  ring

/-- The coefficient assumptions for the primitive coefficients `A = S^(n−1)`,
`B = (n − 1) S^(n−2) f`, with any continuous monotone anchor. -/
theorem primitive_coefficientAssumptions (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) {μ : ℝ → ℝ} (hμc : ContinuousOn μ (Icc 0 1))
    (hμm : MonotoneOn μ (Icc 0 1)) :
    CoefficientAssumptions (primitiveA f n) (primitiveB f n) μ where
  continuousOn_A := primitiveA_continuousOn (by omega) hf
  continuousOn_B := primitiveB_continuousOn hf
  continuousOn_μ := hμc
  A_pos := fun _ hc ↦ primitiveA_pos hf hF1 hfm hlo hc
  B_pos := fun _ hc ↦ primitiveB_pos hn hf hF1 hfm hlo hc
  monotoneOn_μ := hμm

/-! #### A general affine row -/

private theorem deriv_affine (κ b z : ℝ) : deriv (fun w ↦ κ * w - b) z = κ := by
  have h := ((hasDerivAt_id z).const_mul κ).sub_const b
  simp only [id, mul_one] at h
  exact h.deriv

/-- Regularity of a winner-only game with winning profit `κ z − φ c s`. -/
theorem affineRow_regular {κ : ℝ} {φ : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ → ℝ}
    (hW : ∀ c z s, W c z s = κ * z - φ c s) {c : ℝ} (hφ : ContinuousOn (φ c) (Icc 0 1))
    (hf : ContinuousOn f (Icc 0 1)) :
    PayoffRegular W (fun _ _ _ ↦ 0) (lowestRivalDensity f n) c := by
  refine PayoffRegular.of_hasDerivAt (Wz := fun _ _ _ ↦ κ) (Lz := fun _ _ _ ↦ 0)
    (fun z s _ ↦ ?_) (fun z s _ ↦ hasDerivAt_const z (0 : ℝ)) ?_ continuousOn_const
    continuousOn_const continuousOn_const (primitiveB_continuousOn hf)
  · have h := ((hasDerivAt_id z).const_mul κ).sub_const (φ c s)
    simp only [id, mul_one] at h
    simpa only [hW] using h
  · simp only [hW]
    exact (continuous_const.mul continuous_fst).continuousOn.sub
      (hφ.comp continuousOn_snd fun p hp ↦ hp.2)

/-- The price channel of the affine row is `κ A c`. -/
theorem affineRow_priceChannel {κ : ℝ} {φ : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ → ℝ}
    (hW : ∀ c z s, W c z s = κ * z - φ c s) (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    priceChannel W (fun _ _ _ ↦ 0) (lowestRivalDensity f n) c z = κ * primitiveA f n c := by
  simp only [priceChannel, lowestRivalDensity, hW, deriv_affine, deriv_const', zero_mul,
    intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_const_mul]
  rw [integral_primitiveB hn hf hF1 hc]

/-- **The affine row.**  A winner-only game with independent types and winning profit
`κ z − φ c s` is a Möbius pricing game with `A = κ·primitiveA`, `B = κ·primitiveB` and any
anchor with `κ μ c = φ c c`. -/
theorem affineRow_isMobius {κ : ℝ} {φ : ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ → ℝ}
    (hW : ∀ c z s, W c z s = κ * z - φ c s)
    (hφ : ∀ c ∈ Ioo (0 : ℝ) 1, ContinuousOn (φ c) (Icc 0 1)) (hn : 2 ≤ n)
    (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) {A B μ : ℝ → ℝ}
    (hA : ∀ c ∈ Ioo (0 : ℝ) 1, A c = κ * primitiveA f n c)
    (hB : ∀ c ∈ Ioo (0 : ℝ) 1, B c = κ * primitiveB f n c)
    (hμ : ∀ c ∈ Ioo (0 : ℝ) 1, κ * μ c = φ c c) :
    IsMobiusPricingGame (interimPayoff W (fun _ _ _ ↦ 0) (lowestRivalDensity f n)) A B μ := by
  rw [isMobiusPricingGame_iff fun c hc ↦ affineRow_regular hW (hφ c hc) hf]
  intro c hc
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [affineRow_priceChannel hW hn hf hF1 (Ioo_subset_Icc_self hc), hA c hc]
  · simp only [allocationChannel, lowestRivalDensity, hW, sub_zero, hB c hc]
    linear_combination primitiveB f n c * hμ c hc

/-! #### The rows -/

/-- **First-price procurement** (`W = z − c`). -/
theorem firstPrice_isMobius (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    IsMobiusPricingGame
      (interimPayoff (fun c z _ ↦ z - c) (fun _ _ _ ↦ 0) (lowestRivalDensity f n))
      (primitiveA f n) (primitiveB f n) (fun c ↦ c) :=
  affineRow_isMobius (κ := 1) (φ := fun c _ ↦ c) (fun _ _ _ ↦ by ring)
    (fun _ _ ↦ continuousOn_const) hn hf hF1 (fun _ _ ↦ (one_mul _).symm)
    (fun _ _ ↦ (one_mul _).symm) (fun _ _ ↦ one_mul _)

theorem firstPrice_coefficients (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) :
    CoefficientAssumptions (primitiveA f n) (primitiveB f n) (fun c ↦ c) :=
  primitive_coefficientAssumptions hn hf hF1 hfm hlo continuousOn_id monotoneOn_id

/-- **Cost sharing** (`W = z − η c`).  Membership holds for every `η`. -/
theorem costSharing_isMobius (η : ℝ) (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    IsMobiusPricingGame
      (interimPayoff (fun c z _ ↦ z - η * c) (fun _ _ _ ↦ 0) (lowestRivalDensity f n))
      (primitiveA f n) (primitiveB f n) (fun c ↦ η * c) :=
  affineRow_isMobius (κ := 1) (φ := fun c _ ↦ η * c) (fun _ _ _ ↦ by ring)
    (fun _ _ ↦ continuousOn_const) hn hf hF1 (fun _ _ ↦ (one_mul _).symm)
    (fun _ _ ↦ (one_mul _).symm) (fun _ _ ↦ one_mul _)

/-- The coefficient assumptions for cost sharing need only `η ≥ 0` (monotone anchor). -/
theorem costSharing_coefficients {η : ℝ} (hη : 0 ≤ η) (hn : 2 ≤ n)
    (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) :
    CoefficientAssumptions (primitiveA f n) (primitiveB f n) (fun c ↦ η * c) :=
  primitive_coefficientAssumptions hn hf hF1 hfm hlo (continuousOn_const.mul continuousOn_id)
    fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hη

/-- **Ad valorem** (`W = κ z − c`).  Membership holds for every `κ ≠ 0`. -/
theorem adValorem_isMobius {κ : ℝ} (hκ : κ ≠ 0) (hn : 2 ≤ n) (hf : ContinuousOn f (Icc 0 1))
    (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    IsMobiusPricingGame
      (interimPayoff (fun c z _ ↦ κ * z - c) (fun _ _ _ ↦ 0) (lowestRivalDensity f n))
      (fun c ↦ κ * primitiveA f n c) (fun c ↦ κ * primitiveB f n c) (fun c ↦ c / κ) :=
  affineRow_isMobius (κ := κ) (φ := fun c _ ↦ c) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ continuousOn_const) hn hf hF1 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun c _ ↦ mul_div_cancel₀ c hκ)

theorem adValorem_coefficients {κ : ℝ} (hκ : 0 < κ) (hn : 2 ≤ n)
    (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) :
    CoefficientAssumptions (fun c ↦ κ * primitiveA f n c) (fun c ↦ κ * primitiveB f n c)
      (fun c ↦ c / κ) :=
  (primitive_coefficientAssumptions hn hf hF1 hfm hlo continuousOn_id monotoneOn_id).const_mul
    hκ (continuousOn_id.div_const κ) fun _ _ _ _ hab ↦ div_le_div_of_nonneg_right hab hκ.le

/-- **Interdependent costs** (`W = z − cbar c s`), with `cbar c` continuous on `[0,1]`. -/
theorem interdependent_isMobius {cbar : ℝ → ℝ → ℝ}
    (hcbar : ∀ c ∈ Ioo (0 : ℝ) 1, ContinuousOn (cbar c) (Icc 0 1)) (hn : 2 ≤ n)
    (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) :
    IsMobiusPricingGame
      (interimPayoff (fun c z s ↦ z - cbar c s) (fun _ _ _ ↦ 0) (lowestRivalDensity f n))
      (primitiveA f n) (primitiveB f n) (fun c ↦ cbar c c) :=
  affineRow_isMobius (κ := 1) (φ := cbar) (fun _ _ _ ↦ by ring) hcbar hn hf hF1
    (fun _ _ ↦ (one_mul _).symm) (fun _ _ ↦ (one_mul _).symm) (fun _ _ ↦ one_mul _)

/-- The coefficient assumptions for interdependent costs, with the cost at the diagonal
`c ↦ cbar c c` continuous and monotone on `[0,1]`. -/
theorem interdependent_coefficients {cbar : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun c ↦ cbar c c) (Icc 0 1))
    (hmono : MonotoneOn (fun c ↦ cbar c c) (Icc 0 1)) (hn : 2 ≤ n)
    (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) :
    CoefficientAssumptions (primitiveA f n) (primitiveB f n) (fun c ↦ cbar c c) :=
  primitive_coefficientAssumptions hn hf hF1 hfm hlo hcont hmono

/-- **Nonlinear winning profit** (`n = 2`, `f = 1` on `[0,1]`):
`W = z − c + k z² (s − c)(3s − c − 2)` is a Möbius pricing game with `A = 1 − c`, `B = 1`,
`μ = c`, for every `k`.  The marginal payoff is the certified field of
`nonlinearWinningSurplus_economic_field`. -/
theorem nonlinearWinning_isMobius (hf1 : ∀ s ∈ Icc (0 : ℝ) 1, f s = 1) (k : ℝ) :
    IsMobiusPricingGame
      (interimPayoff (fun c z s ↦ z - c + k * z ^ 2 * (s - c) * (3 * s - c - 2))
        (fun _ _ _ ↦ 0) (lowestRivalDensity f 2))
      (fun c ↦ 1 - c) (fun _ ↦ 1) (fun c ↦ c) := by
  intro c hc β hβm hβc u hu hβd
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hfc : ContinuousOn f (Icc 0 1) := continuousOn_const.congr hf1
  have hg1 : ∀ s ∈ Icc (0 : ℝ) 1, lowestRivalDensity f 2 c s = 1 := fun s hs ↦ by
    rw [lowestRivalDensity, primitiveB_two, hf1 s hs]
  have hreg : PayoffRegular (fun c z s ↦ z - c + k * z ^ 2 * (s - c) * (3 * s - c - 2))
      (fun _ _ _ ↦ 0) (lowestRivalDensity f 2) c :=
    PayoffRegular.of_hasDerivAt (Wz := fun c z s ↦ nonlinearWinningSurplusZ k c z s)
      (Lz := fun _ _ _ ↦ 0) (fun z s _ ↦ nonlinearWinningSurplus_hasDerivAt k c z s)
      (fun z _ _ ↦ hasDerivAt_const z (0 : ℝ))
      (by fun_prop) continuousOn_const
      (by unfold nonlinearWinningSurplusZ; fun_prop) continuousOn_const
      (primitiveB_continuousOn hfc)
  have h := interimPayoff_hasDerivAt hreg hc hβm hβc hu hβd
  have hT : priceChannel (fun c z s ↦ z - c + k * z ^ 2 * (s - c) * (3 * s - c - 2))
      (fun _ _ _ ↦ 0) (lowestRivalDensity f 2) c (β c)
      = winSensitivity (nonlinearWinningSurplusZ k c) (fun _ ↦ 1) c (β c) := by
    simp only [priceChannel, winSensitivity, deriv_const', zero_mul,
      intervalIntegral.integral_zero, zero_add]
    refine integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hcI.2] at hs
    have hd : deriv (fun w ↦ w - c + k * w ^ 2 * (s - c) * (3 * s - c - 2)) (β c)
        = nonlinearWinningSurplusZ k c (β c) s :=
      (nonlinearWinningSurplus_hasDerivAt k c (β c) s).deriv
    simp only [hd, hg1 s ⟨hcI.1.trans hs.1, hs.2⟩]
  have hfield := nonlinearWinningSurplus_economic_field k c (β c) u
  simp only [cutoffField, generalPayoffField, OptimizationDynamics.TransportDamping.drift, uniformEconomicMobius, id] at hfield
  convert h using 1
  rw [hT, allocationChannel, hg1 c hcI, sub_zero]
  have hW : (β c - c + k * β c ^ 2 * (c - c) * (3 * c - c - 2))
      = nonlinearWinningSurplus k c (β c) c := rfl
  rw [hW, hfield]

theorem nonlinearWinning_coefficients :
    CoefficientAssumptions (fun c ↦ 1 - c) (fun _ ↦ 1) (fun c ↦ c) where
  continuousOn_A := (continuous_const.sub continuous_id).continuousOn
  continuousOn_B := continuousOn_const
  continuousOn_μ := continuousOn_id
  A_pos := fun _ hc ↦ sub_pos.2 hc.2
  B_pos := fun _ _ ↦ one_pos
  monotoneOn_μ := monotoneOn_id

end IndependentTypes

/-! ### Non-members -/

section NonMembers

variable {g : ℝ → ℝ → ℝ} {A B μ : ℝ → ℝ}

/-- **Elastic demand** (`W = (z − c) D(z)`, `D` continuous, `L = 0`).  If the game is a Möbius
pricing game with `B c ≠ 0` at one interior type `c` (where `g c` is continuous on `[0,1]`),
then `μ c = c` and demand is the constant `B c / g c c`. -/
theorem elasticDemand_eq {D : ℝ → ℝ} (hD : Continuous D)
    (hπ : IsMobiusPricingGame (interimPayoff (fun c z _ ↦ (z - c) * D z) (fun _ _ _ ↦ 0) g)
      A B μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hg : ContinuousOn (g c) (Icc 0 1)) (hB : B c ≠ 0) :
    μ c = c ∧ ∀ z, D z = B c / g c c := by
  have hrel := winnerOnly_marginal_relation (P := fun c z ↦ (z - c) * D z) hπ hc hg
    (by fun_prop)
  have hμ : μ c = c := by
    have h := hrel c
    simp only [sub_self, zero_mul, mul_zero] at h
    rcases mul_eq_zero.1 h.symm with h' | h'
    · exact absurd h' hB
    · linarith
  have hg0 : g c c ≠ 0 := by
    intro h0
    have h := hrel (c + 1)
    rw [h0, hμ] at h
    exact hB (by linarith)
  have hoff : ∀ z, z ≠ c → D z = B c / g c c := by
    intro z hz
    have h := hrel z
    rw [hμ] at h
    have hz' : z - c ≠ 0 := sub_ne_zero.2 hz
    have hprod : (z - c) * (g c c * D z - B c) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hprod with h' | h'
    · exact absurd h' hz'
    · field_simp
      linarith
  refine ⟨hμ, fun z ↦ ?_⟩
  rcases eq_or_ne z c with hz | hz
  · rw [hz]
    have h1 : Tendsto D (𝓝[≠] c) (𝓝 (D c)) :=
      hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto D (𝓝[≠] c) (𝓝 (B c / g c c)) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hoff y hy).symm)
    exact tendsto_nhds_unique h1 h2
  · exact hoff z hz

/-- **Elastic demand is not Möbius unless demand is constant.** -/
theorem elasticDemand_const {D : ℝ → ℝ} (hD : Continuous D)
    (hπ : IsMobiusPricingGame (interimPayoff (fun c z _ ↦ (z - c) * D z) (fun _ _ _ ↦ 0) g)
      A B μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hg : ContinuousOn (g c) (Icc 0 1)) (hB : B c ≠ 0) :
    ∃ d : ℝ, ∀ z, D z = d :=
  ⟨B c / g c c, (elasticDemand_eq hD hπ hc hg hB).2⟩

/-- **Risk aversion** (`W = v(z − c)` with `v` strictly concave on `ℝ`, `L = 0`).  Every
Möbius representation has `B c = 0` at each interior type where `g c` is continuous on
`[0,1]`. -/
theorem riskAversion_B_eq_zero {v : ℝ → ℝ} (hv : StrictConcaveOn ℝ univ v)
    (hπ : IsMobiusPricingGame (interimPayoff (fun c z _ ↦ v (z - c)) (fun _ _ _ ↦ 0) g) A B μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hg : ContinuousOn (g c) (Icc 0 1)) : B c = 0 := by
  have hvc : Continuous v := by
    have h := hv.concaveOn.continuousOn_interior
    rw [interior_univ] at h
    exact continuousOn_univ.1 h
  have hrel := winnerOnly_marginal_relation (P := fun c z ↦ v (z - c)) hπ hc hg
    (hvc.comp (continuous_id.sub continuous_const))
  have hlin : ∀ t, g c c * v t = B c * (t + c - μ c) := by
    intro t
    have h := hrel (t + c)
    simp only [add_sub_cancel_right] at h
    exact h
  have hstrict := hv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hstrict
  have hg0 : g c c = 0 := by
    have e : g c c * (1 / 2 * v 0 + 1 / 2 * v 1 - v (1 / 2)) = 0 := by
      linear_combination (1 / 2 : ℝ) * hlin 0 + (1 / 2 : ℝ) * hlin 1 - hlin (1 / 2)
    rcases mul_eq_zero.1 e with h | h
    · exact h
    · linarith
  have h1 := hlin (μ c - c + 1)
  rw [hg0] at h1
  linear_combination -h1

/-- **All-pay contest** (`W = V − z`, `L = −z`).  The allocation channel is the prize `V`,
independent of the price, so every Möbius representation has `B c = 0` at each interior type
where `g c` is continuous on `[0,1]`. -/
theorem allPay_B_eq_zero {V : ℝ}
    (hπ : IsMobiusPricingGame (interimPayoff (fun _ z _ ↦ V - z) (fun _ z _ ↦ -z) g) A B μ)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (hg : ContinuousOn (g c) (Icc 0 1)) : B c = 0 := by
  have hreg : PayoffRegular (fun _ z _ ↦ V - z) (fun _ z _ ↦ -z) g c :=
    PayoffRegular.of_hasDerivAt (Wz := fun _ _ _ ↦ -1) (Lz := fun _ _ _ ↦ -1)
      (fun z _ _ ↦ by simpa using (hasDerivAt_id z).const_sub V)
      (fun z _ _ ↦ hasDerivAt_neg z)
      (by fun_prop) (by fun_prop) continuousOn_const continuousOn_const hg
  have hΔ := (hπ.channels hc hreg).2
  have h0 := hΔ (μ c)
  have h1 := hΔ (μ c + 1)
  simp only [allocationChannel] at h0 h1
  linear_combination h0 - h1

end NonMembers

/-! ### Selling versus procurement -/

section Reflection

variable {β : ℝ → ℝ}

/-- The reflected strategy `α(v) = 1 − β(1 − v)` of a selling auction with values
`v = 1 − c`. -/
def reflectStrategy (β : ℝ → ℝ) (v : ℝ) : ℝ := 1 - β (1 - v)

theorem reflectStrategy_strictMonoOn (hβm : StrictMonoOn β (Icc 0 1)) :
    StrictMonoOn (reflectStrategy β) (Icc 0 1) := by
  intro a ha b hb hab
  have ha' : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have h := hβm hb' ha' (by linarith)
  simp only [reflectStrategy]
  linarith

/-- The implied type of the reflected strategy is the reflected implied type:
`α⁻¹(z) = 1 − β⁻¹(1 − z)`, including the clamped branches. -/
theorem impliedType_reflect (hβm : StrictMonoOn β (Icc 0 1)) (hβc : ContinuousOn β (Icc 0 1))
    (z : ℝ) : impliedType (reflectStrategy β) z = 1 - impliedType β (1 - z) := by
  have hαm := reflectStrategy_strictMonoOn hβm
  have hα0 : reflectStrategy β 0 = 1 - β 1 := by simp [reflectStrategy]
  have hα1 : reflectStrategy β 1 = 1 - β 0 := by simp [reflectStrategy]
  rcases lt_or_ge z (reflectStrategy β 0) with hz | hz
  · rw [impliedType_of_le hz.le, impliedType_of_ge hβm (by linarith)]
    ring
  rcases lt_or_ge (reflectStrategy β 1) z with hz' | hz'
  · rw [impliedType_of_ge hαm hz'.le, impliedType_of_le (by linarith)]
    ring
  obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc zero_le_one hβc
    (show 1 - z ∈ Icc (β 0) (β 1) from ⟨by linarith, by linarith⟩)
  have hw' : 1 - w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hαw : reflectStrategy β (1 - w) = z := by
    simp only [reflectStrategy, sub_sub_cancel, hwz]
  calc impliedType (reflectStrategy β) z
      = impliedType (reflectStrategy β) (reflectStrategy β (1 - w)) := by rw [hαw]
    _ = 1 - w := impliedType_apply hαm hw'
    _ = 1 - impliedType β (1 - z) := by rw [← hwz, impliedType_apply hβm hw]

/-- Interim payoff in the **selling** auction (the highest bid wins): a bidder with value `v`
bids `z` against `n − 1` rivals with value distribution `FV` who bid according to `α`. -/
noncomputable def sellingPayoff (FV α : ℝ → ℝ) (n : ℕ) (v z : ℝ) : ℝ :=
  (v - z) * FV (impliedType α z) ^ (n - 1)

/-- Interim payoff in the **procurement** auction (the lowest price wins): a seller with cost
`c` posts `z` against `n − 1` rivals with cost survival function `S` who price according to
`β`. -/
noncomputable def procurementPayoff (S β : ℝ → ℝ) (n : ℕ) (c z : ℝ) : ℝ :=
  (z - c) * S (impliedType β z) ^ (n - 1)

/-- **reflection.**  With `F_V(v) = S(1 − v)` and `α(v) = 1 − β(1 − v)`, the selling
payoff of value `v` at bid `z` is the procurement payoff of cost `1 − v` at price `1 − z`. -/
theorem sellingPayoff_eq_procurementPayoff (hβm : StrictMonoOn β (Icc 0 1))
    (hβc : ContinuousOn β (Icc 0 1)) (S : ℝ → ℝ) (n : ℕ) (v z : ℝ) :
    sellingPayoff (fun w ↦ S (1 - w)) (reflectStrategy β) n v z =
      procurementPayoff S β n (1 - v) (1 - z) := by
  rw [sellingPayoff, procurementPayoff, impliedType_reflect hβm hβc z, sub_sub_cancel]
  ring

variable {f : ℝ → ℝ} {n : ℕ}

/-- The procurement payoff with the cost survival function of `f` is the auction payoff of
`MobiusPricingGames.Foundations.Transport.AuctionBayesNash` with the weight `A = S^(n−1)`. -/
theorem procurementPayoff_eq_auctionPayoff (hn : 2 ≤ n) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1)
    (hβm : StrictMonoOn β (Icc 0 1)) (hβc : ContinuousOn β (Icc 0 1)) (c z : ℝ) :
    procurementPayoff (costSurvival f) β n c z = auctionPayoff (primitiveA f n) β c z := by
  have h01 : β 0 < β 1 :=
    hβm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  rw [procurementPayoff, auctionPayoff]
  congr 1
  change primitiveA f n (impliedType β z) = auctionWinProb (primitiveA f n) β z
  rcases lt_or_ge z (β 0) with hz | hz
  · rw [impliedType_of_le hz.le, auctionWinProb, ite_eq_left hz]
  rcases lt_or_ge (β 1) z with hz' | hz'
  · rw [impliedType_of_ge hβm hz'.le, auctionWinProb, ite_eq_right (not_lt.2 hz), ite_eq_left hz',
      primitiveA_one hn hF1]
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one hβc ⟨hz, hz'⟩
  rw [impliedType_apply hβm hx, auctionWinProb_apply hβm hx]

/-- **the selling equilibrium.**  The reflection of the procurement equilibrium
`β* = generalEquilibrium (primitiveA f n)` is
`α*(v) = v − F_V(v)^(1−n) ∫₀^v F_V^(n−1)` with `F_V(v) = S(1 − v)`.  The identity holds for
every `v` (in particular for `v ∈ (0,1]`), with no hypothesis on `f` or `n`. -/
theorem reflect_generalEquilibrium (f : ℝ → ℝ) (n : ℕ) (v : ℝ) :
    1 - generalEquilibrium (primitiveA f n) (1 - v) =
      v - (∫ s in (0 : ℝ)..v, costSurvival f (1 - s) ^ (n - 1)) /
        costSurvival f (1 - v) ^ (n - 1) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := v)
    (fun s ↦ costSurvival f s ^ (n - 1)) 1
  simp only [sub_zero] at h
  rw [generalEquilibrium, h]
  simp only [primitiveA]
  ring

/-- **The reflected equilibrium is a Bayes–Nash equilibrium of the selling auction.**  Under
the primitives (`0 < fm ≤ f ≤ fp` on `[0,1]`, `∫₀¹ f = 1`, `n ≥ 2`), no value `v ∈ [0,1]`
gains by bidding any `z` instead of `α*(v)` when the rivals bid `α*`. -/
theorem selling_equilibrium_isBayesNash {fm fp : ℝ} (hn : 2 ≤ n)
    (hf : ContinuousOn f (Icc 0 1)) (hF1 : ∫ x in (0 : ℝ)..1, f x = 1) (hfm : 0 < fm)
    (hlo : ∀ c ∈ Icc (0 : ℝ) 1, fm ≤ f c) (hhi : ∀ c ∈ Icc (0 : ℝ) 1, f c ≤ fp) :
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ z : ℝ,
      sellingPayoff (fun w ↦ costSurvival f (1 - w))
          (reflectStrategy (generalEquilibrium (primitiveA f n))) n v z ≤
        sellingPayoff (fun w ↦ costSurvival f (1 - w))
          (reflectStrategy (generalEquilibrium (primitiveA f n))) n v
          (reflectStrategy (generalEquilibrium (primitiveA f n)) v) := by
  obtain ⟨⟨hcont, hmono, -, hNE⟩, -⟩ := primitives_bayesNash_existsUnique hn hf hF1 hfm hlo hhi
  intro v hv z
  have hv' : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [sellingPayoff_eq_procurementPayoff hmono hcont, sellingPayoff_eq_procurementPayoff hmono hcont,
    procurementPayoff_eq_auctionPayoff hn hF1 hmono hcont,
    procurementPayoff_eq_auctionPayoff hn hF1 hmono hcont, reflectStrategy, sub_sub_cancel]
  exact hNE (1 - v) hv' (1 - z)

end Reflection

end MobiusPricingGames
