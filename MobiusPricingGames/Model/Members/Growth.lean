/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Model.Members.Allocation

/-!
# The growth columns p and a of Table 1

Paper: Proposition 2.3, Table 1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set MeasureTheory intervalIntegral

variable {f : ℝ → ℝ} {fm fp : ℝ}

/-! ### Tools -/

/-- `f₋^j (1 − c)^j ≤ S(c)^j` on `[0,1]`. -/
theorem pow_mul_pow_le_costSurvival_pow (hd : CostDensity f fm fp) (j : ℕ) {c : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) : fm ^ j * (1 - c) ^ j ≤ costSurvival f c ^ j := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hd.fm_pos.le (sub_nonneg.2 hc.2))
    (costSurvival_lower hd.continuousOn hd.integral_one hd.lower hc) j

/-! ### Pay-as-bid allocations -/

/-! ### Row 1: pay-as-bid with `K` units, `A = Q_K`, `μ = c`, `C = 1` -/

/-- **Pay-as-bid, growth**: `a = f₋^(n−K)`, `p = n − K`. -/
theorem payAsBid_table_growth (hd : CostDensity f fm fp) {n K : ℕ} (hK1 : 1 ≤ K)
    (hKn : K ≤ n - 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    fm ^ (n - K) * (1 - c) ^ (n - K) ≤ payAsBidQ f n K c :=
  (pow_mul_pow_le_costSurvival_pow hd _ hc).trans (payAsBidQ_lower hd hK1 hKn hc)

/-! ### Row 2: generalized first price, `A = Q^α`, `μ = c`, `C = 1` -/

/-- **GFP, growth**: `a = α_K f₋^(n−K)`, `p = n − K`. -/
theorem gfp_table_growth (hd : CostDensity f fm fp) {n K : ℕ} {α : ℕ → ℝ}
    (hα : ClickRates α K) (hK1 : 1 ≤ K) (hKn : K ≤ n - 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    α K * fm ^ (n - K) * (1 - c) ^ (n - K) ≤ gfpQ f n K α c := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_mul_pow_le_costSurvival_pow hd _ hc)
    hα.last_pos.le).trans (gfpQ_lower hd hα hK1 hKn hc)

/-! ### Row 3: a random number of rivals, `A = ∑ π_k S^k`, `μ = c`, `C = 1` -/

/-- **Random number of rivals, growth**: for every `p ∈ {1, …, K}`, `π_p f₋^p (1 − c)^p ≤ A(c)`
(informative when `π_p > 0`; the table takes `p = min {k : π_k > 0}`, see
`rivals_table_growth_min`). -/
theorem rivals_table_growth (hd : CostDensity f fm fp) {K : ℕ} {π : ℕ → ℝ} (hπ : RivalLaw π K)
    {p : ℕ} (hp : p ∈ Finset.Icc 1 K) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    π p * fm ^ p * (1 - c) ^ p ≤ rivalsQ f K π c := by
  have hnn : ∀ j ∈ Finset.Icc 1 K, 0 ≤ π j * costSurvival f c ^ j := fun j hj ↦
    mul_nonneg (hπ.nonneg j hj) (pow_nonneg (hd.S_nonneg hc) _)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (pow_mul_pow_le_costSurvival_pow hd p hc)
    (hπ.nonneg p hp)).trans (Finset.single_le_sum hnn hp)

/-- The smallest number of rivals that has positive probability, `min {k : π_k > 0}`. -/
noncomputable def rivalsExponent {K : ℕ} {π : ℕ → ℝ} (hπ : RivalLaw π K) : ℕ := by
  classical
  exact Nat.find (p := fun k ↦ k ∈ Finset.Icc 1 K ∧ 0 < π k) hπ.exists_pos

theorem rivalsExponent_spec {K : ℕ} {π : ℕ → ℝ} (hπ : RivalLaw π K) :
    rivalsExponent hπ ∈ Finset.Icc 1 K ∧ 0 < π (rivalsExponent hπ) := by
  classical
  unfold rivalsExponent
  exact Nat.find_spec hπ.exists_pos

/-- **Random number of rivals, growth with the table's exponent** `p = min {k : π_k > 0}` and
`a = π_p f₋^p > 0`. -/
theorem rivals_table_growth_min (hd : CostDensity f fm fp) {K : ℕ} {π : ℕ → ℝ}
    (hπ : RivalLaw π K) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    0 < π (rivalsExponent hπ) * fm ^ rivalsExponent hπ ∧
      π (rivalsExponent hπ) * fm ^ rivalsExponent hπ * (1 - c) ^ rivalsExponent hπ ≤
        rivalsQ f K π c :=
  ⟨mul_pos (rivalsExponent_spec hπ).2 (pow_pos hd.fm_pos _),
    rivals_table_growth hd hπ (rivalsExponent_spec hπ).1 hc⟩

/-! ### Row 4: platform fee, `A = κ S^(n−1)`, `μ = c/κ`, `C = 1/κ` -/

/-- **Platform fee, growth**: `a = κⁿ f₋^(n−1)`, `p = n − 1`, `w(c) = 1/κ − c/κ`. -/
theorem platformFee_table_growth (hd : CostDensity f fm fp) {n : ℕ} (hn : 1 ≤ n) {κ : ℝ}
    (hκ : 0 < κ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    κ ^ n * fm ^ (n - 1) * (1 / κ - c / κ) ^ (n - 1) ≤ κ * primitiveA f n c := by
  have e : κ ^ n * fm ^ (n - 1) * (1 / κ - c / κ) ^ (n - 1) =
      κ * (fm ^ (n - 1) * (1 - c) ^ (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, show 1 / κ - c / κ = (1 - c) / κ by ring, div_pow, pow_succ]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_mul_pow_le_costSurvival_pow hd _ hc) hκ.le

/-! ### Row 5: cost sharing, `A = S^(n−1)`, `μ = η c`, `C = η` -/

/-- **Cost sharing, growth**: `a = (f₋/η)^(n−1)`, `p = n − 1`, `w(c) = η − η c`. -/
theorem costSharing_table_growth (hd : CostDensity f fm fp) (n : ℕ) {η : ℝ} (hη : 0 < η)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (fm / η) ^ (n - 1) * (η - η * c) ^ (n - 1) ≤ primitiveA f n c := by
  have e : (fm / η) ^ (n - 1) * (η - η * c) ^ (n - 1) = fm ^ (n - 1) * (1 - c) ^ (n - 1) := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [e]
  exact pow_mul_pow_le_costSurvival_pow hd _ hc

/-! ### Row 6: the nonlinear family, `A = 1 − c`, `B = 1`, `μ = c`, `C = 1` -/

/-- **Nonlinear family, growth** with equality: `a = 1`, `p = 1`. -/
theorem nonlinear_table_growth (c : ℝ) : (1:ℝ) * (1 - c) ^ 1 = 1 - c := by ring

end MobiusPricingGames
