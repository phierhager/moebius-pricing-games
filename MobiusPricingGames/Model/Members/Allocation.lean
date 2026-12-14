/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/
import MobiusPricingGames.Equilibrium.Allocation.Basic
import MobiusPricingGames.Foundations.Transport.Primitives

/-!
# Members: allocation games with independent costs

Paper: Proposition 2.3, Table 1.
-/

namespace MobiusPricingGames

open MobiusPricingGames.Foundations Set Filter Topology MeasureTheory intervalIntegral Polynomial

/-! ### The cost distribution -/

/-- The cost distribution function `F c = ∫₀ᶜ f`. -/
noncomputable def costCDF (f : ℝ → ℝ) (c : ℝ) : ℝ := ∫ x in (0:ℝ)..c, f x

theorem costSurvival_eq_one_sub_costCDF (f : ℝ → ℝ) (c : ℝ) :
    costSurvival f c = 1 - costCDF f c := rfl

theorem costCDF_add_costSurvival (f : ℝ → ℝ) (c : ℝ) : costCDF f c + costSurvival f c = 1 := by
  rw [costSurvival_eq_one_sub_costCDF]
  ring

theorem costCDF_zero (f : ℝ → ℝ) : costCDF f 0 = 0 := integral_same

theorem costSurvival_zero (f : ℝ → ℝ) : costSurvival f 0 = 1 := by
  rw [costSurvival_eq_one_sub_costCDF, costCDF_zero, sub_zero]

/-- The standing assumptions on the cost density. -/
structure CostDensity (f : ℝ → ℝ) (fm fp : ℝ) : Prop where
  continuousOn : ContinuousOn f (Icc 0 1)
  integral_one : ∫ x in (0:ℝ)..1, f x = 1
  fm_pos : 0 < fm
  lower : ∀ c ∈ Icc (0:ℝ) 1, fm ≤ f c
  upper : ∀ c ∈ Icc (0:ℝ) 1, f c ≤ fp

namespace CostDensity

variable {f : ℝ → ℝ} {fm fp : ℝ} (hd : CostDensity f fm fp)
include hd

theorem f_pos {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : 0 < f c := hd.fm_pos.trans_le (hd.lower c hc)

theorem f_nonneg {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : 0 ≤ f c := (hd.f_pos hc).le

theorem S_hasDerivAt {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) : HasDerivAt (costSurvival f) (-f c) c :=
  (costSurvival_hasDerivWithinAt hd.continuousOn (Ioo_subset_Icc_self hc)).hasDerivAt
    (Icc_mem_nhds hc.1 hc.2)

theorem F_hasDerivAt {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) : HasDerivAt (costCDF f) (f c) c := by
  have h := (hd.S_hasDerivAt hc).const_sub 1
  have e : (fun x ↦ 1 - costSurvival f x) = costCDF f := by
    funext x
    rw [costSurvival_eq_one_sub_costCDF]
    ring
  rwa [e, neg_neg] at h

theorem S_continuousOn : ContinuousOn (costSurvival f) (Icc 0 1) :=
  costSurvival_continuousOn hd.continuousOn

theorem F_continuousOn : ContinuousOn (costCDF f) (Icc 0 1) :=
  ((continuousOn_const (c := (1:ℝ))).sub hd.S_continuousOn).congr fun x _ ↦ by
    change costCDF f x = 1 - costSurvival f x
    rw [costSurvival_eq_one_sub_costCDF]
    ring

theorem S_nonneg {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : 0 ≤ costSurvival f c :=
  costSurvival_nonneg hd.continuousOn hd.integral_one hd.fm_pos hd.lower hc

theorem S_pos {c : ℝ} (hc : c ∈ Ico (0:ℝ) 1) : 0 < costSurvival f c :=
  costSurvival_pos hd.continuousOn hd.integral_one hd.fm_pos hd.lower hc

theorem F_nonneg {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : 0 ≤ costCDF f c :=
  integral_nonneg hc.1 fun _ hx ↦ hd.f_nonneg ⟨hx.1, hx.2.trans hc.2⟩

theorem F_pos {c : ℝ} (hc : c ∈ Ioc (0:ℝ) 1) : 0 < costCDF f c :=
  intervalIntegral_pos_of_pos_on
    ((hd.continuousOn.mono (Icc_subset_Icc le_rfl hc.2)).intervalIntegrable_of_Icc hc.1.le)
    (fun _ hx ↦ hd.f_pos ⟨hx.1.le, hx.2.le.trans hc.2⟩) hc.1

theorem F_one : costCDF f 1 = 1 := hd.integral_one

theorem S_one : costSurvival f 1 = 0 := by
  rw [costSurvival_eq_one_sub_costCDF, hd.F_one, sub_self]

end CostDensity

/-! ### Changing the anchor -/

/-! ### Pay-as-bid with `K` units -/

/-- The derivative of a partial sum of Bernstein polynomials telescopes:
`(∑_{j ≤ k} b_{N,j})' = −N b_{N−1,k}`. -/
theorem derivative_sum_bernstein (N k : ℕ) :
    derivative (∑ j ∈ Finset.range (k + 1), bernsteinPolynomial ℝ N j) =
      -(N : ℝ[X]) * bernsteinPolynomial ℝ (N - 1) k := by
  induction k with
  | zero => simp [bernsteinPolynomial.derivative_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, derivative_add, ih, bernsteinPolynomial.derivative_succ]
    ring

theorem eval_bernstein (N j : ℕ) (p : ℝ) :
    (bernsteinPolynomial ℝ N j).eval p = (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) := by
  simp [bernsteinPolynomial]

/-- **Pay-as-bid allocation with `K` units**: the probability
`∑_{j<K} C(n−1, j) F^j S^(n−1−j)` that at most `K − 1` of the `n − 1` rivals have a lower
cost. -/
noncomputable def payAsBidQ (f : ℝ → ℝ) (n K : ℕ) (c : ℝ) : ℝ :=
  ∑ j ∈ Finset.range K, ((n - 1).choose j : ℝ) * costCDF f c ^ j * costSurvival f c ^ (n - 1 - j)

/-- Its rate `q_K = (n−1) C(n−2, K−1) F^(K−1) S^(n−1−K) f`. -/
noncomputable def payAsBidq (f : ℝ → ℝ) (n K : ℕ) (c : ℝ) : ℝ :=
  ((n : ℝ) - 1) * ((n - 2).choose (K - 1) : ℝ) * costCDF f c ^ (K - 1) *
    costSurvival f c ^ (n - 1 - K) * f c

theorem payAsBidQ_eq_eval (f : ℝ → ℝ) (n K : ℕ) (c : ℝ) :
    payAsBidQ f n K c =
      (∑ j ∈ Finset.range K, bernsteinPolynomial ℝ (n - 1) j).eval (costCDF f c) := by
  simp only [payAsBidQ, eval_finsetSum, eval_bernstein, costSurvival_eq_one_sub_costCDF]

/-- With one unit, pay-as-bid is the first-price auction: `Q_1 = S^(n−1) = primitiveA f n`. -/
theorem payAsBidQ_one (f : ℝ → ℝ) (n : ℕ) : payAsBidQ f n 1 = primitiveA f n := by
  funext c
  simp [payAsBidQ, primitiveA]

/-- With one unit, `q_1 = (n−1) S^(n−2) f = primitiveB f n`. -/
theorem payAsBidq_one (f : ℝ → ℝ) (n : ℕ) : payAsBidq f n 1 = primitiveB f n := by
  funext c
  simp only [payAsBidq, primitiveB, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one, Nat.sub_sub]

variable {f : ℝ → ℝ} {fm fp : ℝ}

/-- **`Q_K' = −q_K`** on `(0,1)`. -/
theorem payAsBidQ_hasDerivAt (hd : CostDensity f fm fp) {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) : HasDerivAt (payAsBidQ f n K) (-payAsBidq f n K c) c := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hP := (Polynomial.hasDerivAt (∑ j ∈ Finset.range (k + 1),
    bernsteinPolynomial ℝ (n - 1) j) (costCDF f c)).comp c (hd.F_hasDerivAt hc)
  rw [derivative_sum_bernstein] at hP
  have hfun : payAsBidQ f n (k + 1) = (fun x ↦ (∑ j ∈ Finset.range (k + 1),
      bernsteinPolynomial ℝ (n - 1) j).eval x) ∘ costCDF f :=
    funext fun x ↦ payAsBidQ_eq_eval f n (k + 1) x
  rw [hfun]
  refine hP.congr_deriv ?_
  have e1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have e2 : n - 1 - 1 = n - 2 := by omega
  have e3 : n - 1 - (k + 1) = n - 2 - k := by omega
  simp only [eval_mul, eval_neg, eval_natCast, eval_bernstein, payAsBidq, e1, e2, e3,
    Nat.add_sub_cancel, costSurvival_eq_one_sub_costCDF]
  ring

theorem payAsBidQ_continuousOn (hd : CostDensity f fm fp) (n K : ℕ) :
    ContinuousOn (payAsBidQ f n K) (Icc 0 1) := by
  have hfun : payAsBidQ f n K = (fun x ↦ (∑ j ∈ Finset.range K,
      bernsteinPolynomial ℝ (n - 1) j).eval x) ∘ costCDF f :=
    funext fun x ↦ payAsBidQ_eq_eval f n K x
  rw [hfun]
  exact (Polynomial.continuous _).comp_continuousOn hd.F_continuousOn

theorem payAsBidq_continuousOn (hd : CostDensity f fm fp) (n K : ℕ) :
    ContinuousOn (payAsBidq f n K) (Icc 0 1) := by
  unfold payAsBidq
  exact (((continuousOn_const.mul continuousOn_const).mul (hd.F_continuousOn.pow _)).mul
    (hd.S_continuousOn.pow _)).mul hd.continuousOn

theorem payAsBidq_nonneg (hd : CostDensity f fm fp) {n : ℕ} (hn : 1 ≤ n) (K : ℕ) {c : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) : 0 ≤ payAsBidq f n K c := by
  have h1 : (0:ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  unfold payAsBidq
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 (Nat.cast_nonneg _))
    (pow_nonneg (hd.F_nonneg hc) _)) (pow_nonneg (hd.S_nonneg hc) _)) (hd.f_nonneg hc)

/-- **`q_K > 0` on `(0,1)`** (`1 ≤ K ≤ n − 1`). -/
theorem payAsBidq_pos (hd : CostDensity f fm fp) {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n - 1)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) : 0 < payAsBidq f n K c := by
  have h1 : (0:ℝ) < (n : ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hch : (0:ℝ) < ((n - 2).choose (K - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold payAsBidq
  exact mul_pos (mul_pos (mul_pos (mul_pos h1 hch) (pow_pos (hd.F_pos ⟨hc.1, hc.2.le⟩) _))
    (pow_pos (hd.S_pos ⟨hc.1.le, hc.2⟩) _)) (hd.f_pos (Ioo_subset_Icc_self hc))

/-- For `K ≥ 2` units the rate vanishes at the lowest type: `q_K 0 = 0`. -/
theorem payAsBidq_zero {n K : ℕ} (hK : 2 ≤ K) : payAsBidq f n K 0 = 0 := by
  unfold payAsBidq
  rw [costCDF_zero, zero_pow (by omega)]
  ring

/-- **`S^(n−K) ≤ Q_K`** on `[0,1]`: termwise, `S^(n−K) (F + S)^(K−1)` is
`∑_{j<K} C(K−1, j) F^j S^(n−1−j)` and `C(K−1, j) ≤ C(n−1, j)`. -/
theorem payAsBidQ_lower (hd : CostDensity f fm fp) {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n - 1)
    {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : costSurvival f c ^ (n - K) ≤ payAsBidQ f n K c := by
  have hF := hd.F_nonneg hc
  have hS := hd.S_nonneg hc
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  calc costSurvival f c ^ (n - (k + 1))
      = costSurvival f c ^ (n - (k + 1)) * (costCDF f c + costSurvival f c) ^ k := by
        rw [costCDF_add_costSurvival, one_pow, mul_one]
    _ = ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * costCDF f c ^ j * costSurvival f c ^ (n - 1 - j) := by
        rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj := Finset.mem_range.1 hj
        have e : n - 1 - j = (n - (k + 1)) + (k - j) := by omega
        rw [e, pow_add]
        ring
    _ ≤ payAsBidQ f n (k + 1) c := by
        unfold payAsBidQ
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj := Finset.mem_range.1 hj
        have hch : (k.choose j : ℝ) ≤ ((n - 1).choose j : ℝ) := by
          exact_mod_cast Nat.choose_le_choose j (by omega)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (pow_nonneg hF j))
          (pow_nonneg hS _)

theorem payAsBidQ_at_one (hd : CostDensity f fm fp) {n K : ℕ} (hKn : K ≤ n - 1) :
    payAsBidQ f n K 1 = 0 := by
  unfold payAsBidQ
  rw [hd.F_one, hd.S_one]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have : n - 1 - j ≠ 0 := by
    have := Finset.mem_range.1 hj
    omega
  rw [zero_pow this, mul_zero]

/-- **The hypotheses of Theorem 2(b) for pay-as-bid** (`1 ≤ K ≤ n − 1`), with any continuous strictly
increasing anchor. -/
theorem payAsBid_data (hd : CostDensity f fm fp) {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n - 1)
    {m : ℝ → ℝ} (hmc : ContinuousOn m (Icc 0 1)) (hmm : StrictMonoOn m (Icc 0 1)) :
    AllocationData (payAsBidQ f n K) (payAsBidq f n K) m where
  continuousOn_Q := payAsBidQ_continuousOn hd n K
  hasDerivAt_Q := fun _ hc ↦ payAsBidQ_hasDerivAt hd (by omega) hK1 hc
  continuousOn_q := payAsBidq_continuousOn hd n K
  q_nonneg := fun _ hc ↦ payAsBidq_nonneg hd (by omega) K hc
  Q_one := payAsBidQ_at_one hd hKn
  Q_pos := fun c hc ↦ (pow_pos (hd.S_pos hc) _).trans_le
    (payAsBidQ_lower hd hK1 hKn (Ico_subset_Icc_self hc))
  continuousOn_m := hmc
  strictMonoOn_m := hmm

/-! ### First-price procurement / Bertrand with unit demand -/

/-- **The hypotheses of Theorem 2(b) for the first-price auction** `Q = S^(n−1)` (`n ≥ 2`). -/
theorem firstPriceAlloc_data (hd : CostDensity f fm fp) {n : ℕ} (hn : 2 ≤ n) {m : ℝ → ℝ}
    (hmc : ContinuousOn m (Icc 0 1)) (hmm : StrictMonoOn m (Icc 0 1)) :
    AllocationData (primitiveA f n) (primitiveB f n) m := by
  have h := payAsBid_data hd (n := n) (K := 1) le_rfl (by omega) hmc hmm
  rwa [payAsBidQ_one, payAsBidq_one] at h

/-- **Cross-check**: the closed-form rest point of the first-price auction (`m = id`) is the
Bayes–Nash equilibrium `generalEquilibrium (primitiveA f n)` of `MobiusPricingGames.Foundations.Transport.Primitives`. -/
theorem firstPrice_allocRest_eq (hd : CostDensity f fm fp) {n : ℕ} (hn : 2 ≤ n) :
    EqOn (allocRest (primitiveA f n) (primitiveB f n) id) (generalEquilibrium (primitiveA f n))
      (Icc 0 1) := by
  have hD := firstPriceAlloc_data hd hn continuousOn_id strictMonoOn_id
  have hge := (primitives_bayesNash_existsUnique hn hd.continuousOn hd.integral_one hd.fm_pos
    hd.lower hd.upper).1
  have hApos : ∀ c ∈ Ico (0:ℝ) 1, 0 < primitiveA f n c := hD.Q_pos
  exact eqOn_of_rest_identity (A := primitiveA f n) (B := primitiveB f n) (μ := id)
    (s₂' := generalEquilibriumSlope (primitiveA f n) (primitiveB f n))
    (fun c hc ↦ hApos c (Ioo_subset_Ico_self hc))
    (fun c hc ↦ hD.q_nonneg c (Ioo_subset_Icc_self hc))
    hD.allocRest_continuousOn hge.1 (fun c hc ↦ hD.allocRest_hasDerivAt hc)
    (fun c hc ↦ generalEquilibrium_hasDerivAt_of_mem_Ioo
      (primitiveA_continuousOn (by omega) hd.continuousOn) hc
      (hApos c (Ioo_subset_Ico_self hc)).ne' (primitiveA_hasDerivAt (by omega) hd.continuousOn hc))
    (fun c hc ↦ hD.allocRest_identity hc)
    (fun c hc ↦ generalEquilibrium_identity _ _ (hApos c (Ioo_subset_Ico_self hc)).ne')
    (by rw [allocRest_one, generalEquilibrium_at_one]; rfl)

/-! ### Generalized first-price position auctions -/

/-- Click-through rates `α₁ ≥ ⋯ ≥ α_K > 0`, `α_{K+1} = 0`. -/
structure ClickRates (α : ℕ → ℝ) (K : ℕ) : Prop where
  anti : ∀ k ∈ Finset.Icc 1 K, α (k + 1) ≤ α k
  last_pos : 0 < α K
  after : α (K + 1) = 0

/-- **The GFP allocation** `∑_{k=1}^K (α_k − α_{k+1}) Q_k`. -/
noncomputable def gfpQ (f : ℝ → ℝ) (n K : ℕ) (α : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (α k - α (k + 1)) * payAsBidQ f n k c

/-- Its rate `∑_{k=1}^K (α_k − α_{k+1}) q_k`. -/
noncomputable def gfpq (f : ℝ → ℝ) (n K : ℕ) (α : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (α k - α (k + 1)) * payAsBidq f n k c

namespace ClickRates

variable {α : ℕ → ℝ} {K : ℕ} (hα : ClickRates α K)
include hα

theorem weight_nonneg {k : ℕ} (hk : k ∈ Finset.Icc 1 K) : 0 ≤ α k - α (k + 1) :=
  sub_nonneg.2 (hα.anti k hk)

theorem weight_last : α K - α (K + 1) = α K := by rw [hα.after, sub_zero]

end ClickRates

theorem gfpQ_hasDerivAt (hd : CostDensity f fm fp) {n K : ℕ} (α : ℕ → ℝ) (hKn : K ≤ n - 1)
    {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) : HasDerivAt (gfpQ f n K α) (-gfpq f n K α c) c := by
  have h := HasDerivAt.fun_sum (u := Finset.Icc 1 K)
    (A := fun k x ↦ (α k - α (k + 1)) * payAsBidQ f n k x)
    (A' := fun k ↦ (α k - α (k + 1)) * -payAsBidq f n k c) (x := c) fun k hk ↦
      ((payAsBidQ_hasDerivAt hd (by have := (Finset.mem_Icc.1 hk); omega)
        (Finset.mem_Icc.1 hk).1 hc).const_mul _)
  have hfun : gfpQ f n K α = fun x ↦ ∑ k ∈ Finset.Icc 1 K, (α k - α (k + 1)) * payAsBidQ f n k x :=
    rfl
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [gfpq, mul_neg, Finset.sum_neg_distrib]

/-- **`α_K S^(n−K) ≤ Q`** on `[0,1]`. -/
theorem gfpQ_lower (hd : CostDensity f fm fp) {n K : ℕ} {α : ℕ → ℝ} (hα : ClickRates α K)
    (hK1 : 1 ≤ K) (hKn : K ≤ n - 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    α K * costSurvival f c ^ (n - K) ≤ gfpQ f n K α c := by
  have hmem : K ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨hK1, le_rfl⟩
  have hnn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ (α k - α (k + 1)) * payAsBidQ f n k c := fun k hk ↦
    mul_nonneg (hα.weight_nonneg hk)
      ((pow_nonneg (hd.S_nonneg hc) _).trans (payAsBidQ_lower hd (Finset.mem_Icc.1 hk).1
        (by have := Finset.mem_Icc.1 hk; omega) hc))
  calc α K * costSurvival f c ^ (n - K) ≤ (α K - α (K + 1)) * payAsBidQ f n K c := by
        rw [hα.weight_last]
        exact mul_le_mul_of_nonneg_left (payAsBidQ_lower hd hK1 hKn hc) hα.last_pos.le
    _ ≤ gfpQ f n K α c := Finset.single_le_sum hnn hmem

/-- **The hypotheses of Theorem 2(b) for the GFP auction.** -/
theorem gfp_data (hd : CostDensity f fm fp) {n K : ℕ} {α : ℕ → ℝ} (hα : ClickRates α K)
    (hK1 : 1 ≤ K) (hKn : K ≤ n - 1) {m : ℝ → ℝ} (hmc : ContinuousOn m (Icc 0 1))
    (hmm : StrictMonoOn m (Icc 0 1)) : AllocationData (gfpQ f n K α) (gfpq f n K α) m where
  continuousOn_Q := continuousOn_finsetSum _ fun k _ ↦
    continuousOn_const.mul (payAsBidQ_continuousOn hd n k)
  hasDerivAt_Q := fun _ hc ↦ gfpQ_hasDerivAt hd α hKn hc
  continuousOn_q := continuousOn_finsetSum _ fun k _ ↦
    continuousOn_const.mul (payAsBidq_continuousOn hd n k)
  q_nonneg := fun _ hc ↦ Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hα.weight_nonneg hk) (payAsBidq_nonneg hd (by omega) k hc)
  Q_one := Finset.sum_eq_zero fun k hk ↦ by
    rw [payAsBidQ_at_one hd (by have := Finset.mem_Icc.1 hk; omega), mul_zero]
  Q_pos := fun c hc ↦ (mul_pos hα.last_pos (pow_pos (hd.S_pos hc) _)).trans_le
    (gfpQ_lower hd hα hK1 hKn (Ico_subset_Icc_self hc))
  continuousOn_m := hmc
  strictMonoOn_m := hmm

/-- **The rate at the lowest type**: `q 0 = (n−1) f(0) (α₁ − α₂)`. -/
theorem gfpq_zero {n K : ℕ} (α : ℕ → ℝ) (hK1 : 1 ≤ K) :
    gfpq f n K α 0 = ((n : ℝ) - 1) * f 0 * (α 1 - α 2) := by
  unfold gfpq
  rw [Finset.sum_eq_single 1]
  · simp [payAsBidq, costSurvival_zero, Nat.sub_sub]
    ring
  · intro k hk hk1
    have hk2 : 2 ≤ k := by have := Finset.mem_Icc.1 hk; omega
    rw [payAsBidq_zero hk2, mul_zero]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨le_rfl, hK1⟩) h

/-- `q 0 > 0` iff `α₁ > α₂`. -/
theorem gfpq_zero_pos_iff (hd : CostDensity f fm fp) {n K : ℕ} (α : ℕ → ℝ) (hn : 2 ≤ n)
    (hK1 : 1 ≤ K) : 0 < gfpq f n K α 0 ↔ α 2 < α 1 := by
  have h1 : (0:ℝ) < (n : ℝ) - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hf0 := hd.f_pos (left_mem_Icc.2 zero_le_one)
  rw [gfpq_zero α hK1]
  constructor
  · intro h
    exact sub_pos.1 (pos_of_mul_pos_right h (mul_pos h1 hf0).le)
  · intro h
    exact mul_pos (mul_pos h1 hf0) (sub_pos.2 h)

/-! ### A random number of rivals -/

/-- **Allocation against a random number of rivals**: `∑_{k=1}^K p_k S^k`. -/
noncomputable def rivalsQ (f : ℝ → ℝ) (K : ℕ) (p : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, p k * costSurvival f c ^ k

/-- Its rate `∑_{k=1}^K p_k k S^(k−1) f`. -/
noncomputable def rivalsq (f : ℝ → ℝ) (K : ℕ) (p : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, p k * ((k : ℝ) * costSurvival f c ^ (k - 1) * f c)

/-- A probability distribution on `{1, …, K}`. -/
structure RivalLaw (p : ℕ → ℝ) (K : ℕ) : Prop where
  nonneg : ∀ k ∈ Finset.Icc 1 K, 0 ≤ p k
  sum_one : ∑ k ∈ Finset.Icc 1 K, p k = 1

theorem RivalLaw.exists_pos {p : ℕ → ℝ} {K : ℕ} (hp : RivalLaw p K) :
    ∃ k ∈ Finset.Icc 1 K, 0 < p k := by
  have h : ∑ k ∈ Finset.Icc 1 K, (0:ℝ) < ∑ k ∈ Finset.Icc 1 K, p k := by
    rw [hp.sum_one, Finset.sum_const_zero]
    exact one_pos
  exact Finset.exists_lt_of_sum_lt h

theorem rivalsQ_hasDerivAt (hd : CostDensity f fm fp) (K : ℕ) (p : ℕ → ℝ) {c : ℝ}
    (hc : c ∈ Ioo (0:ℝ) 1) : HasDerivAt (rivalsQ f K p) (-rivalsq f K p c) c := by
  have h := HasDerivAt.fun_sum (u := Finset.Icc 1 K) (A := fun k x ↦ p k * costSurvival f x ^ k)
    (A' := fun k ↦ p k * ((k : ℝ) * costSurvival f c ^ (k - 1) * -f c)) (x := c)
    fun k _ ↦ ((hd.S_hasDerivAt hc).pow k).const_mul (p k)
  have hfun : rivalsQ f K p = fun x ↦ ∑ k ∈ Finset.Icc 1 K, p k * costSurvival f x ^ k := rfl
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [rivalsq, mul_neg, Finset.sum_neg_distrib]

/-- **The hypotheses of Theorem 2(b) against a random number of rivals.** -/
theorem rivals_data (hd : CostDensity f fm fp) {K : ℕ} {p : ℕ → ℝ} (hp : RivalLaw p K)
    {m : ℝ → ℝ} (hmc : ContinuousOn m (Icc 0 1)) (hmm : StrictMonoOn m (Icc 0 1)) :
    AllocationData (rivalsQ f K p) (rivalsq f K p) m where
  continuousOn_Q := continuousOn_finsetSum _ fun k _ ↦
    continuousOn_const.mul (hd.S_continuousOn.pow k)
  hasDerivAt_Q := fun _ hc ↦ rivalsQ_hasDerivAt hd K p hc
  continuousOn_q := continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul
    ((continuousOn_const.mul (hd.S_continuousOn.pow _)).mul hd.continuousOn)
  q_nonneg := fun c hc ↦ Finset.sum_nonneg fun k hk ↦ mul_nonneg (hp.nonneg k hk)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hd.S_nonneg hc) _))
      (hd.f_nonneg hc))
  Q_one := Finset.sum_eq_zero fun k hk ↦ by
    rw [hd.S_one, zero_pow (by have := Finset.mem_Icc.1 hk; omega), mul_zero]
  Q_pos := fun c hc ↦ by
    obtain ⟨k, hk, hpk⟩ := hp.exists_pos
    have hnn : ∀ j ∈ Finset.Icc 1 K, 0 ≤ p j * costSurvival f c ^ j := fun j hj ↦
      mul_nonneg (hp.nonneg j hj) (pow_nonneg (hd.S_nonneg (Ico_subset_Icc_self hc)) _)
    exact (mul_pos hpk (pow_pos (hd.S_pos hc) k)).trans_le (Finset.single_le_sum hnn hk)
  continuousOn_m := hmc
  strictMonoOn_m := hmm

/-! ### Ad valorem, platform fee and cost sharing -/

/-- **Ad valorem**: the winning profit `κ z − c` is `κ (z − c/κ)`. -/
theorem adValorem_payoff_eq {κ : ℝ} (hκ : κ ≠ 0) (Q β : ℝ → ℝ) (c z : ℝ) :
    allocationPayoff κ (fun c ↦ c / κ) Q c β z = (κ * z - c) * Q (impliedType β z) := by
  unfold allocationPayoff
  field_simp

/-- **Platform fee** `τ < 1`: the winning profit `(1 − τ) z − c`. -/
theorem platformFee_payoff_eq {τ : ℝ} (hτ : τ ≠ 1) (Q β : ℝ → ℝ) (c z : ℝ) :
    allocationPayoff (1 - τ) (fun c ↦ c / (1 - τ)) Q c β z =
      ((1 - τ) * z - c) * Q (impliedType β z) :=
  adValorem_payoff_eq (sub_ne_zero.2 hτ.symm) Q β c z

end MobiusPricingGames
