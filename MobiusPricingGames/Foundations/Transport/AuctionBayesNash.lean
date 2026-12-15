/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import MobiusPricingGames.Foundations.Transport.Equilibrium

/-!
# The equilibrium rule is the symmetric Bayes–Nash equilibrium
-/

namespace MobiusPricingGames.Foundations

open Filter Set MeasureTheory Topology

/-! ### The payoff model -/

section PayoffModel

/-- Probability of winning with the price `z` against `n - 1` rivals who all
use the pricing rule `β`, for a weight `A` with `A x` the probability that all
rivals have costs above `x` (in the paper `A = (1 - F)^(n-1)`).

The model is intended for `β` continuous and strictly increasing on `[0,1]`:
then posting `β x` beats exactly the rival types above `x`, so for
`β 0 ≤ z ≤ β 1` the price wins with probability `A x`, where `x ∈ [0,1]` is the
unique type with `β x = z` (selected here by `Function.invFunOn`; see
`auctionWinProb_apply`).  A price `z < β 0` undercuts every rival type and wins
with probability `A 0` (which is `1` for the primitives of `MobiusPricingGames.Foundations.Transport.Primitives`); a price
`z > β 1` is undercut by every rival type and never wins.  Ties occur with
probability zero and are not modelled. -/
noncomputable def auctionWinProb (A β : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z < β 0 then A 0
  else if β 1 < z then 0
  else A (Function.invFunOn β (Icc 0 1) z)

/-- Interim payoff of a firm of cost `c` that posts the price `z` against
rivals using `β`: the markup `z - c` times the probability of winning. -/
noncomputable def auctionPayoff (A β : ℝ → ℝ) (c z : ℝ) : ℝ :=
  (z - c) * auctionWinProb A β z

/-- `β` is a symmetric Bayes–Nash equilibrium of the auction with weight `A`:
no cost type `c ∈ [0,1]` earns more by posting any price `z` than by posting
`β c` when all rivals use `β`. -/
def IsAuctionBayesNash (A β : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, auctionPayoff A β c z ≤ auctionPayoff A β c (β c)

/-- Against a strictly increasing rule, the price `β x` of a type
`x ∈ [0,1]` wins with probability `A x`. -/
theorem auctionWinProb_apply {A β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    auctionWinProb A β (β x) = A x := by
  have h0 : β 0 ≤ β x := hβ.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1
  have h1 : β x ≤ β 1 := hβ.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2
  rw [auctionWinProb, ite_eq_right (not_lt.mpr h0), ite_eq_right (not_lt.mpr h1),
    hβ.injOn.leftInvOn_invFunOn hx]

/-- Against a strictly increasing rule, mimicking type `x ∈ [0,1]` (posting
`β x`) earns `(β x - c) * A x`. -/
theorem auctionPayoff_apply {A β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 1))
    (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    auctionPayoff A β c (β x) = (β x - c) * A x := by
  rw [auctionPayoff, auctionWinProb_apply hβ hx]

/-- **Reduction to mimicking deviations.**  For a rule that is continuous and
strictly increasing on `[0,1]`, if no type gains by mimicking another type,
then no type gains by posting any price.  Prices in `[β 0, β 1]` are those of
some type by the intermediate value theorem; a price `z < β 0` earns
`(z - c) A(0) ≤ (β 0 - c) A(0)`, the payoff of mimicking type `0`; a price
`z > β 1` earns `0 = (β 1 - c) A(1)`, the payoff of mimicking type `1`. -/
theorem isAuctionBayesNash_of_mimicking {A β : ℝ → ℝ}
    (hβc : ContinuousOn β (Icc 0 1)) (hβ : StrictMonoOn β (Icc 0 1))
    (hA0 : 0 ≤ A 0) (hA1 : A 1 = 0)
    (hmim : ∀ c ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      (β x - c) * A x ≤ (β c - c) * A c) :
    IsAuctionBayesNash A β := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  intro c hc z
  rw [auctionPayoff_apply hβ c hc]
  by_cases hlo : z < β 0
  · -- undercutting every rival type: dominated by mimicking type `0`
    rw [auctionPayoff, auctionWinProb, ite_eq_left hlo]
    calc (z - c) * A 0 ≤ (β 0 - c) * A 0 :=
          mul_le_mul_of_nonneg_right (by linarith) hA0
      _ ≤ (β c - c) * A c := hmim c hc 0 h0
  by_cases hhi : β 1 < z
  · -- never winning: the payoff of mimicking type `1`
    rw [auctionPayoff, auctionWinProb, ite_eq_right hlo, ite_eq_left hhi, mul_zero]
    have := hmim c hc 1 h1
    rwa [hA1, mul_zero] at this
  · -- a price in the range of `β` is the price of some type
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc zero_le_one hβc
      ⟨not_lt.mp hlo, not_lt.mp hhi⟩
    rw [auctionPayoff_apply hβ c hx]
    exact hmim c hc x hx

/-- **First-order condition of a differentiable equilibrium.**  If `β` is a
Bayes–Nash equilibrium that is strictly increasing on `[0,1]` and
differentiable at an interior type `c`, then the mimicking payoff
`x ↦ (β x - c) A x` has an interior maximum at `x = c`, so its derivative
vanishes there: this is the equilibrium identity `A β' = B (β - c)`. -/
theorem IsAuctionBayesNash.equilibriumIdentity {A B β : ℝ → ℝ}
    (hNE : IsAuctionBayesNash A β) (hβ : StrictMonoOn β (Icc 0 1))
    {c D : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hA : HasDerivAt A (-B c) c) (hβd : HasDerivAt β D c) :
    EquilibriumIdentity (A c) (B c) (β c) D c := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hmax : IsLocalMax (fun y ↦ (β y - c) * A y) c := by
    filter_upwards [Icc_mem_nhds hc.1 hc.2] with y hy
    have := hNE c hcI (β y)
    rwa [auctionPayoff_apply hβ c hy, auctionPayoff_apply hβ c hcI] at this
  have hderiv : HasDerivAt (fun y ↦ (β y - c) * A y) (D * A c + (β c - c) * -B c) c :=
    (hβd.sub_const c).mul hA
  have h0 := hmax.hasDerivAt_eq_zero hderiv
  rw [EquilibriumIdentity]
  linear_combination h0

end PayoffModel

/-! ### Interior forms of the equilibrium lemmas -/

section Interior

/-- **No deviation to another type's price pays**, from interior derivatives.
If the mimicking payoff `Π(x) = (β*(x) - c) A(x)` is continuous on `[0,1]` and
has derivative `B(x)(c - x)` with `B ≥ 0` at every interior point, then
pricing as one's own type is optimal.  This is `equilibrium_mimicking_le`
without the two-sided derivatives at `0` and `1`. -/
theorem equilibrium_mimicking_le_of_interior {A B betaStar : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hB : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ B x)
    (hcont : ContinuousOn (fun y ↦ (betaStar y - c) * A y) (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ (betaStar y - c) * A y) (B x * (c - x)) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, (betaStar x - c) * A x ≤ (betaStar c - c) * A c := by
  intro x hx
  rcases le_total x c with hxc | hxc
  · -- below one's own cost the payoff is nondecreasing
    have hmono : MonotoneOn (fun y ↦ (betaStar y - c) * A y) (Icc x c) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc hx.1 hc.2)) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hderiv y ⟨hx.1.trans_lt hy.1, hy.2.trans_le hc.2⟩).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hymem : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hy.1, hy.2.trans_le hc.2⟩
        rw [(hderiv y hymem).deriv]
        exact mul_nonneg (hB y hymem) (by linarith [hy.2])
    exact hmono (left_mem_Icc.2 hxc) (right_mem_Icc.2 hxc) hxc
  · -- above it the payoff is nonincreasing
    have hanti : AntitoneOn (fun y ↦ (betaStar y - c) * A y) (Icc c x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Icc_subset_Icc hc.1 hx.2)) ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hderiv y ⟨hc.1.trans_lt hy.1, hy.2.trans_le hx.2⟩).differentiableAt
          |>.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hymem : y ∈ Ioo (0 : ℝ) 1 := ⟨hc.1.trans_lt hy.1, hy.2.trans_le hx.2⟩
        rw [(hderiv y hymem).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hB y hymem) (by linarith [hy.1])
    exact hanti (left_mem_Icc.2 hxc) (right_mem_Icc.2 hxc) hxc

/-- `generalEquilibrium_unique` with the derivatives and the equilibrium
identity required only on the open interval `(0,1)`: two pricing rules
continuous on `[0,1]` that satisfy the identity on `(0,1)` coincide on `[0,1]`.
The invariant `A (βa - βb)` has zero derivative on `(0,1)`, so by the mean
value theorem it is constant on `[0,1]`, equal to its value `0` at `c = 1`. -/
theorem generalEquilibrium_unique_Ioo
    {A B βa βb Da Db : ℝ → ℝ}
    (hAcont : ContinuousOn A (Icc 0 1))
    (hacont : ContinuousOn βa (Icc 0 1))
    (hbcont : ContinuousOn βb (Icc 0 1))
    (hA1 : A 1 = 0)
    (hAne : ∀ c ∈ Ico (0 : ℝ) 1, A c ≠ 0)
    (hAderiv : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B c) c)
    (haderiv : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt βa (Da c) c)
    (hbderiv : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt βb (Db c) c)
    (haid : ∀ c ∈ Ioo (0 : ℝ) 1, EquilibriumIdentity (A c) (B c) (βa c) (Da c) c)
    (hbid : ∀ c ∈ Ioo (0 : ℝ) 1, EquilibriumIdentity (A c) (B c) (βb c) (Db c) c) :
    EqOn βa βb (Icc 0 1) := by
  have hcont : ContinuousOn (fun u ↦ A u * (βa u - βb u)) (Icc 0 1) :=
    hAcont.mul (hacont.sub hbcont)
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun u ↦ A u * (βa u - βb u)) ((fun _ ↦ (0 : ℝ)) y) y := by
    intro y hy
    have ha := haid y hy
    have hb := hbid y hy
    rw [EquilibriumIdentity] at ha hb
    have hprod : HasDerivAt (fun u ↦ A u * (βa u - βb u))
        (-B y * (βa y - βb y) + A y * (Da y - Db y)) y :=
      (hAderiv y hy).mul ((haderiv y hy).sub (hbderiv y hy))
    have h0 : -B y * (βa y - βb y) + A y * (Da y - Db y) = 0 := by
      linear_combination ha - hb
    rwa [h0] at hprod
  -- the invariant vanishes on `[0,1)`, by the mean value theorem on `[x,1]`
  have hIco : EqOn βa βb (Ico 0 1) := by
    intro x hx
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope (fun u ↦ A u * (βa u - βb u))
      (fun _ ↦ (0 : ℝ)) hx.2 (hcont.mono (Icc_subset_Icc hx.1 le_rfl))
      fun y hy ↦ hderiv y ⟨hx.1.trans_lt hy.1, hy.2⟩
    have h1x : (1 : ℝ) - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    rw [hA1, zero_mul, eq_div_iff h1x, zero_mul, zero_sub, zero_eq_neg] at hξ
    rcases mul_eq_zero.mp hξ with h | h
    · exact absurd h (hAne x hx)
    · exact sub_eq_zero.mp h
  -- and at `c = 1` by continuity
  refine hIco.of_subset_closure hacont hbcont Ico_subset_Icc_self ?_
  rw [closure_Ico (zero_ne_one' ℝ)]

end Interior

/-! ### The equilibrium rule under the primitives -/

section Primitives

variable {A B : ℝ → ℝ} {fm fp p : ℝ}

/-- The weight is positive on `[0,1)` under the lower power bound. -/
theorem pos_of_lower_bound (hfm : 0 < fm)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) : 0 < A c :=
  lt_of_lt_of_le (mul_pos hfm (Real.rpow_pos_of_pos (by linarith [hc.2]) p))
    (hlow c ⟨hc.1, hc.2.le⟩)

/-- `generalEquilibrium A` on `[0,1]` only depends on `A` on `[0,1]`. -/
theorem generalEquilibrium_congr {A A' : ℝ → ℝ} (h : EqOn A A' (Icc 0 1)) :
    EqOn (generalEquilibrium A) (generalEquilibrium A') (Icc 0 1) := by
  intro c hc
  have hsub : uIcc c 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le hc.2]
    exact Icc_subset_Icc hc.1 le_rfl
  rw [generalEquilibrium, generalEquilibrium,
    intervalIntegral.integral_congr (h.mono hsub), h hc]

/-- Derivative of the equilibrium rule at an interior cost, for a weight that
is only known to be continuous on `[0,1]`.  The proof applies
`generalEquilibrium_hasDerivAt` to the continuous extension `A ∘ projIcc`,
which agrees with `A` on `[0,1]`. -/
theorem generalEquilibrium_hasDerivAt_of_mem_Ioo
    (hAcont : ContinuousOn A (Icc 0 1)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hAc : A c ≠ 0) (hB : HasDerivAt A (-B c) c) :
    HasDerivAt (generalEquilibrium A) (generalEquilibriumSlope A B c) c := by
  set Ae : ℝ → ℝ := fun y ↦ A (projIcc (0 : ℝ) 1 zero_le_one y) with hAe_def
  have hAe : Continuous Ae :=
    hAcont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun y ↦ (projIcc (0 : ℝ) 1 zero_le_one y).2
  have hEq : EqOn Ae A (Icc 0 1) := fun y hy ↦ by
    simp only [hAe_def, projIcc_of_mem zero_le_one hy]
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 c := Icc_mem_nhds hc.1 hc.2
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hAeB : HasDerivAt Ae (-B c) c :=
    hB.congr_of_eventuallyEq (Filter.mem_of_superset hnhds hEq)
  have h := generalEquilibrium_hasDerivAt Ae B hAe (by rwa [hEq hcI]) hAeB
  have hslope : generalEquilibriumSlope Ae B c = generalEquilibriumSlope A B c := by
    have hsub : uIcc c 1 ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le hcI.2]
      exact Icc_subset_Icc hcI.1 le_rfl
    rw [generalEquilibriumSlope, generalEquilibriumSlope,
      intervalIntegral.integral_congr (hEq.mono hsub), hEq hcI]
  rw [hslope] at h
  exact h.congr_of_eventuallyEq
    (Filter.mem_of_superset hnhds (generalEquilibrium_congr hEq).symm)

/-- The equilibrium rule is differentiable on `(0,1)`. -/
theorem generalEquilibrium_differentiableOn (hfm : 0 < fm)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s) :
    DifferentiableOn ℝ (generalEquilibrium A) (Ioo 0 1) := fun x hx ↦
  (generalEquilibrium_hasDerivAt_of_mem_Ioo hAcont hx
    (pos_of_lower_bound hfm hlow (Ioo_subset_Ico_self hx)).ne'
    (hAderiv x hx)).differentiableAt.differentiableWithinAt

/-- **The equilibrium rule is strictly increasing on `[0,1]`** when `B > 0`
on `(0,1)`: its slope `B ∫_c^1 A / A(c)²` is positive there. -/
theorem generalEquilibrium_strictMonoOn (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hBpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < B x)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p) :
    StrictMonoOn (generalEquilibrium A) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (generalEquilibrium_continuousOn hfm hp hAcont hlow hup) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hAx : 0 < A x := pos_of_lower_bound hfm hlow (Ioo_subset_Ico_self hx)
  rw [(generalEquilibrium_hasDerivAt_of_mem_Ioo hAcont hx hAx.ne' (hAderiv x hx)).deriv,
    generalEquilibriumSlope]
  have hI : 0 < ∫ s in x..(1 : ℝ), A s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs ↦ ?_) hx.2
    · exact (hAcont.mono (Icc_subset_Icc hx.1.le le_rfl)).intervalIntegrable_of_Icc hx.2.le
    · exact pos_of_lower_bound hfm hlow ⟨hx.1.le.trans hs.1.le, hs.2⟩
  have := hBpos x hx
  positivity

/-- **The mimicking payoff is maximised by the truth** for the equilibrium
rule: for every cost `c ∈ [0,1]` and every type `x ∈ [0,1]`,
`(β*(x) - c) A(x) ≤ (β*(c) - c) A(c)`.  Uses only interior derivatives and
continuity of `β*` up to the boundary. -/
theorem generalEquilibrium_mimicking_le (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hB : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ B x)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p)
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∀ x ∈ Icc (0 : ℝ) 1, (generalEquilibrium A x - c) * A x ≤
      (generalEquilibrium A c - c) * A c := by
  refine equilibrium_mimicking_le_of_interior hc hB
    (((generalEquilibrium_continuousOn hfm hp hAcont hlow hup).sub continuousOn_const).mul
      hAcont) fun x hx ↦ ?_
  have hAx : A x ≠ 0 := (pos_of_lower_bound hfm hlow (Ioo_subset_Ico_self hx)).ne'
  exact equilibrium_mimicking_hasDerivAt (hAderiv x hx)
    (generalEquilibrium_hasDerivAt_of_mem_Ioo hAcont hx hAx (hAderiv x hx))
    (generalEquilibrium_identity A B hAx)

/-- **Bayes–Nash equilibrium, uniqueness.**  Under the primitives, a symmetric
Bayes–Nash equilibrium that is continuous and strictly increasing on `[0,1]` and
differentiable on `(0,1)` is the rule `β* = generalEquilibrium A` on `[0,1]`.
No sign condition on `B` is needed for this direction. -/
theorem auction_bayesNash_unique (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hA1 : A 1 = 0)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p)
    {β : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβd : DifferentiableOn ℝ β (Ioo 0 1)) (hNE : IsAuctionBayesNash A β) :
    EqOn β (generalEquilibrium A) (Icc 0 1) := by
  have hAne : ∀ c ∈ Ico (0 : ℝ) 1, A c ≠ 0 := fun c hc ↦
    (pos_of_lower_bound hfm hlow hc).ne'
  have hβD : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt β (deriv β c) c := fun c hc ↦
    (hβd.differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt
  exact generalEquilibrium_unique_Ioo (Da := deriv β)
    (Db := generalEquilibriumSlope A B) hAcont hβc
    (generalEquilibrium_continuousOn hfm hp hAcont hlow hup) hA1 hAne hAderiv hβD
    (fun c hc ↦ generalEquilibrium_hasDerivAt_of_mem_Ioo hAcont hc
      (hAne c (Ioo_subset_Ico_self hc)) (hAderiv c hc))
    (fun c hc ↦ hNE.equilibriumIdentity hβm hc (hAderiv c hc) (hβD c hc))
    (fun c hc ↦ generalEquilibrium_identity A B (hAne c (Ioo_subset_Ico_self hc)))

/-- **Characterisation of Bayes–Nash equilibria in the smooth monotone class.**
For a rule `β` that is continuous and strictly increasing on `[0,1]` and
differentiable on `(0,1)`, `β` is a symmetric Bayes–Nash equilibrium if and
only if it agrees with `β* = generalEquilibrium A` on `[0,1]`. -/
theorem auction_bayesNash_iff (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hA1 : A 1 = 0)
    (hB : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ B x)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p)
    {β : ℝ → ℝ} (hβc : ContinuousOn β (Icc 0 1)) (hβm : StrictMonoOn β (Icc 0 1))
    (hβd : DifferentiableOn ℝ β (Ioo 0 1)) :
    IsAuctionBayesNash A β ↔ EqOn β (generalEquilibrium A) (Icc 0 1) := by
  refine ⟨auction_bayesNash_unique hfm hp hAcont hAderiv hA1 hlow hup hβc hβm hβd,
    fun hEq ↦ ?_⟩
  -- the mimicking payoff of `β = β*` is maximised by the truth
  refine isAuctionBayesNash_of_mimicking hβc hβm
    (pos_of_lower_bound hfm hlow (left_mem_Ico.mpr zero_lt_one)).le hA1
    fun c hc x hx ↦ ?_
  rw [hEq hc, hEq hx]
  exact generalEquilibrium_mimicking_le hfm hp hAcont hAderiv hB hlow hup hc x hx

/-- **Bayes–Nash equilibrium, no profitable deviation.**  Under the primitives
(with `B > 0` on `(0,1)`, which makes `β*` strictly increasing so that the
payoff model applies), for every cost `c ∈ [0,1]` and every price `z`, a firm of
cost `c` facing rivals who use `β* = generalEquilibrium A` earns no more by
posting `z` than by posting `β*(c)`. -/
theorem generalEquilibrium_isBayesNash (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hA1 : A 1 = 0)
    (hBpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < B x)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p) :
    IsAuctionBayesNash A (generalEquilibrium A) :=
  (auction_bayesNash_iff hfm hp hAcont hAderiv hA1 (fun x hx ↦ (hBpos x hx).le) hlow hup
    (generalEquilibrium_continuousOn hfm hp hAcont hlow hup)
    (generalEquilibrium_strictMonoOn hfm hp hAcont hAderiv hBpos hlow hup)
    (generalEquilibrium_differentiableOn hfm hAcont hAderiv hlow)).mpr fun _ _ ↦ rfl

/-- **Bayes–Nash equilibrium, packaged.**  `β*` is continuous and strictly
increasing on `[0,1]`, differentiable on `(0,1)`, and a symmetric Bayes–Nash
equilibrium; and every symmetric Bayes–Nash equilibrium with these regularity
properties agrees with `β*` on `[0,1]`. -/
theorem generalEquilibrium_bayesNash_existsUnique (hfm : 0 < fm) (hp : 0 ≤ p)
    (hAcont : ContinuousOn A (Icc 0 1))
    (hAderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (-B x) x)
    (hA1 : A 1 = 0)
    (hBpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < B x)
    (hlow : ∀ s ∈ Icc (0 : ℝ) 1, fm * (1 - s) ^ p ≤ A s)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, A s ≤ fp * (1 - s) ^ p) :
    (ContinuousOn (generalEquilibrium A) (Icc 0 1) ∧
      StrictMonoOn (generalEquilibrium A) (Icc 0 1) ∧
      DifferentiableOn ℝ (generalEquilibrium A) (Ioo 0 1) ∧
      IsAuctionBayesNash A (generalEquilibrium A)) ∧
    ∀ β : ℝ → ℝ, ContinuousOn β (Icc 0 1) → StrictMonoOn β (Icc 0 1) →
      DifferentiableOn ℝ β (Ioo 0 1) → IsAuctionBayesNash A β →
      EqOn β (generalEquilibrium A) (Icc 0 1) :=
  ⟨⟨generalEquilibrium_continuousOn hfm hp hAcont hlow hup,
    generalEquilibrium_strictMonoOn hfm hp hAcont hAderiv hBpos hlow hup,
    generalEquilibrium_differentiableOn hfm hAcont hAderiv hlow,
    generalEquilibrium_isBayesNash hfm hp hAcont hAderiv hA1 hBpos hlow hup⟩,
    fun _ hβc hβm hβd hNE ↦
      auction_bayesNash_unique hfm hp hAcont hAderiv hA1 hlow hup hβc hβm hβd hNE⟩

end Primitives

end MobiusPricingGames.Foundations
